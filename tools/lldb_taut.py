#!/usr/bin/env python3
"""tools/lldb_taut.py — LLDB Pretty-Printers & Synthetic Children for Taut & Kova Binaries

Usage inside LLDB:
    (lldb) command script import tools/lldb_taut.py

Formats:
  - Taut `Text`    : UTF-8 string preview with exact byte length (reads RC heap header `[rc, len, cap, data...]`)
  - Taut `Bytes`   : length + hex preview (first 16 bytes)
  - Taut `List[T]` : element count + synthetic indexed children `[0]`, `[1]`, ...
  - Taut `Option`  : `None` or `Some(<payload>)`
  - Taut `Result`  : `Ok(<payload>)` or `Err(<payload>)`
  - Kova `KirFunc` : `@<name> (blocks=<nb>, insts=<ni>, params=<np>)`

Run standalone self-test without LLDB:
    python3 tools/lldb_taut.py --self-test
"""

import struct
import sys

try:
    import lldb  # type: ignore
except ImportError:
    lldb = None


# Taut heap buffer header layout (64-bit little-endian):
#   offset  0: i64 refcount
#   offset  8: i64 len
#   offset 16: i64 cap (or data ptr for List/Bytes/Text)
#   offset 24: payload bytes (for inline Text/Bytes) or data_ptr (for boxed List)
TAUT_HDR_LEN_OFF = 8
TAUT_HDR_CAP_OFF = 16
TAUT_HDR_DATA_OFF = 24
MAX_PREVIEW_CHARS = 64
MAX_PREVIEW_BYTES = 16
MAX_SYNTH_ELEMS = 64


def _read_memory(process, addr: int, size: int) -> bytes:
    if process is None or addr == 0 or size <= 0:
        return b""
    if lldb is not None and hasattr(lldb, "SBError"):
        err = lldb.SBError()
        raw = process.ReadMemory(addr, size, err)
        if not err.Success() or raw is None:
            return b""
        return bytes(raw)
    return bytes(process.ReadMemory(addr, size, None))


def _val_addr(valobj) -> int:
    try:
        return int(valobj.GetValueAsUnsigned(0))
    except Exception:
        return 0


def _child_int(valobj, name: str, default: int = 0) -> int:
    c = valobj.GetChildMemberWithName(name)
    if c is None or not c.IsValid():
        return default
    try:
        return int(c.GetValueAsSigned(default))
    except Exception:
        return default


def format_taut_text_bytes(raw: bytes, total_len: int) -> str:
    decoded = raw.decode("utf-8", errors="replace")
    escaped = (
        decoded.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    if total_len > len(raw):
        return f'"{escaped}..." (len={total_len})'
    return f'"{escaped}" (len={total_len})'


def format_taut_bytes_preview(raw: bytes, total_len: int) -> str:
    hex_str = " ".join(f"{b:02x}" for b in raw[:MAX_PREVIEW_BYTES])
    if total_len > MAX_PREVIEW_BYTES:
        return f"Bytes(len={total_len}) [{hex_str} ...]"
    return f"Bytes(len={total_len}) [{hex_str}]"


def taut_text_summary(valobj, _internal_dict) -> str:
    """LLDB summary provider for Taut `Text` values."""
    addr = _val_addr(valobj)
    if addr == 0:
        return '"" (null)'
    proc = valobj.GetProcess()
    hdr = _read_memory(proc, addr, 24)
    if len(hdr) < 24:
        return f"Text(0x{addr:x})"
    _rc, length, _cap = struct.unpack("<qqq", hdr)
    if length < 0 or length > (1 << 30):
        return f"Text(0x{addr:x}, invalid len={length})"
    n_read = min(length, MAX_PREVIEW_CHARS)
    payload = _read_memory(proc, addr + TAUT_HDR_DATA_OFF, n_read)
    return format_taut_text_bytes(payload, length)


def taut_bytes_summary(valobj, _internal_dict) -> str:
    """LLDB summary provider for Taut `Bytes` buffers."""
    addr = _val_addr(valobj)
    if addr == 0:
        return "Bytes(null)"
    proc = valobj.GetProcess()
    hdr = _read_memory(proc, addr, 24)
    if len(hdr) < 24:
        return f"Bytes(0x{addr:x})"
    _rc, length, _cap = struct.unpack("<qqq", hdr)
    if length < 0 or length > (1 << 30):
        return f"Bytes(0x{addr:x}, invalid len={length})"
    n_read = min(length, MAX_PREVIEW_BYTES)
    payload = _read_memory(proc, addr + TAUT_HDR_DATA_OFF, n_read)
    return format_taut_bytes_preview(payload, length)


def taut_list_summary(valobj, _internal_dict) -> str:
    """LLDB summary provider for Taut `List[T]` containers."""
    addr = _val_addr(valobj)
    if addr == 0:
        return "List(null)"
    proc = valobj.GetProcess()
    hdr = _read_memory(proc, addr, 24)
    if len(hdr) < 24:
        return f"List(0x{addr:x})"
    _rc, length, cap = struct.unpack("<qqq", hdr)
    if length < 0 or length > (1 << 30):
        return f"List(0x{addr:x}, invalid len={length})"
    return f"List(len={length}, cap={cap})"


class TautListSyntheticProvider:
    """LLDB synthetic child provider for Taut `List[T]` (`[0]`, `[1]`, ...)."""

    def __init__(self, valobj, _internal_dict):
        self.valobj = valobj
        self.length = 0
        self.data_ptr = 0
        self.elem_size = 8
        self.update()

    def num_children(self) -> int:
        return min(self.length, MAX_SYNTH_ELEMS)

    def get_child_index(self, name: str) -> int:
        if name.startswith("[") and name.endswith("]"):
            try:
                return int(name[1:-1])
            except ValueError:
                return -1
        return -1

    def get_child_at_index(self, index: int):
        if index < 0 or index >= self.num_children() or self.data_ptr == 0:
            return None
        elem_addr = self.data_ptr + index * self.elem_size
        if hasattr(self.valobj, "CreateValueFromAddress"):
            elem_ty = self.valobj.GetType()
            return self.valobj.CreateValueFromAddress(f"[{index}]", elem_addr, elem_ty)
        proc = self.valobj.GetProcess()
        raw = _read_memory(proc, elem_addr, self.elem_size)
        val = struct.unpack("<q", raw)[0] if len(raw) == 8 else 0
        return (f"[{index}]", val)

    def update(self):
        addr = _val_addr(self.valobj)
        self.length = 0
        self.data_ptr = 0
        if addr == 0:
            return False
        proc = self.valobj.GetProcess()
        hdr = _read_memory(proc, addr, 32)
        if len(hdr) < 32:
            return False
        _rc, length, _cap, data_ptr = struct.unpack("<qqqq", hdr)
        if 0 <= length <= (1 << 30):
            self.length = length
            self.data_ptr = data_ptr
        return False


def taut_option_summary(valobj, _internal_dict) -> str:
    """LLDB summary provider for Taut `Option[T]` (`tag == 0 => None`, `tag == 1 => Some(val)`)."""
    tag = _child_int(valobj, "tag", -1)
    if tag == 0:
        return "None"
    if tag == 1:
        val = valobj.GetChildMemberWithName("value")
        if val is not None and val.IsValid():
            s = val.GetSummary() or val.GetValue() or "?"
            return f"Some({s})"
        return "Some(...)"
    return f"Option(tag={tag})"


def taut_result_summary(valobj, _internal_dict) -> str:
    """LLDB summary provider for Taut `Result[T, E]` (`tag == 0 => Ok(val)`, `tag == 1 => Err(err)`)."""
    tag = _child_int(valobj, "tag", -1)
    if tag == 0:
        val = valobj.GetChildMemberWithName("ok") or valobj.GetChildMemberWithName("value")
        s = (val.GetSummary() or val.GetValue() or "?") if (val is not None and val.IsValid()) else "..."
        return f"Ok({s})"
    if tag == 1:
        val = valobj.GetChildMemberWithName("err") or valobj.GetChildMemberWithName("value")
        s = (val.GetSummary() or val.GetValue() or "?") if (val is not None and val.IsValid()) else "..."
        return f"Err({s})"
    return f"Result(tag={tag})"


def kova_kir_func_summary(valobj, _internal_dict) -> str:
    """LLDB summary provider for Kova `KirFunc` records."""
    name_v = valobj.GetChildMemberWithName("name")
    fname = taut_text_summary(name_v, {}) if (name_v is not None and name_v.IsValid()) else '"?"'
    blocks_v = valobj.GetChildMemberWithName("blocks")
    insts_v = valobj.GetChildMemberWithName("insts")
    nb = 0
    ni = 0
    proc = valobj.GetProcess()
    if blocks_v is not None and blocks_v.IsValid():
        bh = _read_memory(proc, _val_addr(blocks_v), 24)
        if len(bh) == 24:
            nb = struct.unpack("<qqq", bh)[1]
    if insts_v is not None and insts_v.IsValid():
        ih = _read_memory(proc, _val_addr(insts_v), 24)
        if len(ih) == 24:
            ni = struct.unpack("<qqq", ih)[1]
    return f"KirFunc({fname}, blocks={nb}, insts={ni})"


def __lldb_init_module(debugger, _internal_dict):
    """Register all Taut & Kova formatters automatically on `command script import`."""
    cat = "Taut"
    cmds = [
        f'type summary add -w {cat} -F lldb_taut.taut_text_summary -x "^(Taut|taut_)?Text$"',
        f'type summary add -w {cat} -F lldb_taut.taut_bytes_summary -x "^(Taut|taut_)?Bytes$"',
        f'type summary add -w {cat} -F lldb_taut.taut_list_summary -x "^(Taut|taut_)?List<.*>$"',
        f'type synthetic add -w {cat} -l lldb_taut.TautListSyntheticProvider -x "^(Taut|taut_)?List<.*>$"',
        f'type summary add -w {cat} -F lldb_taut.taut_option_summary -x "^(Taut|taut_)?Option<.*>$"',
        f'type summary add -w {cat} -F lldb_taut.taut_result_summary -x "^(Taut|taut_)?Result<.*>$"',
        f'type summary add -w {cat} -F lldb_taut.kova_kir_func_summary -x "^(.*::)?KirFunc$"',
        f"type category enable {cat}",
    ]
    for cmd in cmds:
        debugger.HandleCommand(cmd)
    print("Loaded Taut & Kova LLDB formatters (category: Taut)")


# ---------------------------------------------------------------------------
# Standalone Self-Test (validates all formatter logic on mock byte layouts)
# ---------------------------------------------------------------------------
class _MockProcess:
    def __init__(self):
        self.mem = {}

    def put(self, addr: int, data: bytes):
        self.mem[addr] = data

    def ReadMemory(self, addr: int, size: int, _err):
        for base, buf in self.mem.items():
            if base <= addr < base + len(buf):
                off = addr - base
                return buf[off : off + size]
        return b""


class _MockSBValue:
    def __init__(self, proc, value=0, summary=None, children=None):
        self._proc = proc
        self._value = value
        self._summary = summary
        self._children = children or {}

    def IsValid(self) -> bool:
        return True

    def GetProcess(self):
        return self._proc

    def GetValueAsUnsigned(self, default=0) -> int:
        return int(self._value) if isinstance(self._value, int) else default

    def GetValueAsSigned(self, default=0) -> int:
        return int(self._value) if isinstance(self._value, int) else default

    def GetSummary(self):
        return self._summary

    def GetValue(self):
        return str(self._value)

    def GetChildMemberWithName(self, name: str):
        return self._children.get(name)


def _run_self_test() -> int:
    proc = _MockProcess()

    # 1. Text layout: rc=1, len=11, cap=16, "hello\tworld"
    txt_addr = 0x1000
    proc.put(txt_addr, struct.pack("<qqq", 1, 11, 16) + b"hello\tworld")
    s_txt = taut_text_summary(_MockSBValue(proc, txt_addr), {})
    assert s_txt == '"hello\\tworld" (len=11)', f"unexpected text summary: {s_txt}"

    # 2. Bytes layout: rc=1, len=4, cap=8, [de ad be ef]
    bytes_addr = 0x2000
    proc.put(bytes_addr, struct.pack("<qqq", 1, 4, 8) + bytes([0xDE, 0xAD, 0xBE, 0xEF]))
    s_bytes = taut_bytes_summary(_MockSBValue(proc, bytes_addr), {})
    assert s_bytes == "Bytes(len=4) [de ad be ef]", f"unexpected bytes summary: {s_bytes}"

    # 3. List[Int] layout: rc=1, len=3, cap=4, data_ptr=0x3100 -> [10, 20, 30]
    list_addr = 0x3000
    data_addr = 0x3100
    proc.put(list_addr, struct.pack("<qqqq", 1, 3, 4, data_addr))
    proc.put(data_addr, struct.pack("<qqq", 10, 20, 30))
    list_v = _MockSBValue(proc, list_addr)
    assert taut_list_summary(list_v, {}) == "List(len=3, cap=4)"
    synth = TautListSyntheticProvider(list_v, {})
    assert synth.num_children() == 3
    assert synth.get_child_at_index(0) == ("[0]", 10)
    assert synth.get_child_at_index(2) == ("[2]", 30)

    # 4. Option & Result
    none_v = _MockSBValue(proc, children={"tag": _MockSBValue(proc, 0)})
    some_v = _MockSBValue(
        proc,
        children={"tag": _MockSBValue(proc, 1), "value": _MockSBValue(proc, 42)},
    )
    assert taut_option_summary(none_v, {}) == "None"
    assert taut_option_summary(some_v, {}) == "Some(42)"

    ok_v = _MockSBValue(
        proc,
        children={"tag": _MockSBValue(proc, 0), "ok": _MockSBValue(proc, 99)},
    )
    err_v = _MockSBValue(
        proc,
        children={"tag": _MockSBValue(proc, 1), "err": _MockSBValue(proc, 0, summary='"boom"')},
    )
    assert taut_result_summary(ok_v, {}) == "Ok(99)"
    assert taut_result_summary(err_v, {}) == 'Err("boom")'

    # 5. Kova KirFunc
    fn_name_addr = 0x4000
    fn_blks_addr = 0x4100
    fn_insts_addr = 0x4200
    proc.put(fn_name_addr, struct.pack("<qqq", 1, 10, 16) + b"boot_entry")
    proc.put(fn_blks_addr, struct.pack("<qqq", 1, 2, 4))
    proc.put(fn_insts_addr, struct.pack("<qqq", 1, 7, 8))
    kf_v = _MockSBValue(
        proc,
        children={
            "name": _MockSBValue(proc, fn_name_addr),
            "blocks": _MockSBValue(proc, fn_blks_addr),
            "insts": _MockSBValue(proc, fn_insts_addr),
        },
    )
    s_kf = kova_kir_func_summary(kf_v, {})
    assert s_kf == 'KirFunc("boot_entry" (len=10), blocks=2, insts=7)', f"unexpected KirFunc: {s_kf}"

    print("PASS: tools/lldb_taut.py self-test (Text, Bytes, List, Option, Result, KirFunc)")
    return 0


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        sys.exit(_run_self_test())
    print("Import this module inside LLDB via: command script import tools/lldb_taut.py")
    print("Or run standalone validation via: python3 tools/lldb_taut.py --self-test")
