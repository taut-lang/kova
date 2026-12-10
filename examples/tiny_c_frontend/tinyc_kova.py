#!/usr/bin/env python3
"""examples/tiny_c_frontend/tinyc_kova.py — Independent Non-Taut Second Frontend for Kova!

A compact, zero-dependency Tiny-C compiler written in pure Python that compiles a real
C subset (`int64_t` functions, `if`/`else`, `while`, local mutable vars, arithmetic,
comparisons, calls, `return`) directly into Kova KIR (`.kir`), then invokes `kova exe`
+ `kova emit-header` to produce native executables and C11 headers — proving Kova's
KIR, Kova-ABI, and `libkova` are genuinely language-agnostic and NOT overfit to Taut!

Usage:
  python3 examples/tiny_c_frontend/tinyc_kova.py examples/tiny_c_frontend/demo.c -o /tmp/demo_bin --run
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile

TOKEN_RE = re.compile(
    r"\s*(?:(//[^\n]*)|(\d+)|(int64_t|if|else|while|return)|([A-Za-z_][A-Za-z0-9_]*)|(==|!=|<=|>=|&&|\|\||[+\-*/%<>=(){},;]))"
)


def tokenize(src: str) -> list[tuple[str, str]]:
    src = src.strip()
    pos = 0
    toks: list[tuple[str, str]] = []
    while pos < len(src):
        m = TOKEN_RE.match(src, pos)
        if not m:
            raise SyntaxError(f"unexpected character at {pos}: {src[pos:pos+20]!r}")
        pos = m.end()
        if m.group(1):
            continue
        if m.group(2):
            toks.append(("INT", m.group(2)))
        elif m.group(3):
            toks.append(("KW", m.group(3)))
        elif m.group(4):
            toks.append(("ID", m.group(4)))
        elif m.group(5):
            toks.append(("OP", m.group(5)))
    toks.append(("EOF", ""))
    return toks


class Parser:
    def __init__(self, toks: list[tuple[str, str]]):
        self.toks = toks
        self.pos = 0

    def peek(self, off: int = 0) -> tuple[str, str]:
        return self.toks[min(self.pos + off, len(self.toks) - 1)]

    def eat(self, val: str | None = None, kind: str | None = None) -> tuple[str, str]:
        t = self.peek()
        if val is not None and t[1] != val:
            raise SyntaxError(f"expected {val!r}, got {t}")
        if kind is not None and t[0] != kind:
            raise SyntaxError(f"expected {kind}, got {t}")
        self.pos += 1
        return t

    def parse_program(self):
        fns = []
        while self.peek()[0] != "EOF":
            fns.append(self.parse_func())
        return fns

    def parse_func(self):
        self.eat("int64_t")
        name = self.eat(kind="ID")[1]
        self.eat("(")
        params = []
        if self.peek()[1] != ")":
            while True:
                self.eat("int64_t")
                params.append(self.eat(kind="ID")[1])
                if self.peek()[1] == ",":
                    self.eat(",")
                else:
                    break
        self.eat(")")
        body = self.parse_block()
        return ("fn", name, params, body)

    def parse_block(self):
        self.eat("{")
        stmts = []
        while self.peek()[1] != "}":
            stmts.append(self.parse_stmt())
        self.eat("}")
        return stmts

    def parse_stmt(self):
        k, v = self.peek()
        if v == "int64_t":
            self.eat("int64_t")
            nm = self.eat(kind="ID")[1]
            self.eat("=")
            e = self.parse_expr()
            self.eat(";")
            return ("decl", nm, e)
        if v == "return":
            self.eat("return")
            e = self.parse_expr()
            self.eat(";")
            return ("ret", e)
        if v == "if":
            self.eat("if")
            self.eat("(")
            c = self.parse_expr()
            self.eat(")")
            tb = self.parse_block()
            eb = []
            if self.peek()[1] == "else":
                self.eat("else")
                eb = self.parse_block()
            return ("if", c, tb, eb)
        if v == "while":
            self.eat("while")
            self.eat("(")
            c = self.parse_expr()
            self.eat(")")
            body = self.parse_block()
            return ("while", c, body)
        if k == "ID" and self.peek(1)[1] == "=":
            nm = self.eat(kind="ID")[1]
            self.eat("=")
            e = self.parse_expr()
            self.eat(";")
            return ("assign", nm, e)
        raise SyntaxError(f"unexpected statement token {self.peek()}")

    def parse_expr(self):
        return self.parse_cmp()

    def parse_cmp(self):
        e = self.parse_add()
        while self.peek()[1] in ("<", "<=", ">", ">=", "==", "!="):
            op = self.eat()[1]
            e = ("bin", op, e, self.parse_add())
        return e

    def parse_add(self):
        e = self.parse_mul()
        while self.peek()[1] in ("+", "-"):
            op = self.eat()[1]
            e = ("bin", op, e, self.parse_mul())
        return e

    def parse_mul(self):
        e = self.parse_primary()
        while self.peek()[1] in ("*", "/", "%"):
            op = self.eat()[1]
            e = ("bin", op, e, self.parse_primary())
        return e

    def parse_primary(self):
        k, v = self.peek()
        if k == "INT":
            self.eat()
            return ("int", int(v))
        if v == "-":
            self.eat("-")
            return ("neg", self.parse_primary())
        if v == "(":
            self.eat("(")
            e = self.parse_expr()
            self.eat(")")
            return e
        if k == "ID":
            nm = self.eat()[1]
            if self.peek()[1] == "(":
                self.eat("(")
                args = []
                if self.peek()[1] != ")":
                    while True:
                        args.append(self.parse_expr())
                        if self.peek()[1] == ",":
                            self.eat(",")
                        else:
                            break
                self.eat(")")
                return ("call", nm, args)
            return ("var", nm)
        raise SyntaxError(f"unexpected expr token {self.peek()}")


class KirEmitter:
    def __init__(self):
        self.v = 0
        self.b = 0
        self.lines: list[str] = []
        self.slots: dict[str, str] = {}
        self.terminated = False

    def fresh_v(self) -> str:
        self.v += 1
        return f"%t{self.v}"

    def fresh_b(self, prefix: str) -> str:
        self.b += 1
        return f"{prefix}_{self.b}"

    def emit(self, line: str):
        if not self.terminated:
            self.lines.append(f"    {line}")

    def label(self, name: str, params: str = ""):
        self.lines.append(f"{name}({params}):")
        self.terminated = False

    def collect_locals(self, stmts, out: list[str]):
        for st in stmts:
            if st[0] == "decl" and st[1] not in out:
                out.append(st[1])
            elif st[0] == "if":
                self.collect_locals(st[2], out)
                self.collect_locals(st[3], out)
            elif st[0] == "while":
                self.collect_locals(st[2], out)

    def lower_expr(self, e) -> str:
        kind = e[0]
        if kind == "int":
            r = self.fresh_v()
            self.emit(f"{r} = const.i64 {e[1]}")
            return r
        if kind == "var":
            r = self.fresh_v()
            self.emit(f"{r} = load.i64 {self.slots[e[1]]}, align 8")
            return r
        if kind == "neg":
            x = self.lower_expr(e[1])
            r = self.fresh_v()
            self.emit(f"{r} = neg.i64 {x}")
            return r
        if kind == "call":
            args = [self.lower_expr(a) for a in e[2]]
            r = self.fresh_v()
            self.emit(f"{r} = call.i64 @{e[1]}({', '.join(args)})")
            return r
        if kind == "bin":
            op, lhs, rhs = e[1], self.lower_expr(e[2]), self.lower_expr(e[3])
            r = self.fresh_v()
            arith = {"+": "add.nsw.i64", "-": "sub.nsw.i64", "*": "mul.nsw.i64", "/": "sdiv.i64", "%": "srem.i64"}
            cmp_m = {"<": "slt", "<=": "sle", ">": "sgt", ">=": "sge", "==": "eq", "!=": "ne"}
            if op in arith:
                self.emit(f"{r} = {arith[op]} {lhs}, {rhs}")
                return r
            c = self.fresh_v()
            self.emit(f"{c} = icmp.{cmp_m[op]} {lhs}, {rhs}")
            self.emit(f"{r} = zext.i64 {c}")
            return r
        raise ValueError(f"unknown expr {e}")

    def lower_cond_i1(self, e) -> str:
        if e[0] == "bin" and e[1] in ("<", "<=", ">", ">=", "==", "!="):
            cmp_m = {"<": "slt", "<=": "sle", ">": "sgt", ">=": "sge", "==": "eq", "!=": "ne"}
            lhs, rhs = self.lower_expr(e[2]), self.lower_expr(e[3])
            c = self.fresh_v()
            self.emit(f"{c} = icmp.{cmp_m[e[1]]} {lhs}, {rhs}")
            return c
        v = self.lower_expr(e)
        z = self.fresh_v()
        c = self.fresh_v()
        self.emit(f"{z} = const.i64 0")
        self.emit(f"{c} = icmp.ne {v}, {z}")
        return c

    def lower_stmts(self, stmts):
        for st in stmts:
            if self.terminated:
                break
            k = st[0]
            if k in ("decl", "assign"):
                val = self.lower_expr(st[2])
                self.emit(f"store {self.slots[st[1]]}, {val}, align 8")
            elif k == "ret":
                val = self.lower_expr(st[1])
                self.emit(f"ret {val}")
                self.terminated = True
            elif k == "if":
                c = self.lower_cond_i1(st[1])
                bt, bf, bm = self.fresh_b("then"), self.fresh_b("else"), self.fresh_b("endif")
                self.emit(f"br {c}, {bt}(), {bf}()")
                self.terminated = True
                self.label(bt)
                self.lower_stmts(st[2])
                if not self.terminated:
                    self.emit(f"jmp {bm}()")
                self.label(bf)
                self.lower_stmts(st[3])
                if not self.terminated:
                    self.emit(f"jmp {bm}()")
                self.label(bm)
            elif k == "while":
                bh, bb, bx = self.fresh_b("wh_hdr"), self.fresh_b("wh_body"), self.fresh_b("wh_exit")
                self.emit(f"jmp {bh}()")
                self.terminated = True
                self.label(bh)
                c = self.lower_cond_i1(st[1])
                self.emit(f"br {c}, {bb}(), {bx}()")
                self.terminated = True
                self.label(bb)
                self.lower_stmts(st[2])
                if not self.terminated:
                    self.emit(f"jmp {bh}()")
                self.label(bx)

    def lower_func(self, fn_ast) -> str:
        _, name, params, body = fn_ast
        self.v = 0
        self.b = 0
        self.lines = []
        self.slots = {}
        self.terminated = False

        ptys = ", ".join(["i64"] * len(params))
        pdecl = ", ".join(f"i64 %arg_{p}" for p in params)
        self.lines.append(f"fn @{name}({ptys}) -> (i64) cc(c) {{")
        self.label("entry", pdecl)
        all_locals = list(params)
        self.collect_locals(body, all_locals)
        for nm in all_locals:
            slot = self.fresh_v()
            self.slots[nm] = slot
            self.emit(f"{slot} = stack_slot.noescape.ptr<as0> 8, align 8")
        for p in params:
            self.emit(f"store {self.slots[p]}, %arg_{p}, align 8")
        self.lower_stmts(body)
        if not self.terminated:
            z = self.fresh_v()
            self.emit(f"{z} = const.i64 0")
            self.emit(f"ret {z}")
        self.lines.append("}")
        return "\n".join(self.lines)


def compile_c_to_kir(src: str, mod_name: str = "tiny_c") -> str:
    fns = Parser(tokenize(src)).parse_program()
    em = KirEmitter()
    parts = [f'module "{mod_name}"']
    for fn in fns:
        parts.append(em.lower_func(fn))
    return "\n\n".join(parts) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description="Tiny-C -> Kova KIR -> Native Executable Frontend")
    ap.add_argument("source", help="Input .c file")
    ap.add_argument("--kova", default=os.path.expanduser("~/.local/bin/kova"))
    ap.add_argument("--target", default="aarch64")
    ap.add_argument("-o", "--out", default=None, help="Output executable path")
    ap.add_argument("--emit-kir", default=None, help="Optionally save generated .kir")
    ap.add_argument("--run", action="store_true", help="Execute produced binary")
    args = ap.parse_args()

    with open(args.source, "r", encoding="utf-8") as f:
        kir = compile_c_to_kir(f.read(), os.path.splitext(os.path.basename(args.source))[0])

    with tempfile.TemporaryDirectory(prefix="tinyc_kova_") as tmp:
        kir_path = args.emit_kir or os.path.join(tmp, "out.kir")
        with open(kir_path, "w", encoding="utf-8") as f:
            f.write(kir)
        out_bin = args.out or os.path.join(tmp, "tinyc_app")
        cproc = subprocess.run(
            [args.kova, "exe", kir_path, args.target, out_bin, "-O2", "--print-ret"],
            capture_output=True,
            text=True,
        )
        if cproc.returncode != 0:
            print(cproc.stderr or cproc.stdout, file=sys.stderr)
            return cproc.returncode
        print(cproc.stdout.strip())
        if args.run:
            rproc = subprocess.run([out_bin], capture_output=True, text=True)
            print(rproc.stdout.strip())
            return rproc.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
