/* Shared Kova site interactions: syntax highlighting (KIR/C/Rust/Python/Shell/Taut),
   copy buttons, accessible ARIA tabs (with hidden=until-found beforematch sync),
   filter search, scrollspy, popover drawer, and EN / 中文 toggle. */

(function (global) {
  "use strict";

  const KIR_KEYWORDS = new Set([
    "module", "fn", "extern", "data", "data.mut", "bss", "cc", "preserve",
    "ctx", "pinned", "ret", "jmp", "br", "br.hot", "br.cold", "switch",
    "call", "call_indirect", "tailcall", "unreachable", "trap",
    "const", "add", "sub", "mul", "sdiv", "udiv", "srem", "urem",
    "and", "or", "xor", "shl", "lshr", "ashr", "icmp", "fcmp",
    "fadd", "fsub", "fmul", "fdiv", "fmadd", "select", "freeze",
    "load", "store", "ptr_add", "stack_slot", "sym_addr", "ret_val",
    "intrin", "target_op", "assume", "assert", "align", "atomic_load",
    "atomic_store", "atomic_cas", "atomic_rmw"
  ]);

  const KIR_TYPES = new Set([
    "i1", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64",
    "f16", "bf16", "f32", "f64", "v128", "ptr", "void"
  ]);

  const SHELL_CMDS = new Set([
    "kova", "taut", "curl", "tar", "export", "git", "python3", "bash", "sh",
    "cc", "clang", "z3", "cargo", "rustc", "lipo", "codesign", "wasmtime",
    "Invoke-WebRequest", "Expand-Archive", "sha256sum"
  ]);

  const C_KEYWORDS = new Set([
    "static", "const", "char", "int", "void", "return", "if", "else", "while",
    "for", "struct", "enum", "typedef", "extern", "include", "pragma", "sizeof"
  ]);

  const C_TYPES = new Set([
    "int8_t", "int16_t", "int32_t", "int64_t", "uint8_t", "uint16_t",
    "uint32_t", "uint64_t", "size_t", "bool", "FILE"
  ]);

  const RUST_KEYWORDS = new Set([
    "pub", "const", "fn", "let", "mut", "use", "extern", "unsafe", "return",
    "if", "else", "match", "for", "in", "while", "struct", "enum", "impl", "mod"
  ]);

  const RUST_TYPES = new Set([
    "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize", "isize",
    "bool", "str", "String", "Result", "Option", "CString", "Vec"
  ]);

  const PY_KEYWORDS = new Set([
    "from", "import", "as", "def", "class", "return", "for", "in", "while",
    "if", "elif", "else", "with", "assert", "True", "False", "None", "and", "or", "not"
  ]);

  function escHtml(s) {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;");
  }

  function span(cls, text) {
    return `<span class="${cls}">${escHtml(text)}</span>`;
  }

  function highlightKir(code) {
    return code.split("\n").map((line) => {
      const trimmed = line.trimStart();
      if (trimmed.startsWith("//") || trimmed.startsWith(";")) {
        return span("hl-cm", line);
      }
      let out = "";
      let i = 0;
      const n = line.length;
      while (i < n) {
        const ch = line[i];
        const next = i + 1 < n ? line[i + 1] : "";
        if (ch === "/" && next === "/") {
          out += span("hl-cm", line.slice(i));
          break;
        }
        if (ch === '"') {
          let j = i + 1;
          while (j < n && line[j] !== '"') {
            if (line[j] === "\\" && j + 1 < n) j += 2;
            else j += 1;
          }
          if (j < n) j += 1;
          out += span("hl-str", line.slice(i, j));
          i = j;
          continue;
        }
        if (ch === "%") {
          let j = i + 1;
          while (j < n && /[A-Za-z0-9_.]/.test(line[j])) j += 1;
          out += span("hl-var", line.slice(i, j));
          i = j;
          continue;
        }
        if (ch === "@") {
          let j = i + 1;
          while (j < n && /[A-Za-z0-9_.$]/.test(line[j])) j += 1;
          out += span("hl-fn", line.slice(i, j));
          i = j;
          continue;
        }
        if (/[0-9]/.test(ch) || (ch === "-" && /[0-9]/.test(next) && (i === 0 || /[\s,(]/.test(line[i - 1])))) {
          let j = i + 1;
          if (ch === "0" && (line[j] === "x" || line[j] === "X")) {
            j += 1;
            while (j < n && /[0-9a-fA-F_]/.test(line[j])) j += 1;
          } else {
            while (j < n && /[0-9_.]/.test(line[j])) j += 1;
          }
          out += span("hl-num", line.slice(i, j));
          i = j;
          continue;
        }
        if (/[A-Za-z_]/.test(ch)) {
          let j = i + 1;
          while (j < n && /[A-Za-z0-9_.]/.test(line[j])) j += 1;
          const word = line.slice(i, j);
          const head = word.split(".")[0];
          if (word.startsWith("ptr") && line[j] === "<") {
            let k = j + 1;
            while (k < n && line[k] !== ">") k += 1;
            if (k < n) k += 1;
            out += span("hl-ty", line.slice(i, k));
            i = k;
            continue;
          }
          if (line[j] === ":" && i === line.length - trimmed.length) {
            out += span("hl-attr", word);
          } else if (KIR_TYPES.has(word)) {
            out += span("hl-ty", word);
          } else if (KIR_KEYWORDS.has(word) || KIR_KEYWORDS.has(head)) {
            const dot = word.indexOf(".");
            if (dot > 0) {
              const parts = word.split(".");
              const last = parts[parts.length - 1];
              if (KIR_TYPES.has(last)) {
                out += span("hl-kw", parts.slice(0, -1).join(".")) + "." + span("hl-ty", last);
              } else {
                out += span("hl-kw", word);
              }
            } else {
              out += span("hl-kw", word);
            }
          } else {
            out += escHtml(word);
          }
          i = j;
          continue;
        }
        if ((ch === "-" && next === ">") || (ch === "=" && next === ">")) {
          out += span("hl-op", ch + next);
          i += 2;
          continue;
        }
        out += escHtml(ch);
        i += 1;
      }
      return out;
    }).join("\n");
  }

  function highlightShell(code) {
    return code.split("\n").map((line) => {
      const trimmed = line.trimStart();
      if (trimmed.startsWith("#")) return span("hl-cm", line);
      let out = "";
      let i = 0;
      const n = line.length;
      let isCmdStart = true;
      while (i < n) {
        const ch = line[i];
        if (ch === "#" && (i === 0 || /\s/.test(line[i - 1]))) {
          out += span("hl-cm", line.slice(i));
          break;
        }
        if (ch === '"' || ch === "'") {
          let j = i + 1;
          while (j < n && line[j] !== ch) {
            if (ch === '"' && line[j] === "\\" && j + 1 < n) j += 2;
            else j += 1;
          }
          if (j < n) j += 1;
          out += span("hl-str", line.slice(i, j));
          i = j;
          isCmdStart = false;
          continue;
        }
        if (ch === "$") {
          let j = i + 1;
          while (j < n && /[A-Za-z0-9_:{}.]/.test(line[j])) j += 1;
          out += span("hl-var", line.slice(i, j));
          i = j;
          continue;
        }
        if (/[A-Za-z0-9_./-]/.test(ch)) {
          let j = i;
          while (j < n && /[A-Za-z0-9_./:=+-]/.test(line[j])) j += 1;
          const tok = line.slice(i, j);
          if (tok.startsWith("-")) {
            out += span("hl-attr", tok);
          } else if (tok.includes("=") && /^[A-Za-z_][A-Za-z0-9_]*=/.test(tok)) {
            const eq = tok.indexOf("=");
            out += span("hl-var", tok.slice(0, eq)) + "=" + span("hl-str", tok.slice(eq + 1));
          } else if (isCmdStart && (SHELL_CMDS.has(tok) || tok.endsWith("/kova") || tok.endsWith("kova.exe"))) {
            out += span("hl-fn", tok);
            isCmdStart = false;
          } else {
            out += escHtml(tok);
            isCmdStart = false;
          }
          i = j;
          continue;
        }
        if (ch === "|" || ch === "&" || ch === ";") {
          out += span("hl-op", ch);
          isCmdStart = true;
        } else {
          out += escHtml(ch);
        }
        i += 1;
      }
      return out;
    }).join("\n");
  }

  function highlightCLike(code, kwSet, tySet, hashComment) {
    let out = "";
    let i = 0;
    const n = code.length;
    while (i < n) {
      const ch = code[i];
      const next = i + 1 < n ? code[i + 1] : "";
      if (hashComment && ch === "#") {
        let j = i + 1;
        while (j < n && code[j] !== "\n") j += 1;
        out += span("hl-cm", code.slice(i, j));
        i = j;
        continue;
      }
      if (!hashComment && ch === "#" && (i === 0 || code[i - 1] === "\n")) {
        let j = i + 1;
        while (j < n && code[j] !== "\n") j += 1;
        out += span("hl-attr", code.slice(i, j));
        i = j;
        continue;
      }
      if (ch === "/" && next === "/") {
        let j = i + 2;
        while (j < n && code[j] !== "\n") j += 1;
        out += span("hl-cm", code.slice(i, j));
        i = j;
        continue;
      }
      if (ch === "/" && next === "*") {
        let j = i + 2;
        while (j + 1 < n && !(code[j] === "*" && code[j + 1] === "/")) j += 1;
        j = Math.min(n, j + 2);
        out += span("hl-cm", code.slice(i, j));
        i = j;
        continue;
      }
      if (ch === '"' || ch === "'") {
        let j = i + 1;
        while (j < n && code[j] !== ch) {
          if (code[j] === "\\" && j + 1 < n) j += 2;
          else j += 1;
        }
        if (j < n) j += 1;
        out += span("hl-str", code.slice(i, j));
        i = j;
        continue;
      }
      if (/[0-9]/.test(ch)) {
        let j = i + 1;
        while (j < n && /[0-9a-fA-FxX_.]/.test(code[j])) j += 1;
        out += span("hl-num", code.slice(i, j));
        i = j;
        continue;
      }
      if (/[A-Za-z_]/.test(ch)) {
        let j = i + 1;
        while (j < n && /[A-Za-z0-9_]/.test(code[j])) j += 1;
        const word = code.slice(i, j);
        let k = j;
        while (k < n && code[k] === " ") k += 1;
        const isCall = code[k] === "(" || code[k] === "!";
        if (kwSet.has(word)) out += span("hl-kw", word);
        else if (tySet.has(word) || /^[A-Z][A-Za-z0-9_]*$/.test(word)) out += span("hl-ty", word);
        else if (isCall) out += span("hl-fn", word);
        else out += escHtml(word);
        i = j;
        continue;
      }
      out += escHtml(ch);
      i += 1;
    }
    return out;
  }

  function highlight(code, lang) {
    switch ((lang || "kir").toLowerCase()) {
      case "shell":
      case "bash":
      case "sh":
      case "powershell":
      case "ps1":
        return highlightShell(code);
      case "c":
        return highlightCLike(code, C_KEYWORDS, C_TYPES, false);
      case "rust":
      case "rs":
        return highlightCLike(code, RUST_KEYWORDS, RUST_TYPES, false);
      case "python":
      case "py":
        return highlightCLike(code, PY_KEYWORDS, new Set(), true);
      case "none":
      case "plain":
        return escHtml(code);
      default:
        return highlightKir(code);
    }
  }

  global.KovaHighlight = { highlight, escHtml };
})(window);

/* Auto-highlight static <pre><code> blocks */
document.querySelectorAll("pre > code").forEach((codeEl) => {
  if (codeEl.dataset.noHighlight !== undefined || codeEl.id === "hero-code") return;
  if (codeEl.querySelector("span")) return;
  const raw = codeEl.textContent || "";
  if (!raw.trim()) return;
  const lang = codeEl.dataset.lang || "kir";
  codeEl.innerHTML = window.KovaHighlight.highlight(raw, lang);
});

/* Helper for current language */
function isZhLang() {
  return Boolean(document.documentElement && document.documentElement.lang && document.documentElement.lang.startsWith("zh"));
}

/* Copy buttons (localized EN / 中文) */
document.querySelectorAll("[data-copy]").forEach((button) => {
  const code = document.getElementById(button.dataset.copy);
  if (!code) return;
  let reset;
  button.hidden = false;
  button.addEventListener("click", async () => {
    const zh = isZhLang();
    try {
      await navigator.clipboard.writeText(code.textContent);
      button.textContent = zh ? "已复制" : "Copied";
    } catch {
      const sel = window.getSelection();
      const range = document.createRange();
      range.selectNodeContents(code);
      sel.removeAllRanges();
      sel.addRange(range);
      button.textContent = zh ? "已选中" : "Selected";
    }
    clearTimeout(reset);
    reset = setTimeout(() => { button.textContent = isZhLang() ? "复制" : "Copy"; }, 1800);
  });
});

/* Accessible ARIA Tabs with keyboard navigation & hidden="until-found" beforematch sync */
document.querySelectorAll("[data-tabs]").forEach((shell) => {
  const tabs = Array.from(
    shell.querySelectorAll(':scope > [role="tablist"] [role="tab"], :scope > .tab-bar [role="tab"]')
  );
  if (!tabs.length) return;

  const panels = tabs.map((tab) => {
    const id = tab.dataset.panel || tab.getAttribute("aria-controls");
    return id ? document.getElementById(id) : null;
  });

  function activate(targetTab, focus) {
    tabs.forEach((tab, i) => {
      const active = tab === targetTab;
      tab.setAttribute("aria-selected", String(active));
      tab.tabIndex = active ? 0 : -1;
      const panel = panels[i];
      if (panel) {
        if (active) panel.removeAttribute("hidden");
        else panel.setAttribute("hidden", "until-found");
      }
    });
    targetTab.scrollIntoView({ block: "nearest", inline: "nearest" });
    if (focus) targetTab.focus();
  }

  tabs.forEach((tab, idx) => {
    tab.addEventListener("click", () => activate(tab, false));
    tab.addEventListener("keydown", (e) => {
      let next = null;
      if (e.key === "ArrowRight") next = (idx + 1) % tabs.length;
      else if (e.key === "ArrowLeft") next = (idx - 1 + tabs.length) % tabs.length;
      else if (e.key === "Home") next = 0;
      else if (e.key === "End") next = tabs.length - 1;
      if (next !== null) {
        e.preventDefault();
        activate(tabs[next], true);
      }
    });
    const panel = panels[idx];
    if (panel) {
      panel.addEventListener("beforematch", () => activate(tab, false));
    }
  });
});

/* Client-side search & category chip filter */
document.querySelectorAll("[data-filter-root]").forEach((root) => {
  const input = root.querySelector("[data-filter-input]");
  const chips = Array.from(root.querySelectorAll("[data-filter-chip]"));
  const items = Array.from(root.querySelectorAll("[data-filter-item]"));
  const counter = root.querySelector("[data-filter-count]");
  let activeCat = "all";

  function apply() {
    const q = (input ? input.value : "").trim().toLowerCase();
    let shown = 0;
    items.forEach((el) => {
      const cat = (el.dataset.category || "").toLowerCase();
      const hay = (el.dataset.search || el.textContent || "").toLowerCase();
      const matchCat = activeCat === "all" || cat.split(/\s+/).includes(activeCat);
      const matchQ = !q || hay.includes(q);
      const visible = matchCat && matchQ;
      el.hidden = !visible;
      if (visible) shown += 1;
    });
    if (counter) {
      counter.textContent = isZhLang()
        ? `已显示 ${shown} / ${items.length} 项`
        : `${shown} of ${items.length} shown`;
    }
  }

  if (input) input.addEventListener("input", apply);
  chips.forEach((chip) => {
    chip.addEventListener("click", () => {
      activeCat = (chip.dataset.filterChip || "all").toLowerCase();
      chips.forEach((c) => c.setAttribute("aria-pressed", String(c === chip)));
      apply();
    });
  });
  document.addEventListener("kova:langchange", apply);
  apply();
});

/* Docs sidebar active section scrollspy */
const asideLinks = Array.from(document.querySelectorAll(".guide-aside nav a[href^='#']"));
if (asideLinks.length && "IntersectionObserver" in window) {
  const sections = asideLinks
    .map((a) => ({ a, el: document.querySelector(a.getAttribute("href")) }))
    .filter((x) => x.el);

  const observer = new IntersectionObserver(
    (entries) => {
      for (const entry of entries) {
        if (entry.isIntersecting) {
          sections.forEach(({ a, el }) => a.classList.toggle("is-active", el === entry.target));
        }
      }
    },
    { rootMargin: "-15% 0px -70% 0px", threshold: 0 }
  );
  sections.forEach(({ el }) => observer.observe(el));
}

/* Close mobile popover drawer on link click */
const navDrawer = document.getElementById("site-menu");
if (navDrawer) {
  navDrawer.querySelectorAll("a").forEach((a) => {
    a.addEventListener("click", () => {
      if (typeof navDrawer.hidePopover === "function") {
        try { navDrawer.hidePopover(); } catch {}
      }
    });
  });
}

/* Bilingual EN / 中文 toggle (default EN; matches Taut website pattern) */
(function initLangToggle() {
  const TEXT_ZH = {
    "Skip to content": "跳至正文",
    "Overview": "概览",
    "Why Kova": "为什么做 Kova",
    "Guide": "入门指南",
    "KIR & Spec": "KIR 与规范",
    "Benchmarks": "性能与验证",
    "Reference": "参考手册",
    "Releases": "发布下载",
    "Taut Lang": "Taut 语言",
    "← Ecosystem": "← 生态",
    "GitHub Repository": "GitHub 仓库",
    "Menu": "菜单",
    "Copy": "复制",
    "In this guide": "本页目录",
    "In this spec": "本页目录",
    "In this reference": "本页目录",
    "On this page": "本页目录",
    "Open source under the MIT License.": "基于 MIT 许可证开源。",
    "All": "全部",
    "Core SSA": "核心 SSA",
    "Memory & Atomic": "内存与原子",
    "Memory": "内存",
    "Tier-1 Intrin": "Tier-1 原语",
    "SIMD & Crypto": "SIMD 与密码学",
    "Verify / Escape": "验证与逃生舱",
    "Build & Link": "构建与链接",
    "Verify & Fuzz": "验证与模糊测试",
    "Run / JIT / PGO": "运行 / JIT / PGO",
    "Packs & Ring-2": "目标包与 Ring-2",
    "IR & Inspect": "IR 与检查",
    "Build": "构建",
    "Verify": "验证",
    "Exec": "运行",
    "Packs": "目标包",
    "Ring-2": "Ring-2",
    "IR": "IR",
    "Specification": "规范",
    "Evidence": "实测证据",
    "Ecosystem": "生态",
    "Spec": "规范",
    "Thesis": "架构立论",
    "Design": "设计文档",
    "Roadmap": "路线图",
    "Dimension": "维度",
    "KIR Syntax": "KIR 语法",
    "Behavior & Use Cases": "行为与适用场景",
    "Operation": "操作",
    "Category": "分类",
    "Semantics & Target Lowering": "语义与目标降级",
    "Target Profile": "目标配置",
    "Binary Format": "二进制格式",
    "Overlays & Hardware Features": "扩展叠加与硬件特性",
    "Benchmark": "基准项目",
    "Relative": "相对耗时",
    "Cold Compile (LLVM / Kova)": "冷编译耗时（LLVM / Kova）",
    "Binary Size (LLVM / Kova)": "产物体积（LLVM / Kova）",
    "Verification Gate": "验证门禁",
    "Scope & Command": "覆盖范围与命令",
    "Measured Result": "实测结果",
    "Command": "命令",
    "Description": "说明",
    "2. First Native Executable (Zero cc/ld)": "2. 第一个原生可执行文件（零 cc/ld）",
    "3. Dynamic Executables & Shared Libraries": "3. 动态可执行文件与共享库",
    "4. 3-Tier Verification & Alive2 Proof": "4. 三档形式化验证与 Alive2 等价证明",
    "5. Embedding libkova (C / Rust / Python)": "5. 嵌入 libkova（C / Rust / Python）",
    "6. PGO (.kpgo), Disk Cache & Autotuning": "6. PGO（.kpgo）、磁盘缓存与自动调参",
    "7. Using Kova as Taut's Backend": "7. 作为 Taut 原生后端使用",
    "1. KIR v0.1 Design & 16B Arena Layout": "1. KIR v0.1 设计与 16B 平坦 Arena 布局",
    "2. Orthogonal 4-D ABI & Register Control": "2. 正交四维 ABI 与寄存器保留控制",
    "3. Core Instructions & Tier-1 Intrinsics": "3. 核心指令与 Tier-1 便携原语",
    "4. Out-of-Tree Target Packs (.ktpk v4)": "4. 树外目标包（.ktpk v4）与 6 大架构",
    "5. Ring-2 Opt-In Modules": "5. Ring-2 按需扩展模块",
    "6. v1.0+ Wire-Format Stability Guarantees": "6. v1.0+ 线缆格式稳定承诺",
    "1. CLI Subcommands": "1. CLI 子命令总览",
    "2. libkova C-ABI Reference": "2. libkova C-ABI 接口参考",
    "3. Architecture Design Documents": "3. 架构设计文档与规范",
    "1. Four Structural Problems in LLVM": "1. LLVM 的四大结构性死锁",
    "2. Case Study: ESP32 / Xtensa Lock-Out": "2. 深度解剖：ESP32 / Xtensa 排异案例",
    "3. Kova's Six First-Principles Tenets": "3. Kova 的六条第一性原理铁律",
    "4. Positioning vs. LLVM / Cranelift / QBE": "4. 与 LLVM / Cranelift / QBE 定位对比",
    "5. Three-Ring Scope & Honest Trade-Offs": "5. 三圈层边界与坦诚工程权衡",
    "macOS Universal": "macOS 通用版 (arm64+x64)",
    "Linux (x64 / ARM64)": "Linux (x64 / ARM64)",
    "Windows (x64 / ARM64)": "Windows (x64 / ARM64)",
    "Build from Source": "从源码构建",
    "CLI Pipeline": "CLI 管线",
    "C Host (kova.h)": "C 语言嵌入 (kova.h)",
    "Rust (kova-sys)": "Rust (kova-sys)",
    "Python 3 (ctypes)": "Python 3 (ctypes)",
    "Tiny-C Frontend": "Tiny-C 前端示例"
  };

  function getStoredLang() {
    try {
      const saved = window.localStorage.getItem("kova_lang");
      if (saved === "zh" || saved === "en") return saved;
    } catch {}
    return "en";
  }

  function applyLang(lang) {
    if (document.documentElement) {
      document.documentElement.lang = lang === "zh" ? "zh-CN" : "en";
    }
    try { window.localStorage.setItem("kova_lang", lang); } catch {}

    const titleEl = document.querySelector("title[data-zh]");
    if (titleEl) {
      if (!titleEl.dataset.enText) titleEl.dataset.enText = titleEl.textContent;
      document.title = lang === "zh" ? titleEl.dataset.zh : titleEl.dataset.enText;
    }

    document.querySelectorAll("[data-zh]:not(title)").forEach((el) => {
      if (!el.dataset.enHtml) el.dataset.enHtml = el.innerHTML;
      el.innerHTML = lang === "zh" ? el.dataset.zh : el.dataset.enHtml;
    });

    document.querySelectorAll("[data-zh-placeholder]").forEach((el) => {
      if (!el.dataset.enPlaceholder) el.dataset.enPlaceholder = el.getAttribute("placeholder") || "";
      el.setAttribute("placeholder", lang === "zh" ? el.dataset.zhPlaceholder : el.dataset.enPlaceholder);
    });

    document
      .querySelectorAll(".skip-link, .nav-toggle, .nav-links a, .nav-drawer-list a, .footer-links a, .guide-aside nav a, .guide-aside h2, .site-footer span[data-i18n], .copy-button, .chip, .link-kind, .tab-bar [role='tab']:not([data-zh]), thead th:not([data-zh]), tbody td[data-label='Category']:not([data-zh]), tbody td[data-en-label='Category']:not([data-zh]), h2:not([data-zh]), h3:not([data-zh])")
      .forEach((el) => {
        if (el.hasAttribute("data-zh")) return;
        if (el.querySelector && el.querySelector("[data-zh], code, span.badge")) return;
        if (!el.dataset.enText) el.dataset.enText = el.textContent.replace(/\s+/g, " ").trim();
        const en = el.dataset.enText;
        let zhText = TEXT_ZH[en];
        if (!zhText && /^v\d+\.\d+\.\d+\s+Releases$/.test(en)) {
          zhText = en.replace(/\s+Releases$/, " 发布");
        } else if (!zhText && /^1\.\s+Install Kova v\d+\.\d+\.\d+$/.test(en)) {
          zhText = en.replace(/^1\.\s+Install Kova\s+/, "1. 安装 Kova ");
        } else if (!zhText && /^6\.\s+Measured Proof Points \(v\d+\.\d+\.\d+\)$/.test(en)) {
          zhText = en.replace(/^6\.\s+Measured Proof Points\s+\((v\d+\.\d+\.\d+)\)$/, "6. 实测验证结果（$1）");
        }
        el.textContent = (lang === "zh" && zhText) ? zhText : en;
      });

    document.querySelectorAll("[data-zh-label]").forEach((el) => {
      if (!el.dataset.enLabel) el.dataset.enLabel = el.getAttribute("data-label") || "";
      el.setAttribute("data-label", lang === "zh" ? el.dataset.zhLabel : el.dataset.enLabel);
    });

    document.querySelectorAll(".lang-toggle").forEach((btn) => {
      btn.textContent = lang === "zh" ? "EN" : "中文";
      btn.setAttribute("aria-label", lang === "zh" ? "Switch to English" : "切换到中文");
      btn.setAttribute("aria-pressed", String(lang === "zh"));
    });

    document.dispatchEvent(new CustomEvent("kova:langchange", { detail: { lang } }));
  }

  function makeToggleBtn() {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "lang-toggle";
    btn.textContent = "中文";
    btn.addEventListener("click", () => {
      const next = isZhLang() ? "en" : "zh";
      applyLang(next);
    });
    return btn;
  }

  const navList = document.querySelector(".topbar .nav-links");
  if (navList) {
    const li = document.createElement("li");
    li.appendChild(makeToggleBtn());
    navList.appendChild(li);
  }
  const drawerList = document.querySelector(".nav-drawer-list");
  if (drawerList) {
    const li = document.createElement("li");
    li.appendChild(makeToggleBtn());
    drawerList.appendChild(li);
  }

  if (getStoredLang() === "zh") applyLang("zh");
})();
