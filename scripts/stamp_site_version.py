#!/usr/bin/env python3
"""Stamp the latest Kova release version into site/ HTML, og-card.svg, og-card.png, and release.json.

Used automatically by `.github/workflows/pages.yml` (on `main` pushes and when invoked
via `workflow_call` at the end of `.github/workflows/release.yml` after a new `v*` GitHub
Release is published), and usable locally by maintainers (`--tag v1.4.0`).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys

SEMVER_RE = re.compile(r"^v?(\d+)\.(\d+)\.(\d+)$")


def parse_semver(raw: str) -> tuple[int, int, int] | None:
    m = SEMVER_RE.match(raw.strip())
    if not m:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def read_taut_toml_version(repo_root: pathlib.Path) -> str:
    toml_path = repo_root / "taut.toml"
    if not toml_path.exists():
        raise RuntimeError(f"Missing {toml_path}")
    for line in toml_path.read_text(encoding="utf-8").splitlines():
        m = re.match(r'^\s*version\s*=\s*"(\d+\.\d+\.\d+)"', line)
        if m:
            return m.group(1)
    raise RuntimeError(f"Could not find semver version in {toml_path}")


def latest_git_release_tag(repo_root: pathlib.Path) -> str | None:
    try:
        out = subprocess.check_output(
            ["git", "tag", "--list", "v*"],
            cwd=repo_root,
            stderr=subprocess.DEVNULL,
            text=True,
        )
    except Exception:
        return None
    versions: list[tuple[tuple[int, int, int], str]] = []
    for line in out.splitlines():
        sv = parse_semver(line)
        if sv is not None:
            versions.append((sv, f"{sv[0]}.{sv[1]}.{sv[2]}"))
    if not versions:
        return None
    versions.sort()
    return versions[-1][1]


def resolve_target_version(repo_root: pathlib.Path, explicit_tag: str | None) -> str:
    if explicit_tag:
        sv = parse_semver(explicit_tag)
        if sv is None:
            raise ValueError(f"Invalid semver tag/version: {explicit_tag!r}")
        return f"{sv[0]}.{sv[1]}.{sv[2]}"
    git_ver = latest_git_release_tag(repo_root)
    if git_ver:
        return git_ver
    return read_taut_toml_version(repo_root)


def stamp_site(
    site_dir: pathlib.Path,
    target_version: str,
    require_png: bool = False,
) -> tuple[str, int]:
    meta_path = site_dir / "release.json"
    if not meta_path.exists():
        raise RuntimeError(f"Missing {meta_path}")
    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    base_version = str(meta.get("version", "")).strip()
    if parse_semver(base_version) is None:
        raise RuntimeError(f"Invalid baseline version in {meta_path}: {base_version!r}")

    target_tag = f"v{target_version}"
    updated_files = 0

    if base_version != target_version:
        # Surgical replacement of the exact committed baseline semver (e.g. 1.3.4 -> 1.4.0)
        # using non-digit boundaries so historical baselines (e.g. v1.3.3+) and spec versions
        # (v0.1, v1.0+, v4, v700) are never modified.
        pat = re.compile(rf"(?<![0-9.]){re.escape(base_version)}(?![0-9.])")
        targets = sorted(site_dir.rglob("*.html")) + [site_dir / "og-card.svg"]
        for path in targets:
            if not path.exists():
                continue
            orig = path.read_text(encoding="utf-8")
            new_txt, n = pat.subn(target_version, orig)
            if n:
                path.write_text(new_txt, encoding="utf-8")
                updated_files += 1
                print(f"  stamped {path}: {n} occurrence(s) ({base_version} -> {target_version})")

        meta["version"] = target_version
        meta["tag"] = target_tag
        meta["release_url"] = f"https://github.com/taut-lang/kova/releases/tag/{target_tag}"
        meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
        updated_files += 1

        svg_path = site_dir / "og-card.svg"
        png_path = site_dir / "og-card.png"
        rsvg = shutil.which("rsvg-convert")
        if svg_path.exists() and rsvg:
            subprocess.check_call([rsvg, "-w", "1200", "-h", "630", str(svg_path), "-o", str(png_path)])
            updated_files += 1
            print(f"  re-rendered {png_path} from {svg_path} ({target_tag})")
        elif require_png:
            raise RuntimeError("rsvg-convert not found; cannot re-render og-card.png")

    return base_version, updated_files


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--site-dir", default="site", help="Path to site directory (default: site)")
    ap.add_argument("--repo-root", default=".", help="Path to git repository root (default: .)")
    ap.add_argument("--tag", default="", help="Explicit release tag or semver (e.g. v1.4.0)")
    ap.add_argument("--require-png", action="store_true", help="Fail if rsvg-convert is unavailable when version changes")
    args = ap.parse_args()

    repo_root = pathlib.Path(args.repo_root).resolve()
    site_dir = pathlib.Path(args.site_dir).resolve()
    explicit = args.tag.strip() or None
    target_version = resolve_target_version(repo_root, explicit)
    base_version, count = stamp_site(site_dir, target_version, require_png=args.require_png)

    if base_version == target_version:
        print(f"SITE VERSION UP-TO-DATE: v{target_version} (0 files rewritten)")
    else:
        print(f"SITE VERSION STAMPED: v{base_version} -> v{target_version} ({count} file(s) updated)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
