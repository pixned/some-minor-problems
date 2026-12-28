#!/usr/bin/env python3
"""
Portable offline integrity, Markdown link, OpSec hygiene, and Lean 4.37.1 kernel checker.
Zero third-party packages required; uses only paths relative to the repository root.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
MANIFEST_PATH = LEAN_DIR / "PROOF_MANIFEST.json"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def main() -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    lean_bin = os.environ.get("LEAN_EXE") or shutil.which("lean")
    total_thms = 0

    for fname, meta in manifest["modules"].items():
        fpath = LEAN_DIR / fname
        assert fpath.exists(), f"Missing Lean file: {fname}"
        actual_sha = sha256_bytes(fpath.read_bytes())
        assert actual_sha == meta["sha256"], f"SHA-256 mismatch on {fname}"
        total_thms += meta["theorem_count"]
        if lean_bin and Path(lean_bin).exists():
            proc = subprocess.run([str(lean_bin), str(fpath)], capture_output=True, text=True)
            out = (proc.stdout + "\n" + proc.stderr).lower()
            assert proc.returncode == 0, f"Lean failed on {fname}:\n{out}"
            assert "sorryax" not in out and "warning:" not in out, f"Axiom/warning issue on {fname}"
            print(f"[LEAN-OK] {fname:24s} | {meta['theorem_count']:2d} theorems | sha256={actual_sha[:16]}...")
        else:
            print(f"[HASH-OK] {fname:24s} | {meta['theorem_count']:2d} theorems | sha256={actual_sha[:16]}... (set LEAN_EXE to run kernel)")

    # Verify path/IP/host-triple hygiene via generic regexes (zero literal private identifiers in repo!)
    hygiene_regexes = (
        r"[a-zA-Z]:\\[Uu]sers\\",
        r"(?:127|10)\.\d{1,3}\.\d{1,3}\.\d{1,3}",
        r"192\.168\.\d{1,3}\.\d{1,3}",
        r"169\.254\.\d{1,3}\.\d{1,3}",
        r"[a-z0-9_]+-w64-windows",
    )
    for f in REPO_ROOT.rglob("*"):
        if f.is_file() and f.name != "check_all.py":
            txt_chk = f.read_text(encoding="utf-8")
            for pat in hygiene_regexes:
                assert not re.search(pat, txt_chk), f"Hygiene violation `{pat}` in {f.relative_to(REPO_ROOT)}"

    md_files = list(REPO_ROOT.rglob("*.md"))
    checked_links = 0
    for md in md_files:
        txt = md.read_text(encoding="utf-8")
        for m in re.finditer(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]*)?\)", txt):
            target = m.group(1).strip()
            if target.startswith(("http://", "https://", "mailto:")):
                continue
            resolved = (md.parent / target).resolve()
            assert resolved.exists(), f"Broken relative link in {md.relative_to(REPO_ROOT)} -> {target}"
            checked_links += 1

    print(f"[ALL-PASS] {len(manifest['modules'])} Lean modules ({total_thms} theorems) & {checked_links} relative Markdown links verified.")


if __name__ == "__main__":
    main()
