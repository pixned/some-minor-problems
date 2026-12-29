#!/usr/bin/env python3
"""
Portable git-safe offline integrity, dynamic Lean 4.37.1 AST/axiom auditor,
Markdown relative-link checker, and OpSec hygiene verifier.
Zero third-party packages required; runs cleanly inside any `git clone` or archive.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
MANIFEST_PATH = LEAN_DIR / "PROOF_MANIFEST.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SKIP_DIR_PARTS = {".git", "__pycache__", "target", ".lake", ".venv"}


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def strip_lean_comments(src: str) -> str:
    """Strips nested `/- ... -/` block comments and `-- ...` line comments."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
            depth += 1
            i += 2
            continue
        if depth > 0:
            if i + 1 < n and src[i] == "-" and src[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if i + 1 < n and src[i] == "-" and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def audit_lean_source(fname: str, src: str, expected_theorems: list[str]) -> list[str]:
    code = strip_lean_comments(src)
    assert re.search(r"^\s*set_option\s+autoImplicit\s+false\b", code, flags=re.M), (
        f"{fname}: missing top-level `set_option autoImplicit false`"
    )
    banned_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "user-defined axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"@\[extern\b", "@[extern]"),
        (r"@\[implemented_by\b", "@[implemented_by]"),
        (r"\bunsafe\s+def\b", "unsafe def"),
    ]
    for pat, label in banned_patterns:
        assert not re.search(pat, code, flags=re.M), f"{fname}: forbidden `{label}` detected!"

    public_thms = re.findall(r"^\s*theorem\s+([A-Za-z0-9_'.]+)\b", code, flags=re.M)
    assert public_thms == expected_theorems, (
        f"{fname}: public theorem list mismatch vs PROOF_MANIFEST.json!\n"
        f"  scanned={len(public_thms)} manifest={len(expected_theorems)}"
    )
    for thm in public_thms:
        short_thm = thm.split(".")[-1]
        assert re.search(rf"^\s*#print\s+axioms\s+(?:[A-Za-z0-9_'.]+\.)?{re.escape(short_thm)}\b", code, flags=re.M), (
            f"{fname}: missing `#print axioms` audit line for public theorem `{thm}`"
        )
    return public_thms


def verify_axiom_stdout(fname: str, raw_out: str, public_thms: list[str]) -> None:
    normalized = re.sub(r"\n\s+", " ", raw_out)
    seen = set()
    for line in normalized.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", line.strip())
        if m_none:
            seen.add(m_none.group(1).split(".")[-1])
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$", line.strip())
        if m_dep:
            seen.add(m_dep.group(1).split(".")[-1])
            axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            illegal = axs - ALLOWED_AXIOMS
            assert not illegal, f"{fname}: illegal axioms on `{m_dep.group(1)}`: {sorted(illegal)}"
    expected_shorts = {t.split(".")[-1] for t in public_thms}
    missing = expected_shorts - seen
    assert not missing, f"{fname}: `#print axioms` output missing for theorems: {sorted(missing)}"


def main() -> None:
    allow_no_lean = "--allow-no-lean" in sys.argv
    allow_any_lean_ver = "--allow-any-lean-version" in sys.argv
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    lean_bin = os.environ.get("LEAN_EXE") or shutil.which("lean")
    if (not lean_bin or not Path(lean_bin).exists()) and not allow_no_lean:
        raise SystemExit(
            "Lean 4.37.1 binary not found on PATH or LEAN_EXE. "
            "Install Lean 4.37.1 / set LEAN_EXE for full kernel verification, "
            "or pass `--allow-no-lean` to run offline SHA-256 + AST + link + hygiene checks only."
        )
    if lean_bin and Path(lean_bin).exists():
        vproc = subprocess.run([str(lean_bin), "--version"], capture_output=True, text=True)
        vout = (vproc.stdout + " " + vproc.stderr).strip()
        if (not re.search(r"\bversion\s+4\.37\.1\b", vout)) and (not allow_any_lean_ver):
            raise SystemExit(
                f"Expected Lean 4.37.1 toolchain (`{manifest.get('lean_version')}`), got `{vout}`. "
                "Pass `--allow-any-lean-version` to override."
            )
    total_thms = 0

    lean_files_on_disk = sorted(p.name for p in LEAN_DIR.glob("*.lean"))
    assert lean_files_on_disk == sorted(manifest["modules"].keys()), (
        f"Unlisted or missing .lean files: disk={lean_files_on_disk}"
    )

    for fname, meta in manifest["modules"].items():
        fpath = LEAN_DIR / fname
        raw_bytes = fpath.read_bytes()
        actual_sha = sha256_bytes(raw_bytes)
        assert actual_sha == meta["sha256"], f"SHA-256 mismatch on {fname}"
        src = raw_bytes.decode("utf-8")
        public_thms = audit_lean_source(fname, src, meta["theorems"])
        assert len(public_thms) == meta["theorem_count"], f"Theorem count mismatch on {fname}"
        total_thms += len(public_thms)

        if lean_bin and Path(lean_bin).exists():
            proc = subprocess.run([str(lean_bin), str(fpath)], capture_output=True, text=True)
            combined = proc.stdout + "\n" + proc.stderr
            low = combined.lower()
            assert proc.returncode == 0, f"Lean failed on {fname}:\n{combined}"
            assert "sorryax" not in low and "warning:" not in low, f"Axiom/warning issue on {fname}:\n{combined}"
            verify_axiom_stdout(fname, combined, public_thms)
            print(f"[LEAN-OK] {fname:24s} | {len(public_thms):2d} theorems | 100% #print axioms clean | sha256={actual_sha[:16]}...")
        else:
            print(f"[AST+HASH-OK] {fname:20s} | {len(public_thms):2d} theorems | autoImplicit=false & #print axioms present (set LEAN_EXE to run kernel)")

    hygiene_regexes = (
        r"[a-zA-Z]:\\",
        r"(?:127|10)\.\d{1,3}\.\d{1,3}\.\d{1,3}",
        r"192\.168\.\d{1,3}\.\d{1,3}",
        r"169\.254\.\d{1,3}\.\d{1,3}",
        r"[a-z0-9_]+-w64-windows",
        r"(?i)solely\s+the\s+responsibility",
        r"(?i)\bpix(?:act|ds|deck|pulse|guard|brain|veil|process|notary|chrono|stop|theta|trit|morse|c|bilge|voice|class)\b",
    )
    scanned_files = 0
    for f in REPO_ROOT.rglob("*"):
        if not f.is_file() or f.name == "check_all.py":
            continue
        rel_parts = set(f.relative_to(REPO_ROOT).parts)
        if rel_parts & SKIP_DIR_PARTS or f.name == ".DS_Store":
            continue
        try:
            txt_chk = f.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        scanned_files += 1
        for pat in hygiene_regexes:
            assert not re.search(pat, txt_chk), f"Hygiene violation `{pat}` in {f.relative_to(REPO_ROOT)}"

    md_files = [
        p for p in REPO_ROOT.rglob("*.md")
        if not (set(p.relative_to(REPO_ROOT).parts) & SKIP_DIR_PARTS)
    ]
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

    tag = "[ALL-PASS]" if (lean_bin and Path(lean_bin).exists()) else "[HASH+AST-ONLY-PASS]"
    print(
        f"{tag} {len(manifest['modules'])} Lean modules ({total_thms} public theorems), "
        f"{scanned_files} git-safe text files, & {checked_links} relative Markdown links verified."
    )


if __name__ == "__main__":
    main()
