# Reproducibility & Toolchain Requirements (`REQUIREMENTS.md`)

1. **Python (`3.10+`, `0` third-party `pip` packages):**
   - Runs `python scripts/check_all.py` (git-safe SHA-256 verification, dynamic Lean AST/`autoImplicit`/`#print axioms` coverage check, Markdown link check, and OpSec hygiene check) and `python scripts/check_mutants.py`.
2. **Lean 4 Theorem Prover (`v4.37.1`):**
   - Exact kernel version: `Lean (version 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
   - Zero external packages (`mathlib` is **not** required; all `9` proof modules compile directly against the bare Lean 4 core standard library in `~12–15` seconds total with `set_option autoImplicit false`).
3. **Rust Toolchain (`rustc / cargo 1.80+`, `0` external crates):**
   - Compiles and tests [`reference/tritguard_ref/`](reference/tritguard_ref/src/lib.rs) (`#![forbid(unsafe_code)]`, `overflow-checks = true`) and executes Safe-Rust verifier mutants `M25`–`M28` inside `python scripts/check_mutants.py` (pass `--lean-only` if running on a machine without `cargo`).
4. **C11 Compiler (`gcc` or `clang` with `-std=c11 -O3`, `0` external libraries beyond `-lm`):**
   - Compiles and runs [`reference/vailpulse_c11/vailpulse_arena.c`](reference/vailpulse_c11/vailpulse_arena.c) (`64 B`-aligned static zero-malloc arena STE QAT + Mersenne `1:3:7` noisy framing + `-75.76%` thermometer + recursive ACT benchmark).
