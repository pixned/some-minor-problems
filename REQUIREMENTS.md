# Reproducibility & Toolchain Requirements (`REQUIREMENTS.md`)

1. **Python (`3.10+`, `0` third-party `pip` packages):**
   - Runs `python scripts/check_all.py` (git-safe SHA-256 verification, dynamic Lean AST/`autoImplicit`/`#print axioms` coverage check, Markdown link check, and OpSec hygiene check) and `python scripts/check_mutants.py`.
2. **Lean 4 Theorem Prover (`v4.37.1`):**
   - Exact kernel version: `Lean (version 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
   - Zero external packages (`mathlib` is **not** required; all `9` proof modules compile directly against the bare Lean 4 core standard library in `~12–15` seconds total with `set_option autoImplicit false`).
3. **Rust Toolchain (`rustc / cargo 1.80+`, `0` external crates):**
   - Compiles and tests [`reference/tritguard_ref/`](reference/tritguard_ref/src/lib.rs) (`#![forbid(unsafe_code)]`, `overflow-checks = true`) and executes Safe-Rust verifier mutants `M26`–`M32` inside `python scripts/check_mutants.py` (pass `--lean-only` if running on a machine without `cargo`).
4. **C11 / C++17 Compilers (`gcc`/`g++` or `clang`/`clang++` with `-std=c11` / `-std=c++17 -O3`, `0` external libraries beyond `-lm`):**
   - Compiles and runs [`reference/vailpulse_c11/vailpulse_arena.c`](reference/vailpulse_c11/vailpulse_arena.c) (`64 B`-aligned static zero-malloc arena STE QAT + symmetric `57.40% / 97.60% / 97.60%` framing & `2.42x` OOK wire-cost benchmark + `-75.76%` thermometer + recursive ACT) and its companion unpooled heap container baseline [`reference/vailpulse_c11/vailpulse_cpp17_heap_baseline.cpp`](reference/vailpulse_c11/vailpulse_cpp17_heap_baseline.cpp).
