# Reproducibility & Toolchain Requirements (`REQUIREMENTS.md`)

1. **Lean 4 Theorem Prover (`v4.37.1`):**
   - Exact kernel version: `Lean (version 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
   - Zero external packages (`mathlib` is **not** required; all `9` proof modules compile directly against the bare Lean 4 core standard library in `< 15` seconds total).
2. **Python (`3.10+`):**
   - Standard library only (`0` `pip` dependencies) for `python scripts/check_all.py` and `python scripts/check_mutants.py`.
3. **Companion Reference Implementation Harnesses (`Rust 1.80+` / `ISO C11`):**
   - This repository packages the complete research manuscripts (`notes/0001`–`0006`) and all `9` mechanized Lean 4 proof modules (`lean/`). The companion benchmark crates evaluated in the notes compile with `#![forbid(unsafe_code)]`, `overflow-checks = true`, and zero external `Cargo.toml` dependencies. See [`BENCHMARK_ENVIRONMENT.md`](BENCHMARK_ENVIRONMENT.md) for the exact hardware profiles and measurement methodology behind all reported microsecond/millisecond/throughput figures.
