# Runnable Zero-Dependency Reference Implementations (`reference/`)

To make both the cryptographic/coding verifiers and the single-defect verifier mutations (`M25`–`M28` in [`../MUTATION_AUDIT.md`](../MUTATION_AUDIT.md)) directly reproducible from a fresh `git clone`, this directory packages two standalone, zero-dependency reference harnesses:

1. **[`tritguard_ref/`](tritguard_ref/src/lib.rs) (`Rust 1.80+`, `#![forbid(unsafe_code)]`, `overflow-checks = true`, `0` external crates):**
   - Exact **P1363 64-byte `<->` minimal ASN.1 DER** signature adapter (including the `0x30` leading-byte corner case from [`Note 0001`](../notes/0001-vigil-two-phase-authorization/README.md)).
   - **`w = q*S + r` PTQ boundary remainder guard** neutralizing `1,024 / 1,024 -> 0 / 1,024` adversarial boundary triggers ([`Note 0002`](../notes/0002-tritguard-ternary-pq3-ratchet/README.md)).
   - **Ternary Module-LWE (`R_3329 = Z_3329[X]/(X^256+1)`, `k=2, W=96`)** with **Fujisaki-Okamoto (`FO-CCA2`)** implicit rejection (`SHA512_256(sk.z_reject || H(ct))`), `64 B` single-use reveal-and-rotate hash commitment anchor, and best-effort safe-Rust `black_box` zeroization ([`Note 0002`](../notes/0002-tritguard-ternary-pq3-ratchet/README.md)).
   - **`(72,64)` Extended Hamming SECDED** (1-bit self-healing vs 2-bit parity trap) and **Lyapunov optimal stopping** reproducing all `4` canonical agent pathology traces of Note 0004 Table 2 cell-by-cell (`17,800 + 18,000 + 3,100 + 21,000 = 59,900 -> 18,000` tokens = `69.95%` savings; [`Note 0004`](../notes/0004-chronostop-triplemath-lyapunov/README.md)).
   - **`[12,6,6]_3` Extended Ternary Golay (`289` 0/1/2-trit self-healing syndromes + `440` 3-trit quarantine syndromes)** ([`Note 0005`](../notes/0005-tritstream-golay-odirect-moe/README.md)).
   - **Lossless `VailPulse` sub-1-bit hybrid codec** packing and bit-by-bit decoding actual raw `Vec<u8>` byte buffers for both the **`0.8730 bits/weight`** `(1,5,9)`-bit stream (`4.87x` vs `MXFP4`, `5.15x` vs `NVFP4`) and **`0.9983 bits/weight`** `(1,6,10)`-bit stream (`4.26x` vs `MXFP4`, `4.51x` vs `NVFP4`) with `SHA-256` bit-exact round-trip and **`-75.76%`** antipodal thermometer bus transitions ([`Note 0006`](../notes/0006-vailpulse-sub1bit-morse-coset/README.md)).

2. **[`vailpulse_c11/vailpulse_arena.c`](vailpulse_c11/vailpulse_arena.c) (`ISO C11`, `-std=c11 -O3 -Wall -Wextra -Werror`, compile-time `static _Alignas(64)` zero-malloc arena):**
   - Executes a `1,044,288`-parameter balanced-ternary Straight-Through Estimator (`STE`) QAT step inside a compile-time `static _Alignas(64)` cache-line arena (`0` `malloc`/`free` calls anywhere in the binary, startup or runtime).
   - Benchmarks a real bit-level Mersenne `1:3:7` zero-run self-resynchronizing bitstream parser under `2.5%` burst bit-slip corruption against an 8-bit length-prefixed bitstream parser, confirms the `-75.76%` thermometer transition reduction, and verifies fuel-bounded `1..20` recursive ACT termination.

---

## Reproducing All Reference Tests & Benchmarks Locally

```bash
# 1) Run the Safe-Rust reference test & benchmark suite:
cargo test --release --manifest-path reference/tritguard_ref/Cargo.toml -- --nocapture

# 2) Compile and run the zero-malloc ISO-C11 arena benchmark:
cc -std=c11 -O3 -Wall -Wextra -Werror reference/vailpulse_c11/vailpulse_arena.c -lm -o vailpulse_arena
./vailpulse_arena
```
