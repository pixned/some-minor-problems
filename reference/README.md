# Runnable Zero-Dependency Reference Implementations (`reference/`)

To make both the cryptographic/coding verifiers and all single-defect verifier mutations (`M26`–`M32` in [`../MUTATION_AUDIT.md`](../MUTATION_AUDIT.md)) directly reproducible from a fresh `git clone`, this directory packages two standalone, zero-dependency reference harnesses:

1. **[`tritguard_ref/`](tritguard_ref/src/lib.rs) (`Rust 1.80+`, `#![forbid(unsafe_code)]`, `overflow-checks = true`, `0` external crates):**
   - Exact **P1363 64-byte `<->` minimal ASN.1 DER** signature adapter (including the `0x30` leading-byte corner case from [`Note 0001`](../notes/0001-vigil-two-phase-authorization/README.md)).
   - **Synthetic `64`-weight `Group64` `w = q*S + r` PTQ boundary remainder sweep** using antithetic pair-balanced unbiased boundary dithering over `|r_i| >= 3S/8` (`0 / 1,024` benign false alarms, `0` mid-band `[S/4, 3S/8)` perturbations, and `1,024 / 1,024 -> 0 / 1,024` neutralization across 16, 20, and 24 poisoned boundary cells; [`Note 0002`](../notes/0002-tritguard-ternary-pq3-ratchet/README.md)).
   - **Ternary Module-LWE (`R_3329 = Z_3329[X]/(X^256+1)`, `k=2, W=96`)** with **Fujisaki-Okamoto (`FO-CCA2`)** implicit rejection (`SHA512_256(sk.z_reject || H(ct))`), non-`Clone` secret key with `[REDACTED]` `Debug` formatting, `64 B` single-use reveal-and-rotate hash commitment anchor, and best-effort safe-Rust `black_box` zeroization ([`Note 0002`](../notes/0002-tritguard-ternary-pq3-ratchet/README.md)).
   - **`(72,64)` Extended Hamming SECDED** (exhaustive `72/72` 1-bit self-healing, **exhaustive `2,556/2,556` all-pairs 2-bit trap**, plus out-of-range odd-parity 3-bit `syn > 71` rejection) and the **unified 1-to-1 `decide_stop` + `step_agent_loop` Lyapunov referee** reproducing the `4` synthetic canonical pathology traces of Note 0004 Table 2 cell-by-cell (`17,800 + 18,000 + 3,100 + 21,000 = 59,900 -> 18,000` tokens = `69.95%` savings; [`Note 0004`](../notes/0004-chronostop-triplemath-lyapunov/README.md)).
   - **`[12,6,6]_3` Extended Ternary Golay (`289` 0/1/2-trit self-healing syndromes + `440` 3-trit quarantine syndromes)** ([`Note 0005`](../notes/0005-tritstream-golay-odirect-moe/README.md)).
   - **Lossless `VailPulse` hybrid codec** packing and bit-by-bit decoding actual raw `Vec<u8>` byte buffers on the deterministic `131,072`-trit $p_0=0.84$ stream (`H_2 = 0.7942 b/w`): **`0.8757 bits/weight`** (`0.8749` i.i.d. expectation; `1.83x` vs `Pack5`, `4.85x` vs `MXFP4`, `5.14x` vs `NVFP4`) in the sub-1-bit `(1,5,9)`-bit stream and **`1.0013 bits/weight`** (`1.0005` i.i.d. expectation, `~1.00 b/w`) in the optional byte-aligned `(1,6,10)`-bit stream, with `SHA-256` bit-exact round-trip and **`-75.76%`** single-wire serial line thermometer transitions ([`Note 0006`](../notes/0006-vailpulse-sub1bit-morse-coset/README.md)).

2. **[`vailpulse_c11/vailpulse_arena.c`](vailpulse_c11/vailpulse_arena.c) (`ISO C11`, `-std=c11 -O3 -Wall -Wextra -Werror`, compile-time `static _Alignas(64)` zero-malloc arena):**
   - Executes a `3`-layer **`1,044,480`-parameter** (`4080 -> 240 -> 204 -> 80`, matching Notes `0002`, `0005` & `0006` to the exact parameter) balanced-ternary Straight-Through Estimator (`STE`) QAT step inside a compile-time `static _Alignas(64)` cache-line arena (`0` `malloc`/`free` calls anywhere in the binary).
   - Benchmarks symmetric `2.5%` bit-slip/burst corruption across `2,000` `CRC-16-CCITT` + `seq_id` verified messages: an actively resynchronizing `0x7E`-flagged length-header bitstream parser (**`89.00%`** recovery due to unstuffed payload `0x7E` false-sync shadow drops) vs. headerless Mersenne `1:3:7` zero-gap framing (**`97.60%`** recovery, isolating faults strictly to the `48` directly corrupted frames), plus `-75.76%` single-wire serial thermometer transitions and `1..20` recursive ACT termination.

---

## Reproducing All Reference Tests & Benchmarks Locally

```bash
# 1) Run the Safe-Rust reference test & benchmark suite:
cargo test --release --manifest-path reference/tritguard_ref/Cargo.toml -- --nocapture

# 2) Compile and run the zero-malloc ISO-C11 arena benchmark:
cc -std=c11 -O3 -Wall -Wextra -Werror reference/vailpulse_c11/vailpulse_arena.c -lm -o vailpulse_arena
./vailpulse_arena
```
