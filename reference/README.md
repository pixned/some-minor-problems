# Runnable Zero-Dependency Reference Implementations (`reference/`)

To make both the cryptographic/coding verifiers and all single-defect verifier mutations (`M26`–`M32` in [`../MUTATION_AUDIT.md`](../MUTATION_AUDIT.md)) directly reproducible from a fresh `git clone`, this directory packages two standalone, zero-dependency reference harnesses:

1. **[`tritguard_ref/`](tritguard_ref/src/lib.rs) (`Rust 1.80+`, `#![forbid(unsafe_code)]`, `overflow-checks = true`, `0` external crates):**
   - Exact **P1363 64-byte `<->` minimal ASN.1 DER** signature adapter (including the `0x30` leading-byte corner case from [`Note 0001`](../notes/0001-vigil-two-phase-authorization/README.md)).
   - **Non-adaptive & adaptive white-box `15`-cell Quantization-Conditioned Backdoor (`QCB`) ternary classifier suite (`evaluate_qcb_backdoor_classifier` & `evaluate_adaptive_midband_qcb`)**: demonstrates that *(i)* `15`-cell boundary attacks evade (`0 / 1,024`) a passive `4.2`-sigma remainder-sum threshold (`7,350`), *(ii)* boundary-only (`|r| >= 3S/8`) unbiased rounding stops non-adaptive boundary QCBs (`100.00% -> 2.44%` i.i.d. / `0.00%` antithetic ASR) **yet is bypassed (`100.00%` ASR) by an adaptive white-box mid-band QCB (`w in [650..699]`, `|r| < 3S/8`)**, and *(iii)* **full-domain (`beta = 1`, all `r != 0`) unbiased stochastic rounding** (`quantize_ptq_full_domain_unbiased`) restores `E[<q*S, x>] = <w, x>` across all `[-S, +S]`, collapsing the adaptive mid-band QCB from `100.00%` (`1,024/1,024`) to **`4.69%` (`48/1,024`) single-draw** and **`0.10%` (`1/1,024`) 5-seed majority ASR** at **`99.80%` (`1,022/1,024`) clean accuracy** ([`Note 0002`](../notes/0002-tritguard-ternary-pq3-ratchet/README.md)).
   - **Ternary Module-LWE (`R_3329 = Z_3329[X]/(X^256+1)`, `k=2, W=96`)** with **Fujisaki-Okamoto (`FO-CCA2`)** implicit rejection (`SHA512_256(sk.z_reject || H(ct))`), non-`Clone` secret key with `[REDACTED]` `Debug` formatting, `64 B` single-use reveal-and-rotate hash commitment anchor, and best-effort safe-Rust `black_box` zeroization ([`Note 0002`](../notes/0002-tritguard-ternary-pq3-ratchet/README.md)).
   - **`(72,64)` Extended Hamming SECDED** (exhaustive `72/72` 1-bit self-healing, **exhaustive `2,556/2,556` all-pairs 2-bit trap**, plus out-of-range odd-parity 3-bit `syn > 71` rejection) and the **unified 1-to-1 `detect_repeated_fingerprint` + `detect_ping_pong_cycle` + `decide_stop` + `step_agent_loop` Lyapunov referee** reproducing the `4` synthetic canonical pathology traces of Note 0004 Table 2 cell-by-cell (`17,800 + 18,000 + 3,100 + 21,000 = 59,900 -> 18,000` tokens = `69.95%` savings; [`Note 0004`](../notes/0004-chronostop-triplemath-lyapunov/README.md)).
   - **`[12,6,6]_3` Extended Ternary Golay (`289` 0/1/2-trit self-healing syndromes + `440` 3-trit quarantine syndromes)** ([`Note 0005`](../notes/0005-tritstream-golay-odirect-moe/README.md)).
   - **Lossless `VailPulse` hybrid codec** packing and bit-by-bit decoding raw `Vec<u8>` byte buffers on both the deterministic `131,072`-trit i.i.d. $p_0=0.84$ stream (`H_2 = 0.7943 b/w`) and the reproducible first-order Markov-clustered STE QAT delta fixture (`generate_clustered_qat_deltas_131k`, $p_0=0.8378$, empirical conditional entropy rate `H(X_t | X_{t-1}) = 0.7620 b/w`, marginal `H_0 = 0.8016 b/w`): **`0.8757 bits/weight` i.i.d. (`+10.2%` vs `0.7943`) / `0.8431 bits/weight` clustered (`+10.6%` vs `0.7620`)** in the sub-1-bit `(1,5,9)`-bit stream and **`1.0013` i.i.d. / `0.9504` clustered** in the optional byte-aligned `(1,6,10)`-bit stream, with `SHA-256` bit-exact round-trip and **`-75.76%`** single-wire serial line thermometer transitions ([`Note 0006`](../notes/0006-vailpulse-sub1bit-morse-coset/README.md)).

2. **[`vailpulse_c11/vailpulse_arena.c`](vailpulse_c11/vailpulse_arena.c) (`ISO C11`, `-std=c11 -O3 -Wall -Wextra -Werror`, compile-time `static _Alignas(64)` zero-malloc arena) + [`vailpulse_c11/vailpulse_cpp17_heap_baseline.cpp`](vailpulse_c11/vailpulse_cpp17_heap_baseline.cpp) (two-arm C++17 2D `vector<vector>` OOP vs flat 1D pre-allocated ablation):**
   - Executes the identical `3`-layer **`1,044,480`-parameter** (`4080 -> 240 -> 204 -> 80`) balanced-ternary STE QAT step (`0` `malloc`/`free` calls in `vailpulse_arena.c`), and `vailpulse_cpp17_heap_baseline.cpp` directly isolates the speedup into *(a)* eliminating 2D `vector<vector>` row-pointer indirection + per-sample `std::vector` heap allocations (`5.55 ms -> 1.23 ms`, `4.53x`, ~`89%` of the gain on `9975WX`; hardware-dependent `~2.15x` total on 2-core cloud VMs) vs *(b)* static `64 B`-aligned C11 arena placement (`1.23 ms -> 1.14 ms`, `1.08x`).
   - Benchmarks symmetric `2.5%` bit-flip/clock-slip corruption across `2,000` `CRC-16-CCITT` + `seq_id` verified messages: sequential length headers without a resync marker drop to **`57.40%`** (`22` batch resets, `55.98` bits/frame), whereas **both** a `1`-bit sliding `0x7E`+length+CRC-16 parser (`sp += 1`, **`63.98` bits/frame**) and headerless Mersenne `1:3:7` pulse-gap framing (**`154.68` pulse-slots/frame = `2.42x` baseband OOK cost**) achieve **`97.60%`** recovery (`0` cascade drops), quantifying the exact bandwidth-vs-headerless-OOK trade-off alongside `-75.76%` single-wire serial thermometer transitions and `1..20` recursive ACT termination.

---

## Reproducing All Reference Tests & Benchmarks Locally

```bash
# 1) Run the Safe-Rust reference test & benchmark suite:
cargo test --release --manifest-path reference/tritguard_ref/Cargo.toml -- --nocapture

# 2) Compile and run the zero-malloc ISO-C11 arena vs unpooled C++17 container baseline:
cc -std=c11 -O3 -Wall -Wextra -Werror reference/vailpulse_c11/vailpulse_arena.c -lm -o vailpulse_arena
./vailpulse_arena
c++ -std=c++17 -O3 -Wall -Wextra -Werror reference/vailpulse_c11/vailpulse_cpp17_heap_baseline.cpp -o vailpulse_cpp17_heap
./vailpulse_cpp17_heap
# (Add `-ffast-math -march=native` on GCC/Clang or `/fp:fast /arch:AVX2` on MSVC to enable SIMD FMA auto-vectorization)
```
