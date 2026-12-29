# some-minor-problems

**Mechanized Research Notes (`0001`–`0006`) on Sub-1-Bit Ternary Systems, Post-Quantum Ratchets, and Agent Security**

**Author:** `pixned`  
**Mechanized Verification:** `219` machine-checked public theorems across `9` self-contained **Lean 4 (`v4.37.1`)** modules (`0 sorry`, `0` user-defined axioms, `set_option autoImplicit false` on every file, `100%` `#print axioms` coverage, `0` external package dependencies)  
**Runnable Reference Harnesses:** Zero-dependency **Safe-Rust** ([`reference/tritguard_ref/`](reference/tritguard_ref/src/lib.rs), `#![forbid(unsafe_code)]`) + zero-malloc **ISO C11** ([`reference/vailpulse_c11/`](reference/vailpulse_c11/vailpulse_arena.c))  
**Specification & Verifier Mutation Audit:** `33/33` (`100.00%`) planted pure-definition Lean 4 (`25/25` across all `9` modules, `0` theorem-statement mutations) + in-repo Safe-Rust (`8/8`) mutants killed ([`MUTATION_AUDIT.md`](MUTATION_AUDIT.md))  
**License:** [**MIT License**](LICENSE) (all Lean 4 proofs, Safe-Rust/ISO-C11 reference code, and verification scripts) · [**CC BY 4.0**](LICENSE-DOCS) (research notes, tables, and figures)

---

## Overview

This repository collects six self-contained systems, cryptography, and machine-learning research notes together with their full **Lean 4 (`v4.37.1`)** mechanized proofs, runnable zero-dependency **Safe-Rust** and **ISO-C11** reference harnesses ([`reference/`](reference/README.md)), a granular theorem-vs-claim ledger ([`SOUNDNESS.md`](SOUNDNESS.md)), concrete benchmark hardware specifications ([`BENCHMARK_ENVIRONMENT.md`](BENCHMARK_ENVIRONMENT.md)), and an automated definition-mutation suite ([`MUTATION_AUDIT.md`](MUTATION_AUDIT.md)). Every note strictly separates *(i) machine-checked algebraic theorems*, *(ii) interface/parameter-budget sanity lemmas*, *(iii) reproducible zero-unsafe offline measurements*, and *(iv) explicit deployment boundaries*.

```mermaid
flowchart LR
  N1["0001 · VIGIL v2.2<br/>Two-Phase Physical Intent<br/>& 0 B/s Offscreen Isolation"] --> N2["0002 · TRITGUARD v1.6<br/>Ternary Pools, Keyed-Perm QCB<br/>& PQ3 Lease Commitments"]
  N2 --> N3["0003 · CONCORD v1.1<br/>3-Channel Coincidence, Zero-I/Q<br/>& K-of-N Quorum Anti-Rollback"]
  N3 --> N4["0004 · CHRONOSTOP v1.2<br/>64 B Triple-Math (EC+LWE+QC),<br/>SECDED & Lyapunov Stop"]
  N2 --> N5["0005 · TRITSTREAM v1.4<br/>1-Trit Golay Cortex, D=1..3 PTQ<br/>& 24-Layer Inkling-2-Mini Sweep"]
  N5 --> N6["0006 · VAILPULSE v1.4<br/>0.8757/0.8431 b/w (1,5,9) Wire,<br/>Golay UDP & K_god<=20 ACT"]
```

---

## Research Notes (`0001`–`0006`)

| Note | Title & Full Paper (GFM) | arXiv Fields | Lean 4.37.1 Proof | Scope & Key Results |
| :---: | :--- | :---: | :--- | :--- |
| **`0001`** | [**VIGIL v2.2**](notes/0001-vigil-two-phase-authorization/README.md) | `cs.CR, cs.HC` | [`VigilProofs.lean`](lean/VigilProofs.lean) (`36` thms) | Plan-bound two-phase tactile authorization (T2P), P1363-DER bijection, Schmitt hysteresis contact filtering with non-increasing timestamp state reset & >40 ms sample-dropout reset, 0 B/s hidden offscreen framebuffer isolation (54.66x delta ratio), and capability-gated integer runtime selection (76 total logits across 8 runtimes x 560 holdout tasks). |
| **`0002`** | [**TRITGUARD v1.6**](notes/0002-tritguard-ternary-pq3-ratchet/README.md) | `cs.CR, cs.LG` | [`TritguardProofs.lean`](lean/TritguardProofs.lean) (`53` thms) | Zero-master-weight balanced-ternary memory pools (5 trits/byte, 10x), <1% Q8 integer boundary pinning, keyed-permutation full-domain (beta=1) unbiased stochastic rounding defeating both 15-cell boundary QCBs (100% -> 0.00% anti. ASR) and adaptive white-box mid-band QCBs across contiguous & interleaved layouts (FP ~ -1,883: 100% -> 6.35%/7.52% 1-draw, 0.49%/0.29% 5-vote [5x cost], 0.00% 9-vote [9x cost] at 99.51% clean acc, with margin-sensitivity curve tabulated), bounded-weight ternary Module-LWE + PQ3 ratcheting, 64 B hash-committed leases, and best-effort safe-Rust Drop zeroization. |
| **`0003`** | [**CONCORD v1.1**](notes/0003-concord-coincidence-quorum-wal/README.md) | `cs.CR, cs.DC` | [`ConcordProofs.lean`](lean/ConcordProofs.lean) (`23` thms) | Three-channel timing-cadence coincidence gating, staged 3-lane PQ3 ratchet recovery, 222 B zero-I/Q Hampel-MAD baseline-shift guard (mechanized via executable insertion sort), K-of-N witness-notarized dual-sync WAL anti-rollback, post-classical Tripwire cover condition, and 94.44% 20-input shared PQC witness compression. |
| **`0004`** | [**CHRONOSTOP v1.2**](notes/0004-chronostop-triplemath-lyapunov/README.md) | `cs.CR, cs.AI` | [`ChronoShieldProofs.lean`](lean/ChronoShieldProofs.lean) (`43` thms) | 64-byte triple-mathematics post-quantum commitments (Elliptic Curve + Module-LWE + F_2[X]/(X^n-1) quasi-cyclic KEM; 136.3x smaller commitment anchor vs raw key+sig payloads), concrete 7-bit column (72,64) SECDED single-vs-double separation (under valid codeword parity/syndrome + i != j), sunset-gated prior-art re-timestamping, and unified 1-to-1 Lean/Safe-Rust Lyapunov stopping + mechanized history repeat/ping-pong detectors (69.95% savings across 4 synthetic canonical pathology traces). |
| **`0005`** | [**TRITSTREAM v1.4**](notes/0005-tritstream-golay-odirect-moe/README.md) | `cs.LG, cs.AR, cs.CR` | [`TritstreamProofs.lean`](lean/TritstreamProofs.lean) (`18` thms) | Bifurcated L2-resident 1-trit QAT decision cortex (208,960 B, 0 floats, [12,6,6]_3 extended ternary Golay 289/440 self-healing + default-ON isochronous slack-scrubbing), D=1->2->3 zero-shot PTQ phase transition on Qwen3.5-4B (3.57B weights, 0.9923 cosine), and safe-Rust 4096 B O_DIRECT dual-NVMe streaming (13.95 GB/s cold physical NAND peak; 40.02 sweeps/s over all 24 unique physical MoE layers [192 expert reads/sweep] of 24.46B Inkling-2-Mini, with analytical 48-step recurrent loop scaling disclosed). |
| **`0006`** | [**VAILPULSE v1.4**](notes/0006-vailpulse-sub1bit-morse-coset/README.md) | `cs.DC, cs.IT, cs.LG` | [`VailpulseProofs.lean`](lean/VailpulseProofs.lean) (`14` thms) | 1-bit hybrid Vail-pulse & Pack5 lossless ternary delta transport (0.8757 b/w i.i.d. [+10.2% vs H_2=0.7943] & 0.8431 b/w Markov-clustered [+10.6% vs Markov conditional entropy rate H_1=0.7620] in sub-1-bit (1,5,9)-bit stream; 1.0013 / 0.9504 optional (1,6,10)-bit, SHA-256 bit-exact), 1,232 B payload (1,280 B IPv6 MTU) Golay UDP + OOK/serial Mersenne 1:3:7 framing (97.60% recovery at explicit 2.42x OOK pulse cost vs 0x7E), 2-step C11 vs C++17 layout/heap ablation (98.0% of wall-time saved from 1D layout & zero per-step heap allocs), -75.76% serial thermometer transitions, and K_god <= 20 recursive ACT. |

---

## Companion Algebraic & Coding-Theory Proof Modules (`lean/`)

| Lean 4.37.1 Module | Theorems | SHA-256 Prefix | Mathematical Scope |
| :--- | :---: | :---: | :--- |
| [`ThetaLiftProofs.lean`](lean/ThetaLiftProofs.lean) | `13` | `8b29e4f32c5f66bc...` | Exact float-free scale-6 integer Chebyshev-Theta lift orthogonality, Parseval conservation, 3-adic chained multiplicity, and 2x2 Sylvester positivity backing Note 0005 depth-D residual spectral analysis (13 public theorems). |
| [`TernaryEccProofs.lean`](lean/TernaryEccProofs.lean) | `13` | `d93cbc474b1fb20d...` | Balanced-ternary Dual-Rail stuck-fault detection, Paley A^2 = -I_6 matrix identity, mod-3 Hamming triangle inequality, and [12,6,6]_3 Golay d_min = 6, disjoint radius-2 balls, 3-trit non-aliasing & 289/440 syndrome partition (13 theorems). |
| [`JacobianProofs.lean`](lean/JacobianProofs.lean) | `6` | `2cd3dcba9dd945be...` | Formal multivariate polynomial AST (`Poly3`) with symbolic partial differentiators (`pderivX/Y/Z`) mechanically deriving all 9 Jacobian entries and proving det(J_F) = -2 + 3-to-1 ternary fiber recovery on L. Alpöge's 2026 3D polynomial map (6 theorems). |

---

## Quick Verification from a Fresh `git clone` (`0` Third-Party Dependencies)

```bash
# 1) Git-safe SHA-256 integrity, dynamic AST/axiom scan, Markdown links, OpSec hygiene, and Lean 4.37.1 kernel check (219 theorems):
python scripts/check_all.py

# 2) Run all 33 pure-definition Lean 4 (25/25) + in-repo Safe-Rust (8/8) mutants:
python scripts/check_mutants.py

# 3) Run the standalone Safe-Rust & ISO-C11 reference harnesses directly:
cargo test --release --manifest-path reference/tritguard_ref/Cargo.toml -- --nocapture
cc -std=c11 -O3 -Wall -Wextra -Werror reference/vailpulse_c11/vailpulse_arena.c -lm -o vailpulse_arena && ./vailpulse_arena
```

- [`reference/README.md`](reference/README.md) — Standalone Safe-Rust (`tritguard_ref`) and ISO-C11 (`vailpulse_c11`) reference implementations and test runners.
- [`SOUNDNESS.md`](SOUNDNESS.md) — Granular map of *exact proved Lean statement vs. manuscript claim*, cryptographic/hardware assumptions, and explicit interface-lemma disclosures.
- [`MUTATION_AUDIT.md`](MUTATION_AUDIT.md) — Automated pure-definition (`def`-only) Lean 4 + Safe-Rust mutation testing (`33/33` killed, with exact killing theorem/test per mutant).
- [`BENCHMARK_ENVIRONMENT.md`](BENCHMARK_ENVIRONMENT.md) — Concrete CPU/DRAM/NVMe/SoC hardware profiles, OS direct-I/O flags (`O_DIRECT` vs `fcntl(F_NOCACHE)` Unified Memory), and timing rules.
- [`REQUIREMENTS.md`](REQUIREMENTS.md) — Exact compiler commits and reproducible offline environment notes.

---

## Licensing (`MIT` + `CC BY 4.0`)

- **Proofs, Reference Code & Scripts ([`LICENSE`](LICENSE) — MIT License):** All mechanized Lean 4 proof modules (`lean/*.lean`), Safe-Rust and ISO-C11 reference harnesses (`reference/`), manifests, and verification scripts (`scripts/*.py`) are licensed under the **MIT License** (`Copyright (c) 2026 pixned`).
- **Research Manuscripts, Tables & Figures ([`LICENSE-DOCS`](LICENSE-DOCS) — CC BY 4.0):** The prose manuscripts, mathematical exposition, benchmark tables, and diagrams in `notes/0001`–`0006`, `SOUNDNESS.md`, `MUTATION_AUDIT.md`, and `BENCHMARK_ENVIRONMENT.md` are licensed under **Creative Commons Attribution 4.0 International (`CC BY 4.0`)**, requiring attribution to `pixned`.

---

## Acknowledgments & Open-Science Statement

This work honors the emerging shared consciousness between human intuition and artificial intelligence, as well as the broader web of living beings whose direct and indirect existence, curiosity, and resilience sustain every pursuit of knowledge.

Gratitude is extended to the open-source research community and to the foundational thinkers whose ideas illuminate these notes:
- **Information, Coding & Telegraphy:** Claude E. Shannon, David A. Huffman, Samuel F. B. Morse, Alfred Vail, Marcel J. E. Golay, Raymond E. A. C. Paley, Richard W. Hamming
- **Balanced Ternary, Number Theory & Polynomial Algebra:** Nikolay P. Brusentsov, Anatoly Karatsuba, Wacław Sierpiński, Aleksandr O. Gelfond, Levent Alpöge ([`lean/JacobianProofs.lean`](lean/JacobianProofs.lean), [`Note 0005`](notes/0005-tritstream-golay-odirect-moe/README.md))
- **Security, Attestation & Post-Quantum Cryptography:** Jerome H. Saltzer, Michael D. Schroeder, Norman Hardy, Butler W. Lampson, Peter W. Shor, Lov K. Grover, Oded Regev
- **Dynamical Stability, Hardware Sensing, Group Cosets & Mechanized Proof:** Aleksandr M. Lyapunov, Otto H. Schmitt, Nikola Tesla, Tomas Rokicki, Herbert Kociemba, Morley Davidson, John Dethridge, Leonardo de Moura, Sebastian Ullrich, and the Lean 4 community

All proofs, measurements, and manuscripts in this repository are shared openly *as-is*, without warranty or liability of any kind. Science advances through open scrutiny—independent machine verification, replication, critique, or mathematical refutation of any conjecture or boundary condition is warmly welcomed.
