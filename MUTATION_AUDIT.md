# Specification & Cryptographic Verifier Mutation Audit (`MUTATION_AUDIT.md`)

A formal proof or unit-test suite is only as strong as its resistance to vacuous definitions and missing verification branches. To verify that neither our **Lean 4.37.1** theorem specifications nor our **Safe-Rust** cryptographic verifiers silently pass under weakened rules, we execute automated single-defect mutation testing (`23/23` = **`100.0%` mutant kill rate**).
- **In-repository Lean 4 specification mutants (`M01`–`M20`, covering 100% of all `9` Lean modules):** Run directly inside this repository via `python scripts/check_mutants.py` against [`lean/`](lean/).
- **Reference Safe-Rust verifier mutants (`M21`–`M23`):** Executed against the companion zero-unsafe Rust reference verifier suite (`#![forbid(unsafe_code)]`, `cargo test --release`) during release sealing.

> [!IMPORTANT]
> **Real Cryptographic Hardening Caught During Mutation Auditing (`M21_RUST_FO_CCA2_BYPASS_CT_EQ`):**
> When mutating `let valid = ct_eq(&ct_bytes, &ct_expected.to_bytes());` to `let valid = true;` inside Fujisaki-Okamoto (`FO-CCA2`) Module-LWE decapsulation, a naive test asserting only `ss_tampered != ss_alice` on a `+1 mod q` perturbation *falsely survived*: because `+1` stays inside the zero-error noise ball (`386 < 832`), `k_pre` remained unchanged while `H(ct_tampered)` changed, producing `SHA512_256(k_pre || H(ct_tampered)) != ss_alice` — a value an active CCA2 attacker could compute without knowing `sk.z_reject`! Tightening the verifier test to assert exact implicit-rejection output `SHA512_256(sk.z_reject || H(ct_tampered))` immediately killed `M21` and closed this test-coverage blind spot.

---

## Planted Mutant Results (`23 / 23` Killed)

| Mutant ID | Verification Layer | Target File | Planted Defect / Broken Invariant | Verdict & Time |
| :--- | :--- | :--- | :--- | :---: |
| `M01_VIGIL_ALLOW_EXPIRED_BOUNDARY` | `Lean-4.37.1-Kernel` | `VigilProofs.lean` | Weakens half-open expiry [t0, t1) to closed [t0, t1], admitting expired authorization at t1 | **KILLED** (`1011.6 ms`) |
| `M02_VIGIL_BRUSH_SKIP_COUNTER_RESERVE` | `Lean-4.37.1-Kernel` | `VigilProofs.lean` | Fails to burn monotonic sequence counter on <180 ms tactile brush contact | **KILLED** (`962.8 ms`) |
| `M03_TRITGUARD_ALLOW_BYTE_243` | `Lean-4.37.1-Kernel` | `TritguardProofs.lean` | Weakens canonical 5-trit byte ingest guard to admit covert code 243 | **KILLED** (`2302.34 ms`) |
| `M04_TRITGUARD_NO_SECRET_ZEROIZE` | `Lean-4.37.1-Kernel` | `TritguardProofs.lean` | Omits zeroization in Drop buffer wipe definition | **KILLED** (`2478.69 ms`) |
| `M05_TRITGUARD_MULTI_TARGET_WEAK_DIGEST` | `Lean-4.37.1-Kernel` | `TritguardProofs.lean` | Replaces 256-bit tweaked commitment digest with 140-bit digest across 10^8 targets | **KILLED** (`2344.75 ms`) |
| `M06_CONCORD_BREAK_COVER_CONDITION` | `Lean-4.37.1-Kernel` | `ConcordProofs.lean` | Drops PQC backup leaf execution path after classical ECC disablement | **KILLED** (`850.25 ms`) |
| `M07_CONCORD_BATCH_NO_SAVINGS` | `Lean-4.37.1-Kernel` | `ConcordProofs.lean` | Falsifies 20-input shared PQC witness byte accounting | **KILLED** (`851.04 ms`) |
| `M08_THETA_BREAK_CHEBYSHEV_P2_ORTHOGONALITY` | `Lean-4.37.1-Kernel` | `ThetaLiftProofs.lean` | Shifts discrete Chebyshev-3 curvature polynomial P2, breaking ternary orthogonality | **KILLED** (`720.01 ms`) |
| `M09_THETA_BREAK_SCALE6_RECONSTRUCTION` | `Lean-4.37.1-Kernel` | `ThetaLiftProofs.lean` | Corrupts first discrete Theta transform coefficient, breaking scale-6 exact reconstruction | **KILLED** (`722.79 ms`) |
| `M10_CHRONO_ALLOW_HALLUCINATED_DONE` | `Lean-4.37.1-Kernel` | `ChronoShieldProofs.lean` | Allows agent stopping referee to declare ConvergedDone with 1 broken syndrome | **KILLED** (`561.89 ms`) |
| `M11_CHRONO_WEAK_LYAPUNOV_POTENTIAL` | `Lean-4.37.1-Kernel` | `ChronoShieldProofs.lean` | Off-by-one bug in Lyapunov potential weight allowing fuel refill to stall decrease | **KILLED** (`542.31 ms`) |
| `M12_ECC_PALEY_MATRIX_SIGN_DEFECT` | `Lean-4.37.1-Kernel` | `TernaryEccProofs.lean` | Flips one sign in bordered Paley matrix A, breaking A^2 = -I_6 and [12,6,6]_3 d_min = 6 | **KILLED** (`573.11 ms`) |
| `M13_ECC_QUARANTINE_LEAKS_NONZERO` | `Lean-4.37.1-Kernel` | `TernaryEccProofs.lean` | Leaks +1 instead of neutral 0 on quarantined 3-trit burst error cell | **KILLED** (`3805.61 ms`) |
| `M14_JACOBIAN_DET_SIGN_CORRUPTION` | `Lean-4.37.1-Kernel` | `JacobianProofs.lean` | Flips sign of Jacobian entry J_22, breaking det(J_F) = -2 polynomial identity | **KILLED** (`819.68 ms`) |
| `M15_JACOBIAN_BRANCH_TAG_COLLISION` | `Lean-4.37.1-Kernel` | `JacobianProofs.lean` | Maps -1 ternary branch tag to rootB instead of rootC on 3-to-1 fiber collapse | **KILLED** (`493.88 ms`) |
| `M16_TRITSTREAM_MISALIGNED_ODIRECT_4095` | `Lean-4.37.1-Kernel` | `TritstreamProofs.lean` | Corrupts safe O_DIRECT 4096-byte page alignment arithmetic by 1 byte | **KILLED** (`542.39 ms`) |
| `M17_TRITSTREAM_NAN_LEAKS_ONE` | `Lean-4.37.1-Kernel` | `TritstreamProofs.lean` | Maps NaN/Inf checkpoint cell to +1 trit instead of neutral 0 quarantine | **KILLED** (`542.21 ms`) |
| `M18_VAILPULSE_MERSENNE_GAP_COLLISION` | `Lean-4.37.1-Kernel` | `VailpulseProofs.lean` | Collapses inter-frame zero delimiter from 7 to 3, colliding with inter-symbol gap | **KILLED** (`633.37 ms`) |
| `M19_VAILPULSE_ANTIPODAL_SHIFT_4` | `Lean-4.37.1-Kernel` | `VailpulseProofs.lean` | Breaks (d + 5) mod 10 antipodal polarity symmetry on thermometer digits | **KILLED** (`676.68 ms`) |
| `M20_VAILPULSE_UNBOUNDED_GOD_DEPTH_21` | `Lean-4.37.1-Kernel` | `VailpulseProofs.lean` | Allows recursive ACT loop to exceed Rubik God's-Number bound 20 | **KILLED** (`665.29 ms`) |
| `M21_RUST_FO_CCA2_BYPASS_CT_EQ` | `Rust-Safe-Verifier` | `src/lib.rs` | Bypasses Fujisaki-Okamoto CCA2 ciphertext re-encryption check | **KILLED** (`825.54 ms`) |
| `M22_RUST_ALLOW_COMMITMENT_KEY_REUSE` | `Rust-Safe-Verifier` | `src/lib.rs` | Disables single-use reveal-and-rotate key-reuse rejection | **KILLED** (`1017.05 ms`) |
| `M23_RUST_DISABLE_DROP_ZEROIZATION` | `Rust-Safe-Verifier` | `src/lib.rs` | Removes actual memory zeroing inside zeroize_slice_bar | **KILLED** (`1033.16 ms`) |
