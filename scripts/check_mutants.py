#!/usr/bin/env python3
"""
Portable standalone Lean 4.37.1 (`M01`..`M25` pure `def`-only) + in-repository
Safe-Rust (`M26`..`M33` against `reference/tritguard_ref`) mutation runner.

Mechanically enforces `assert_target_inside_def_block` so zero Lean mutants ever
touch a `theorem` or `lemma` statement. Pass `--lean-only` if `cargo` is unavailable.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
RUST_REF_DIR = REPO_ROOT / "reference" / "tritguard_ref"

LEAN_MUTANTS = [
    [
        "M01_VIGIL_ALLOW_EXPIRED_BOUNDARY",
        "VigilProofs.lean",
        "P.t0 ≤ nowMs ∧ nowMs < P.t1",
        "P.t0 ≤ nowMs ∧ nowMs ≤ P.t1",
        "Weakens half-open expiry [t0, t1) in `def verifierRechecksRecord` to closed [t0, t1]"
    ],
    [
        "M02_VIGIL_BRUSH_SKIP_COUNTER_RESERVE",
        "VigilProofs.lean",
        "let stReserved : VerifierState := { st with lastCounter := ev.seq }",
        "let stReserved : VerifierState := st",
        "Omits monotonic counter burn on <180 ms tactile brush in `def verifyStep`"
    ],
    [
        "M03_VIGIL_SCHMITT_IGNORE_40MS_DROPOUT",
        "VigilProofs.lean",
        "else if maxGapMs < s.tMs - tPrev then",
        "else if false then",
        "Disables >40 ms sample-dropout gate reset in `def schmittTimedStep`"
    ],
    [
        "M04_TRITGUARD_ALLOW_BYTE_243",
        "TritguardProofs.lean",
        "if 243 ≤ c then",
        "if 244 ≤ c then",
        "Weakens 5-trit byte decoder in `def unpackTrit5` to admit non-canonical byte 243"
    ],
    [
        "M05_TRITGUARD_NO_SECRET_ZEROIZE",
        "TritguardProofs.lean",
        "def zeroizeBuffer (n : Nat) (_secret : Fin n → UInt8) : Fin n → UInt8 :=\n  fun _ => 0",
        "def zeroizeBuffer (n : Nat) (_secret : Fin n → UInt8) : Fin n → UInt8 :=\n  fun i => _secret i",
        "Leaves secret bytes intact in `def zeroizeBuffer`"
    ],
    [
        "M06_TRITGUARD_MULTI_TARGET_SHORT_DIGEST",
        "TritguardProofs.lean",
        "def commitDigestBits : Nat := 256",
        "def commitDigestBits : Nat := 140",
        "Shrinks `def commitDigestBits` from 256 to 140 across 10^8 tweaked targets (<128-bit margin)"
    ],
    [
        "M07_CONCORD_BREAK_COVER_CONDITION",
        "ConcordProofs.lean",
        "((!classicalDisabled) && everydayEcc actors) || pqcBackup actors",
        "(!classicalDisabled) && everydayEcc actors",
        "Drops PQC backup execution leaf in `def canExecuteContract` after classical disablement"
    ],
    [
        "M08_CONCORD_BATCH_NO_WITNESS_SHARING",
        "ConcordProofs.lean",
        "def sharedWitnessBatchBytes (numInputs sigBytes hashBytes : Nat) : Nat :=\n  sigBytes + numInputs * hashBytes",
        "def sharedWitnessBatchBytes (numInputs sigBytes hashBytes : Nat) : Nat :=\n  numInputs * sigBytes + numInputs * hashBytes",
        "Duplicates full PQC signature per input in `def sharedWitnessBatchBytes`"
    ],
    [
        "M09_THETA_BREAK_CHEBYSHEV_P2_ORTHOGONALITY",
        "ThetaLiftProofs.lean",
        "def P2 (t : Trit) : Int := 3 * (t.toInt * t.toInt) - 2",
        "def P2 (t : Trit) : Int := 3 * (t.toInt * t.toInt) - 1",
        "Perturbs discrete Chebyshev-3 polynomial `def P2`, breaking ternary orthogonality"
    ],
    [
        "M10_THETA_BREAK_SCALE6_RECONSTRUCTION",
        "ThetaLiftProofs.lean",
        "def thetaHat1 (f : Trit → Int) : Int := sumTrit (fun u => f u * P1 u)",
        "def thetaHat1 (f : Trit → Int) : Int := sumTrit (fun u => f u * P0 u)",
        "Corrupts first discrete Theta coefficient `def thetaHat1`, breaking scale-6 reconstruction"
    ],
    [
        "M11_CHRONO_ALLOW_HALLUCINATED_DONE",
        "ChronoShieldProofs.lean",
        "if st.unresolvedSyndromes == 0 then",
        "if st.unresolvedSyndromes <= 1 then",
        "Permits `def decideStop` to declare ConvergedDone while 1 syndrome remains broken"
    ],
    [
        "M12_CHRONO_WEAK_LYAPUNOV_POTENTIAL",
        "ChronoShieldProofs.lean",
        "st.unresolvedSyndromes * (bMax + 1) + st.remainingFuel",
        "st.unresolvedSyndromes * bMax + st.remainingFuel",
        "Off-by-one weight in `def lyapunovPotential` allowing fuel refill to stall strict decrease"
    ],
    [
        "M13_CHRONO_FUEL_ZERO_FALSE_CONVERGENCE",
        "ChronoShieldProofs.lean",
        "    else if st.remainingFuel == 0 then\n      .BudgetOrPingPongCut",
        "    else if st.remainingFuel == 0 then\n      .ConvergedDone",
        "Returns false `ConvergedDone` below `qMin` when fuel hits 0 in `def decideStop`"
    ],
    [
        "M14_CHRONO_X1_FUEL_ZERO_INFINITE_CONTINUE",
        "ChronoShieldProofs.lean",
        "  else if st.remainingFuel == 0 then\n    .BudgetOrPingPongCut",
        "  else if st.remainingFuel == 0 then\n    .ContinueStep",
        "Reviewer-B X1 defect: returns `ContinueStep` at `remainingFuel == 0` in `def decideStop` (infinite loop)"
    ],
    [
        "M15_CHRONO_X2_DISABLE_PIVOT_STRATEGY",
        "ChronoShieldProofs.lean",
        "  else if decide (maxStall ≤ st.stallStreak) then\n    .PivotStrategy",
        "  else if decide (maxStall ≤ st.stallStreak) then\n    .ContinueStep",
        "Reviewer-B X2 defect: disables `.PivotStrategy` on `maxStall <= stallStreak` in `def decideStop`"
    ],
    [
        "M16_CHRONO_PIVOT_OMIT_STALL_RESET",
        "ChronoShieldProofs.lean",
        "        Sum.inr { st with remainingFuel       := st.remainingFuel - 1,\n                          stallStreak         := 0,",
        "        Sum.inr { st with remainingFuel       := st.remainingFuel - 1,\n                          stallStreak         := st.stallStreak + 1,",
        "Reviewer-B Round-2 defect: fails to reset `stallStreak := 0` after `.PivotStrategy` in `def stepAgentLoop`"
    ],
    [
        "M17_ECC_PALEY_MATRIX_SIGN_DEFECT",
        "TernaryEccProofs.lean",
        "centerMod3 (m0       + m2 - m3 - m4 + m5),",
        "centerMod3 (m0       + m2 + m3 - m4 + m5),",
        "Flips one sign in bordered Paley matrix `def paleyMul`, breaking A^2 = -I_6 and d_min = 6"
    ],
    [
        "M18_ECC_QUARANTINE_LEAKS_NONZERO",
        "TernaryEccProofs.lean",
        "| .quarantine => 0",
        "| .quarantine => 1",
        "Leaks +1 instead of neutral 0 on quarantined 3-trit burst in `def safeAccumulatorContribution`"
    ],
    [
        "M19_JACOBIAN_PDERIVZ_SIGN_DEFECT",
        "JacobianProofs.lean",
        "def pderivZ : Poly3 → Poly3\n  | .const _ => .const 0\n  | .varX    => .const 0\n  | .varY    => .const 0\n  | .varZ    => .const 1",
        "def pderivZ : Poly3 → Poly3\n  | .const _ => .const 0\n  | .varX    => .const 0\n  | .varY    => .const 0\n  | .varZ    => .const (-1)",
        "Flips `d(z)/dz` sign in mechanical differentiator `def pderivZ`, breaking `det(J_F) = -2`"
    ],
    [
        "M20_JACOBIAN_BRANCH_TAG_COLLISION",
        "JacobianProofs.lean",
        "| -1 => some rootC_scaled",
        "| -1 => some rootB_scaled",
        "Collides `-1` ternary branch tag with `rootB` in `def recoverCollisionBranch`"
    ],
    [
        "M21_TRITSTREAM_MISALIGNED_ODIRECT_4095",
        "TritstreamProofs.lean",
        "if rem = 0 then 0 else 4096 - rem",
        "if rem = 0 then 0 else 4095 - rem",
        "Corrupts 4096-byte page alignment arithmetic by 1 byte in `def safePageAlignOffset`"
    ],
    [
        "M22_TRITSTREAM_NAN_LEAKS_ONE",
        "TritstreamProofs.lean",
        "| .nonFinite   => 0",
        "| .nonFinite   => 1",
        "Maps NaN/Inf cell to +1 instead of neutral 0 quarantine in `def quantizeCellSafe`"
    ],
    [
        "M23_VAILPULSE_MERSENNE_GAP_COLLISION",
        "VailpulseProofs.lean",
        "def interFrameZeroGap  : Nat := 2 ^ 3 - 1 -- 7",
        "def interFrameZeroGap  : Nat := 2 ^ 2 - 1 -- 3",
        "Collapses `def interFrameZeroGap` from 7 to 3, colliding with inter-symbol zero gap"
    ],
    [
        "M24_VAILPULSE_THERMOMETER_DIGIT6_DEFECT",
        "VailpulseProofs.lean",
        "| 6 => if k < 1 then .neg else .pos",
        "| 6 => if k < 2 then .neg else .pos",
        "Perturbs digit-6 threshold in `def morseDigit5`, breaking `(d+5) mod 10` antipodal symmetry"
    ],
    [
        "M25_VAILPULSE_UNBOUNDED_GOD_DEPTH_21",
        "VailpulseProofs.lean",
        "def maxGodDepth : Nat := 20",
        "def maxGodDepth : Nat := 21",
        "Raises `def maxGodDepth` fuel ceiling from 20 to 21 in recursive `runActLoop`"
    ]
]

RUST_MUTANTS = [
    [
        "M26_RUST_FO_CCA2_BYPASS_CT_EQ",
        "let valid = ct_eq(&ct_bytes, &ct_expected.to_bytes());",
        "let valid = true;",
        "Bypasses Fujisaki-Okamoto CCA2 ciphertext re-encryption check in `ternary_kem_decaps`"
    ],
    [
        "M27_RUST_ALLOW_COMMITMENT_KEY_REUSE",
        "if ct_eq(&next_commitment, &self.active_commitment) {\n            return Err(\"KEY_REUSE_FORBIDDEN\");\n        }",
        "if false {\n            return Err(\"KEY_REUSE_FORBIDDEN\");\n        }",
        "Disables single-use reveal-and-rotate key-reuse rejection in `HashCommittedIdentityAnchor`"
    ],
    [
        "M28_RUST_DISABLE_DROP_ZEROIZATION",
        "buf.fill(zero);",
        "let _ = zero;",
        "Removes memory wipe inside `zeroize_slice_bar`"
    ],
    [
        "M29_RUST_BYPASS_PTQ_REMAINDER_GUARD",
        "let dither_enabled = dither_seed != 0;",
        "let dither_enabled = false;",
        "Disables keyed unbiased PTQ boundary dithering in `quantize_ptq_block_ternary`"
    ],
    [
        "M30_RUST_PTQ_BAND_3S8_TO_S4",
        "let boundary_band = (step_s * 3) / 8;",
        "let boundary_band = step_s / 4;",
        "Reviewer-B Round-2 defect: widens PTQ boundary band from `3S/8` to `S/4`, falsely perturbing innocent mid-band weights"
    ],
    [
        "M31_RUST_SECDED_ALLOW_SYN_GT_71",
        "} else if overall_odd && syn <= 71 {",
        "} else if overall_odd {",
        "Reviewer-B Round-2 defect: misreports out-of-range odd-parity 3-bit syndrome `syn > 71` as `CorrectedSingleBit`"
    ],
    [
        "M32_RUST_LEAK_SECRET_KEY_DEBUG",
        ".field(\"z_reject\", &\"[REDACTED]\")",
        ".field(\"z_reject\", &self.z_reject)",
        "Reviewer-B Round-2 defect: leaks `z_reject` secret bytes through `Debug` formatting of `TernaryKemSecretKey`"
    ],
    [
        "M33_RUST_ANTITHETIC_UNKEYED_CONTIGUOUS_PAIRS",
        "let use_keyed_perm = dither_enabled && antithetic;",
        "let use_keyed_perm = false;",
        "Reviewer-B Round-5 defect: pairs adjacent indices without secret keyed permutation, letting interleaved triggers double ASR (`48->89` 1-draw, `1->12` 5-vote)"
    ]
]


def assert_target_inside_def_block(mid: str, fname: str, src: str, target: str) -> None:
    idx = src.find(target)
    assert idx >= 0, f"[{mid}] Target anchor missing in {fname}"
    prefix = src[: idx + len(target)]
    decls = list(
        re.finditer(
            r"^\s*(?:private\s+)?(def|abbrev|inductive|structure|theorem|lemma)\s+([A-Za-z0-9_'.]+)",
            prefix,
            flags=re.M,
        )
    )
    assert decls, f"[{mid}] No enclosing declaration found in {fname}"
    kind, name = decls[-1].group(1), decls[-1].group(2)
    assert kind in ("def", "abbrev"), (
        f"[{mid}] INVALID MUTANT: located inside `{kind} {name}` instead of a `def` specification!"
    )


def main() -> None:
    lean_only = "--lean-only" in sys.argv
    lean_bin = os.environ.get("LEAN_EXE") or shutil.which("lean")
    if not lean_bin or not Path(lean_bin).exists():
        raise SystemExit("Set LEAN_EXE or add `lean` (v4.37.1) to PATH to execute live kernel mutation checks.")

    killed = 0
    with tempfile.TemporaryDirectory(prefix="some_minor_probs_mutants_") as tmpd:
        tmp_path = Path(tmpd)
        for mid, fname, target, replacement, _desc in LEAN_MUTANTS:
            src = (LEAN_DIR / fname).read_text(encoding="utf-8")
            assert_target_inside_def_block(mid, fname, src, target)
            mutated = src.replace(target, replacement, 1)
            mfile = tmp_path / f"{mid}_{fname}"
            mfile.write_text(mutated, encoding="utf-8")
            proc = subprocess.run([str(lean_bin), str(mfile)], capture_output=True, text=True)
            assert proc.returncode != 0, f"SURVIVED LEAN MUTANT {mid}!"
            killed += 1
            print(f"[KILLED] {mid:42s} (Lean 4.37.1 def: {fname})")

        cargo_bin = shutil.which("cargo")
        if not lean_only:
            if not cargo_bin or not (RUST_REF_DIR / "Cargo.toml").is_file():
                raise SystemExit(
                    "`cargo` not found on PATH for M26..M32 Safe-Rust verifier mutations. "
                    "Install Rust 1.80+ or pass `--lean-only` to run only M01..M25 Lean 4 def mutants."
                )
            rust_sbx = tmp_path / "tritguard_ref_sbx"
            (rust_sbx / "src").mkdir(parents=True, exist_ok=True)
            shutil.copy2(RUST_REF_DIR / "Cargo.toml", rust_sbx / "Cargo.toml")
            orig_rs = (RUST_REF_DIR / "src" / "lib.rs").read_text(encoding="utf-8")
            for mid, target, replacement, _desc in RUST_MUTANTS:
                assert target in orig_rs, f"[{mid}] Target anchor missing in reference/tritguard_ref/src/lib.rs"
                (rust_sbx / "src" / "lib.rs").write_text(orig_rs.replace(target, replacement, 1), encoding="utf-8")
                proc = subprocess.run(
                    [str(cargo_bin), "test", "--release", "--quiet"],
                    cwd=str(rust_sbx),
                    capture_output=True,
                    text=True,
                )
                assert proc.returncode != 0, f"SURVIVED RUST MUTANT {mid}!"
                killed += 1
                print(f"[KILLED] {mid:42s} (Safe-Rust: reference/tritguard_ref)")
            total = len(LEAN_MUTANTS) + len(RUST_MUTANTS)
            print(f"[MUTATION-PASS] {killed}/{total} Lean 4 def + Safe-Rust verifier mutants killed (100.00%).")
        else:
            print(
                f"[LEAN-ONLY-MUTATION-PASS] {killed}/{len(LEAN_MUTANTS)} Lean 4 def mutants killed (100.00%)."
            )


if __name__ == "__main__":
    main()
