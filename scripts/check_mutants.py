#!/usr/bin/env python3
"""
Portable standalone Lean 4.37.1 specification mutation runner (M01..M20 across all 9 proof modules).
Injects each single-rule defect into a temporary copy and verifies the Lean 4 kernel rejects it.
"""

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"

LEAN_MUTANTS = [
    [
        "M01_VIGIL_ALLOW_EXPIRED_BOUNDARY",
        "VigilProofs.lean",
        "decide (P.refPair = r ∧ P.scope = reqScope ∧ P.version = reqVer ∧ P.t0 ≤ nowMs ∧ nowMs < P.t1)",
        "decide (P.refPair = r ∧ P.scope = reqScope ∧ P.version = reqVer ∧ P.t0 ≤ nowMs ∧ nowMs ≤ P.t1)"
    ],
    [
        "M02_VIGIL_BRUSH_SKIP_COUNTER_RESERVE",
        "VigilProofs.lean",
        "let stReserved : VerifierState := { st with lastCounter := ev.seq }",
        "let stReserved : VerifierState := st"
    ],
    [
        "M03_TRITGUARD_ALLOW_BYTE_243",
        "TritguardProofs.lean",
        "if 243 ≤ c then",
        "if 244 ≤ c then"
    ],
    [
        "M04_TRITGUARD_NO_SECRET_ZEROIZE",
        "TritguardProofs.lean",
        "def zeroizeBuffer (n : Nat) (_secret : Fin n → UInt8) : Fin n → UInt8 :=\n  fun _ => 0",
        "def zeroizeBuffer (n : Nat) (_secret : Fin n → UInt8) : Fin n → UInt8 :=\n  fun i => _secret i"
    ],
    [
        "M05_TRITGUARD_MULTI_TARGET_WEAK_DIGEST",
        "TritguardProofs.lean",
        "128 ≤ 256 - log2Targets",
        "128 ≤ 140 - log2Targets"
    ],
    [
        "M06_CONCORD_BREAK_COVER_CONDITION",
        "ConcordProofs.lean",
        "((!classicalDisabled) && everydayEcc actors) || pqcBackup actors",
        "(!classicalDisabled) && everydayEcc actors"
    ],
    [
        "M07_CONCORD_BATCH_NO_SAVINGS",
        "ConcordProofs.lean",
        "5777 + 20 * 32 = 6417",
        "5777 + 20 * 32 = 115540"
    ],
    [
        "M08_THETA_BREAK_CHEBYSHEV_P2_ORTHOGONALITY",
        "ThetaLiftProofs.lean",
        "def P2 (t : Trit) : Int := 3 * (t.toInt * t.toInt) - 2",
        "def P2 (t : Trit) : Int := 3 * (t.toInt * t.toInt) - 1"
    ],
    [
        "M09_THETA_BREAK_SCALE6_RECONSTRUCTION",
        "ThetaLiftProofs.lean",
        "def thetaHat1 (f : Trit → Int) : Int := sumTrit (fun u => f u * P1 u)",
        "def thetaHat1 (f : Trit → Int) : Int := sumTrit (fun u => f u * P0 u)"
    ],
    [
        "M10_CHRONO_ALLOW_HALLUCINATED_DONE",
        "ChronoShieldProofs.lean",
        "if st.unresolvedSyndromes == 0 then",
        "if st.unresolvedSyndromes <= 1 then"
    ],
    [
        "M11_CHRONO_WEAK_LYAPUNOV_POTENTIAL",
        "ChronoShieldProofs.lean",
        "st.unresolvedSyndromes * (bMax + 1) + st.remainingFuel",
        "st.unresolvedSyndromes * bMax + st.remainingFuel"
    ],
    [
        "M12_ECC_PALEY_MATRIX_SIGN_DEFECT",
        "TernaryEccProofs.lean",
        "centerMod3 (m0       + m2 - m3 - m4 + m5),",
        "centerMod3 (m0       + m2 + m3 - m4 + m5),"
    ],
    [
        "M13_ECC_QUARANTINE_LEAKS_NONZERO",
        "TernaryEccProofs.lean",
        "| .quarantine => 0",
        "| .quarantine => 1"
    ],
    [
        "M14_JACOBIAN_DET_SIGN_CORRUPTION",
        "JacobianProofs.lean",
        "def j22 (x : Int) : Int :=\n  -(x ^ 3)",
        "def j22 (x : Int) : Int :=\n  x ^ 3"
    ],
    [
        "M15_JACOBIAN_BRANCH_TAG_COLLISION",
        "JacobianProofs.lean",
        "| -1 => some rootC_scaled",
        "| -1 => some rootB_scaled"
    ],
    [
        "M16_TRITSTREAM_MISALIGNED_ODIRECT_4095",
        "TritstreamProofs.lean",
        "let off := if rem = 0 then 0 else 4096 - rem",
        "let off := if rem = 0 then 0 else 4095 - rem"
    ],
    [
        "M17_TRITSTREAM_NAN_LEAKS_ONE",
        "TritstreamProofs.lean",
        "| .nonFinite   => 0",
        "| .nonFinite   => 1"
    ],
    [
        "M18_VAILPULSE_MERSENNE_GAP_COLLISION",
        "VailpulseProofs.lean",
        "def interFrameZeroGap  : Nat := 2 ^ 3 - 1 -- 7",
        "def interFrameZeroGap  : Nat := 2 ^ 2 - 1 -- 3"
    ],
    [
        "M19_VAILPULSE_ANTIPODAL_SHIFT_4",
        "VailpulseProofs.lean",
        "morseDigit5 ((d + 5) % 10) k",
        "morseDigit5 ((d + 4) % 10) k"
    ],
    [
        "M20_VAILPULSE_UNBOUNDED_GOD_DEPTH_21",
        "VailpulseProofs.lean",
        "else min maxGodDepth (1 + contradictionScore / threshold)",
        "else min (maxGodDepth + 1) (1 + contradictionScore / threshold)"
    ]
]


def main() -> None:
    lean_bin = os.environ.get("LEAN_EXE") or shutil.which("lean")
    if not lean_bin or not Path(lean_bin).exists():
        raise SystemExit("Set LEAN_EXE or add `lean` (v4.37.1) to PATH to execute live kernel mutation checks.")
    killed = 0
    for mid, fname, target, replacement in LEAN_MUTANTS:
        src = (LEAN_DIR / fname).read_text(encoding="utf-8")
        assert target in src, f"{mid}: target anchor missing in {fname}"
        mutated = src.replace(target, replacement, 1)
        with tempfile.TemporaryDirectory() as tmpd:
            mfile = Path(tmpd) / fname
            mfile.write_text(mutated, encoding="utf-8")
            proc = subprocess.run([str(lean_bin), str(mfile)], capture_output=True, text=True)
            assert proc.returncode != 0, f"SURVIVED MUTANT {mid}!"
            killed += 1
            print(f"[KILLED] {mid:40s} ({fname})")
    print(f"[MUTATION-PASS] {killed}/{len(LEAN_MUTANTS)} Lean 4 specification mutants killed (100.00%).")


if __name__ == "__main__":
    main()
