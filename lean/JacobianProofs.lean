set_option autoImplicit false

/-
  JacobianProofs.lean — Mechanized Formal Proofs in Lean 4.37.1 (Zero `sorry`, Zero Custom Axioms)
  Covers:
    1. Formal multivariate polynomial syntax tree `Poly3` over `Z[x, y, z]` equipped with mechanical formal
       partial differentiation operators `pderivX`, `pderivY`, `pderivZ` and symbolic 3x3 Jacobian determinant
       `det3x3Poly`, mechanically differentiating all 9 partial derivatives of L. Alpoge's July 2026 3D
       Jacobian Conjecture counterexample `F = (F1, F2, F3)` and proving `det(J_F(x, y, z)) = -2` identically
       for all `x, y, z : Int` (zero hand-typed derivative trust gap!).
    2. Exact rational 3-to-1 fiber collapse (`F(0, 0, -1/4) = F(1, -3/2, 13/2) = F(-1, 3/2, 13/2) = (-1/4, 0, 0)`)
       under denominator-free scale `256`, plus ternary branch-tag disambiguation (`{-1, 0, +1}`).
-/

namespace JacobianProofs

/-! ## 1. Formal Multivariate Polynomial Ring `Poly3` & Mechanical Partial Differentiation -/

inductive Poly3 where
  | const : Int → Poly3
  | varX  : Poly3
  | varY  : Poly3
  | varZ  : Poly3
  | neg   : Poly3 → Poly3
  | add   : Poly3 → Poly3 → Poly3
  | sub   : Poly3 → Poly3 → Poly3
  | mul   : Poly3 → Poly3 → Poly3
deriving DecidableEq, Repr

def Poly3.eval (p : Poly3) (x y z : Int) : Int :=
  match p with
  | .const c => c
  | .varX    => x
  | .varY    => y
  | .varZ    => z
  | .neg a   => -(a.eval x y z)
  | .add a b => a.eval x y z + b.eval x y z
  | .sub a b => a.eval x y z - b.eval x y z
  | .mul a b => a.eval x y z * b.eval x y z

def polyPow (p : Poly3) : Nat → Poly3
  | 0     => .const 1
  | k + 1 => .mul p (polyPow p k)

/-- Formal algebraic partial derivative `d/dx` on `Poly3` via sum and Leibniz product rule. -/
def pderivX : Poly3 → Poly3
  | .const _ => .const 0
  | .varX    => .const 1
  | .varY    => .const 0
  | .varZ    => .const 0
  | .neg a   => .neg (pderivX a)
  | .add a b => .add (pderivX a) (pderivX b)
  | .sub a b => .sub (pderivX a) (pderivX b)
  | .mul a b => .add (.mul (pderivX a) b) (.mul a (pderivX b))

/-- Formal algebraic partial derivative `d/dy` on `Poly3` via sum and Leibniz product rule. -/
def pderivY : Poly3 → Poly3
  | .const _ => .const 0
  | .varX    => .const 0
  | .varY    => .const 1
  | .varZ    => .const 0
  | .neg a   => .neg (pderivY a)
  | .add a b => .add (pderivY a) (pderivY b)
  | .sub a b => .sub (pderivY a) (pderivY b)
  | .mul a b => .add (.mul (pderivY a) b) (.mul a (pderivY b))

/-- Formal algebraic partial derivative `d/dz` on `Poly3` via sum and Leibniz product rule. -/
def pderivZ : Poly3 → Poly3
  | .const _ => .const 0
  | .varX    => .const 0
  | .varY    => .const 0
  | .varZ    => .const 1
  | .neg a   => .neg (pderivZ a)
  | .add a b => .add (pderivZ a) (pderivZ b)
  | .sub a b => .sub (pderivZ a) (pderivZ b)
  | .mul a b => .add (.mul (pderivZ a) b) (.mul a (pderivZ b))

/-- Symbolic 3x3 Jacobian determinant computed directly from formal partial derivatives of `(P1, P2, P3)`. -/
def det3x3Poly (P1 P2 P3 : Poly3) : Poly3 :=
  let d00 := pderivX P1; let d01 := pderivY P1; let d02 := pderivZ P1
  let d10 := pderivX P2; let d11 := pderivY P2; let d12 := pderivZ P2
  let d20 := pderivX P3; let d21 := pderivY P3; let d22 := pderivZ P3
  .add
    (.sub
      (.mul d00 (.sub (.mul d11 d22) (.mul d12 d21)))
      (.mul d01 (.sub (.mul d10 d22) (.mul d12 d20))))
    (.mul d02 (.sub (.mul d10 d21) (.mul d11 d20)))

/-! ## 2. Alpoge's 2026 3D Polynomial Map `F = (F1, F2, F3)` as Formal `Poly3` ASTs -/

def uPoly : Poly3 := .add (.const 1) (.mul .varX .varY)
def wPoly : Poly3 := .add (.const 4) (.mul (.const 3) (.mul .varX .varY))

def F1_poly : Poly3 :=
  .add (.mul (polyPow uPoly 3) .varZ)
       (.mul (.mul (polyPow .varY 2) uPoly) wPoly)

def F2_poly : Poly3 :=
  .add (.add .varY (.mul (.mul (.const 3) .varX) (.mul (polyPow uPoly 2) .varZ)))
       (.mul (.mul (.const 3) .varX) (.mul (polyPow .varY 2) wPoly))

def F3_poly : Poly3 :=
  .sub (.sub (.mul (.const 2) .varX)
             (.mul (.const 3) (.mul (polyPow .varX 2) .varY)))
       (.mul (polyPow .varX 3) .varZ)

def f1 (x y z : Int) : Int :=
  let u := 1 + x * y
  (u ^ 3) * z + (y ^ 2) * u * (4 + 3 * x * y)

def f2 (x y z : Int) : Int :=
  let u := 1 + x * y
  y + 3 * x * (u ^ 2) * z + 3 * x * (y ^ 2) * (4 + 3 * x * y)

def f3 (x y z : Int) : Int :=
  2 * x - 3 * (x ^ 2) * y - (x ^ 3) * z

theorem poly3_ast_matches_f1_f2_f3 (x y z : Int) :
    F1_poly.eval x y z = f1 x y z ∧
    F2_poly.eval x y z = f2 x y z ∧
    F3_poly.eval x y z = f3 x y z := by
  simp only [F1_poly, F2_poly, F3_poly, uPoly, wPoly, polyPow, Poly3.eval, f1, f2, f3]
  grind

def j00 (x y z : Int) : Int :=
  3 * (x ^ 2) * (y ^ 3) * z + 6 * x * (y ^ 4) + 6 * x * (y ^ 2) * z + 7 * (y ^ 3) + 3 * y * z
def j01 (x y z : Int) : Int :=
  3 * (x ^ 3) * (y ^ 2) * z + 12 * (x ^ 2) * (y ^ 3) + 6 * (x ^ 2) * y * z + 21 * x * (y ^ 2) + 3 * x * z + 8 * y
def j02 (x y : Int) : Int :=
  (x ^ 3) * (y ^ 3) + 3 * (x ^ 2) * (y ^ 2) + 3 * x * y + 1

def j10 (x y z : Int) : Int :=
  9 * (x ^ 2) * (y ^ 2) * z + 18 * x * (y ^ 3) + 12 * x * y * z + 12 * (y ^ 2) + 3 * z
def j11 (x y z : Int) : Int :=
  6 * (x ^ 3) * y * z + 27 * (x ^ 2) * (y ^ 2) + 6 * (x ^ 2) * z + 24 * x * y + 1
def j12 (x y : Int) : Int :=
  3 * (x ^ 3) * (y ^ 2) + 6 * (x ^ 2) * y + 3 * x

def j20 (x y z : Int) : Int :=
  -3 * (x ^ 2) * z - 6 * x * y + 2
def j21 (x : Int) : Int :=
  -3 * (x ^ 2)
def j22 (x : Int) : Int :=
  -(x ^ 3)

/-- All 9 entries of the 3x3 Jacobian matrix match the formal algebraic partial derivatives `pderivX/Y/Z` of `F1, F2, F3`! -/
theorem all_nine_partials_mechanically_derived (x y z : Int) :
    (pderivX F1_poly).eval x y z = j00 x y z ∧
    (pderivY F1_poly).eval x y z = j01 x y z ∧
    (pderivZ F1_poly).eval x y z = j02 x y ∧
    (pderivX F2_poly).eval x y z = j10 x y z ∧
    (pderivY F2_poly).eval x y z = j11 x y z ∧
    (pderivZ F2_poly).eval x y z = j12 x y ∧
    (pderivX F3_poly).eval x y z = j20 x y z ∧
    (pderivY F3_poly).eval x y z = j21 x ∧
    (pderivZ F3_poly).eval x y z = j22 x := by
  simp only [F1_poly, F2_poly, F3_poly, uPoly, wPoly, polyPow, pderivX, pderivY, pderivZ, Poly3.eval,
             j00, j01, j02, j10, j11, j12, j20, j21, j22]
  grind

/-- Main Mechanized Theorem: The formal symbolic Jacobian determinant `det3x3Poly F1_poly F2_poly F3_poly`
    differentiated directly from `(F1_poly, F2_poly, F3_poly)` evaluates identically to `-2` for all `x, y, z : Int`! -/
theorem jacobian_det_identically_neg_two (x y z : Int) :
    (det3x3Poly F1_poly F2_poly F3_poly).eval x y z = -2 := by
  have hP := all_nine_partials_mechanically_derived x y z
  simp only [det3x3Poly, Poly3.eval]
  rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2]
  unfold j00 j01 j02 j10 j11 j12 j20 j21 j22
  grind

/-! ## 3. Exact Rational 3-to-1 Fiber Collapse (`Scale 256`) & Ternary Branch Disambiguation -/

def F256 (X Y Z : Int) : Int × Int × Int :=
  let u4 := 4 + X * Y
  let w4 := 16 + 3 * X * Y
  let p256 := (u4 ^ 3) * Z + 4 * (Y ^ 2) * u4 * w4
  let q256 := 128 * Y + 6 * X * (u4 ^ 2) * Z + 24 * X * (Y ^ 2) * w4
  let r256 := 256 * X - 96 * (X ^ 2) * Y - 8 * (X ^ 3) * Z
  (p256, q256, r256)

theorem F256_agrees_with_256_mul_F (x y z : Int) :
    F256 (2 * x) (2 * y) (4 * z) = (256 * f1 x y z, 256 * f2 x y z, 256 * f3 x y z) := by
  unfold F256 f1 f2 f3
  dsimp only
  grind

def rootA_scaled : Int × Int × Int := (0, 0, -1)
def rootB_scaled : Int × Int × Int := (2, -3, 26)
def rootC_scaled : Int × Int × Int := (-2, 3, 26)

theorem three_distinct_ternary_roots_collapse_to_same_image :
    rootA_scaled ≠ rootB_scaled ∧
    rootB_scaled ≠ rootC_scaled ∧
    rootA_scaled ≠ rootC_scaled ∧
    F256 0 0 (-1) = (-64, 0, 0) ∧
    F256 2 (-3) 26 = (-64, 0, 0) ∧
    F256 (-2) 3 26 = (-64, 0, 0) := by
  decide

def recoverCollisionBranch : Int → Option (Int × Int × Int)
  | 0  => some rootA_scaled
  | 1  => some rootB_scaled
  | -1 => some rootC_scaled
  | _  => none

theorem tagged_ternary_branch_disambiguates_preimage :
    recoverCollisionBranch 0 = some rootA_scaled ∧
    recoverCollisionBranch 1 = some rootB_scaled ∧
    recoverCollisionBranch (-1) = some rootC_scaled := by
  decide

end JacobianProofs

#print axioms JacobianProofs.poly3_ast_matches_f1_f2_f3
#print axioms JacobianProofs.all_nine_partials_mechanically_derived
#print axioms JacobianProofs.jacobian_det_identically_neg_two
#print axioms JacobianProofs.F256_agrees_with_256_mul_F
#print axioms JacobianProofs.three_distinct_ternary_roots_collapse_to_same_image
#print axioms JacobianProofs.tagged_ternary_branch_disambiguates_preimage
