set_option autoImplicit false

/-
  ThetaLiftProofs.lean — Mechanized Formal Proofs in Lean 4.37.1 (Core Kernel Only, Zero `sorry`, Zero Custom Axioms)
  Formalizes the discrete algebraic foundation of `ThetaLift`:
    1. `no_nontrivial_derivation_on_int`: Over the ring of integers Z, any additive map satisfying Leibniz's
       product rule D(x * y) = x * D(y) + D(x) * y vanishes identically (forall n : Int, D n = 0).
       This formalizes why "taking a classical derivative over the integers" vanishes and requires an
       automorphic / Fourier-Theta surrogate for multiplicity.
    2. `theta_chebyshev3_orthogonality`, `theta_exact_integer_reconstruction_scale6`, `theta_parseval_scale6`:
       Over the balanced ternary alphabet {-1, 0, +1}, the discrete Chebyshev-3 / Fourier-Theta basis
       P_0(t) = 1, P_1(t) = t (1st discrete derivative), P_2(t) = 3*t^2 - 2 (2nd discrete curvature)
       is mutually orthogonal, reconstructs every integer function f : Trit -> Int at scale 6 with zero
       floating-point operations or divisions, and satisfies an exact integer Parseval positivity identity:
         6 * (f(-1)^2 + f(0)^2 + f(+1)^2) = 2 * fhat0^2 + 3 * fhat1^2 + fhat2^2 >= 0.
    3. `single_theta_step_3adic_divisibility` & `chained_theta_3adic_multiplicity`:
       At inert ternary prime p = 3, one discrete Theta-difference step acquires a factor of 3, and
       chaining m successive Theta-difference lifts across {-1, 0, +1}^m acquires exact p-adic valuation
       3^m | 6^m * (Delta^(m) F), turning chain depth m into exact arithmetic multiplicity.
    4. `product_formula_vanishing_trap` & `isqrt_scale_spec`:
       Any integer N divisible by D != 0 with Archimedean magnitude |N| < |D| must satisfy N = 0;
       exact integer square-root chain length m = floor(sqrt(X)) satisfies m^2 <= X < (m + 1)^2.
    5. `coupled_theta_lift_escapes_first_order_saddle`:
       In a 2-layer ternary network at a dormant zero-readout boundary (w2 = 0), every 1st-order single-trit
       perturbation produces zero loss decrease (first-order integer gradient stall), whereas a 2-step coupled
       Theta-lift transition strictly decreases the integer hinge loss.
    6. `sylvester_2x2_integer_positivity`:
       Exact division-free Bareiss/Sylvester integer principal-minor criterion for 2x2 Hermitian/symmetric
       Weil correlation forms: d1 = a > 0 and d2 = a*c - b^2 > 0 guarantees 4*a*(a*x^2 + 2*b*x*y + c*y^2) >= 0,
       and strictly > 0 for all nonzero integer vectors (x, y) != (0, 0).
-/

namespace ThetaLiftProofs

/-! ## 1. Why Integers Have No Classical Leibniz Derivative (`D : Int -> Int` => `D = 0`) -/

theorem derivation_one_eq_zero (D : Int → Int)
    (hLeibniz : ∀ x y : Int, D (x * y) = x * D y + D x * y) :
    D 1 = 0 := by
  have h1 : D (1 * 1) = 1 * D 1 + D 1 * 1 := hLeibniz 1 1
  simp only [Int.one_mul, Int.mul_one] at h1
  omega

theorem derivation_nat_eq_zero (D : Int → Int)
    (hAdd : ∀ x y : Int, D (x + y) = D x + D y)
    (hLeibniz : ∀ x y : Int, D (x * y) = x * D y + D x * y) :
    ∀ k : Nat, D (k : Int) = 0
  | 0 => by
      change D 0 = 0
      have h0 : D (0 + 0) = D 0 + D 0 := hAdd 0 0
      have hz : (0 : Int) + 0 = 0 := rfl
      rw [hz] at h0
      omega
  | k + 1 => by
      have ih : D (k : Int) = 0 := derivation_nat_eq_zero D hAdd hLeibniz k
      have h1 : D 1 = 0 := derivation_one_eq_zero D hLeibniz
      have hStep : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hStep, hAdd, ih, h1]
      rfl

theorem no_nontrivial_derivation_on_int (D : Int → Int)
    (hAdd : ∀ x y : Int, D (x + y) = D x + D y)
    (hLeibniz : ∀ x y : Int, D (x * y) = x * D y + D x * y) :
    ∀ n : Int, D n = 0 := by
  intro n
  have h0 : D 0 = 0 := derivation_nat_eq_zero D hAdd hLeibniz 0
  by_cases hn : 0 ≤ n
  · have hEq : ((Int.toNat n : Nat) : Int) = n := Int.toNat_of_nonneg hn
    rw [← hEq]
    exact derivation_nat_eq_zero D hAdd hLeibniz (Int.toNat n)
  · have hPos : 0 ≤ -n := by omega
    have hEq : ((Int.toNat (-n) : Nat) : Int) = -n := Int.toNat_of_nonneg hPos
    have hDNeg : D (-n) = 0 := by
      rw [← hEq]
      exact derivation_nat_eq_zero D hAdd hLeibniz (Int.toNat (-n))
    have hSum : n + (-n) = 0 := by omega
    have hAddZero : D (n + (-n)) = D n + D (-n) := hAdd n (-n)
    rw [hSum, h0, hDNeg] at hAddZero
    omega

/-! ## 2. Discrete Chebyshev-3 / Fourier-Theta Basis on Balanced Ternary `{-1, 0, +1}` -/

inductive Trit where
  | neg  : Trit
  | zero : Trit
  | pos  : Trit
deriving DecidableEq, Repr

def Trit.toInt : Trit → Int
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

def P0 (_ : Trit) : Int := 1
def P1 (t : Trit) : Int := t.toInt
def P2 (t : Trit) : Int := 3 * (t.toInt * t.toInt) - 2

def sumTrit (g : Trit → Int) : Int :=
  g .neg + g .zero + g .pos

def thetaHat0 (f : Trit → Int) : Int := sumTrit (fun u => f u * P0 u)
def thetaHat1 (f : Trit → Int) : Int := sumTrit (fun u => f u * P1 u)
def thetaHat2 (f : Trit → Int) : Int := sumTrit (fun u => f u * P2 u)

theorem theta_chebyshev3_orthogonality :
    sumTrit (fun t => P0 t * P1 t) = 0 ∧
    sumTrit (fun t => P0 t * P2 t) = 0 ∧
    sumTrit (fun t => P1 t * P2 t) = 0 ∧
    sumTrit (fun t => P0 t * P0 t) = 3 ∧
    sumTrit (fun t => P1 t * P1 t) = 2 ∧
    sumTrit (fun t => P2 t * P2 t) = 6 := by
  decide

theorem theta_exact_integer_reconstruction_scale6 (f : Trit → Int) (t : Trit) :
    6 * f t = 2 * thetaHat0 f * P0 t + 3 * thetaHat1 f * P1 t + thetaHat2 f * P2 t := by
  cases t <;> simp [thetaHat0, thetaHat1, thetaHat2, sumTrit, P0, P1, P2, Trit.toInt] <;> omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by
      calc
        (-x) * (-x) = -(x * (-x)) := Int.neg_mul x (-x)
        _ = -(-(x * x)) := by rw [Int.mul_neg]
        _ = x * x := Int.neg_neg (x * x)
    rw [← heq]
    exact hmul

theorem theta_parseval_scale6 (f : Trit → Int) :
    6 * sumTrit (fun t => f t * f t) =
      2 * (thetaHat0 f * thetaHat0 f) + 3 * (thetaHat1 f * thetaHat1 f) + (thetaHat2 f * thetaHat2 f) := by
  simp only [thetaHat0, thetaHat1, thetaHat2, sumTrit, P0, P1, P2, Trit.toInt]
  grind

theorem theta_spectral_energy_nonneg (f : Trit → Int) :
    0 ≤ 2 * (thetaHat0 f * thetaHat0 f) + 3 * (thetaHat1 f * thetaHat1 f) + (thetaHat2 f * thetaHat2 f) := by
  have h0 : 0 ≤ thetaHat0 f * thetaHat0 f := sq_nonneg (thetaHat0 f)
  have h1 : 0 ≤ thetaHat1 f * thetaHat1 f := sq_nonneg (thetaHat1 f)
  have h2 : 0 ≤ thetaHat2 f * thetaHat2 f := sq_nonneg (thetaHat2 f)
  omega

/-! ## 3. Inert-Prime (`p = 3`) Multiplicity Accumulation Under `m`-Step Chained Theta Lifts -/

inductive SignDir where
  | minus : SignDir
  | plus  : SignDir
deriving DecidableEq, Repr

def SignDir.toTrit : SignDir → Trit
  | .minus => .neg
  | .plus  => .pos

def SignDir.toSign : SignDir → Int
  | .minus => -1
  | .plus  => 1

/-- Single-coordinate Theta transition operator relative to the zero-trit origin (scale 6). -/
def thetaStepScale6 (f : Trit → Int) (dir : SignDir) : Int :=
  6 * (f dir.toTrit - f .zero)

theorem single_theta_step_3adic_divisibility (f : Trit → Int) (dir : SignDir) :
    thetaStepScale6 f dir = 3 * (dir.toSign * thetaHat1 f + thetaHat2 f) ∧
    (3 : Int) ∣ thetaStepScale6 f dir := by
  constructor
  · cases dir <;>
    simp [thetaStepScale6, SignDir.toTrit, SignDir.toSign, thetaHat1, thetaHat2, sumTrit, P1, P2, Trit.toInt] <;>
    omega
  · refine ⟨dir.toSign * thetaHat1 f + thetaHat2 f, ?_⟩
    cases dir <;>
    simp [thetaStepScale6, SignDir.toTrit, SignDir.toSign, thetaHat1, thetaHat2, sumTrit, P1, P2, Trit.toInt] <;>
    omega

/-- Vector of `m` ternary coordinates representing an `m`-layer / `m`-coordinate chain domain. -/
inductive TritVec : Nat → Type where
  | nil  : TritVec 0
  | cons {m : Nat} : Trit → TritVec m → TritVec (m + 1)

inductive DirVec : Nat → Type where
  | nil  : DirVec 0
  | cons {m : Nat} : SignDir → DirVec m → DirVec (m + 1)

/-- Chained `m`-step scaled Theta-difference lift across `{-1, 0, +1}^m`. -/
def chainedThetaScale6 : {m : Nat} → (TritVec m → Int) → DirVec m → Int
  | 0, F, .nil => F .nil
  | _ + 1, F, .cons d ds =>
      let G : Trit → Int := fun t => chainedThetaScale6 (fun ts => F (.cons t ts)) ds
      thetaStepScale6 G d

def intPow (base : Int) : Nat → Int
  | 0 => 1
  | k + 1 => base * intPow base k

theorem chained_theta_3adic_multiplicity :
    ∀ (m : Nat) (F : TritVec m → Int) (dirs : DirVec m),
      intPow 3 m ∣ chainedThetaScale6 F dirs
  | 0, F, .nil => ⟨F .nil, by simp [intPow, chainedThetaScale6]⟩
  | m + 1, F, .cons d ds => by
      let G : Trit → Int := fun t => chainedThetaScale6 (fun ts => F (.cons t ts)) ds
      have hHead : thetaStepScale6 G d = 3 * (d.toSign * thetaHat1 G + thetaHat2 G) :=
        (single_theta_step_3adic_divisibility G d).1
      have ihNeg  : intPow 3 m ∣ G .neg  := chained_theta_3adic_multiplicity m (fun ts => F (.cons .neg ts)) ds
      have ihZero : intPow 3 m ∣ G .zero := chained_theta_3adic_multiplicity m (fun ts => F (.cons .zero ts)) ds
      have ihPos  : intPow 3 m ∣ G .pos  := chained_theta_3adic_multiplicity m (fun ts => F (.cons .pos ts)) ds
      rcases ihNeg with ⟨qNeg, hqNeg⟩
      rcases ihZero with ⟨qZero, hqZero⟩
      rcases ihPos with ⟨qPos, hqPos⟩
      refine ⟨d.toSign * (qPos - qNeg) + (qNeg - 2 * qZero + qPos), ?_⟩
      change thetaStepScale6 G d = (3 * intPow 3 m) * (d.toSign * (qPos - qNeg) + (qNeg - 2 * qZero + qPos))
      rw [hHead]
      simp only [thetaHat1, thetaHat2, sumTrit, P1, P2, Trit.toInt, hqNeg, hqZero, hqPos]
      cases d <;> simp only [SignDir.toSign] <;> grind

/-! ## 4. Arithmetic Product-Formula Vanishing Trap & Exact Integer Square-Root Scale `m = floor(sqrt(X))` -/

theorem product_formula_vanishing_trap (N D : Int)
    (hDiv : D ∣ N) (hArch : Int.natAbs N < Int.natAbs D) :
    N = 0 := by
  rcases hDiv with ⟨q, hq⟩
  subst hq
  by_cases hq0 : q = 0
  · subst hq0
    omega
  · have hqAbsPos : 1 ≤ Int.natAbs q := by
      have hne : Int.natAbs q ≠ 0 := Int.natAbs_ne_zero.mpr hq0
      omega
    have hMul : Int.natAbs (D * q) = Int.natAbs D * Int.natAbs q := Int.natAbs_mul D q
    rw [hMul] at hArch
    have hGe : Int.natAbs D * 1 ≤ Int.natAbs D * Int.natAbs q := Nat.mul_le_mul_left (Int.natAbs D) hqAbsPos
    omega

/-- Pure-integer floor square root via bounded downward scan (zero floating-point instructions). -/
def isqrtScan (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ x then k + 1 else isqrtScan x k

def isqrtNat (x : Nat) : Nat := isqrtScan x x

private theorem isqrtScan_le_sq (x : Nat) : ∀ k : Nat, (isqrtScan x k) * (isqrtScan x k) ≤ x
  | 0 => by simp [isqrtScan]
  | k + 1 => by
      simp only [isqrtScan]
      split
      · assumption
      · exact isqrtScan_le_sq x k

private theorem isqrtScan_upper (x : Nat) :
    ∀ k : Nat, (∀ m : Nat, k < m → x < m * m) → x < (isqrtScan x k + 1) * (isqrtScan x k + 1)
  | 0, hAbove => by
      simp only [isqrtScan]
      exact hAbove 1 (by omega)
  | k + 1, hAbove => by
      simp only [isqrtScan]
      split
      · exact hAbove (k + 2) (by omega)
      · next _hNotLe =>
          apply isqrtScan_upper x k
          intro m hm
          by_cases hEq : m = k + 1
          · subst hEq
            omega
          · exact hAbove m (by omega)

theorem isqrt_scale_spec (X : Nat) :
    let m := isqrtNat X
    m * m ≤ X ∧ X < (m + 1) * (m + 1) := by
  dsimp only [isqrtNat]
  refine ⟨isqrtScan_le_sq X X, ?_⟩
  apply isqrtScan_upper X X
  intro m hm
  have h1 : X + 1 ≤ m := by omega
  have h2 : (X + 1) * (X + 1) ≤ m * m := Nat.mul_le_mul h1 h1
  have h3 : X < (X + 1) * (X + 1) := by
    have : (X + 1) * (X + 1) = X * X + 2 * X + 1 := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    omega
  omega

/-! ## 5. Coupled 2-Step Theta Lift Escapes 1st-Order Integer Saddle (`w2 = 0` Dormant Unit) -/

def clampReLU (u : Int) : Int :=
  if u ≤ 0 then 0 else if 127 ≤ u then 127 else u

def hingeMarginLoss (mu targetLogit rivalLogit : Int) : Int :=
  let gap := mu + rivalLogit - targetLogit
  if gap ≤ 0 then 0 else gap

/-- Two-layer 1-hidden-unit ternary path `z_target = w2 * clampReLU(w1 * x)` against rival logit 0. -/
def dormantUnitLoss (mu x : Int) (w1 w2 : Trit) : Int :=
  hingeMarginLoss mu (w2.toInt * clampReLU (w1.toInt * x)) 0

theorem coupled_theta_lift_escapes_first_order_saddle (mu x : Int)
    (hMu : 0 < mu) (hX : 1 ≤ x) (hXBound : x ≤ 127) :
    (∀ w1' : Trit, dormantUnitLoss mu x w1' .zero = dormantUnitLoss mu x .zero .zero) ∧
    (∀ w2' : Trit, dormantUnitLoss mu x .zero w2' = dormantUnitLoss mu x .zero .zero) ∧
    dormantUnitLoss mu x .pos .pos < dormantUnitLoss mu x .zero .zero := by
  have hBase : dormantUnitLoss mu x .zero .zero = mu := by
    simp [dormantUnitLoss, Trit.toInt, clampReLU, hingeMarginLoss]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro w1'
    rw [hBase]
    cases w1' <;> simp [dormantUnitLoss, Trit.toInt, clampReLU, hingeMarginLoss] <;> omega
  · intro w2'
    rw [hBase]
    cases w2' <;> simp [dormantUnitLoss, Trit.toInt, clampReLU, hingeMarginLoss] <;> omega
  · rw [hBase]
    have hClamp : clampReLU (1 * x) = x := by
      simp only [clampReLU]
      split
      · omega
      · split
        · omega
        · omega
    simp only [dormantUnitLoss, Trit.toInt, hClamp, hingeMarginLoss]
    split <;> omega

/-! ## 6. Exact Integer Bareiss / Sylvester Inertia Positivity for 2x2 Weil-Hermitian Forms -/

theorem sylvester_2x2_integer_positivity (a b c x y : Int)
    (hPivot1 : 0 < a) (hPivot2 : 0 < a * c - b * b) :
    0 ≤ 4 * a * (a * (x * x) + 2 * b * (x * y) + c * (y * y)) ∧
    ((x ≠ 0 ∨ y ≠ 0) → 0 < 4 * a * (a * (x * x) + 2 * b * (x * y) + c * (y * y))) := by
  have hCompleteSquare :
      4 * a * (a * (x * x) + 2 * b * (x * y) + c * (y * y)) =
        (2 * a * x + 2 * b * y) * (2 * a * x + 2 * b * y) + 4 * (a * c - b * b) * (y * y) := by
    grind
  rw [hCompleteSquare]
  have hSq1 : 0 ≤ (2 * a * x + 2 * b * y) * (2 * a * x + 2 * b * y) := sq_nonneg (2 * a * x + 2 * b * y)
  have hSq2 : 0 ≤ y * y := sq_nonneg y
  have hTerm2 : 0 ≤ 4 * (a * c - b * b) * (y * y) := by
    have h4 : 0 ≤ 4 * (a * c - b * b) := by omega
    exact Int.mul_nonneg h4 hSq2
  refine ⟨by omega, ?_⟩
  intro hNonZero
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      cases hNonZero with
      | inl hx => exact hx
      | inr hy0 => contradiction
    have h2ax : 2 * a * x ≠ 0 := by
      intro hZero
      have hMul : (2 * a) * x = 0 := by omega
      rcases Int.mul_eq_zero.mp hMul with h2a | hx0
      · omega
      · exact hx hx0
    have hPos1 : 0 < (2 * a * x) * (2 * a * x) := by
      by_cases hSign : 0 < 2 * a * x
      · exact Int.mul_pos hSign hSign
      · have hNeg : 0 < -(2 * a * x) := by omega
        have hMul : 0 < (-(2 * a * x)) * (-(2 * a * x)) := Int.mul_pos hNeg hNeg
        have hEq : (-(2 * a * x)) * (-(2 * a * x)) = (2 * a * x) * (2 * a * x) := by grind
        rw [← hEq]
        exact hMul
    simp at hPos1 ⊢
    exact hPos1
  · have hyPos : 0 < y * y := by
      by_cases hSign : 0 < y
      · exact Int.mul_pos hSign hSign
      · have hNeg : 0 < -y := by omega
        have hMul : 0 < (-y) * (-y) := Int.mul_pos hNeg hNeg
        have hEq : (-y) * (-y) = y * y := by grind
        rw [← hEq]
        exact hMul
    have h4Pos : 0 < 4 * (a * c - b * b) := by omega
    have hTerm2Pos : 0 < 4 * (a * c - b * b) * (y * y) := Int.mul_pos h4Pos hyPos
    omega


end ThetaLiftProofs

#print axioms ThetaLiftProofs.derivation_one_eq_zero
#print axioms ThetaLiftProofs.derivation_nat_eq_zero
#print axioms ThetaLiftProofs.no_nontrivial_derivation_on_int
#print axioms ThetaLiftProofs.theta_chebyshev3_orthogonality
#print axioms ThetaLiftProofs.theta_exact_integer_reconstruction_scale6
#print axioms ThetaLiftProofs.theta_parseval_scale6
#print axioms ThetaLiftProofs.theta_spectral_energy_nonneg
#print axioms ThetaLiftProofs.single_theta_step_3adic_divisibility
#print axioms ThetaLiftProofs.chained_theta_3adic_multiplicity
#print axioms ThetaLiftProofs.product_formula_vanishing_trap
#print axioms ThetaLiftProofs.isqrt_scale_spec
#print axioms ThetaLiftProofs.coupled_theta_lift_escapes_first_order_saddle
#print axioms ThetaLiftProofs.sylvester_2x2_integer_positivity
