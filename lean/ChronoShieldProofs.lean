set_option autoImplicit false

/-
  ChronoShieldProofs.lean — Mechanized Formal Proofs in Lean 4.37.1 (Core Kernel Only, Zero `sorry`, Zero Custom Axioms)
  Covers the three unified pillars of CHRONOSTOP:
    1. Binary Cyclic Polynomial Ring `F_2[X]/(X^n - 1)`, Majority/Repetition ECC, and Extended Hamming SECDED:
       - Full commutative-ring formalization of `PolyF2 n` (`polyXor`, `circulantMulF2` commutativity,
         associativity, bilinearity, Hamming weight triangle inequality, and exact HQC polynomial cancellation
         `(v + u * y) = m + (x * r2 + r1 * y + e)` for all `n > 0`).
       - `ecc_repetition_majority_zero_bit_error` and `hqc_toy_block47_noise_budget`.
       - `secded_single_vs_double_distance`: In any distance-`>= 3` linear syndrome code extended by an overall
         even-parity bit (such as `(72,64)` SECDED), every 1-bit fault produces `(syndrome != 0, parity = true)`
         whereas every 2-bit fault (`i != j`) produces `(syndrome != 0, parity = false)`, strictly separating
         correctable 1-bit errors from uncorrectable 2-bit faults.
       - `lease_64b_exact_layout` and `triple_math_survival_combiner` (explicitly scoped combiner logic).
    2. Concrete Quorum-Log Post-Quantum Re-Timestamping (`ChronoStamp`):
       - `chrono_reanchor_preserves_priority` and non-circular `chrono_blocks_post_sunset_backdating` over an
         explicit `WitnessNotaryLog` with zero implicit/unbound variables.
    3. Concrete State-Transition Multi-Agent Optimal Stopping Referee (`ChronoStop`):
       - `decideStop` returns `.BudgetOrPingPongCut` (never `.ConvergedDone`) when `remainingFuel == 0` and
         quality `< qMin`, and `stepAgentLoop` couples `decideStop` directly to fuel consumption, pivot resets,
         regressing-edit rollback, and strict decrease of `lyapunovPotential`.
-/

namespace ChronoShieldProofs

/-! ## 1. Binary Cyclic Polynomial Ring `F_2[X]/(X^n - 1)` & HQC Polynomial Cancellation -/

abbrev PolyF2 (n : Nat) := Fin n → Bool

def polyZeroF2 (n : Nat) : PolyF2 n := fun _ => false

def polyXor {n : Nat} (a b : PolyF2 n) : PolyF2 n :=
  fun i => (a i != b i)

theorem bool_bne_assoc (a b c : Bool) : ((a != b) != c) = (a != (b != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_bne_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

theorem bool_bne_self (a : Bool) : (a != a) = false := by
  cases a <;> rfl

theorem bool_bne_false (a : Bool) : (a != false) = a := by
  cases a <;> rfl

theorem bool_false_bne (a : Bool) : (false != a) = a := by
  cases a <;> rfl

theorem bool_and_bne_distrib_left (a b c : Bool) : (a && (b != c)) = ((a && b) != (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_and_bne_distrib_right (a b c : Bool) : ((a != b) && c) = ((a && c) != (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem polyXor_comm {n : Nat} (a b : PolyF2 n) : polyXor a b = polyXor b a := by
  funext i
  exact bool_bne_comm (a i) (b i)

theorem polyXor_assoc {n : Nat} (a b c : PolyF2 n) :
    polyXor (polyXor a b) c = polyXor a (polyXor b c) := by
  funext i
  exact bool_bne_assoc (a i) (b i) (c i)

theorem polyXor_cancel_right {n : Nat} (a b : PolyF2 n) :
    polyXor (polyXor a b) b = a := by
  funext i
  unfold polyXor
  cases a i <;> cases b i <;> rfl

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | m + 1, f => (f ⟨0, Nat.zero_lt_succ m⟩) != xorFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem xorFin_const_false : ∀ (n : Nat), xorFin n (fun _ => false) = false
  | 0 => rfl
  | m + 1 => by
      unfold xorFin
      rw [xorFin_const_false m]
      rfl

theorem xorFin_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    xorFin n (fun i => f i != g i) = (xorFin n f != xorFin n g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
      unfold xorFin
      dsimp only
      rw [xorFin_xor m]
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;>
      cases g ⟨0, Nat.zero_lt_succ m⟩ <;>
      cases xorFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;>
      cases xorFin m (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;>
      rfl

theorem xorFin_and_right : ∀ (n : Nat) (f : Fin n → Bool) (z : Bool),
    (xorFin n f && z) = xorFin n (fun i => f i && z)
  | 0, _, z => by cases z <;> rfl
  | m + 1, f, z => by
      unfold xorFin
      rw [bool_and_bne_distrib_right, xorFin_and_right m]

theorem xorFin_and_left : ∀ (n : Nat) (z : Bool) (f : Fin n → Bool),
    (z && xorFin n f) = xorFin n (fun i => z && f i)
  | 0, z, _ => by cases z <;> rfl
  | m + 1, z, f => by
      unfold xorFin
      rw [bool_and_bne_distrib_left, xorFin_and_left m]

theorem xorFin_swap : ∀ (n m : Nat) (F : Fin n → Fin m → Bool),
    xorFin n (fun i => xorFin m (fun j => F i j)) =
    xorFin m (fun j => xorFin n (fun i => F i j))
  | 0, m, F => by
      have hR : (fun j : Fin m => xorFin 0 (fun i => F i j)) = (fun _ => false) := rfl
      rw [hR, xorFin_const_false m]
      rfl
  | k + 1, m, F => by
      have hL : xorFin (k + 1) (fun i => xorFin m (fun j => F i j)) =
                (xorFin m (fun j => F ⟨0, Nat.zero_lt_succ k⟩ j) !=
                 xorFin k (fun i => xorFin m (fun j => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j))) := rfl
      have hR : (fun j : Fin m => xorFin (k + 1) (fun i => F i j)) =
                (fun j : Fin m => F ⟨0, Nat.zero_lt_succ k⟩ j !=
                 xorFin k (fun i => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)) := rfl
      rw [hL, hR, xorFin_swap k m (fun i j => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j), xorFin_xor m]

theorem xorFin_delta : ∀ (n : Nat) (target : Fin n) (val : Bool),
    xorFin n (fun t => if t.val == target.val then val else false) = val
  | 0, target, _ => Fin.elim0 target
  | m + 1, ⟨0, _⟩, val => by
      unfold xorFin
      have hTail : (fun i : Fin m => if (i.val + 1 == 0) then val else false) = (fun _ => false) := by
        funext i
        have hNe : (i.val + 1 == 0) = false := by
          cases h : (i.val + 1 == 0)
          · rfl
          · simp at h
        rw [hNe]
        rfl
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hTail, xorFin_const_false m, bool_bne_false]
  | m + 1, ⟨k + 1, hk⟩, val => by
      unfold xorFin
      dsimp only
      have hHead : ((0 : Nat) == k + 1) = false := by
        cases h : ((0 : Nat) == k + 1)
        · rfl
        · simp at h
      have hTail :
          (fun i : Fin m => if (i.val + 1 == k + 1) then val else false) =
          (fun i : Fin m => if (i.val == k) then val else false) := by
        funext i
        have hEq : (i.val + 1 == k + 1) = (i.val == k) := by
          by_cases h : i.val = k
          · subst h; simp
          · have h1 : (i.val + 1 == k + 1) = false := by
              cases hb : (i.val + 1 == k + 1)
              · rfl
              · simp at hb; omega
            have h2 : (i.val == k) = false := by
              cases hb : (i.val == k)
              · rfl
              · simp at hb; omega
            rw [h1, h2]
        rw [hEq]
      rw [hHead]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hTail, xorFin_delta m ⟨k, Nat.lt_of_succ_lt_succ hk⟩ val, bool_false_bne]

/-- Cyclic polynomial multiplication in `F_2[X]/(X^n - 1)`. -/
def circulantMulF2 {n : Nat} (a b : PolyF2 n) : PolyF2 n :=
  fun l =>
    xorFin n (fun i =>
      xorFin n (fun j =>
        if (i.val + j.val) % n == l.val then (a i && b j) else false))

theorem circulantMulF2_comm {n : Nat} (a b : PolyF2 n) :
    circulantMulF2 a b = circulantMulF2 b a := by
  funext l
  unfold circulantMulF2
  rw [xorFin_swap n n]
  congr 1; funext j; congr 1; funext i
  rw [Nat.add_comm j.val i.val, Bool.and_comm (b j) (a i)]

theorem circulantMulF2_xor_right {n : Nat} (a b c : PolyF2 n) :
    circulantMulF2 a (polyXor b c) = polyXor (circulantMulF2 a b) (circulantMulF2 a c) := by
  funext l
  unfold circulantMulF2 polyXor
  have hInner : ∀ i : Fin n,
      xorFin n (fun j => if (i.val + j.val) % n == l.val then (a i && (b j != c j)) else false) =
      (xorFin n (fun j => if (i.val + j.val) % n == l.val then (a i && b j) else false) !=
       xorFin n (fun j => if (i.val + j.val) % n == l.val then (a i && c j) else false)) := by
    intro i
    rw [← xorFin_xor n]
    congr 1; funext j
    rw [bool_and_bne_distrib_left]
    by_cases hCond : ((i.val + j.val) % n == l.val) = true
    · simp [hCond]
    · simp [hCond]
  have hMap : (fun i : Fin n =>
      xorFin n (fun j => if (i.val + j.val) % n == l.val then (a i && (b j != c j)) else false)) =
      (fun i : Fin n =>
        xorFin n (fun j => if (i.val + j.val) % n == l.val then (a i && b j) else false) !=
        xorFin n (fun j => if (i.val + j.val) % n == l.val then (a i && c j) else false)) :=
    funext hInner
  rw [hMap, xorFin_xor n]

theorem circulantMulF2_xor_left {n : Nat} (a b c : PolyF2 n) :
    circulantMulF2 (polyXor a b) c = polyXor (circulantMulF2 a c) (circulantMulF2 b c) := by
  rw [circulantMulF2_comm (polyXor a b) c, circulantMulF2_xor_right c a b,
      circulantMulF2_comm c a, circulantMulF2_comm c b]

theorem circulantMulF2_assoc {n : Nat} (hn : 0 < n) (a b c : PolyF2 n) :
    circulantMulF2 (circulantMulF2 a b) c = circulantMulF2 a (circulantMulF2 b c) := by
  funext l
  unfold circulantMulF2
  have hLHS :
      xorFin n (fun t =>
        xorFin n (fun k =>
          if (t.val + k.val) % n == l.val then
            (xorFin n (fun i => xorFin n (fun j => if (i.val + j.val) % n == t.val then (a i && b j) else false)) && c k)
          else false)) =
      xorFin n (fun i => xorFin n (fun j => xorFin n (fun k =>
        if (i.val + j.val + k.val) % n == l.val then ((a i && b j) && c k) else false))) := by
    have h1 : ∀ (t k : Fin n),
        (if (t.val + k.val) % n == l.val then
          (xorFin n (fun i => xorFin n (fun j => if (i.val + j.val) % n == t.val then (a i && b j) else false)) && c k)
         else false) =
        xorFin n (fun i => xorFin n (fun j =>
          if (t.val + k.val) % n == l.val then
            (if (i.val + j.val) % n == t.val then ((a i && b j) && c k) else false)
          else false)) := by
      intro t k
      by_cases htk : ((t.val + k.val) % n == l.val) = true
      · simp only [htk, ↓reduceIte]
        rw [xorFin_and_right n]
        congr 1; funext i
        rw [xorFin_and_right n]
        congr 1; funext j
        by_cases hij : ((i.val + j.val) % n == t.val) = true <;> simp [hij]
      · simp only [htk, Bool.false_eq_true, ↓reduceIte]
        have hZero : (fun _i : Fin n => xorFin n (fun _j : Fin n => false)) = (fun _ => false) := by
          funext _; exact xorFin_const_false n
        rw [hZero, xorFin_const_false n]
    simp only [h1]
    have hSwap1 :
        xorFin n (fun t => xorFin n (fun k => xorFin n (fun i => xorFin n (fun j =>
          if (t.val + k.val) % n == l.val then
            (if (i.val + j.val) % n == t.val then ((a i && b j) && c k) else false)
          else false)))) =
        xorFin n (fun i => xorFin n (fun j => xorFin n (fun k => xorFin n (fun t =>
          if (t.val + k.val) % n == l.val then
            (if (i.val + j.val) % n == t.val then ((a i && b j) && c k) else false)
          else false)))) := by
      rw [xorFin_swap n n]
      have hStepK : ∀ k : Fin n,
          xorFin n (fun t => xorFin n (fun i => xorFin n (fun j =>
            if (t.val + k.val) % n == l.val then
              (if (i.val + j.val) % n == t.val then ((a i && b j) && c k) else false)
            else false))) =
          xorFin n (fun i => xorFin n (fun j => xorFin n (fun t =>
            if (t.val + k.val) % n == l.val then
              (if (i.val + j.val) % n == t.val then ((a i && b j) && c k) else false)
            else false))) := by
        intro k
        rw [xorFin_swap n n]
        congr 1; funext i
        rw [xorFin_swap n n]
      simp only [hStepK]
      rw [xorFin_swap n n]
      congr 1; funext i
      rw [xorFin_swap n n]
    rw [hSwap1]
    congr 1; funext i; congr 1; funext j; congr 1; funext k
    let target : Fin n := ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩
    have hCollapse :
        (fun t : Fin n =>
          if (t.val + k.val) % n == l.val then
            (if (i.val + j.val) % n == t.val then ((a i && b j) && c k) else false)
          else false) =
        (fun t : Fin n =>
          if t.val == target.val then
            (if (i.val + j.val + k.val) % n == l.val then ((a i && b j) && c k) else false)
          else false) := by
      funext t
      by_cases hEq : t.val = target.val
      · have hBeq1 : (t.val == target.val) = true := by simp [hEq]
        have hBeq2 : ((i.val + j.val) % n == t.val) = true := by simp [hEq, target]
        have hModEq : (t.val + k.val) % n = (i.val + j.val + k.val) % n := by
          rw [hEq]
          dsimp [target]
          rw [Nat.add_mod ((i.val + j.val) % n) k.val n, Nat.mod_mod, ← Nat.add_mod]
        simp [hBeq1, hBeq2, hModEq]
      · have hBeq1 : (t.val == target.val) = false := by
          cases hb : (t.val == target.val)
          · rfl
          · simp at hb; exact False.elim (hEq hb)
        have hBeq2 : ((i.val + j.val) % n == t.val) = false := by
          cases hb : ((i.val + j.val) % n == t.val)
          · rfl
          · simp at hb; exact False.elim (hEq hb.symm)
        simp [hBeq1, hBeq2]
    rw [hCollapse, xorFin_delta n target]
  have hRHS :
      xorFin n (fun i =>
        xorFin n (fun t =>
          if (i.val + t.val) % n == l.val then
            (a i && xorFin n (fun j => xorFin n (fun k => if (j.val + k.val) % n == t.val then (b j && c k) else false)))
          else false)) =
      xorFin n (fun i => xorFin n (fun j => xorFin n (fun k =>
        if (i.val + j.val + k.val) % n == l.val then (a i && (b j && c k)) else false))) := by
    congr 1; funext i
    have h1 : ∀ t : Fin n,
        (if (i.val + t.val) % n == l.val then
          (a i && xorFin n (fun j => xorFin n (fun k => if (j.val + k.val) % n == t.val then (b j && c k) else false)))
         else false) =
        xorFin n (fun j => xorFin n (fun k =>
          if (i.val + t.val) % n == l.val then
            (if (j.val + k.val) % n == t.val then (a i && (b j && c k)) else false)
          else false)) := by
      intro t
      by_cases hit : ((i.val + t.val) % n == l.val) = true
      · simp only [hit, ↓reduceIte]
        rw [xorFin_and_left n]
        congr 1; funext j
        rw [xorFin_and_left n]
        congr 1; funext k
        by_cases hjk : ((j.val + k.val) % n == t.val) = true <;> simp [hjk]
      · simp only [hit, Bool.false_eq_true, ↓reduceIte]
        have hZero : (fun _j : Fin n => xorFin n (fun _k : Fin n => false)) = (fun _ => false) := by
          funext _; exact xorFin_const_false n
        rw [hZero, xorFin_const_false n]
    simp only [h1]
    rw [xorFin_swap n n]
    congr 1; funext j
    rw [xorFin_swap n n]
    congr 1; funext k
    let target : Fin n := ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩
    have hCollapse :
        (fun t : Fin n =>
          if (i.val + t.val) % n == l.val then
            (if (j.val + k.val) % n == t.val then (a i && (b j && c k)) else false)
          else false) =
        (fun t : Fin n =>
          if t.val == target.val then
            (if (i.val + j.val + k.val) % n == l.val then (a i && (b j && c k)) else false)
          else false) := by
      funext t
      by_cases hEq : t.val = target.val
      · have hBeq1 : (t.val == target.val) = true := by simp [hEq]
        have hBeq2 : ((j.val + k.val) % n == t.val) = true := by simp [hEq, target]
        have hModEq : (i.val + t.val) % n = (i.val + j.val + k.val) % n := by
          rw [hEq]
          dsimp [target]
          rw [Nat.add_mod i.val ((j.val + k.val) % n) n, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simp [hBeq1, hBeq2, hModEq]
      · have hBeq1 : (t.val == target.val) = false := by
          cases hb : (t.val == target.val)
          · rfl
          · simp at hb; exact False.elim (hEq hb)
        have hBeq2 : ((j.val + k.val) % n == t.val) = false := by
          cases hb : ((j.val + k.val) % n == t.val)
          · rfl
          · simp at hb; exact False.elim (hEq hb.symm)
        simp [hBeq1, hBeq2]
    rw [hCollapse, xorFin_delta n target]
  rw [hLHS, hRHS]
  congr 1; funext i; congr 1; funext j; congr 1; funext k
  rw [Bool.and_assoc]

/-- Exact HQC Quasi-Cyclic Polynomial Cancellation over `F_2[X]/(X^n - 1)`:
    For public polynomial `h`, secret `(x, y)` with `s_pub = x + h*y`, ephemeral `(r1, r2, e)`,
    `u = r1 + h*r2`, and `v = m + s_pub*r2 + e`, decryption `v + u*y` cancels `(h*y)*r2` against `(h*r2)*y`
    identically across all `n` coordinates (`n = 12,032`, `n = 17,669`, or arbitrary `n > 0`), leaving
    `m + ((x*r2 + r1*y) + e)`. -/
theorem hqc_polynomial_ring_cancellation {n : Nat} (hn : 0 < n)
    (h x y r1 r2 e m : PolyF2 n) :
    let sPub := polyXor x (circulantMulF2 h y)
    let u    := polyXor r1 (circulantMulF2 h r2)
    let v    := polyXor (polyXor m (circulantMulF2 sPub r2)) e
    polyXor v (circulantMulF2 u y) =
      polyXor m (polyXor (polyXor (circulantMulF2 x r2) (circulantMulF2 r1 y)) e) := by
  dsimp only
  have hS : circulantMulF2 (polyXor x (circulantMulF2 h y)) r2 =
            polyXor (circulantMulF2 x r2) (circulantMulF2 (circulantMulF2 h y) r2) :=
    circulantMulF2_xor_left x (circulantMulF2 h y) r2
  have hU : circulantMulF2 (polyXor r1 (circulantMulF2 h r2)) y =
            polyXor (circulantMulF2 r1 y) (circulantMulF2 (circulantMulF2 h r2) y) :=
    circulantMulF2_xor_left r1 (circulantMulF2 h r2) y
  have hH : circulantMulF2 (circulantMulF2 h y) r2 = circulantMulF2 (circulantMulF2 h r2) y := by
    rw [circulantMulF2_assoc hn h y r2, circulantMulF2_comm y r2, ← circulantMulF2_assoc hn h r2 y]
  rw [hS, hU, hH]
  funext i
  unfold polyXor
  cases m i <;>
  cases circulantMulF2 x r2 i <;>
  cases circulantMulF2 (circulantMulF2 h r2) y i <;>
  cases e i <;>
  cases circulantMulF2 r1 y i <;>
  rfl

def hammingWeightList : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + hammingWeightList bs

def xorBlock : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x != y) :: xorBlock xs ys

theorem hammingWeight_xorBlock_le :
    ∀ (xs ys : List Bool),
      hammingWeightList (xorBlock xs ys) ≤ hammingWeightList xs + hammingWeightList ys
  | [], _ => by simp [xorBlock, hammingWeightList]
  | _ :: _, [] => by simp [xorBlock, hammingWeightList]
  | x :: xs, y :: ys => by
      have ih := hammingWeight_xorBlock_le xs ys
      cases x <;> cases y <;> simp [xorBlock, hammingWeightList] <;> omega

def encodeRepetition (len : Nat) (m : Bool) : List Bool :=
  List.replicate len m

theorem xorBlock_replicate_weight :
    ∀ (err : List Bool) (m : Bool),
      hammingWeightList (xorBlock (List.replicate err.length m) err) =
        if m then err.length - hammingWeightList err else hammingWeightList err
  | [], m => by cases m <;> simp [xorBlock, hammingWeightList]
  | e :: es, m => by
      have ih := xorBlock_replicate_weight es m
      have hBound : hammingWeightList es ≤ es.length := by
        clear ih
        induction es with
        | nil => simp [hammingWeightList]
        | cons b bs _ => cases b <;> simp [hammingWeightList] <;> omega
      cases m <;> cases e <;> simp [List.replicate, xorBlock, hammingWeightList, ih] <;> omega

def decodeMajority (t : Nat) (received : List Bool) : Bool :=
  decide (t < hammingWeightList received)

theorem ecc_repetition_majority_zero_bit_error (t : Nat) (m : Bool) (err : List Bool)
    (hLen : err.length = 2 * t + 1)
    (hErr : hammingWeightList err ≤ t) :
    decodeMajority t (xorBlock (encodeRepetition err.length m) err) = m := by
  unfold decodeMajority encodeRepetition
  rw [xorBlock_replicate_weight err m]
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    omega
  · simp only [↓reduceIte, decide_eq_true_eq]
    omega

/-- Algebraic prototype noise budget (`w = 3` non-cryptographic reference; NIST HQC-128 uses `n = 17,669, w = 66`). -/
theorem hqc_toy_block47_noise_budget :
    let w : Nat := 3
    let worstNoise : Nat := w * w + w * w + w
    let correctionRadius : Nat := (47 - 1) / 2
    worstNoise ≤ correctionRadius ∧ 2 * correctionRadius + 1 = 47 := by
  decide

/-! ### Extended Hamming SECDED (`(72,64)` / Even-Parity Distance-4) 1-Bit vs 2-Bit Fault Separation -/

def flipBitAt {n : Nat} (pos : Fin n) (word : PolyF2 n) : PolyF2 n :=
  fun i => if i.val == pos.val then !word i else word i

theorem overallParity_flipBitAt : ∀ (n : Nat) (pos : Fin n) (word : PolyF2 n),
    xorFin n (flipBitAt pos word) = !(xorFin n word)
  | 0, pos, _ => Fin.elim0 pos
  | m + 1, ⟨0, _⟩, word => by
      unfold xorFin flipBitAt
      have hTail :
          (fun i : Fin m => if (i.val + 1 == 0) then !word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          (fun i : Fin m => word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        funext i
        have hNe : (i.val + 1 == 0) = false := by
          cases hb : (i.val + 1 == 0)
          · rfl
          · simp at hb
        rw [hNe]
        rfl
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hTail]
      cases word ⟨0, Nat.zero_lt_succ m⟩ <;>
      cases xorFin m (fun i => word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;>
      rfl
  | m + 1, ⟨k + 1, hk⟩, word => by
      unfold xorFin flipBitAt
      have hHead : ((0 : Nat) == k + 1) = false := by
        cases hb : ((0 : Nat) == k + 1)
        · rfl
        · simp at hb
      have hTail :
          (fun i : Fin m =>
            if (i.val + 1 == k + 1) then !word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            else word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          flipBitAt ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i : Fin m => word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        funext i
        unfold flipBitAt
        have hEq : (i.val + 1 == k + 1) = (i.val == k) := by
          by_cases h : i.val = k
          · subst h; simp
          · have h1 : (i.val + 1 == k + 1) = false := by
              cases hb : (i.val + 1 == k + 1)
              · rfl
              · simp at hb; omega
            have h2 : (i.val == k) = false := by
              cases hb : (i.val == k)
              · rfl
              · simp at hb; omega
            rw [h1, h2]
        rw [hEq]
      rw [hHead]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hTail, overallParity_flipBitAt m ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
      cases word ⟨0, Nat.zero_lt_succ m⟩ <;>
      cases xorFin m (fun i => word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;>
      rfl

/-- SECDED Single-Error Correction vs Double-Error Detection Separation:
    Let `syndrome : PolyF2 n -> Nat` be any linear parity-check syndrome map of a distance-`>= 3` Hamming code
    (such as `(71,64)` extended to `(72,64)` by overall even parity `xorFin n code = false`), where every
    1-bit and 2-bit corrupted word has `syndrome != 0`. Then:
    - Any 1-bit error `flipBitAt i code` has `(syndrome != 0, overallParity = true)` -> uniquely tagged 1-bit fault.
    - Any 2-bit error `flipBitAt j (flipBitAt i code)` (`i != j`) has `(syndrome != 0, overallParity = false)` ->
      strictly disjoint from both clean codewords (`syndrome = 0`) and all 1-bit errors (`overallParity = true`)! -/
theorem secded_single_vs_double_distance {n : Nat}
    (code : PolyF2 n) (syndrome : PolyF2 n → Nat)
    (i j : Fin n)
    (hCleanEven : xorFin n code = false)
    (hCleanSyn  : syndrome code = 0)
    (hSingleSyn : syndrome (flipBitAt i code) ≠ 0)
    (hDoubleSyn : syndrome (flipBitAt j (flipBitAt i code)) ≠ 0) :
    let w1 := flipBitAt i code
    let w2 := flipBitAt j (flipBitAt i code)
    (syndrome w1 ≠ 0 ∧ xorFin n w1 = true) ∧
    (syndrome w2 ≠ 0 ∧ xorFin n w2 = false) ∧
    (xorFin n w1 ≠ xorFin n w2) ∧
    (syndrome w2 ≠ syndrome code) := by
  dsimp only
  have hP1 : xorFin n (flipBitAt i code) = true := by
    rw [overallParity_flipBitAt n i code, hCleanEven]
    rfl
  have hP2 : xorFin n (flipBitAt j (flipBitAt i code)) = false := by
    rw [overallParity_flipBitAt n j (flipBitAt i code), hP1]
    rfl
  refine ⟨⟨hSingleSyn, hP1⟩, ⟨hDoubleSyn, hP2⟩, ?_, ?_⟩
  · rw [hP1, hP2]; decide
  · rw [hCleanSyn]; exact hDoubleSyn

theorem lease_64b_exact_layout :
    let headerBytes : Nat := 24
    let sha512_256CommitBytes : Nat := 32
    let epochAnchorBytes : Nat := 8
    let rawTripleMathRevealBytes : Nat := 32 + 1184 + 2249 + 5261
    headerBytes + sha512_256CommitBytes + epochAnchorBytes = 64 ∧
    rawTripleMathRevealBytes = 8726 ∧
    64 * 136 < rawTripleMathRevealBytes := by
  decide

def combinedKeyBroken (brokenEC brokenLattice brokenBinaryECC : Bool) : Bool :=
  brokenEC && brokenLattice && brokenBinaryECC

theorem triple_math_survival_combiner (brokenEC brokenLattice brokenBinaryECC : Bool)
    (hAtLeastOneIntact : brokenEC = false ∨ brokenLattice = false ∨ brokenBinaryECC = false) :
    combinedKeyBroken brokenEC brokenLattice brokenBinaryECC = false := by
  rcases hAtLeastOneIntact with h1 | h2 | h3
  · subst h1; simp [combinedKeyBroken]
  · subst h2; cases brokenEC <;> simp [combinedKeyBroken]
  · subst h3; cases brokenEC <;> cases brokenLattice <;> simp [combinedKeyBroken]

/-! ## 2. Concrete Witness-Log Post-Quantum Re-Timestamping (`ChronoStamp`) -/

structure NotaryReceipt where
  claimDigest  : Nat
  reanchorTime : Nat
deriving DecidableEq, Repr

structure ReAnchoredClaim where
  claimDigest    : Nat
  claimTime      : Nat
  reanchorTime   : Nat
  legacyValidPre : Bool
deriving DecidableEq, Repr

/-- Verifies a historical claim against `tSunset` using an explicit post-quantum witness quorum log `quorumLog`:
    (1) `claimTime <= reanchorTime < tSunset`,
    (2) `legacyValidPre = true`, and
    (3) the exact pair `(claimDigest, reanchorTime)` is recorded in the unforgeable PQ witness quorum log. -/
def validChronoCapsule (c : ReAnchoredClaim) (tSunset : Nat) (quorumLog : List NotaryReceipt) : Bool :=
  decide (c.claimTime ≤ c.reanchorTime) &&
  decide (c.reanchorTime < tSunset) &&
  c.legacyValidPre &&
  decide ({ claimDigest := c.claimDigest, reanchorTime := c.reanchorTime } ∈ quorumLog)

theorem chrono_reanchor_preserves_priority
    (priorClaim laterClaim : ReAnchoredClaim) (tSunset : Nat) (quorumLog : List NotaryReceipt)
    (hPriorValid : validChronoCapsule priorClaim tSunset quorumLog = true)
    (hPriority : priorClaim.reanchorTime < laterClaim.claimTime) :
    priorClaim.claimTime < laterClaim.claimTime := by
  unfold validChronoCapsule at hPriorValid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPriorValid
  omega

/-- Non-Circular Post-Sunset Quantum Backdating Resistance:
    Suppose the PQ witness quorum log `quorumLog = preSunsetLog ++ postAdvLog` consists of:
    - `preSunsetLog`: receipts notarized before `tSunset`, none of which committed to `forgedClaim.claimDigest`, and
    - `postAdvLog`: receipts notarized after the quantum attacker arrives at `tAdv >= tSunset` (so every new receipt
      honestly stamped by the PQ witness quorum carries `reanchorTime >= tAdv`).
    Then `validChronoCapsule forgedClaim tSunset (preSunsetLog ++ postAdvLog) = false` unconditionally! -/
theorem chrono_blocks_post_sunset_backdating
    (forgedClaim : ReAnchoredClaim) (tSunset tAdv : Nat)
    (preSunsetLog postAdvLog : List NotaryReceipt)
    (hAfterSunset : tSunset ≤ tAdv)
    (hNotCommittedPre : ∀ r ∈ preSunsetLog, r.claimDigest ≠ forgedClaim.claimDigest)
    (hPostClockMonotone : ∀ r ∈ postAdvLog, tAdv ≤ r.reanchorTime) :
    validChronoCapsule forgedClaim tSunset (preSunsetLog ++ postAdvLog) = false := by
  unfold validChronoCapsule
  cases hValid :
      (decide (forgedClaim.claimTime ≤ forgedClaim.reanchorTime) &&
       decide (forgedClaim.reanchorTime < tSunset) &&
       forgedClaim.legacyValidPre &&
       decide ({ claimDigest := forgedClaim.claimDigest, reanchorTime := forgedClaim.reanchorTime } ∈ preSunsetLog ++ postAdvLog)) with
  | false => rfl
  | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_append] at hValid
      rcases hValid with ⟨⟨⟨_, hLtSunset⟩, _⟩, hMem⟩
      cases hMem with
      | inl hPre =>
          exact False.elim (hNotCommittedPre _ hPre rfl)
      | inr hPost =>
          have hGeAdv := hPostClockMonotone _ hPost
          dsimp only at hGeAdv
          omega

/-! ## 3. Concrete State-Transition Multi-Agent Optimal Stopping Referee (`ChronoStop`) -/

inductive StopVerdict where
  | ConvergedDone       : StopVerdict
  | ContinueStep        : StopVerdict
  | PivotStrategy       : StopVerdict
  | BudgetOrPingPongCut : StopVerdict
deriving DecidableEq, Repr

structure AgentLoopState where
  unresolvedSyndromes : Nat
  remainingFuel       : Nat
  stallStreak         : Nat
  qualityScore        : Nat
  marginalGain        : Nat
deriving DecidableEq, Repr

structure StepObservation where
  candidateSyndromes : Nat
  candidateQuality   : Nat
  candidateGain      : Nat
deriving DecidableEq, Repr

def decideStop (st : AgentLoopState) (qMin costThreshold maxStall : Nat) : StopVerdict :=
  if st.unresolvedSyndromes == 0 then
    if decide (qMin ≤ st.qualityScore) && decide (st.marginalGain < costThreshold) then
      .ConvergedDone
    else if st.remainingFuel == 0 then
      .BudgetOrPingPongCut
    else if decide (maxStall ≤ st.stallStreak) then
      .PivotStrategy
    else
      .ContinueStep
  else if st.remainingFuel == 0 then
    .BudgetOrPingPongCut
  else if decide (maxStall ≤ st.stallStreak) then
    .PivotStrategy
  else
    .ContinueStep

/-- Concrete referee-governed agent step transition:
    - Terminal verdicts (`.ConvergedDone` or `.BudgetOrPingPongCut`) halt immediately (`Sum.inl verdict`).
    - Active verdicts (`.ContinueStep` or `.PivotStrategy`):
      * Strictly resolving >= 1 syndrome (`obs.candidateSyndromes < st.unresolvedSyndromes`) commits the improvement,
        resets `remainingFuel := bMax`, and clears `stallStreak := 0`.
      * Equal syndromes (`obs.candidateSyndromes == st.unresolvedSyndromes`) burns 1 fuel unit (`st.remainingFuel - 1`);
        if `.PivotStrategy` fired, the strategy pivot resets `stallStreak := 0`, else increments `stallStreak + 1`.
      * Regressing edits (`obs.candidateSyndromes > st.unresolvedSyndromes`) are rolled back to `st.unresolvedSyndromes`
        while burning 1 fuel unit (`st.remainingFuel - 1`), preventing Lyapunov non-monotonicity! -/
def stepAgentLoop (bMax qMin costThreshold maxStall : Nat)
    (st : AgentLoopState) (obs : StepObservation) : Sum StopVerdict AgentLoopState :=
  let v := decideStop st qMin costThreshold maxStall
  match v with
  | .ConvergedDone => Sum.inl .ConvergedDone
  | .BudgetOrPingPongCut => Sum.inl .BudgetOrPingPongCut
  | .PivotStrategy =>
      if obs.candidateSyndromes < st.unresolvedSyndromes then
        Sum.inr { unresolvedSyndromes := obs.candidateSyndromes,
                  remainingFuel       := bMax,
                  stallStreak         := 0,
                  qualityScore        := obs.candidateQuality,
                  marginalGain        := obs.candidateGain }
      else
        Sum.inr { st with remainingFuel := st.remainingFuel - 1,
                          stallStreak   := 0 }
  | .ContinueStep =>
      if obs.candidateSyndromes < st.unresolvedSyndromes then
        Sum.inr { unresolvedSyndromes := obs.candidateSyndromes,
                  remainingFuel       := bMax,
                  stallStreak         := 0,
                  qualityScore        := obs.candidateQuality,
                  marginalGain        := obs.candidateGain }
      else if obs.candidateSyndromes == st.unresolvedSyndromes then
        Sum.inr { unresolvedSyndromes := st.unresolvedSyndromes,
                  remainingFuel       := st.remainingFuel - 1,
                  stallStreak         := st.stallStreak + 1,
                  qualityScore        := obs.candidateQuality,
                  marginalGain        := obs.candidateGain }
      else
        Sum.inr { st with remainingFuel := st.remainingFuel - 1,
                          stallStreak   := st.stallStreak + 1 }

theorem chronostop_blocks_hallucinated_early_exit
    (st : AgentLoopState) (qMin costThreshold maxStall : Nat)
    (hUnverified : 0 < st.unresolvedSyndromes) :
    decideStop st qMin costThreshold maxStall ≠ .ConvergedDone := by
  unfold decideStop
  have hNe : (st.unresolvedSyndromes == 0) = false := by
    cases h : st.unresolvedSyndromes with
    | zero => omega
    | succ _ => rfl
  rw [hNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · decide
  · split <;> decide

/-- Sound Convergence Guarantee: `ConvergedDone` is emitted ONLY when `unresolvedSyndromes = 0` AND `qMin <= qualityScore`
    (never merely because `remainingFuel` hit `0`!). -/
theorem chronostop_never_converges_below_qmin
    (st : AgentLoopState) (qMin costThreshold maxStall : Nat)
    (hConv : decideStop st qMin costThreshold maxStall = .ConvergedDone) :
    st.unresolvedSyndromes = 0 ∧ qMin ≤ st.qualityScore ∧ st.marginalGain < costThreshold := by
  unfold decideStop at hConv
  by_cases hS : st.unresolvedSyndromes = 0
  · have hSBeq : (st.unresolvedSyndromes == 0) = true := by simp [hS]
    rw [hSBeq] at hConv
    simp only [↓reduceIte] at hConv
    cases hQ : (decide (qMin ≤ st.qualityScore) && decide (st.marginalGain < costThreshold))
    · rw [hQ] at hConv
      simp only [Bool.false_eq_true, ↓reduceIte] at hConv
      split at hConv
      · cases hConv
      · split at hConv <;> cases hConv
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
      exact ⟨hS, hQ.1, hQ.2⟩
  · have hNe : (st.unresolvedSyndromes == 0) = false := by
      cases hb : (st.unresolvedSyndromes == 0)
      · rfl
      · simp at hb; exact False.elim (hS hb)
    rw [hNe] at hConv
    simp only [Bool.false_eq_true, ↓reduceIte] at hConv
    split at hConv
    · cases hConv
    · split at hConv <;> cases hConv

theorem chronostop_instant_convergence_at_sweet_spot
    (st : AgentLoopState) (qMin costThreshold maxStall : Nat)
    (hVerified : st.unresolvedSyndromes = 0)
    (hQual : qMin ≤ st.qualityScore)
    (hSweetSpot : st.marginalGain < costThreshold) :
    decideStop st qMin costThreshold maxStall = .ConvergedDone := by
  unfold decideStop
  simp [hVerified, hQual, hSweetSpot]

/-- Error-Spiral Pivot Law: Whenever unresolved syndromes remain (`> 0`), fuel remains (`> 0`), and `maxStall <= stallStreak`,
    `decideStop` deterministically mandates `.PivotStrategy` (never blind `.ContinueStep`). -/
theorem chronostop_stall_triggers_pivot_strategy
    (st : AgentLoopState) (qMin costThreshold maxStall : Nat)
    (hUnverified : 0 < st.unresolvedSyndromes)
    (hFuelPos : 0 < st.remainingFuel)
    (hStalled : maxStall ≤ st.stallStreak) :
    decideStop st qMin costThreshold maxStall = .PivotStrategy := by
  unfold decideStop
  have hS : (st.unresolvedSyndromes == 0) = false := by
    cases h : st.unresolvedSyndromes with
    | zero => omega
    | succ _ => rfl
  have hF : (st.remainingFuel == 0) = false := by
    cases h : st.remainingFuel with
    | zero => omega
    | succ _ => rfl
  simp [hS, hF, hStalled]

def lyapunovPotential (bMax : Nat) (st : AgentLoopState) : Nat :=
  st.unresolvedSyndromes * (bMax + 1) + st.remainingFuel

theorem decideStop_active_implies_fuel_pos
    (st : AgentLoopState) (qMin costThreshold maxStall : Nat)
    (hActive : decideStop st qMin costThreshold maxStall = .ContinueStep ∨
               decideStop st qMin costThreshold maxStall = .PivotStrategy) :
    0 < st.remainingFuel := by
  cases hF : st.remainingFuel with
  | succ k => omega
  | zero =>
      unfold decideStop at hActive
      have hFBeq : (st.remainingFuel == 0) = true := by simp [hF]
      rw [hFBeq] at hActive
      cases hS : (st.unresolvedSyndromes == 0)
      · rw [hS] at hActive
        simp at hActive
      · rw [hS] at hActive
        cases hSw : (decide (qMin ≤ st.qualityScore) && decide (st.marginalGain < costThreshold))
        · rw [hSw] at hActive; simp at hActive
        · rw [hSw] at hActive; simp at hActive

/-- Coupled Transition Lyapunov Decrease Theorem:
    Every non-halting transition produced by `stepAgentLoop` (which executes ONLY when `decideStop` returns
    `.ContinueStep` or `.PivotStrategy`, including rollback of regressing edits `candidateSyndromes > unresolvedSyndromes`)
    STRICTLY decreases `lyapunovPotential bMax` (`V(next) < V(st)`), guaranteeing termination in at most `V(st_0)` steps! -/
theorem chronostop_step_strictly_decreases_lyapunov
    (bMax qMin costThreshold maxStall : Nat)
    (st next : AgentLoopState) (obs : StepObservation)
    (hStep : stepAgentLoop bMax qMin costThreshold maxStall st obs = Sum.inr next) :
    lyapunovPotential bMax next < lyapunovPotential bMax st := by
  unfold stepAgentLoop at hStep
  dsimp only at hStep
  cases hV : decideStop st qMin costThreshold maxStall with
  | ConvergedDone =>
      rw [hV] at hStep; cases hStep
  | BudgetOrPingPongCut =>
      rw [hV] at hStep; cases hStep
  | PivotStrategy =>
      have hFuelPos : 0 < st.remainingFuel :=
        decideStop_active_implies_fuel_pos st qMin costThreshold maxStall (Or.inr hV)
      rw [hV] at hStep
      dsimp only at hStep
      by_cases hDrop : obs.candidateSyndromes < st.unresolvedSyndromes
      · simp [hDrop] at hStep
        subst hStep
        unfold lyapunovPotential
        dsimp only
        have h1 : obs.candidateSyndromes + 1 ≤ st.unresolvedSyndromes := by omega
        have hMul : (obs.candidateSyndromes + 1) * (bMax + 1) ≤ st.unresolvedSyndromes * (bMax + 1) :=
          Nat.mul_le_mul_right (bMax + 1) h1
        have hExp : (obs.candidateSyndromes + 1) * (bMax + 1) =
            obs.candidateSyndromes * (bMax + 1) + (bMax + 1) :=
          Nat.add_one_mul obs.candidateSyndromes (bMax + 1)
        omega
      · simp [hDrop] at hStep
        subst hStep
        unfold lyapunovPotential
        dsimp only
        omega
  | ContinueStep =>
      have hFuelPos : 0 < st.remainingFuel :=
        decideStop_active_implies_fuel_pos st qMin costThreshold maxStall (Or.inl hV)
      rw [hV] at hStep
      dsimp only at hStep
      by_cases hDrop : obs.candidateSyndromes < st.unresolvedSyndromes
      · simp [hDrop] at hStep
        subst hStep
        unfold lyapunovPotential
        dsimp only
        have h1 : obs.candidateSyndromes + 1 ≤ st.unresolvedSyndromes := by omega
        have hMul : (obs.candidateSyndromes + 1) * (bMax + 1) ≤ st.unresolvedSyndromes * (bMax + 1) :=
          Nat.mul_le_mul_right (bMax + 1) h1
        have hExp : (obs.candidateSyndromes + 1) * (bMax + 1) =
            obs.candidateSyndromes * (bMax + 1) + (bMax + 1) :=
          Nat.add_one_mul obs.candidateSyndromes (bMax + 1)
        omega
      · simp only [hDrop, ↓reduceIte] at hStep
        by_cases hEq : (obs.candidateSyndromes == st.unresolvedSyndromes) = true
        · simp [hEq] at hStep
          subst hStep
          unfold lyapunovPotential
          dsimp only
          omega
        · simp [hEq] at hStep
          subst hStep
          unfold lyapunovPotential
          dsimp only
          omega

end ChronoShieldProofs

#print axioms ChronoShieldProofs.bool_bne_assoc
#print axioms ChronoShieldProofs.bool_bne_comm
#print axioms ChronoShieldProofs.bool_bne_self
#print axioms ChronoShieldProofs.bool_bne_false
#print axioms ChronoShieldProofs.bool_false_bne
#print axioms ChronoShieldProofs.bool_and_bne_distrib_left
#print axioms ChronoShieldProofs.bool_and_bne_distrib_right
#print axioms ChronoShieldProofs.polyXor_comm
#print axioms ChronoShieldProofs.polyXor_assoc
#print axioms ChronoShieldProofs.polyXor_cancel_right
#print axioms ChronoShieldProofs.xorFin_const_false
#print axioms ChronoShieldProofs.xorFin_xor
#print axioms ChronoShieldProofs.xorFin_and_right
#print axioms ChronoShieldProofs.xorFin_and_left
#print axioms ChronoShieldProofs.xorFin_swap
#print axioms ChronoShieldProofs.xorFin_delta
#print axioms ChronoShieldProofs.circulantMulF2_comm
#print axioms ChronoShieldProofs.circulantMulF2_xor_right
#print axioms ChronoShieldProofs.circulantMulF2_xor_left
#print axioms ChronoShieldProofs.circulantMulF2_assoc
#print axioms ChronoShieldProofs.hqc_polynomial_ring_cancellation
#print axioms ChronoShieldProofs.hammingWeight_xorBlock_le
#print axioms ChronoShieldProofs.xorBlock_replicate_weight
#print axioms ChronoShieldProofs.ecc_repetition_majority_zero_bit_error
#print axioms ChronoShieldProofs.hqc_toy_block47_noise_budget
#print axioms ChronoShieldProofs.overallParity_flipBitAt
#print axioms ChronoShieldProofs.secded_single_vs_double_distance
#print axioms ChronoShieldProofs.lease_64b_exact_layout
#print axioms ChronoShieldProofs.triple_math_survival_combiner
#print axioms ChronoShieldProofs.chrono_reanchor_preserves_priority
#print axioms ChronoShieldProofs.chrono_blocks_post_sunset_backdating
#print axioms ChronoShieldProofs.chronostop_blocks_hallucinated_early_exit
#print axioms ChronoShieldProofs.chronostop_never_converges_below_qmin
#print axioms ChronoShieldProofs.chronostop_instant_convergence_at_sweet_spot
#print axioms ChronoShieldProofs.chronostop_stall_triggers_pivot_strategy
#print axioms ChronoShieldProofs.decideStop_active_implies_fuel_pos
#print axioms ChronoShieldProofs.chronostop_step_strictly_decreases_lyapunov
