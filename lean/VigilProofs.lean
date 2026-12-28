set_option autoImplicit false

/-
  VIGIL v2.2 — Mechanized Formal Proofs in Lean 4.37.1 (Core Kernel Only, Zero `sorry`, Zero Custom Axioms)
  Covers all formal results in:
    "VIGIL: Plan-Bound Two-Phase Authorization and Offscreen Framebuffer Isolation for Computer-Use Agents"
    - Lemma 1 (Reference binding under stable slot ownership and half-open expiry [t0, t1))
    - Lemma 2 (At-most-once single grant within an epoch + 179 ms brush counter consumption)
    - Lemma 3 (Unique minimal positive signed ASN.1 DER integer body in 1..33 octets)
    - Theorem 1 (Typed 64-byte IEEE-P1363 <-> minimal ASN.1 DER bijection, 8..72 octets, including 0x30 prefix)
    - Lemma 4 (Schmitt hysteresis dead-band preservation and >= delta transition separation)
    - Theorem 2 (Conditional stability under < delta high runs, palm contact reset, and <= 1 + T/delta bound)
    - Lemma 5 (Default-closed 0-byte hidden ticks and exact inductive frame reconstruction)
    - Algorithm 1 & Lemma 6 (Hard capability precondition Phi: 0 infeasible admissions & first feasible maximizer)
-/

namespace VigilProofs

/-! ## Section 3.1: Freeze and Review — Definition 1 & Lemma 1 (Reference Binding) -/

abbrev PlanRef := Nat × Nat

structure PendingRecord where
  refPair    : PlanRef
  planDigest : Nat
  scope      : Nat
  version    : Nat
  t0         : Nat
  t1         : Nat
  hWindow    : t0 < t1
deriving DecidableEq

def StableReference (reviewed : PendingRecord) (liveSlot : Option PendingRecord) : Prop :=
  liveSlot = some reviewed ∨ liveSlot = none

def verifierRechecksRecord (slot : Option PendingRecord) (r : PlanRef)
    (reqScope reqVer nowMs : Nat) : Bool :=
  match slot with
  | none => false
  | some P =>
      decide (P.refPair = r ∧ P.scope = reqScope ∧ P.version = reqVer ∧ P.t0 ≤ nowMs ∧ nowMs < P.t1)

theorem lemma1_reference_binding
    (P : PendingRecord) (liveSlot : Option PendingRecord)
    (r : PlanRef) (reqScope reqVer nowMs : Nat)
    (hStable : StableReference P liveSlot)
    (hAccept : verifierRechecksRecord liveSlot r reqScope reqVer nowMs = true) :
    liveSlot = some P ∧ P.refPair = r ∧ P.scope = reqScope ∧ P.version = reqVer ∧
    P.t0 ≤ nowMs ∧ nowMs < P.t1 := by
  cases hStable with
  | inr hNone =>
      subst hNone
      simp [verifierRechecksRecord] at hAccept
  | inl hSome =>
      subst hSome
      simp [verifierRechecksRecord] at hAccept
      exact ⟨rfl, hAccept.1, hAccept.2.1, hAccept.2.2.1, hAccept.2.2.2.1, hAccept.2.2.2.2⟩

theorem half_open_expiry_fails_closed
    (P : PendingRecord) (r : PlanRef) (reqScope reqVer nowMs : Nat)
    (hExpired : P.t1 ≤ nowMs) :
    verifierRechecksRecord (some P) r reqScope reqVer nowMs = false := by
  simp only [verifierRechecksRecord, decide_eq_false_iff_not]
  intro h
  omega

/-! ## Section 3.2: Sign and Consume — Brush Counter Consumption & Lemma 2 (Single Grant) -/

structure VerifierState where
  lastCounter : Nat
  pending     : Option PendingRecord

structure SignedEvent where
  refPair : PlanRef
  scope   : Nat
  version : Nat
  holdMs  : Nat
  seq     : Nat
  eventMs : Nat

def verifyStep (st : VerifierState) (ev : SignedEvent) : VerifierState × Bool :=
  if st.lastCounter < ev.seq then
    let stReserved : VerifierState := { st with lastCounter := ev.seq }
    if 180 ≤ ev.holdMs then
      match stReserved.pending with
      | none => (stReserved, false)
      | some P =>
          if P.refPair = ev.refPair ∧ P.scope = ev.scope ∧ P.version = ev.version ∧
             P.t0 ≤ ev.eventMs ∧ ev.eventMs < P.t1 then
            ({ lastCounter := ev.seq, pending := none }, true)
          else
            (stReserved, false)
    else
      (stReserved, false)
  else
    (st, false)

theorem brush_consumes_counter_and_blocks_replay
    (st : VerifierState) (ev1 ev2 : SignedEvent)
    (hFresh : st.lastCounter < ev1.seq)
    (hBrush : ev1.holdMs < 180)
    (hReuse : ev2.seq ≤ ev1.seq) :
    (verifyStep st ev1).2 = false ∧ (verifyStep (verifyStep st ev1).1 ev2).2 = false := by
  have hNotHold : ¬ (180 ≤ ev1.holdMs) := by omega
  have hStep1 : verifyStep st ev1 = ({ st with lastCounter := ev1.seq }, false) := by
    simp [verifyStep, hFresh, hNotHold]
  rw [hStep1]
  refine ⟨rfl, ?_⟩
  have hNotFresh2 : ¬ (ev1.seq < ev2.seq) := by omega
  simp [verifyStep, hNotFresh2]

def countGrants : VerifierState → List SignedEvent → Nat
  | _, [] => 0
  | st, ev :: rest =>
      let res := verifyStep st ev
      (if res.2 then 1 else 0) + countGrants res.1 rest

theorem no_grants_when_slot_empty (c : Nat) (evs : List SignedEvent) :
    countGrants { lastCounter := c, pending := none } evs = 0 := by
  induction evs generalizing c with
  | nil => rfl
  | cons ev rest ih =>
      unfold countGrants verifyStep
      by_cases hSeq : c < ev.seq
      · by_cases hHold : 180 ≤ ev.holdMs
        · simp [hSeq, hHold, ih]
        · simp [hSeq, hHold, ih]
      · simp [hSeq, ih]

theorem lemma2_single_grant_within_epoch (st : VerifierState) (evs : List SignedEvent) :
    countGrants st evs ≤ 1 := by
  induction evs generalizing st with
  | nil => simp [countGrants]
  | cons ev rest ih =>
      cases hPend : st.pending with
      | none =>
          have hSt : st = { lastCounter := st.lastCounter, pending := none } := by
            cases st; simp_all
          rw [hSt, no_grants_when_slot_empty]
          omega
      | some P =>
          unfold countGrants
          dsimp only
          unfold verifyStep
          rw [hPend]
          by_cases hSeq : st.lastCounter < ev.seq
          · by_cases hHold : 180 ≤ ev.holdMs
            · by_cases hMatch : P.refPair = ev.refPair ∧ P.scope = ev.scope ∧ P.version = ev.version ∧
                                P.t0 ≤ ev.eventMs ∧ ev.eventMs < P.t1
              · simp [hSeq, hHold, hMatch, no_grants_when_slot_empty]
              · simp [hSeq, hHold, hMatch]
                exact ih _
            · simp [hSeq, hHold]
              exact ih _
          · simp [hSeq]
            exact ih _

/-! ## Section 4: A Typed Signature Boundary — Lemma 3 & Theorem 1 (P1363–DER Bijection) -/

/-- Big-endian base-256 unsigned value of an octet list `bs`. -/
def evalBE : List Nat → Nat
  | [] => 0
  | b :: bs => b * (256 ^ bs.length) + evalBE bs

/-- Fixed-width `k`-octet big-endian representation `B_k(x)` for `x < 256^k`. -/
def toFixedBE : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => (x / (256 ^ k)) :: toFixedBE k (x % (256 ^ k))

theorem toFixedBE_length (k x : Nat) : (toFixedBE k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [toFixedBE, ih]

theorem toFixedBE_all_octets (k : Nat) : ∀ (x : Nat), x < 256 ^ k → ∀ b ∈ toFixedBE k x, b < 256 := by
  induction k with
  | zero => intro x _ b hb; cases hb
  | succ k ih =>
      intro x hx b hb
      have hPowPos : 0 < 256 ^ k := Nat.pow_pos (by decide)
      have hPowSucc : 256 ^ (k + 1) = (256 ^ k) * 256 := Nat.pow_succ 256 k
      have hHeadLt : x / (256 ^ k) < 256 := by
        rw [Nat.div_lt_iff_lt_mul hPowPos, Nat.mul_comm 256 (256 ^ k), ← hPowSucc]
        exact hx
      have hModLt : x % (256 ^ k) < 256 ^ k := Nat.mod_lt x hPowPos
      simp [toFixedBE] at hb
      cases hb with
      | inl hEq => subst hEq; exact hHeadLt
      | inr hTl => exact ih (x % (256 ^ k)) hModLt b hTl

theorem evalBE_toFixedBE (k : Nat) : ∀ (x : Nat), x < 256 ^ k → evalBE (toFixedBE k x) = x := by
  induction k with
  | zero =>
      intro x hx
      simp [Nat.pow_zero] at hx
      subst hx
      rfl
  | succ k ih =>
      intro x _
      have hPowPos : 0 < 256 ^ k := Nat.pow_pos (by decide)
      have hModLt : x % (256 ^ k) < 256 ^ k := Nat.mod_lt x hPowPos
      unfold toFixedBE evalBE
      rw [toFixedBE_length, ih (x % (256 ^ k)) hModLt]
      rw [Nat.mul_comm (x / (256 ^ k)) (256 ^ k)]
      exact Nat.div_add_mod x (256 ^ k)

theorem evalBE_lt_pow (bs : List Nat) (hOct : ∀ b ∈ bs, b < 256) :
    evalBE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      have hb : b < 256 := hOct b (by simp)
      have hbs : ∀ y ∈ bs, y < 256 := fun y hy => hOct y (by simp [hy])
      have step := ih hbs
      unfold evalBE
      simp only [List.length_cons]
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ bs.length) 256]
      have h1 : b + 1 ≤ 256 := hb
      have h2 : (b + 1) * (256 ^ bs.length) ≤ 256 * (256 ^ bs.length) :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega

theorem toFixedBE_evalBE (bs : List Nat) (hOct : ∀ b ∈ bs, b < 256) :
    toFixedBE bs.length (evalBE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have hbs : ∀ y ∈ bs, y < 256 := fun y hy => hOct y (by simp [hy])
      have hRemLt : evalBE bs < 256 ^ bs.length := evalBE_lt_pow bs hbs
      have hPowPos : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
      simp only [List.length_cons, toFixedBE, evalBE]
      have hValEq : b * (256 ^ bs.length) + evalBE bs = evalBE bs + (256 ^ bs.length) * b := by
        rw [Nat.mul_comm b (256 ^ bs.length), Nat.add_comm]
      have hDiv : (b * (256 ^ bs.length) + evalBE bs) / (256 ^ bs.length) = b := by
        rw [hValEq, Nat.add_mul_div_left _ _ hPowPos, Nat.div_eq_of_lt hRemLt, Nat.zero_add]
      have hMod : (b * (256 ^ bs.length) + evalBE bs) % (256 ^ bs.length) = evalBE bs := by
        rw [hValEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRemLt]
      rw [hDiv, hMod, ih hbs]

def stripLeadingZeros : List Nat → List Nat
  | [] => []
  | 0 :: bs => stripLeadingZeros bs
  | b :: bs => b :: bs

theorem evalBE_stripLeadingZeros (bs : List Nat) :
    evalBE (stripLeadingZeros bs) = evalBE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | zero =>
          simp only [stripLeadingZeros, evalBE, Nat.zero_mul, Nat.zero_add]
          exact ih
      | succ _ => rfl

theorem stripLeadingZeros_nonempty_head_pos (bs : List Nat) (hPos : 0 < evalBE bs) :
    ∃ b rest, stripLeadingZeros bs = b :: rest ∧ 0 < b := by
  induction bs with
  | nil => simp [evalBE] at hPos
  | cons b bs ih =>
      cases b with
      | zero =>
          simp only [stripLeadingZeros]
          simp only [evalBE, Nat.zero_mul, Nat.zero_add] at hPos
          exact ih hPos
      | succ b' =>
          exact ⟨b' + 1, bs, rfl, by omega⟩

theorem stripLeadingZeros_length_le (bs : List Nat) :
    (stripLeadingZeros bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [stripLeadingZeros]
  | cons b bs ih =>
      cases b with
      | zero => simp only [stripLeadingZeros, List.length_cons]; omega
      | succ _ => simp [stripLeadingZeros]

theorem stripLeadingZeros_all_octets (bs : List Nat) (hOct : ∀ b ∈ bs, b < 256) :
    ∀ b ∈ stripLeadingZeros bs, b < 256 := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons x xs ih =>
      cases x with
      | zero => exact ih (fun b hb => hOct b (by simp [hb]))
      | succ _ => exact hOct

theorem evalBE_pos_head_unique (bx : Nat) (rx : List Nat) (by0 : Nat) (ry : List Nat)
    (hOctX : ∀ b ∈ (bx :: rx), b < 256) (hOctY : ∀ b ∈ (by0 :: ry), b < 256)
    (hHeadX : 0 < bx) (hHeadY : 0 < by0)
    (hEq : evalBE (bx :: rx) = evalBE (by0 :: ry)) : bx :: rx = by0 :: ry := by
  have hLowX : 256 ^ rx.length ≤ evalBE (bx :: rx) := by
    unfold evalBE
    have h1 : 1 * (256 ^ rx.length) ≤ bx * (256 ^ rx.length) := Nat.mul_le_mul_right _ hHeadX
    omega
  have hUpX : evalBE (bx :: rx) < 256 ^ (rx.length + 1) := evalBE_lt_pow (bx :: rx) hOctX
  have hLowY : 256 ^ ry.length ≤ evalBE (by0 :: ry) := by
    unfold evalBE
    have h1 : 1 * (256 ^ ry.length) ≤ by0 * (256 ^ ry.length) := Nat.mul_le_mul_right _ hHeadY
    omega
  have hUpY : evalBE (by0 :: ry) < 256 ^ (ry.length + 1) := evalBE_lt_pow (by0 :: ry) hOctY
  have hLenEq : (bx :: rx).length = (by0 :: ry).length := by
    by_cases hCmp : rx.length = ry.length
    · simp [hCmp]
    · cases Nat.lt_or_gt_of_ne hCmp with
      | inl hLt =>
          have hPowLe : 256 ^ (rx.length + 1) ≤ 256 ^ ry.length :=
            Nat.pow_le_pow_right (by decide) hLt
          omega
      | inr hGt =>
          have hPowLe : 256 ^ (ry.length + 1) ≤ 256 ^ rx.length :=
            Nat.pow_le_pow_right (by decide) hGt
          omega
  have hFixX := toFixedBE_evalBE (bx :: rx) hOctX
  have hFixY := toFixedBE_evalBE (by0 :: ry) hOctY
  rw [← hFixX, ← hFixY, hLenEq, hEq]

def IsMinimalPosDerBody (body : List Nat) : Prop :=
  (∀ b ∈ body, b < 256) ∧
  1 ≤ body.length ∧ body.length ≤ 33 ∧
  match body with
  | [] => False
  | 0 :: [] => False
  | 0 :: b1 :: _ => 128 ≤ b1
  | b0 :: _ => 0 < b0 ∧ b0 < 128

def encodeDerIntBody (x : Nat) : List Nat :=
  let mag := stripLeadingZeros (toFixedBE 32 x)
  match mag with
  | [] => [0]
  | b0 :: rest => if 128 ≤ b0 then 0 :: b0 :: rest else b0 :: rest

/-- Lemma 3 (Part A — Validity & Exact Value): Every `x` with `0 < x < 2^256` maps to a minimal
    positive signed DER integer body in `1..33` octets evaluating back to `x`. -/
theorem lemma3_encode_valid (x : Nat) (hPos : 0 < x) (hLt : x < 256 ^ 32) :
    IsMinimalPosDerBody (encodeDerIntBody x) ∧ evalBE (encodeDerIntBody x) = x := by
  have hEval32 : evalBE (toFixedBE 32 x) = x := evalBE_toFixedBE 32 x hLt
  have hPos32 : 0 < evalBE (toFixedBE 32 x) := by rw [hEval32]; exact hPos
  obtain ⟨b0, rest, hStrip, hb0Pos⟩ := stripLeadingZeros_nonempty_head_pos (toFixedBE 32 x) hPos32
  have hLenStrip : (b0 :: rest).length ≤ 32 := by
    rw [← hStrip]
    calc (stripLeadingZeros (toFixedBE 32 x)).length
        ≤ (toFixedBE 32 x).length := stripLeadingZeros_length_le _
      _ = 32 := toFixedBE_length 32 x
  have hOctStrip : ∀ b ∈ (b0 :: rest), b < 256 := by
    rw [← hStrip]
    exact stripLeadingZeros_all_octets _ (toFixedBE_all_octets 32 x hLt)
  have hValStrip : evalBE (b0 :: rest) = x := by
    rw [← hStrip, evalBE_stripLeadingZeros, hEval32]
  unfold encodeDerIntBody
  dsimp only
  rw [hStrip]
  by_cases hHigh : 128 ≤ b0
  · simp only [hHigh, ↓reduceIte]
    refine ⟨⟨?_, ?_, ?_, hHigh⟩, ?_⟩
    · intro b hb
      simp at hb
      cases hb with
      | inl h0 => subst h0; decide
      | inr hIn => exact hOctStrip b (by simp [hIn])
    · simp
    · simp at hLenStrip ⊢; omega
    · simp only [evalBE, Nat.zero_mul, Nat.zero_add]
      exact hValStrip
  · simp only [hHigh, ↓reduceIte]
    refine ⟨⟨hOctStrip, by simp, by simp at hLenStrip ⊢; omega, ?_⟩, hValStrip⟩
    cases b0 with
    | zero => omega
    | succ b0' => exact ⟨by omega, by omega⟩

/-- Lemma 3 (Part B — Uniqueness): Every minimal positive DER integer body with value `< 2^256`
    equals `encodeDerIntBody (evalBE body)`. -/
theorem lemma3_unique_integer_body (body : List Nat)
    (hMin : IsMinimalPosDerBody body) (hLt : evalBE body < 256 ^ 32) :
    encodeDerIntBody (evalBE body) = body := by
  rcases hMin with ⟨hOct, _, _, hShape⟩
  cases body with
  | nil => cases hShape
  | cons b0 rest =>
      cases b0 with
      | zero =>
          cases rest with
          | nil => cases hShape
          | cons b1 tail =>
              have hb1 : 128 ≤ b1 := hShape
              have hVal : evalBE (0 :: b1 :: tail) = evalBE (b1 :: tail) := by
                simp [evalBE]
              have hLt1 : evalBE (b1 :: tail) < 256 ^ 32 := hVal ▸ hLt
              have hOct1 : ∀ b ∈ (b1 :: tail), b < 256 := fun b hb => hOct b (by simp [hb])
              have hEval32 : evalBE (toFixedBE 32 (evalBE (b1 :: tail))) = evalBE (b1 :: tail) :=
                evalBE_toFixedBE 32 _ hLt1
              have hPos1 : 0 < evalBE (b1 :: tail) := by
                unfold evalBE
                have hPowPos : 0 < 256 ^ tail.length := Nat.pow_pos (by decide)
                have hMulPos : 0 < b1 * (256 ^ tail.length) := Nat.mul_pos (by omega) hPowPos
                omega
              have hPos32 : 0 < evalBE (toFixedBE 32 (evalBE (b1 :: tail))) := by
                rw [hEval32]; exact hPos1
              obtain ⟨c0, crest, hStrip, hc0Pos⟩ :=
                stripLeadingZeros_nonempty_head_pos (toFixedBE 32 (evalBE (b1 :: tail))) hPos32
              have hOctC : ∀ b ∈ (c0 :: crest), b < 256 := by
                rw [← hStrip]
                exact stripLeadingZeros_all_octets _ (toFixedBE_all_octets 32 _ hLt1)
              have hValC : evalBE (c0 :: crest) = evalBE (b1 :: tail) := by
                rw [← hStrip, evalBE_stripLeadingZeros, hEval32]
              have hMagEq : c0 :: crest = b1 :: tail :=
                evalBE_pos_head_unique c0 crest b1 tail hOctC hOct1 hc0Pos (by omega) hValC
              unfold encodeDerIntBody
              dsimp only
              rw [hVal, hStrip, hMagEq]
              simp [hb1]
      | succ b0' =>
          rcases hShape with ⟨_, hb0Lt⟩
          have hEval32 : evalBE (toFixedBE 32 (evalBE ((b0' + 1) :: rest))) = evalBE ((b0' + 1) :: rest) :=
            evalBE_toFixedBE 32 _ hLt
          have hPos : 0 < evalBE ((b0' + 1) :: rest) := by
            unfold evalBE
            have hPowPos : 0 < 256 ^ rest.length := Nat.pow_pos (by decide)
            have hMulPos : 0 < (b0' + 1) * (256 ^ rest.length) := Nat.mul_pos (by omega) hPowPos
            omega
          have hPos32 : 0 < evalBE (toFixedBE 32 (evalBE ((b0' + 1) :: rest))) := by
            rw [hEval32]; exact hPos
          obtain ⟨c0, crest, hStrip, hc0Pos⟩ :=
            stripLeadingZeros_nonempty_head_pos (toFixedBE 32 (evalBE ((b0' + 1) :: rest))) hPos32
          have hOctC : ∀ b ∈ (c0 :: crest), b < 256 := by
            rw [← hStrip]
            exact stripLeadingZeros_all_octets _ (toFixedBE_all_octets 32 _ hLt)
          have hValC : evalBE (c0 :: crest) = evalBE ((b0' + 1) :: rest) := by
            rw [← hStrip, evalBE_stripLeadingZeros, hEval32]
          have hMagEq : c0 :: crest = (b0' + 1) :: rest :=
            evalBE_pos_head_unique c0 crest (b0' + 1) rest hOctC hOct hc0Pos (by omega) hValC
          unfold encodeDerIntBody
          dsimp only
          rw [hStrip, hMagEq]
          have hNotHigh : ¬ (128 ≤ b0' + 1) := by omega
          simp [hNotHigh]

def IsValidP1363 (n : Nat) (raw : List Nat) : Prop :=
  raw.length = 64 ∧ (∀ b ∈ raw, b < 256) ∧
  0 < evalBE (raw.take 32) ∧ evalBE (raw.take 32) < n ∧
  0 < evalBE (raw.drop 32) ∧ evalBE (raw.drop 32) < n

def IsValidDerSig (n : Nat) (der : List Nat) : Prop :=
  ∃ b1 b2 : List Nat,
    IsMinimalPosDerBody b1 ∧ IsMinimalPosDerBody b2 ∧
    0 < evalBE b1 ∧ evalBE b1 < n ∧
    0 < evalBE b2 ∧ evalBE b2 < n ∧
    der = [0x30, 4 + b1.length + b2.length, 0x02, b1.length] ++ b1 ++ [0x02, b2.length] ++ b2

def encodeP1363ToDer (raw : List Nat) : List Nat :=
  let b1 := encodeDerIntBody (evalBE (raw.take 32))
  let b2 := encodeDerIntBody (evalBE (raw.drop 32))
  [0x30, 4 + b1.length + b2.length, 0x02, b1.length] ++ b1 ++ [0x02, b2.length] ++ b2

def checkMinimalBodyBool (body : List Nat) : Bool :=
  decide ((∀ b ∈ body, b < 256) ∧ 1 ≤ body.length ∧ body.length ≤ 33) &&
  match body with
  | [] => false
  | 0 :: [] => false
  | 0 :: b1 :: _ => decide (128 ≤ b1)
  | b0 :: _ => decide (0 < b0 ∧ b0 < 128)

def decodeDerToP1363 (n : Nat) (der : List Nat) : Option (List Nat) :=
  match der with
  | 0x30 :: seqLen :: 0x02 :: len1 :: rest =>
      let b1 := rest.take len1
      match rest.drop len1 with
      | 0x02 :: len2 :: b2 =>
          if b1.length = len1 ∧ b2.length = len2 ∧ seqLen = 4 + len1 + len2 ∧
             checkMinimalBodyBool b1 = true ∧ checkMinimalBodyBool b2 = true then
            let r := evalBE b1
            let s := evalBE b2
            if 0 < r ∧ r < n ∧ 0 < s ∧ s < n then
              some (toFixedBE 32 r ++ toFixedBE 32 s)
            else none
          else none
      | _ => none
  | _ => none

theorem checkMinimalBodyBool_iff (body : List Nat) :
    checkMinimalBodyBool body = true ↔ IsMinimalPosDerBody body := by
  unfold checkMinimalBodyBool IsMinimalPosDerBody
  cases body with
  | nil => simp
  | cons b0 rest =>
      cases b0 with
      | zero =>
          cases rest with
          | nil => simp
          | cons b1 tail =>
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
                     fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
      | succ b0' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
                 fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩

theorem decodeDer_of_canonical (n : Nat) (b1 b2 : List Nat)
    (hMin1 : IsMinimalPosDerBody b1) (hMin2 : IsMinimalPosDerBody b2)
    (hrPos : 0 < evalBE b1) (hrLtN : evalBE b1 < n)
    (hsPos : 0 < evalBE b2) (hsLtN : evalBE b2 < n) :
    decodeDerToP1363 n ([0x30, 4 + b1.length + b2.length, 0x02, b1.length] ++ b1 ++ [0x02, b2.length] ++ b2) =
    some (toFixedBE 32 (evalBE b1) ++ toFixedBE 32 (evalBE b2)) := by
  have hShape :
      [0x30, 4 + b1.length + b2.length, 0x02, b1.length] ++ b1 ++ [0x02, b2.length] ++ b2 =
      0x30 :: (4 + b1.length + b2.length) :: 0x02 :: b1.length :: (b1 ++ (0x02 :: b2.length :: b2)) := by
    simp [List.append_assoc]
  rw [hShape]
  unfold decodeDerToP1363
  have hTake : (b1 ++ (0x02 :: b2.length :: b2)).take b1.length = b1 := by simp
  have hDrop : (b1 ++ (0x02 :: b2.length :: b2)).drop b1.length = 0x02 :: b2.length :: b2 := by simp
  simp only [hTake, hDrop]
  have hChk1 : checkMinimalBodyBool b1 = true := (checkMinimalBodyBool_iff b1).mpr hMin1
  have hChk2 : checkMinimalBodyBool b2 = true := (checkMinimalBodyBool_iff b2).mpr hMin2
  have hC1 : b1.length = b1.length ∧ b2.length = b2.length ∧
      4 + b1.length + b2.length = 4 + b1.length + b2.length ∧
      checkMinimalBodyBool b1 = true ∧ checkMinimalBodyBool b2 = true :=
    ⟨rfl, rfl, rfl, hChk1, hChk2⟩
  have hC2 : 0 < evalBE b1 ∧ evalBE b1 < n ∧ 0 < evalBE b2 ∧ evalBE b2 < n :=
    ⟨hrPos, hrLtN, hsPos, hsLtN⟩
  simp [hC1, hC2]

/-- Theorem 1 (Typed P1363–DER Bijection, Length Bounds 8..72, and 0x30 Leading-Byte Safety). -/
theorem theorem1_p1363_der_bijection (n : Nat) (hn : n ≤ 256 ^ 32) :
    (∀ raw, IsValidP1363 n raw →
      IsValidDerSig n (encodeP1363ToDer raw) ∧
      8 ≤ (encodeP1363ToDer raw).length ∧ (encodeP1363ToDer raw).length ≤ 72 ∧
      decodeDerToP1363 n (encodeP1363ToDer raw) = some raw) ∧
    (∀ der, IsValidDerSig n der →
      ∃ raw, IsValidP1363 n raw ∧ decodeDerToP1363 n der = some raw ∧ encodeP1363ToDer raw = der) := by
  constructor
  · intro raw hRaw
    rcases hRaw with ⟨hLen64, hOctRaw, hrPos, hrLtN, hsPos, hsLtN⟩
    have hrLt32 : evalBE (raw.take 32) < 256 ^ 32 := Nat.lt_of_lt_of_le hrLtN hn
    have hsLt32 : evalBE (raw.drop 32) < 256 ^ 32 := Nat.lt_of_lt_of_le hsLtN hn
    obtain ⟨hMin1, hVal1⟩ := lemma3_encode_valid (evalBE (raw.take 32)) hrPos hrLt32
    obtain ⟨hMin2, hVal2⟩ := lemma3_encode_valid (evalBE (raw.drop 32)) hsPos hsLt32
    have hB1Pos : 0 < evalBE (encodeDerIntBody (evalBE (raw.take 32))) := by rw [hVal1]; exact hrPos
    have hB1LtN : evalBE (encodeDerIntBody (evalBE (raw.take 32))) < n := by rw [hVal1]; exact hrLtN
    have hB2Pos : 0 < evalBE (encodeDerIntBody (evalBE (raw.drop 32))) := by rw [hVal2]; exact hsPos
    have hB2LtN : evalBE (encodeDerIntBody (evalBE (raw.drop 32))) < n := by rw [hVal2]; exact hsLtN
    have hL1Min : 1 ≤ (encodeDerIntBody (evalBE (raw.take 32))).length := hMin1.2.1
    have hL1Max : (encodeDerIntBody (evalBE (raw.take 32))).length ≤ 33 := hMin1.2.2.1
    have hL2Min : 1 ≤ (encodeDerIntBody (evalBE (raw.drop 32))).length := hMin2.2.1
    have hL2Max : (encodeDerIntBody (evalBE (raw.drop 32))).length ≤ 33 := hMin2.2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨_, _, hMin1, hMin2, hB1Pos, hB1LtN, hB2Pos, hB2LtN, rfl⟩
    · unfold encodeP1363ToDer
      dsimp only
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · unfold encodeP1363ToDer
      dsimp only
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · unfold encodeP1363ToDer
      dsimp only
      rw [decodeDer_of_canonical n _ _ hMin1 hMin2 hB1Pos hB1LtN hB2Pos hB2LtN, hVal1, hVal2]
      have hLenTake : (raw.take 32).length = 32 := by simp [hLen64]
      have hLenDrop : (raw.drop 32).length = 32 := by simp [hLen64]
      have hOctTake : ∀ b ∈ raw.take 32, b < 256 := fun b hb => hOctRaw b (List.mem_of_mem_take hb)
      have hOctDrop : ∀ b ∈ raw.drop 32, b < 256 := fun b hb => hOctRaw b (List.mem_of_mem_drop hb)
      have hFix1 := toFixedBE_evalBE (raw.take 32) hOctTake
      have hFix2 := toFixedBE_evalBE (raw.drop 32) hOctDrop
      rw [hLenTake] at hFix1
      rw [hLenDrop] at hFix2
      rw [hFix1, hFix2, List.take_append_drop 32 raw]
  · intro der hDer
    rcases hDer with ⟨b1, b2, hMin1, hMin2, hrPos, hrLtN, hsPos, hsLtN, hDerEq⟩
    have hrLt32 : evalBE b1 < 256 ^ 32 := Nat.lt_of_lt_of_le hrLtN hn
    have hsLt32 : evalBE b2 < 256 ^ 32 := Nat.lt_of_lt_of_le hsLtN hn
    let raw := toFixedBE 32 (evalBE b1) ++ toFixedBE 32 (evalBE b2)
    have hTakeRaw : raw.take 32 = toFixedBE 32 (evalBE b1) := by
      have hL : (toFixedBE 32 (evalBE b1)).length = 32 := toFixedBE_length 32 _
      simp [raw, hL]
    have hDropRaw : raw.drop 32 = toFixedBE 32 (evalBE b2) := by
      have hL : (toFixedBE 32 (evalBE b1)).length = 32 := toFixedBE_length 32 _
      simp [raw, hL]
    have hEvalTake : evalBE (raw.take 32) = evalBE b1 := by
      rw [hTakeRaw]; exact evalBE_toFixedBE 32 _ hrLt32
    have hEvalDrop : evalBE (raw.drop 32) = evalBE b2 := by
      rw [hDropRaw]; exact evalBE_toFixedBE 32 _ hsLt32
    have hRawValid : IsValidP1363 n raw := by
      refine ⟨by simp [raw, toFixedBE_length], ?_, ?_⟩
      · intro b hb
        simp [raw] at hb
        cases hb with
        | inl h1 => exact toFixedBE_all_octets 32 (evalBE b1) hrLt32 b h1
        | inr h2 => exact toFixedBE_all_octets 32 (evalBE b2) hsLt32 b h2
      · rw [hEvalTake, hEvalDrop]
        exact ⟨hrPos, hrLtN, hsPos, hsLtN⟩
    have hDecDer : decodeDerToP1363 n der = some raw := by
      rw [hDerEq]
      exact decodeDer_of_canonical n b1 b2 hMin1 hMin2 hrPos hrLtN hsPos hsLtN
    have hEncRaw : encodeP1363ToDer raw = der := by
      unfold encodeP1363ToDer
      dsimp only
      rw [hEvalTake, hEvalDrop,
          lemma3_unique_integer_body b1 hMin1 hrLt32,
          lemma3_unique_integer_body b2 hMin2 hsLt32,
          hDerEq]
    exact ⟨raw, hRawValid, hDecDer, hEncRaw⟩

/-- Explicit witness confirming `0x30`-leading 64-byte P1363 inputs round-trip cleanly AND
    that total DER length `64` is explicitly realized in `D`! -/
theorem theorem1_0x30_prefix_and_64byte_der_witnesses :
    let raw30 := (0x30 :: List.replicate 31 1) ++ List.replicate 32 2
    let rawExact64 := (List.replicate 3 0 ++ List.replicate 29 1) ++ (List.replicate 3 0 ++ List.replicate 29 2)
    raw30.head? = some 0x30 ∧ raw30.length = 64 ∧
    decodeDerToP1363 (256 ^ 32) (encodeP1363ToDer raw30) = some raw30 ∧
    rawExact64.length = 64 ∧ (encodeP1363ToDer rawExact64).length = 64 := by
  decide

/-! ## Section 5: Candidate Gestures under Sampled Noise — Lemma 4 & Theorem 2 -/

structure SchmittState where
  gate      : Bool
  riseStart : Option Nat
  fallStart : Option Nat
  firstEnd  : Option Nat
deriving DecidableEq

def emptySchmitt : SchmittState :=
  { gate := false, riseStart := none, fallStart := none, firstEnd := none }

structure SampleTriple where
  tMs  : Nat
  amp  : Nat
  area : Nat

def schmittStep (delta : Nat) (st : SchmittState) (s : SampleTriple) : SchmittState :=
  if 800 ≤ s.area then
    emptySchmitt
  else if st.gate = false then
    if 680 ≤ s.amp then
      let r0 := match st.riseStart with | some t0 => t0 | none => s.tMs
      if delta ≤ s.tMs - r0 then
        { st with gate := true, riseStart := none, fallStart := none }
      else
        { st with riseStart := some r0, fallStart := none }
    else
      { st with riseStart := none, fallStart := none }
  else
    if s.amp ≤ 420 then
      let f0 := match st.fallStart with | some t0 => t0 | none => s.tMs
      if delta ≤ s.tMs - f0 then
        { st with gate := false, riseStart := none, fallStart := none, firstEnd := some s.tMs }
      else
        { st with fallStart := some f0, riseStart := none }
    else
      { st with riseStart := none, fallStart := none }

theorem lemma4_dead_band_preserves_gate (delta : Nat) (st : SchmittState) (s : SampleTriple)
    (hArea : s.area < 800) (hLow : 420 < s.amp) (hHigh : s.amp < 680) :
    (schmittStep delta st s).gate = st.gate ∧
    (schmittStep delta st s).riseStart = none ∧
    (schmittStep delta st s).fallStart = none := by
  have h1 : ¬ (800 ≤ s.area) := by omega
  have h2 : ¬ (680 ≤ s.amp) := by omega
  have h3 : ¬ (s.amp ≤ 420) := by omega
  cases hG : st.gate <;> simp [schmittStep, h1, h2, h3, hG]

theorem theorem2_palm_resets_completely (delta : Nat) (st : SchmittState) (s : SampleTriple)
    (hPalm : 800 ≤ s.area) :
    schmittStep delta st s = emptySchmitt := by
  simp [schmittStep, hPalm]

theorem theorem2_sub_delta_never_opens (delta : Nat) (hDeltaPos : 0 < delta)
    (st : SchmittState) (s : SampleTriple)
    (hClosed : st.gate = false)
    (hShort : ∀ t0, st.riseStart = some t0 → s.tMs - t0 < delta) :
    (schmittStep delta st s).gate = false := by
  unfold schmittStep
  by_cases hPalm : 800 ≤ s.area
  · simp [hPalm, emptySchmitt]
  · simp only [hPalm, ↓reduceIte, hClosed]
    by_cases hHigh : 680 ≤ s.amp
    · simp only [hHigh, ↓reduceIte]
      cases hRise : st.riseStart with
      | none =>
          have hNe0 : delta ≠ 0 := by omega
          simp [hNe0]
      | some t0 =>
          have hLt : s.tMs - t0 < delta := hShort t0 hRise
          have hNotLe : ¬ (delta ≤ s.tMs - t0) := by omega
          simp [hNotLe]
    · simp [hHigh]

def runSchmitt (delta : Nat) : SchmittState → List SampleTriple → SchmittState
  | st, [] => st
  | st, s :: ss => runSchmitt delta (schmittStep delta st s) ss

/-- Timestamp-guarded Schmitt update implementing Note 0001 Section 5's two stream hygiene rules:
    (1) Non-increasing timestamps (`s.tMs <= tPrev`) clear `SchmittState` to `emptySchmitt` and discard the sample.
    (2) Sample gaps exceeding `maxGapMs` (`> 40 ms` dropout) reset `SchmittState` to `emptySchmitt` before step evaluation. -/
def schmittTimedStep (delta maxGapMs : Nat) (lastSampleMs : Option Nat)
    (st : SchmittState) (s : SampleTriple) : Option Nat × SchmittState :=
  match lastSampleMs with
  | none => (some s.tMs, schmittStep delta st s)
  | some tPrev =>
      if s.tMs ≤ tPrev then
        (some tPrev, emptySchmitt)
      else if maxGapMs < s.tMs - tPrev then
        (some s.tMs, schmittStep delta emptySchmitt s)
      else
        (some s.tMs, schmittStep delta st s)

theorem theorem2_nonincreasing_timestamp_ignored
    (delta maxGapMs tPrev : Nat) (st : SchmittState) (s : SampleTriple)
    (hNonInc : s.tMs ≤ tPrev) :
    schmittTimedStep delta maxGapMs (some tPrev) st s = (some tPrev, emptySchmitt) := by
  unfold schmittTimedStep
  simp [hNonInc]

theorem theorem2_gap_over_40ms_resets_gate
    (delta tPrev : Nat) (hDeltaPos : 0 < delta)
    (st : SchmittState) (s : SampleTriple)
    (hGap : 40 < s.tMs - tPrev) :
    (schmittTimedStep delta 40 (some tPrev) st s).1 = some s.tMs ∧
    (schmittTimedStep delta 40 (some tPrev) st s).2.gate = false := by
  have hInc : ¬ (s.tMs ≤ tPrev) := by omega
  unfold schmittTimedStep
  simp only [hInc, ↓reduceIte, hGap]
  exact ⟨trivial, theorem2_sub_delta_never_opens delta hDeltaPos emptySchmitt s rfl (fun _ h => by cases h)⟩

theorem theorem2_single_tick_spikes_never_open (delta : Nat) :
    ∀ (samples : List SampleTriple) (st : SchmittState),
      st.gate = false → st.riseStart = none →
      (∀ s ∈ samples, 800 ≤ s.area ∨ s.amp < 680) →
      (runSchmitt delta st samples).gate = false := by
  intro samples
  induction samples with
  | nil => intro st hG _ _; exact hG
  | cons s ss ih =>
      intro st hG _ hCond
      have hs := hCond s (by simp)
      have hss : ∀ x ∈ ss, 800 ≤ x.area ∨ x.amp < 680 := fun x hx => hCond x (by simp [hx])
      cases hs with
      | inl hPalm =>
          rw [runSchmitt, theorem2_palm_resets_completely delta st s hPalm]
          exact ih emptySchmitt rfl rfl hss
      | inr hBelow =>
          by_cases hPalm2 : 800 ≤ s.area
          · rw [runSchmitt, theorem2_palm_resets_completely delta st s hPalm2]
            exact ih emptySchmitt rfl rfl hss
          · have hNotHigh : ¬ (680 ≤ s.amp) := by omega
            have hNext : schmittStep delta st s = { st with riseStart := none, fallStart := none } := by
              simp [schmittStep, hPalm2, hG, hNotHigh]
            rw [runSchmitt, hNext]
            exact ih _ hG rfl hss

inductive SeparatedBy (delta : Nat) : List Nat → Prop
  | nil : SeparatedBy delta []
  | single (t : Nat) : SeparatedBy delta [t]
  | cons (t1 t2 : Nat) (rest : List Nat) :
      t1 + delta ≤ t2 → SeparatedBy delta (t2 :: rest) → SeparatedBy delta (t1 :: t2 :: rest)

def spanOf : List Nat → Nat
  | [] => 0
  | [_] => 0
  | t1 :: t2 :: rest => (t2 - t1) + spanOf (t2 :: rest)

theorem separated_span_lower_bound (delta : Nat) (ts : List Nat) (hSep : SeparatedBy delta ts) :
    (ts.length - 1) * delta ≤ spanOf ts := by
  induction hSep with
  | nil => simp [spanOf]
  | single _ => simp [spanOf]
  | cons t1 t2 rest hLe _ ih =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      unfold spanOf
      have hMul : (rest.length + 1) * delta = rest.length * delta + delta := Nat.succ_mul rest.length delta
      have hRestLen : (t2 :: rest).length - 1 = rest.length := rfl
      rw [hRestLen] at ih
      omega

theorem theorem2_transition_count_bound (delta T : Nat) (hDelta : 0 < delta)
    (ts : List Nat) (hSep : SeparatedBy delta ts) (hSpan : spanOf ts ≤ T) :
    ts.length ≤ 1 + T / delta := by
  cases ts with
  | nil => simp
  | cons t0 rest =>
      have hLow := separated_span_lower_bound delta (t0 :: rest) hSep
      simp only [List.length_cons, Nat.add_sub_cancel] at hLow
      have hLeT : rest.length * delta ≤ T := Nat.le_trans hLow hSpan
      have hDiv : rest.length ≤ T / delta := (Nat.le_div_iff_mul_le hDelta).mpr hLeT
      simp only [List.length_cons]
      omega

/-! ## Section 6: Offscreen Rendering and Inspection — Hidden 0-Byte Accounting & Lemma 5 -/

abbrev RGB24 := UInt8 × UInt8 × UInt8

inductive OsrfPacket (nPixels : Nat) where
  | hidden   : OsrfPacket nPixels
  | fullSync : (Fin nPixels → RGB24) → OsrfPacket nPixels
  | deltaRun : List (Fin nPixels × RGB24) → OsrfPacket nPixels

def packetWireBytes {nPixels : Nat} (W H mRuns areaSum : Nat) : OsrfPacket nPixels → Nat
  | .hidden     => 0
  | .fullSync _ => 28 + 3 * W * H
  | .deltaRun _ => 20 + 8 * mRuns + 3 * areaSum

theorem hidden_ticks_emit_zero_bytes {nPixels : Nat} (W H mRuns areaSum : Nat) (k : Nat) :
    ((List.replicate k (OsrfPacket.hidden (nPixels := nPixels))).map
      (packetWireBytes W H mRuns areaSum)).sum = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.map_cons, List.sum_cons, packetWireBytes, Nat.zero_add, ih]

def applyUpdates {n : Nat} (base : Fin n → RGB24) : List (Fin n × RGB24) → (Fin n → RGB24)
  | [] => base
  | (idx, px) :: rest =>
      let next := fun q => if q = idx then px else base q
      applyUpdates next rest

theorem applyUpdates_preserves_unlisted {n : Nat} (base : Fin n → RGB24)
    (ups : List (Fin n × RGB24)) (q : Fin n) (hNotIn : ∀ v, (q, v) ∉ ups) :
    applyUpdates base ups q = base q := by
  induction ups generalizing base with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨idx, px⟩
      have hNe : q ≠ idx := by
        intro hEq; subst hEq
        exact hNotIn px (by simp)
      have hTl : ∀ v, (q, v) ∉ tl := fun v hv => hNotIn v (by simp [hv])
      unfold applyUpdates
      rw [ih _ hTl]
      simp [hNe]

theorem applyUpdates_sets_unique_entry {n : Nat} (base : Fin n → RGB24)
    (ups : List (Fin n × RGB24)) (q : Fin n) (px : RGB24)
    (hMem : (q, px) ∈ ups)
    (hUniqueKey : ups.Pairwise (fun a b => a.1 ≠ b.1)) :
    applyUpdates base ups q = px := by
  induction ups generalizing base with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨idx, v⟩
      rcases List.pairwise_cons.mp hUniqueKey with ⟨hNotAfter, hPwTl⟩
      simp at hMem
      cases hMem with
      | inl hHead =>
          rcases hHead with ⟨hEqIdx, hEqVal⟩
          subst hEqIdx; subst hEqVal
          unfold applyUpdates
          have hNoneInTl : ∀ w, (q, w) ∉ tl := by
            intro w hw
            exact hNotAfter (q, w) hw rfl
          rw [applyUpdates_preserves_unlisted _ tl q hNoneInTl]
          simp
      | inr hTail =>
          unfold applyUpdates
          exact ih _ hTail hPwTl

def ValidDamagePacket {n : Nat} (prev curr : Fin n → RGB24) : OsrfPacket n → Prop
  | .hidden => False
  | .fullSync img => ∀ p, img p = curr p
  | .deltaRun ups =>
      ups.Pairwise (fun a b => a.1 ≠ b.1) ∧
      (∀ p v, (p, v) ∈ ups → v = curr p) ∧
      (∀ p, curr p ≠ prev p → (p, curr p) ∈ ups)

def decodePacket {n : Nat} (reconPrev : Fin n → RGB24) : OsrfPacket n → (Fin n → RGB24)
  | .hidden       => reconPrev
  | .fullSync img => img
  | .deltaRun ups => applyUpdates reconPrev ups

theorem lemma5_step_reconstruction {n : Nat}
    (prev curr reconPrev : Fin n → RGB24) (pkt : OsrfPacket n)
    (hSync : ∀ p, reconPrev p = prev p)
    (hValid : ValidDamagePacket prev curr pkt) :
    ∀ p, decodePacket reconPrev pkt p = curr p := by
  cases pkt with
  | hidden => cases hValid
  | fullSync img =>
      intro p
      exact hValid p
  | deltaRun ups =>
      rcases hValid with ⟨hPw, hSound, hComplete⟩
      intro p
      simp only [decodePacket]
      by_cases hChanged : curr p = prev p
      · by_cases hIn : ∃ v, (p, v) ∈ ups
        · rcases hIn with ⟨v, hv⟩
          have hvEq := hSound p v hv
          subst hvEq
          exact applyUpdates_sets_unique_entry reconPrev ups p (curr p) hv hPw
        · have hNotIn : ∀ v, (p, v) ∉ ups := fun v hv => hIn ⟨v, hv⟩
          rw [applyUpdates_preserves_unlisted reconPrev ups p hNotIn, hSync p, hChanged]
      · have hMem := hComplete p hChanged
        exact applyUpdates_sets_unique_entry reconPrev ups p (curr p) hMem hPw

inductive ValidVisibleStream {n : Nat} : (Fin n → RGB24) → List (OsrfPacket n × (Fin n → RGB24)) → Prop
  | nil (f : Fin n → RGB24) : ValidVisibleStream f []
  | cons (prev curr : Fin n → RGB24) (pkt : OsrfPacket n) (rest : List (OsrfPacket n × (Fin n → RGB24))) :
      ValidDamagePacket prev curr pkt →
      ValidVisibleStream curr rest →
      ValidVisibleStream prev ((pkt, curr) :: rest)

theorem lemma5_inductive_stream_reconstruction {n : Nat}
    (initActual : Fin n → RGB24)
    (stream : List (OsrfPacket n × (Fin n → RGB24)))
    (hStream : ValidVisibleStream initActual stream) :
    ∀ (acc : Fin n → RGB24), (∀ p, acc p = initActual p) →
      ∀ p, (stream.foldl (fun r step => decodePacket r step.1) acc) p =
           (stream.foldl (fun _ step => step.2) initActual) p := by
  induction hStream with
  | nil _ =>
      intro acc hAcc p
      exact hAcc p
  | cons prev curr pkt rest hPkt _ ih =>
      intro acc hAcc p
      simp only [List.foldl]
      have hNext : ∀ q, decodePacket acc pkt q = curr q :=
        lemma5_step_reconstruction prev curr acc pkt hAcc hPkt
      exact ih (decodePacket acc pkt) hNext p

/-! ## Section 7: Capability-Aware Runtime Selection — Algorithm 1 & Lemma 6 -/

def selectRuntimeLoop {R : Type} (phi : R → Bool) (u : R → Int) :
    Option (R × Int) → List R → Option (R × Int)
  | best, [] => best
  | best, r :: rs =>
      if phi r = false then
        selectRuntimeLoop phi u best rs
      else
        let v := u r
        let nextBest :=
          match best with
          | none => some (r, v)
          | some (b, z) => if v > z then some (r, v) else some (b, z)
        selectRuntimeLoop phi u nextBest rs

def selectRuntime {R : Type} (catalog : List R) (phi : R → Bool) (u : R → Int) : Option R :=
  (selectRuntimeLoop phi u none catalog).map Prod.fst

theorem selectRuntimeLoop_spec {R : Type} (phi : R → Bool) (u : R → Int)
    (catalog : List R) (best : Option (R × Int)) :
    (match best with
      | none => True
      | some (b, z) => phi b = true ∧ z = u b) →
    match selectRuntimeLoop phi u best catalog with
    | none => best = none ∧ ∀ r ∈ catalog, phi r = false
    | some (bOut, zOut) =>
        phi bOut = true ∧ zOut = u bOut ∧
        (∀ r ∈ catalog, phi r = true → u r ≤ zOut) ∧
        (match best with
          | none => bOut ∈ catalog
          | some (bIn, zIn) => zIn ≤ zOut ∧ (bOut = bIn ∨ (bOut ∈ catalog ∧ zIn < zOut))) := by
  induction catalog generalizing best with
  | nil =>
      intro hInv
      unfold selectRuntimeLoop
      cases best with
      | none => simp
      | some bz =>
          rcases bz with ⟨b, z⟩
          rcases hInv with ⟨hPhi, hZ⟩
          refine ⟨hPhi, hZ, ?_, ⟨Int.le_refl z, Or.inl rfl⟩⟩
          intro r hr; cases hr
  | cons r rs ih =>
      intro hInv
      unfold selectRuntimeLoop
      by_cases hInfeas : phi r = false
      · simp only [hInfeas, ↓reduceIte]
        have res := ih best hInv
        cases hOut : selectRuntimeLoop phi u best rs with
        | none =>
            rw [hOut] at res
            refine ⟨res.1, ?_⟩
            intro x hx
            simp at hx
            cases hx with
            | inl hEq => subst hEq; exact hInfeas
            | inr hTail => exact res.2 x hTail
        | some bzOut =>
            rcases bzOut with ⟨bOut, zOut⟩
            rw [hOut] at res
            rcases res with ⟨hPhiOut, hZOut, hMaxRs, hRel⟩
            refine ⟨hPhiOut, hZOut, ?_, ?_⟩
            · intro x hx
              simp at hx
              cases hx with
              | inl hEq => subst hEq; intro hTrue; rw [hInfeas] at hTrue; cases hTrue
              | inr hTail => exact hMaxRs x hTail
            · cases best with
              | none => exact List.mem_cons_of_mem r hRel
              | some bzIn =>
                  rcases bzIn with ⟨bIn, zIn⟩
                  rcases hRel with ⟨hLe, hOr⟩
                  refine ⟨hLe, ?_⟩
                  cases hOr with
                  | inl hEq => exact Or.inl hEq
                  | inr hMem => exact Or.inr ⟨List.mem_cons_of_mem r hMem.1, hMem.2⟩
      · have hFeas : phi r = true := by cases h : phi r <;> simp_all
        simp only [hInfeas]
        cases best with
        | none =>
            have res := ih (some (r, u r)) ⟨hFeas, rfl⟩
            cases hOut : selectRuntimeLoop phi u (some (r, u r)) rs with
            | none => rw [hOut] at res; cases res.1
            | some bzOut =>
                rcases bzOut with ⟨bOut, zOut⟩
                rw [hOut] at res
                rcases res with ⟨hPhiOut, hZOut, hMaxRs, hLeR, hOr⟩
                refine ⟨hPhiOut, hZOut, ?_, ?_⟩
                · intro x hx
                  simp at hx
                  cases hx with
                  | inl hEq => subst hEq; intro _; exact hLeR
                  | inr hTail => exact hMaxRs x hTail
                · cases hOr with
                  | inl hEq => subst hEq; simp
                  | inr hMem => exact List.mem_cons_of_mem r hMem.1
        | some bzIn =>
            rcases bzIn with ⟨bIn, zIn⟩
            rcases hInv with ⟨hPhiIn, hZIn⟩
            by_cases hGt : u r > zIn
            · simp only [hGt, ↓reduceIte]
              have res := ih (some (r, u r)) ⟨hFeas, rfl⟩
              cases hOut : selectRuntimeLoop phi u (some (r, u r)) rs with
              | none => rw [hOut] at res; cases res.1
              | some bzOut =>
                  rcases bzOut with ⟨bOut, zOut⟩
                  rw [hOut] at res
                  rcases res with ⟨hPhiOut, hZOut, hMaxRs, hLeR, hOr⟩
                  refine ⟨hPhiOut, hZOut, ?_, ⟨by omega, ?_⟩⟩
                  · intro x hx
                    simp at hx
                    cases hx with
                    | inl hEq => subst hEq; intro _; exact hLeR
                    | inr hTail => exact hMaxRs x hTail
                  · cases hOr with
                    | inl hEq => subst hEq; exact Or.inr ⟨by simp, by omega⟩
                    | inr hMem => exact Or.inr ⟨List.mem_cons_of_mem r hMem.1, by omega⟩
            · simp only [hGt, ↓reduceIte]
              have res := ih (some (bIn, zIn)) ⟨hPhiIn, hZIn⟩
              cases hOut : selectRuntimeLoop phi u (some (bIn, zIn)) rs with
              | none => rw [hOut] at res; cases res.1
              | some bzOut =>
                  rcases bzOut with ⟨bOut, zOut⟩
                  rw [hOut] at res
                  rcases res with ⟨hPhiOut, hZOut, hMaxRs, hLeIn, hOr⟩
                  refine ⟨hPhiOut, hZOut, ?_, ⟨hLeIn, ?_⟩⟩
                  · intro x hx
                    simp at hx
                    cases hx with
                    | inl hEq => subst hEq; intro _; omega
                    | inr hTail => exact hMaxRs x hTail
                  · cases hOr with
                    | inl hEq => exact Or.inl hEq
                    | inr hMem => exact Or.inr ⟨List.mem_cons_of_mem r hMem.1, hMem.2⟩

theorem lemma6_feasible_optimum {R : Type} (catalog : List R) (phi : R → Bool) (u : R → Int) :
    (selectRuntime catalog phi u = none ↔ ∀ r ∈ catalog, phi r = false) ∧
    (∀ _b, selectRuntime catalog phi u = some _b →
      _b ∈ catalog ∧ phi _b = true ∧ ∀ r ∈ catalog, phi r = true → u r ≤ u _b) := by
  have hSpec := selectRuntimeLoop_spec phi u catalog none trivial
  unfold selectRuntime
  cases hLoop : selectRuntimeLoop phi u none catalog with
  | none =>
      rw [hLoop] at hSpec
      simp only [Option.map, true_iff, reduceCtorEq, false_implies, implies_true, and_true]
      exact hSpec.2
  | some bz =>
      rcases bz with ⟨bOut, zOut⟩
      rw [hLoop] at hSpec
      rcases hSpec with ⟨hPhiB, hZB, hMax, hMem⟩
      subst hZB
      constructor
      · simp only [Option.map, reduceCtorEq, false_iff]
        intro hAllFalse
        have := hAllFalse bOut hMem
        rw [hPhiB] at this
        cases this
      · intro b hSome
        simp [Option.map] at hSome
        subst hSome
        exact ⟨hMem, hPhiB, hMax⟩

end VigilProofs

#print axioms VigilProofs.lemma1_reference_binding
#print axioms VigilProofs.half_open_expiry_fails_closed
#print axioms VigilProofs.brush_consumes_counter_and_blocks_replay
#print axioms VigilProofs.no_grants_when_slot_empty
#print axioms VigilProofs.lemma2_single_grant_within_epoch
#print axioms VigilProofs.toFixedBE_length
#print axioms VigilProofs.toFixedBE_all_octets
#print axioms VigilProofs.evalBE_toFixedBE
#print axioms VigilProofs.evalBE_lt_pow
#print axioms VigilProofs.toFixedBE_evalBE
#print axioms VigilProofs.evalBE_stripLeadingZeros
#print axioms VigilProofs.stripLeadingZeros_nonempty_head_pos
#print axioms VigilProofs.stripLeadingZeros_length_le
#print axioms VigilProofs.stripLeadingZeros_all_octets
#print axioms VigilProofs.evalBE_pos_head_unique
#print axioms VigilProofs.lemma3_encode_valid
#print axioms VigilProofs.lemma3_unique_integer_body
#print axioms VigilProofs.checkMinimalBodyBool_iff
#print axioms VigilProofs.decodeDer_of_canonical
#print axioms VigilProofs.theorem1_p1363_der_bijection
#print axioms VigilProofs.theorem1_0x30_prefix_and_64byte_der_witnesses
#print axioms VigilProofs.lemma4_dead_band_preserves_gate
#print axioms VigilProofs.theorem2_palm_resets_completely
#print axioms VigilProofs.theorem2_sub_delta_never_opens
#print axioms VigilProofs.theorem2_nonincreasing_timestamp_ignored
#print axioms VigilProofs.theorem2_gap_over_40ms_resets_gate
#print axioms VigilProofs.theorem2_single_tick_spikes_never_open
#print axioms VigilProofs.separated_span_lower_bound
#print axioms VigilProofs.theorem2_transition_count_bound
#print axioms VigilProofs.hidden_ticks_emit_zero_bytes
#print axioms VigilProofs.applyUpdates_preserves_unlisted
#print axioms VigilProofs.applyUpdates_sets_unique_entry
#print axioms VigilProofs.lemma5_step_reconstruction
#print axioms VigilProofs.lemma5_inductive_stream_reconstruction
#print axioms VigilProofs.selectRuntimeLoop_spec
#print axioms VigilProofs.lemma6_feasible_optimum
