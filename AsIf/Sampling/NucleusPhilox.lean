import AsIf.Float.IEEE754

/-!
Full Philox counter outputs under a fixed key, two known-answer tests,
and discrete ordering and prefix lemmas. The latter use natural
weights. For binary32 cutoff examples see SamplingCDF and SamplingShift.
-/

namespace AsIf.Sampling.NucleusPhilox

/-! ### Philox4x32-10 -/

def M0 : UInt32 := 0xD2511F53
def M1 : UInt32 := 0xCD9E8D57
def W0 : UInt32 := 0x9E3779B9
def W1 : UInt32 := 0xBB67AE85

structure Ctr4 where
  c0 : UInt32
  c1 : UInt32
  c2 : UInt32
  c3 : UInt32
  deriving DecidableEq, Repr

structure Key2 where
  k0 : UInt32
  k1 : UInt32
  deriving DecidableEq, Repr

/-- High and low half of a 32-bit product. -/
def mulHiLo32 (a b : UInt32) : UInt32 × UInt32 :=
  let p : UInt64 := a.toUInt64 * b.toUInt64
  ((p >>> 32).toUInt32, p.toUInt32)

/-- One Philox4x32 round with the multipliers as parameters. -/
def philoxRoundWith (m0 m1 : UInt32) (c : Ctr4) (k : Key2) : Ctr4 :=
  let (hi0, lo0) := mulHiLo32 m0 c.c0
  let (hi1, lo1) := mulHiLo32 m1 c.c2
  { c0 := (hi1 ^^^ c.c1) ^^^ k.k0
    c1 := lo1
    c2 := (hi0 ^^^ c.c3) ^^^ k.k1
    c3 := lo0 }

/-- One Philox4x32 round. -/
def philoxRound (c : Ctr4) (k : Key2) : Ctr4 :=
  philoxRoundWith M0 M1 c k

/-- Key change between rounds. -/
def bumpKey (k : Key2) : Key2 :=
  { k0 := k.k0 + W0, k1 := k.k1 + W1 }

/-- `n` rounds. -/
def philoxRounds : Nat → Ctr4 → Key2 → Ctr4
  | 0 => fun c _ => c
  | m + 1 => fun c k => philoxRounds m (philoxRound c k) (bumpKey k)

/-- Philox4x32 with 10 rounds. -/
def philox4x32_10 (c : Ctr4) (k : Key2) : Ctr4 :=
  philoxRounds 10 c k

/-- Random123 known answer for a zero counter and key. -/
theorem philox4x32_10_kat_zero :
    philox4x32_10 ⟨0, 0, 0, 0⟩ ⟨0, 0⟩ =
      ⟨0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8⟩ := by
  decide +kernel

/-- Random123 known answer for all ones. -/
theorem philox4x32_10_kat_ones :
    philox4x32_10 ⟨0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff⟩ ⟨0xffffffff, 0xffffffff⟩ =
      ⟨0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd⟩ := by
  decide +kernel

/-- Multiplicative inverses of `M0` and `M1` modulo `2^32`. -/
def M0_INV : UInt32 := 0x991A7CDB
def M1_INV : UInt32 := 0x6D7CAE67

theorem M0_inv_ok : M0 * M0_INV = 1 := by decide +kernel
theorem M1_inv_ok : M1 * M1_INV = 1 := by decide +kernel

/-- Inverse of a round with the multipliers as parameters. -/
def philoxRoundInvWith (m0 m1 m0Inv m1Inv : UInt32) (y : Ctr4) (k : Key2) : Ctr4 :=
  let c0 := y.c3 * m0Inv
  let c2 := y.c1 * m1Inv
  let (hi0, _) := mulHiLo32 m0 c0
  let (hi1, _) := mulHiLo32 m1 c2
  { c0 := c0
    c1 := (y.c0 ^^^ k.k0) ^^^ hi1
    c2 := c2
    c3 := (y.c2 ^^^ k.k1) ^^^ hi0 }

/-- Inverse of a round. -/
def philoxRoundInv (y : Ctr4) (k : Key2) : Ctr4 :=
  philoxRoundInvWith M0 M1 M0_INV M1_INV y k

private theorem lo32_mul_eq (a b : UInt32) : (mulHiLo32 a b).2 = a * b := by
  simp only [mulHiLo32]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (a.toUInt64 * b.toUInt64).toUInt32.toNat = (a * b).toNat
  rw [UInt64.toNat_toUInt32, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      UInt32.toNat_mul]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩

private theorem xor_cancel_right (a b c : UInt32) : (((a ^^^ b) ^^^ c) ^^^ c) ^^^ a = b := by
  apply UInt32.eq_of_toBitVec_eq
  change (((a.toBitVec ^^^ b.toBitVec) ^^^ c.toBitVec) ^^^ c.toBitVec) ^^^ a.toBitVec = b.toBitVec
  rw [BitVec.xor_assoc (a.toBitVec ^^^ b.toBitVec) c.toBitVec c.toBitVec,
      BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_comm a.toBitVec b.toBitVec,
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The parameters keep the constants folded during rewriting. -/
private theorem philoxRound_left_inv_gen (m0 m1 m0Inv m1Inv : UInt32)
    (hm0 : m0 * m0Inv = 1) (hm1 : m1 * m1Inv = 1) (c : Ctr4) (k : Key2) :
    philoxRoundInvWith m0 m1 m0Inv m1Inv (philoxRoundWith m0 m1 c k) k = c := by
  cases c with | mk c0 c1 c2 c3 =>
  cases k with | mk k0 k1 =>
  unfold philoxRoundInvWith philoxRoundWith
  dsimp only
  rw [lo32_mul_eq, lo32_mul_eq]
  have hc0 : m0 * c0 * m0Inv = c0 := by
    calc m0 * c0 * m0Inv = (m0 * m0Inv) * c0 := by
          rw [UInt32.mul_comm m0 c0, UInt32.mul_assoc, UInt32.mul_comm c0 (m0 * m0Inv)]
      _ = 1 * c0 := by rw [hm0]
      _ = c0 := UInt32.one_mul c0
  have hc2 : m1 * c2 * m1Inv = c2 := by
    calc m1 * c2 * m1Inv = (m1 * m1Inv) * c2 := by
          rw [UInt32.mul_comm m1 c2, UInt32.mul_assoc, UInt32.mul_comm c2 (m1 * m1Inv)]
      _ = 1 * c2 := by rw [hm1]
      _ = c2 := UInt32.one_mul c2
  rw [hc0, hc2, xor_cancel_right, xor_cancel_right]

/-- The inverse undoes a round, so a round is injective in the counter. -/
theorem philoxRound_left_inv (c : Ctr4) (k : Key2) :
    philoxRoundInv (philoxRound c k) k = c :=
  philoxRound_left_inv_gen M0 M1 M0_INV M1_INV M0_inv_ok M1_inv_ok c k

/-- One unfolding of the round schedule. -/
theorem philoxRounds_succ (m : Nat) (c : Ctr4) (k : Key2) :
    philoxRounds (m + 1) c k = philoxRounds m (philoxRound c k) (bumpKey k) := by
  rw [philoxRounds]

theorem philoxRounds_injective (n : Nat) : ∀ k c₁ c₂,
    philoxRounds n c₁ k = philoxRounds n c₂ k → c₁ = c₂ := by
  induction n with
  | zero => intro _ _ _ h; exact h
  | succ m ih =>
    intro k c₁ c₂ h
    rw [philoxRounds_succ, philoxRounds_succ] at h
    have h1 : philoxRound c₁ k = philoxRound c₂ k :=
      ih (bumpKey k) (philoxRound c₁ k) (philoxRound c₂ k) h
    have h2 : philoxRoundInv (philoxRound c₁ k) k = philoxRoundInv (philoxRound c₂ k) k :=
      congrArg (fun y => philoxRoundInv y k) h1
    rw [philoxRound_left_inv, philoxRound_left_inv] at h2
    exact h2

theorem philox4x32_10_injective (k : Key2) (c₁ c₂ : Ctr4)
    (h : philox4x32_10 c₁ k = philox4x32_10 c₂ k) : c₁ = c₂ := by
  unfold philox4x32_10 at h
  exact philoxRounds_injective 10 k c₁ c₂ h

/-- Counter layout shared with the sampler. The first word is the step. -/
def requestSampleState (seedLo seedHi reqId step : UInt32) : Ctr4 :=
  philox4x32_10 ⟨step, reqId, 0, 0⟩ ⟨seedLo, seedHi⟩

def states (lo hi : UInt32) (batch : List (UInt32 × UInt32)) :=
  batch.map fun (req,step) => requestSampleState lo hi req step

/-- Compare arbitrary positions in two batches of (request,step) pairs,
including repetitions. This concerns all four output words for one key,
not a truncated draw, allocation of counters or concurrent execution. -/
theorem philox_batch_invariant (lo hi : UInt32)
    (a b : List (UInt32 × UInt32)) (i j : Nat) (ia : i < a.length) (jb : j < b.length) :
    (states lo hi a)[i]'(by simpa [states] using ia) =
    (states lo hi b)[j]'(by simpa [states] using jb) ↔ a[i] = b[j] := by
  simp only [states, List.getElem_map]
  constructor
  · intro h
    have e := philox4x32_10_injective _ _ _ h
    simp only [Ctr4.mk.injEq] at e
    exact Prod.ext e.2.1 e.1
  · intro h
    rw [h]

/-- Bound the numerator extracted from one word. -/
theorem u32_to_unit_f32_lt_one (u : UInt32) : (u >>> 8).toNat < 2 ^ 24 := by
  have h : (u >>> 8).toNat = u.toNat / 2 ^ 8 := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hu : u.toNat < 2 ^ 32 := u.toBitVec.isLt
  omega

/-! ### Order of candidates -/

structure Candidate where
  score : Nat   -- monotone IEEE-754 ordinal of probability/logit
  id    : Nat   -- vocabulary token ID
  deriving DecidableEq, Repr

/-- Higher score first, then the smaller token ID. -/
def candLt (a b : Candidate) : Prop :=
  b.score < a.score ∨ (a.score = b.score ∧ a.id < b.id)

theorem candLt_irrefl (a : Candidate) : ¬ candLt a a := by
  unfold candLt; omega

theorem candLt_asym {a b : Candidate} (h : candLt a b) : ¬ candLt b a := by
  unfold candLt at *; omega

theorem candLt_trans {a b c : Candidate} (hab : candLt a b) (hbc : candLt b c) : candLt a c := by
  unfold candLt at *; omega

theorem candLt_trichotomy (a b : Candidate) : candLt a b ∨ a = b ∨ candLt b a := by
  cases a with | mk sa ia =>
  cases b with | mk sb ib =>
  unfold candLt; dsimp only
  by_cases hs : sb < sa
  · exact Or.inl (Or.inl hs)
  · by_cases hs2 : sa < sb
    · exact Or.inr (Or.inr (Or.inl hs2))
    · have hseq : sa = sb := by omega
      by_cases hi : ia < ib
      · exact Or.inl (Or.inr ⟨hseq, hi⟩)
      · by_cases hi2 : ib < ia
        · exact Or.inr (Or.inr (Or.inr ⟨hseq.symm, hi2⟩))
        · have hieq : ia = ib := by omega
          exact Or.inr (Or.inl (by subst hseq hieq; rfl))

/-! ### Top-p and min-p -/

/-- Sum of the weights `0` to `k`. -/
def prefixSum (p : Nat → Nat) : Nat → Nat
  | 0 => p 0
  | k + 1 => prefixSum p k + p (k + 1)

theorem prefixSum_mono (p : Nat → Nat) : ∀ a b, a ≤ b → prefixSum p a ≤ prefixSum p b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [prefixSum]
    omega

/-- The smallest `k` whose prefix sum reaches `P`. -/
def isTopPCutoff (p : Nat → Nat) (P k : Nat) : Prop :=
  P ≤ prefixSum p k ∧ ∀ j < k, prefixSum p j < P

/-- There is at most one cutoff. -/
theorem top_p_cutoff_unique {p : Nat → Nat} {P k₁ k₂ : Nat}
    (h1 : isTopPCutoff p P k₁) (h2 : isTopPCutoff p P k₂) : k₁ = k₂ := by
  cases Nat.lt_or_ge k₁ k₂ with
  | inl hlt =>
    have := h2.2 k₁ hlt
    have := h1.1
    omega
  | inr hge =>
    cases Nat.lt_or_ge k₂ k₁ with
    | inl hlt =>
      have := h1.2 k₂ hlt
      have := h2.1
      omega
    | inr hge2 => omega

/-- If the first `n + 1` weights reach `P`, there is a cutoff. -/
theorem top_p_cutoff_exists (p : Nat → Nat) (P : Nat) :
    ∀ n, P ≤ prefixSum p n → ∃ k ≤ n, isTopPCutoff p P k
  | 0, h => ⟨0, Nat.le_refl 0, h, fun j hj => by omega⟩
  | n + 1, h => by
    by_cases hprev : P ≤ prefixSum p n
    · obtain ⟨k, hk, hcut⟩ := top_p_cutoff_exists p P n hprev
      exact ⟨k, by omega, hcut⟩
    · refine ⟨n + 1, Nat.le_refl _, h, fun j hj => ?_⟩
      have hm := prefixSum_mono p j n (by omega)
      omega

/-- A maximum passes its own threshold when the ratio is at most 1. -/
theorem min_p_preserves_argmax (pMax minP scale : Nat) (h : minP ≤ scale) :
    minP * pMax ≤ scale * pMax :=
  Nat.mul_le_mul_right pMax h

/-- A draw below the prefix sum at `kStar` selects an index of at most `kStar`. -/
theorem inverse_cdf_in_nucleus (p : Nat → Nat) (u kStar : Nat)
    (hu : u < prefixSum p kStar) :
    ∃ j ≤ kStar, u < prefixSum p j ∧ ∀ i < j, prefixSum p i ≤ u := by
  induction kStar with
  | zero => exact ⟨0, Nat.le_refl 0, hu, fun i hi => by omega⟩
  | succ m ih =>
    by_cases hprev : u < prefixSum p m
    · obtain ⟨j, hj, hlt, hmin⟩ := ih hprev
      exact ⟨j, by omega, hlt, hmin⟩
    · refine ⟨m + 1, Nat.le_refl _, hu, fun i hi => ?_⟩
      have hm := prefixSum_mono p i m (by omega)
      omega

/-- One-unit perturbation of supplied integer weights. No rounded
floating-point addition, exponential or normalized probability model. -/
theorem top_p_one_ulp_flip_counterexample :
    let P : Nat := 0x3f666666
    let pExact : Nat → Nat := fun i => if i = 0 then 0x3f666666 else 0x0ccccccc
    let pDrift : Nat → Nat := fun i => if i = 0 then 0x3f666665 else 0x0ccccccc
    (0x3f666666 - 0x3f666665 = 1) ∧
    isTopPCutoff pExact P 0 ∧
    isTopPCutoff pDrift P 1 ∧
    (0 : Nat) ≠ 1 := by
  refine ⟨by omega, ?_, ?_, by decide⟩
  · refine ⟨by simp only [prefixSum, ↓reduceIte]; omega, fun j hj => by omega⟩
  · refine ⟨by
      change 0x3f666666 ≤ 0x3f666665 + 0x0ccccccc
      omega, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [prefixSum, ↓reduceIte]
    omega

end AsIf.Sampling.NucleusPhilox
