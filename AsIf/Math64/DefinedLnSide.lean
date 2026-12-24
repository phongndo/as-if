import AsIf.Math64.DefinedLimbs
import AsIf.Math64.LnSide
import AsIf.Math64.Defined.LnSide

/-!
C defines every operation of `kernels/math64/ln_side.h`, for all exponents and signs, if the
mantissas are in the range that the header asks for. The number of limbs starts at 7 and doubles,
and `asif_m64_more` stops the program before a size can overflow.
-/

namespace AsIf.Math64.Defined

variable {n : Nat} {r p q v : List W64}

/-! ## Lengths -/

@[simp] theorem two_atanh_length (r : List W64) (a b : W64) (terms n : Nat) :
    (asif_m64_two_atanh r a b terms n).length = r.length := by simp [asif_m64_two_atanh]

@[simp] theorem ln_ratio_length (r : List W64) (c : W64) (n : Nat) :
    (asif_m64_ln_ratio r c n).length = r.length := by simp [asif_m64_ln_ratio]

@[simp] theorem ln_mantissa_length (r : List W64) (m : W64) (n : Nat) :
    (asif_m64_ln_mantissa r m n).length = r.length := by simp [asif_m64_ln_mantissa]

@[simp] theorem ln_term_length (p q v : List W64) (c d : W64) (s minus : W) (n : Nat) :
    (asif_m64_ln_term p q v c d s minus n).1.length = p.length := by
  unfold asif_m64_ln_term
  cases minus != 0#32 <;> simp

@[simp] theorem ln_term_length_2 (p q v : List W64) (c d : W64) (s minus : W) (n : Nat) :
    (asif_m64_ln_term p q v c d s minus n).2.length = q.length := by
  unfold asif_m64_ln_term
  cases minus != 0#32 <;> simp

/-! ## Conditions -/

theorem two_atanh_defined {a b : W64} {terms : Nat} (hr : r.length = n) (h2 : 2 ≤ n)
    (hn : n < 2^60) (ht : terms < 2^62) (hb : b ≠ 0#64) :
    asif_m64_two_atanh_defined r a b terms n = true := by
  unfold asif_m64_two_atanh_defined
  defined
  refine loopD_true (fun t : List W64 × List W64 × List W64 × List W64 => t.1.length = n ∧
    t.2.1.length = n ∧ t.2.2.1.length = 2 * (n - 2) ∧ t.2.2.2.length = n) (by simp [hr]) ?_
  rintro k hk t ⟨h1, h2, h3, h4⟩
  constructor
  · defined
    refine loopD_true (fun t : List W64 => t.length = n) h4 fun i hi t h => ⟨?_, by simp [h]⟩
    defined
  · defined

/-- The bounds of `n` are those of the program, which stops before `n` reaches `2^55`. -/
theorem ln_ratio_defined {c : W64} (hr : r.length = n) (h7 : 7 ≤ n) (hn : n < 2^55)
    (lo : 32 ≤ c.toNat) (hi : c.toNat ≤ 64) : asif_m64_ln_ratio_defined r c n = true := by
  unfold asif_m64_ln_ratio_defined
  cases e : n == 7
  · simp only [Bool.cond_false]
    defined
    refine two_atanh_defined hr (by omega) (by omega) (by omega) fun h => ?_
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_add] at h
    simp only [BitVec.toNat_ofNat] at h
    omega
  · simp only [Bool.cond_true]
    have row : (c - 32#64).toNat < 33 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    refine loopD_true (fun t : List W64 => t.length = n) hr fun k hk t h => ⟨?_, by simp [h]⟩
    defined

theorem ln_mantissa_defined {m : W64} (hr : r.length = n) (h7 : 7 ≤ n) (hn : n < 2^55)
    (hm : Mantissa m) : asif_m64_ln_mantissa_defined r m n = true := by
  obtain ⟨lo, hi⟩ := hm
  have cv : (m >>> 52).toNat = m.toNat / 2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have bv : (m <<< 5 + (m >>> 52) <<< 57).toNat ≠ 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, cv, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq]
    omega
  unfold asif_m64_ln_mantissa_defined
  defined
  · exact ln_ratio_defined hr h7 hn (by omega) (by omega)
  · exact two_atanh_defined (by simp [hr]) (by omega) (by omega) (by omega)
      fun h => bv (by rw [h]; rfl)

/-- For all factors, shifts and signs. -/
theorem ln_term_defined (c d : W64) (s minus : W) (hp : p.length = n) (hq : q.length = n)
    (hv : v.length = n) (hn : n < 2^63) : asif_m64_ln_term_defined p q v c d s minus n = true := by
  unfold asif_m64_ln_term_defined
  cases minus != 0#32 <;> defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine ln_mantissa_defined ?_ ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine ln_term_defined _ _ _ _ ?_ ?_ ?_ ?_)

theorem ln_try_defined (minus : W) (y : W64) (s : W) {mb : W64} (eb : W) {mz : W64} (ez : W)
    (h7 : 7 ≤ n) (hn : n < 2^55) (hb : mb = 0#64 ∨ Mantissa mb) (hz : Mantissa mz) :
    asif_m64_ln_try_defined minus y s mb eb mz ez n = true := by
  unfold asif_m64_ln_try_defined
  have two : asif_m64_ln_ratio_defined (limbs n) 64#64 n = true :=
    ln_ratio_defined (by simp) h7 hn (by decide) (by decide)
  cases e : mb == 0#64
  · have hb : Mantissa mb := hb.resolve_left (by simpa using e)
    simp only [Bool.cond_false]
    defined
    refine loopD_true (fun _ => True) trivial fun k hk _ _ => ⟨?_, trivial⟩
    defined
  · simp only [Bool.cond_true]
    defined
    refine loopD_true (fun _ => True) trivial fun k hk _ _ => ⟨?_, trivial⟩
    defined

/-- **`asif_m64_ln_side` executes no undefined operation**, for every number of steps. -/
theorem ln_side_defined (fuel : Nat) (minus : W) (y : W64) (s : W) {mb : W64} (eb : W) {mz : W64}
    (ez : W) (hb : mb = 0#64 ∨ Mantissa mb) (hz : Mantissa mz) :
    asif_m64_ln_side_defined fuel minus y s mb eb mz ez = true := by
  refine searchD_true (fun n => 7 ≤ n ∧ n < 2^55) (by decide)
    (fun n h => ln_try_defined minus y s eb ez h.1 h.2 hb hz) ?_
  intro go h n hn
  dsimp only
  cases e : stops n
  · have : ¬ 2^54 ≤ n := fun h => by rw [stops_iff.mpr h] at e; cases e
    exact h _ (by omega)
  · rfl

end AsIf.Math64.Defined
