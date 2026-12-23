import AsIf.MathCore.SechMain

/-! The branches of the C function `as_if_sigmoid_derivf_cr`. The arithmetic takes an extra power `j` of 2, since
`tanh'(x)` is 4 times this function at `2x`. -/

namespace AsIf.SigmoidDeriv
open MathCore EFT EFT.Lane Grid Alg Hyp

/-- The inputs in the table of hard cases, of both signs. -/
def hardWords : List W := ASIF_HARD_SIGMOID_DERIV.map fun l => at1 l 0#32

/-- `1 + v*2^k`. -/
def under (v : DF) (k : W) : DF := asif_df_add_f (Sech.shifted v k) 0x3f800000#32

/-- `v/(1 + v*2^k)^2`. -/
def ratio (v : DF) (k : W) : DF := asif_df_div v (asif_df_mul (under v k) (under v k))

/-- The result below 36 for the negated argument `n`, times `2^j`. -/
def middle (n j : W) : W := asif_mc_scale_df_pow2 (ratio (core n).1 (core n).2) ((core n).2 + j)

/-- The result from 36 on: `e^n`. -/
def tail (n j : W) : W := asif_mc_scale_df_pow2 (core n).1 ((core n).2 + j)

/-- The result for the magnitude `a`, times `2^j`. -/
def power (j a : W) : W := cond (fle 0x42100000#32 a) (tail (fneg a) j) (middle (fneg a) j)

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := power 0#32 a

/-! The fast evaluation. -/

/-- The scaling step. For results in the last binades it runs the source. -/
noncomputable def scaleG (h l : W) (k : Int) (f : W → Bool) : Bool :=
  cond (decide (-149 ≤ k)) (scaleF h l k f)
    (decide (-200 ≤ k) && forceWord (asif_mc_scale_df_pow2 ⟨h, l⟩ (BitVec.ofInt 32 k)) f)

theorem scaleG_sound {v : DF} {k j : W} {f : W → Bool} (_ : 0 ≤ j.toInt) (_ : j.toInt ≤ 100)
    (h : scaleG v.hi v.lo (k.toInt + j.toInt) f = true) : f (asif_mc_scale_df_pow2 v (k + j)) = true := by
  obtain ⟨a, b⟩ := v
  have sum (h : -200 ≤ k.toInt + j.toInt) (h' : k.toInt + j.toInt ≤ 600) : (k + j).toInt = k.toInt + j.toInt := by
    rw [BitVec.toInt_add, Int.bmod_eq_of_le] <;> omega
  unfold scaleG at h
  cases c : decide (-149 ≤ k.toInt + j.toInt)
  · rw [c, cond_f, Bool.and_eq_true, decide_eq_true_eq, forceWord_eq] at h
    have c := of_decide_eq_false c
    rw [← sum h.1 (by omega), BitVec.ofInt_toInt] at h
    exact h.2
  · rw [c, cond_t] at h
    have ends : k.toInt + j.toInt ≤ 149 := by
      have h := h
      simp only [scaleF, addF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.2
    have c := of_decide_eq_true c
    rw [← sum (by omega) (by omega)] at h
    exact scaleF_sound h

noncomputable def powerF (j a : W) (f : W → Bool) : Bool := negF a fun b => coreF b fun k h l =>
  cond (fle 0x42100000#32 a) (scaleG h l (k + j.toInt) f)
    (forceWord (Sech.power (BitVec.ofInt 32 k)) fun w => mulF h w fun eh => mulF l w fun el =>
      dfAddWordF ⟨eh, el⟩ 0x3f800000#32 fun d => dfMulF d d fun d => dfDivF ⟨h, l⟩ d fun q =>
      scaleG q.hi q.lo (k + j.toInt) f)

theorem powerF_sound {j a : W} {f : W → Bool} (j0 : 0 ≤ j.toInt) (j1 : j.toInt ≤ 100) (h : powerF j a f = true) :
    f (power j a) = true := by
  unfold powerF at h
  rw [negF_eq] at h
  have h := coreF_sound h
  unfold power tail middle core
  generalize asif_exp_df_scaled ⟨fneg a, 0#32⟩ = r at *
  obtain ⟨⟨p, q⟩, k⟩ := r
  dsimp only at h ⊢
  cases c : fle 0x42100000#32 a
  · rw [c, cond_f, forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfDivF_eq, BitVec.ofInt_toInt] at h
    rw [cond_f]
    unfold ratio under Sech.shifted
    dsimp only
    generalize asif_df_div ⟨p, q⟩ _ = v at *
    exact scaleG_sound j0 j1 h
  · rw [c, cond_t] at h
    rw [cond_t]
    exact scaleG_sound (v := ⟨p, q⟩) j0 j1 h

noncomputable def fast (a : W) (f : W → Bool) : Bool := powerF 0#32 a f

theorem fast_sound {a : W} {f : W → Bool} (h : fast a f = true) : f (outcome a) = true :=
  powerF_sound (by decide) (by decide) h

/-! The branches. -/

/-- The function of `x` below the NaNs. `a` is `|x|`, and `o` the ordinary result. -/
def body (x a o : W) : W :=
  cond (a == 0x7f800000#32) 0x00000000#32 <|
  cond (BitVec.ult a 0x39000000#32) 0x3e800000#32 <|
  cond (BitVec.ule 0x42d00000#32 a) 0x00000000#32 <|
  cond (((((at1 ASIF_BLOOM1_SIGMOID_DERIV (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SIGMOID_DERIV (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SIGMOID_DERIV (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_SIGMOID_DERIV (BitVec.ofNat 32 k)) 1#32)) none) 36 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_sigmoid_derivf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) := by
  unfold as_if_sigmoid_derivf_cr
  unfold body outcome power tail middle ratio under Sech.shifted Sech.power core
  simp only [BitVec.add_zero]
  congr 4

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_sigmoid_derivf_cr x = fadd x x := by
  rw [unfolded, nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_sigmoid_derivf_cr x = body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32)) := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f]

theorem of_infinity (x o : W) : body x 0x7f800000#32 o = 0x00000000#32 := by
  rw [body, show (0x7f800000#32 == 0x7f800000#32 : Bool) = true by decide, cond_t]

theorem of_tiny {a : W} (h : a.toNat < 0x39000000) (x o : W) : body x a o = 0x3e800000#32 := by
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_true (by exact h), cond_t]

theorem of_high {a : W} (h : 0x42d00000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) (x o : W) :
    body x a o = 0x00000000#32 := by
  rw [body, Sech.below h', cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_true (by exact h), cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x a : W} (h1 : 0x39000000 ≤ a.toNat) (h2 : a.toNat < 0x42d00000) (soft : x ∉ hardWords) (o : W) :
    body x a o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_SIGMOID_DERIV (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_SIGMOID_DERIV (BitVec.ofNat 32 k)) 1#32)) none) 36 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_SIGMOID_DERIV (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 36).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SIGMOID_DERIV (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_false (by change ¬ 0x42d00000 ≤ a.toNat; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The table. -/

/-- The magnitudes of the table. -/
def hardMags : List W := (hardWords.take 18)

/-- Both signs of a magnitude are in the table. -/
theorem hard_signs : (hardMags.all fun a => hardWords.contains a && hardWords.contains (a + 0x80000000#32)) = true ∧
    (hardWords.all fun x => hardMags.contains (x &&& 0x7fffffff#32)) = true := by decide +kernel

theorem hard_mag {x : W} (h : x ∈ hardWords) : (x &&& 0x7fffffff#32) ∈ hardMags :=
  List.contains_iff_mem.mp (List.all_eq_true.mp hard_signs.2 x h)

/-- A magnitude of the table brings both of its signs. -/
theorem hard_both {x : W} (h : (x &&& 0x7fffffff#32) ∈ hardWords) : x ∈ hardWords := by
  have m := List.all_eq_true.mp hard_signs.1 _ (hard_mag h)
  have e := mag_eq x
  have idem : (x &&& 0x7fffffff#32) &&& 0x7fffffff#32 = x &&& 0x7fffffff#32 := by rw [BitVec.and_assoc]; rfl
  rw [idem, Bool.and_eq_true] at m
  have lt := x.isLt
  by_cases s : x.toNat < 2^31
  · have : x = x &&& 0x7fffffff#32 := BitVec.eq_of_toNat_eq (by rw [e]; omega)
    rw [this]; exact List.contains_iff_mem.mp m.1
  · have : x = (x &&& 0x7fffffff#32) + 0x80000000#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, e, show (0x80000000#32).toNat = 2^31 by rfl]; omega)
    rw [this]; exact List.contains_iff_mem.mp m.2

end AsIf.SigmoidDeriv
