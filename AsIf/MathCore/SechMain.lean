import AsIf.MathCore.SinhSteps
import AsIf.MathCore.Compare

/-! The branches of the C function `as_if_sechf_cr`. -/

namespace AsIf.Sech
open MathCore EFT EFT.Lane Grid Alg Hyp

/-- The inputs in the table of hard cases, of both signs. -/
def hardWords : List W := ASIF_HARD_SECH.map fun l => at1 l 0#32

/-- The word for `2^k`. -/
def power (k : W) : W := (k + 127#32) <<< 23

/-- The pair `e^-a`, when `v*2^k` is that number. -/
def shifted (v : DF) (k : W) : DF := ⟨fmul v.hi (power k), fmul v.lo (power k)⟩

/-- `v/(1 + (v*2^k)^2)`. -/
def ratio (v : DF) (k : W) : DF :=
  asif_df_div v (asif_df_add_f (asif_df_mul (shifted v k) (shifted v k)) 0x3f800000#32)

/-- The result below 20. -/
def middle (a : W) : W := asif_mc_scale_df_pow2 (ratio (core (fneg a)).1 (core (fneg a)).2) ((core (fneg a)).2 + 1#32)

/-- The result from 20 on: `2*e^-a`. -/
def tail (a : W) : W := asif_mc_scale_df_pow2 (core (fneg a)).1 ((core (fneg a)).2 + 1#32)

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := cond (fle 0x41a00000#32 a) (tail a) (middle a)

theorem toInt_succ {k : W} (h : k.toInt + 1 ≤ 600) (h' : -600 ≤ k.toInt + 1) : (k + 1#32).toInt = k.toInt + 1 := by
  rw [BitVec.toInt_add, show (1#32 : W).toInt = 1 by decide, Int.bmod_eq_of_le] <;> omega

/-- The last step for a pair that is taken apart. -/
theorem scaleF_succ {v : DF} {k : W} {f : W → Bool} (h : scaleF v.hi v.lo (k.toInt + 1) f = true) :
    f (asif_mc_scale_df_pow2 v (k + 1#32)) = true := by
  obtain ⟨a, b⟩ := v
  have ends : -149 ≤ k.toInt + 1 ∧ k.toInt + 1 ≤ 149 := by
    have h := h
    simp only [scaleF, addF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2⟩
  rw [← toInt_succ (by omega) (by omega)] at h
  exact scaleF_sound h

noncomputable def outcomeF (a : W) (f : W → Bool) : Bool := negF a fun b => coreF b fun k h l =>
  cond (fle 0x41a00000#32 a) (scaleF h l (k+1) f)
    (forceWord (power (BitVec.ofInt 32 k)) fun w => mulF h w fun eh => mulF l w fun el =>
      dfMulF ⟨eh, el⟩ ⟨eh, el⟩ fun y => dfAddWordF y 0x3f800000#32 fun d => dfDivF ⟨h, l⟩ d fun q =>
      scaleF q.hi q.lo (k+1) f)

theorem outcomeF_sound {a : W} {f : W → Bool} (h : outcomeF a f = true) : f (outcome a) = true := by
  unfold outcomeF at h
  rw [negF_eq] at h
  have h := coreF_sound h
  unfold outcome tail middle core
  generalize asif_exp_df_scaled ⟨fneg a, 0#32⟩ = r at *
  obtain ⟨⟨p, q⟩, k⟩ := r
  dsimp only at h ⊢
  cases c : fle 0x41a00000#32 a
  · rw [c, cond_f, forceWord_eq, mulF_eq, mulF_eq, dfMulF_eq, dfAddWordF_eq, dfDivF_eq, BitVec.ofInt_toInt] at h
    rw [cond_f]
    unfold ratio shifted
    dsimp only
    generalize asif_df_div ⟨p, q⟩ _ = v at *
    exact scaleF_succ h
  · rw [c, cond_t] at h
    rw [cond_t]
    exact scaleF_succ h

/-! The branches. -/

/-- The function of `x` below the NaNs. `a` is `|x|`, and `o` the ordinary result. -/
def body (x a o : W) : W :=
  cond (a == 0x7f800000#32) 0x00000000#32 <|
  cond (BitVec.ult a 0x39000000#32) 0x3f800000#32 <|
  cond (BitVec.ule 0x42d40000#32 a) 0x00000000#32 <|
  cond (((((at1 ASIF_BLOOM1_SECH (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SECH (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SECH (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_SECH (BitVec.ofNat 32 k)) 1#32)) none) 18 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_sechf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) := by
  unfold as_if_sechf_cr body outcome tail middle ratio shifted power core
  dsimp only
  congr 4

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_sechf_cr x = fadd x x := by
  rw [unfolded, nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_sechf_cr x = body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32)) := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f]

theorem of_infinity (x o : W) : body x 0x7f800000#32 o = 0#32 := by
  rw [body, show (0x7f800000#32 == 0x7f800000#32 : Bool) = true by decide, cond_t]

theorem below {a : W} (h : a.toNat < 0x7f800000) : (a == 0x7f800000#32) = false :=
  beq_eq_false_iff_ne.mpr fun e => by rw [e] at h; exact absurd h (by decide)

theorem of_tiny {a : W} (h : a.toNat < 0x39000000) (x o : W) : body x a o = 0x3f800000#32 := by
  rw [body, below (by omega), cond_f, BitVec.ult, decide_eq_true (by exact h), cond_t]

theorem of_high {a : W} (h : 0x42d40000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) (x o : W) : body x a o = 0#32 := by
  rw [body, below h', cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_true (by exact h), cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x a : W} (h1 : 0x39000000 ≤ a.toNat) (h2 : a.toNat < 0x42d40000) (soft : x ∉ hardWords) (o : W) :
    body x a o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_SECH (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_SECH (BitVec.ofNat 32 k)) 1#32)) none) 18 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_SECH (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 18).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SECH (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, below (by omega), cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_false (by change ¬ 0x42d40000 ≤ a.toNat; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The table. -/

/-- The magnitudes of the table. -/
def hardMags : List W := (hardWords.take 9)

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

end AsIf.Sech
