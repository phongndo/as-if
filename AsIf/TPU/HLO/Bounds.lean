import AsIf.Math64.Source.Fmod
import AsIf.Math64.Source.Fmodf
import AsIf.Math64.Source.PowNear
import AsIf.Math64.Source.PowfNear
import AsIf.TPU.HLO.Clip

/-! The loops of `AsIf.Math64` whose number of steps depends on the lane. The text runs each a
constant number of steps, and a lane that is done keeps its state. The theorems say that this number
is enough for every input. -/

namespace AsIf.TPU.HLO
open AsIf.Math64 AsIf.MathCore

clipped fmodSteps := as_if_fmod_cr [32]
clipped fmodfSteps := as_if_fmodf_cr [7]
clipped powTieSteps := asif_m64_pow_tie [34, 32]
clipped powfTieSteps := asif_m64_powf_tie [16, 8]

theorem exponent {α : Type} {w : Nat} (i : BitVec w) (a b : α) :
    (cond (i != 0#w) (a, i - 1#w) (b, i)).2.toNat = i.toNat - 1 := by
  cases w with
  | zero => rw [BitVec.eq_nil i]; rfl
  | succ w =>
    by_cases h : i = 0#(w+1)
    · subst h; simp
    · have : i.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
      rw [bne_iff_ne.mpr h]
      exact BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega) |>.trans (by simp)

theorem steps_le {a : W} {N : Nat} (h : a.toNat ≤ N) (hN : N < 2^31) : steps 0#32 a ≤ N := by
  unfold steps
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  simp
  exact h

theorem word_steps {a : W} {N : Nat} (hN : N < 2^31) (h : a.toNat ≤ N) {σ : Type} (F : Nat → σ → σ)
    (s : σ) : loop F (steps 0#32 a) s =
      loop (fun k s => cond (BitVec.slt (0#32 + BitVec.ofNat 32 k) a) (F k s) s) N s :=
  loop_steps (steps_le h hN) (by simp; omega) F s

theorem fmod_steps (x y : W64) : as_if_fmod_cr x y = fmodSteps x y := by
  refine cond_else fun h1 => cond_else fun h2 => ?_
  generalize ha : x &&& 0x7fffffffffffffff#64 = a at h1 h2 ⊢
  generalize hb : y &&& 0x7fffffffffffffff#64 = b at h1 h2 ⊢
  dsimp only
  have hx := exponent (a >>> 52) ((a &&& 0xfffffffffffff#64) + 0x10000000000000#64) (a &&& 0xfffffffffffff#64)
  have hy := exponent (b >>> 52) ((b &&& 0xfffffffffffff#64) + 0x10000000000000#64) (b &&& 0xfffffffffffff#64)
  generalize cond (a >>> 52 != 0#64) _ _ = X at hx ⊢
  generalize cond (b >>> 52 != 0#64) _ _ = Y at hy ⊢
  simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at h1 h2
  rw [word_steps (N := 32) (by decide)]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hx hy
  have e : (X.2 - Y.2).toNat = X.2.toNat - Y.2.toNat :=
    BitVec.toNat_sub_of_le (by simp at h1 h2 ⊢; simp [BitVec.le_def]; omega)
  simp at h1 h2
  rw [show udiv (X.2 - Y.2) 64#64 = (X.2 - Y.2) / 64#64 from rfl, BitVec.toNat_setWidth, BitVec.toNat_udiv, e]
  simp
  omega

theorem fmodf_steps (x y : W) : as_if_fmodf_cr x y = fmodfSteps x y := by
  refine cond_else fun h1 => cond_else fun h2 => ?_
  generalize ha : x &&& 0x7fffffff#32 = a at h1 h2 ⊢
  generalize hb : y &&& 0x7fffffff#32 = b at h1 h2 ⊢
  dsimp only
  have hx := exponent (a >>> 23) ((a &&& 0x7fffff#32).setWidth 64 + 0x800000#64) ((a &&& 0x7fffff#32).setWidth 64)
  have hy := exponent (b >>> 23) ((b &&& 0x7fffff#32).setWidth 64 + 0x800000#64) ((b &&& 0x7fffff#32).setWidth 64)
  generalize cond (a >>> 23 != 0#32) _ _ = X at hx ⊢
  generalize cond (b >>> 23 != 0#32) _ _ = Y at hy ⊢
  simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at h1 h2
  rw [word_steps (N := 7) (by decide)]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hx hy
  simp at h1 h2
  have e : (X.2 - Y.2).toNat = X.2.toNat - Y.2.toNat :=
    BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)
  rw [show udiv (X.2 - Y.2) 40#32 = (X.2 - Y.2) / 40#32 from rfl, BitVec.toNat_udiv, e]
  simp
  omega

/-- What the exponent of `y` allows for the exponent of the power of two. -/
theorem half_steps {e : W} {k m : Nat} (hk : k < 2^31) (hm : m < 2^31)
    (h : (BitVec.slt (BitVec.ofNat 32 k) e || BitVec.slt e (-BitVec.ofNat 32 k)) = false)
    (h' : BitVec.slt (BitVec.ofNat 32 m) (cond (BitVec.slt 0#32 e) 0#32 (-e)) = false) :
    (1#64 <<< (cond (BitVec.slt 0#32 e) 0#32 (-e)).toNat).toNat ≤ 2^m := by
  have low : (cond (BitVec.slt 0#32 e) 0#32 (-e)).toNat ≤ m := by
    cases he : BitVec.slt 0#32 e with
    | true => exact Nat.zero_le _
    | false =>
      rw [he] at h'
      simp only [Bool.cond_false, BitVec.slt, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, BitVec.toNat_ofNat] at h h' he ⊢
      have := e.isLt
      omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.le_trans (Nat.mod_le _ _) (by simpa using Nat.pow_le_pow_right (by decide) low)

theorem pow_tie_steps (x : Sbinary) (minus : W) (y z : Sbinary) :
    asif_m64_pow_tie x minus y z = powTieSteps x minus y z := by
  refine cond_else fun h1 => cond_else fun _ => cond_else fun _ => cond_else fun _ =>
    cond_else fun h => ?_
  simp only [Bool.or_eq_false_iff] at h
  have hn := h.1.2
  have hr := half_steps (k := 10) (m := 5) (by decide) (by decide) h1 h.2
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at hn
  dsimp only at hn hr ⊢
  rw [loop_word (N := 34) (by simpa using hn) (by decide), loop_word (N := 32) hr (by decide)]

theorem powf_tie_steps (x : Sbinary) (minus : W) (y z : Sbinary) :
    asif_m64_powf_tie x minus y z = powfTieSteps x minus y z := by
  refine cond_else fun h1 => cond_else fun _ => cond_else fun _ => cond_else fun h => ?_
  simp only [Bool.or_eq_false_iff] at h
  have hn := h.1.2
  have hr := half_steps (e := y.e + ctzll y.m) (m := 3) (k := 8) (by decide) (by decide) (by
    simp only [Bool.or_eq_false_iff] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    simp only [BitVec.slt, decide_eq_false_iff_not] at h1 ⊢
    exact fun e => h1.2 (Int.lt_trans e (by decide))) h.2
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at hn
  dsimp only at hn hr ⊢
  rw [loop_word (N := 16) (by simpa using hn) (by decide), loop_word (N := 8) hr (by decide)]

end AsIf.TPU.HLO
