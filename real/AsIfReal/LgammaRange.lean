import AsIfReal.LgammaWord
import AsIfReal.LgammaPoint
import AsIfReal.LgammaFar
import AsIfReal.TrigammaSlices

/-! From a sweep over a binade to the results of the code. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma (Plane Marks Tree word listed unitS unitN)
open AsIf.Trigamma (slices)
open AsIfReal.Trigamma (slices_sound)
open AsIfReal.Digamma (mag mag_pos mag_ge mag_lt spot word_nat word_mod word_fin word_pos word_neg word_form left_arg Weighs Clear Lands listed_cases rounds_pair rounds_sum
  Arg)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {c i s k n o p r : ℕ} {hard : List ℕ} {cuts : Marks} {x : AsIf.MathCore.W}

/-- The input is in the table, or 1 or 2, or the code is correct. -/
def Right (x : AsIf.MathCore.W) : Prop := x ∈ hardWords ∨ isRoot x = true ∨ Rounds (lgam (real x)) (as_if_lgammaf_cr x)

/-! ### The code for an input outside of the table -/

theorem next_pos (h0 : 0 < x.toNat) (h1 : x.toNat < 0x7c44af8e) (soft : x ∉ hardWords) (root : isRoot x = false) :
    as_if_lgammaf_cr x = sum (asif_lgamma_pos_df ⟨x, 0x00000000#32⟩) := by
  rw [next_eq (by omega) (by omega) soft]
  unfold next
  have r : ((x == 0x3f800000#32) || (x == 0x40000000#32)) = false := by
    unfold isRoot at root
    rw [Bool.or_eq_false_iff] at root ⊢
    have a := Nat.ne_of_beq_eq_false root.1
    have b := Nat.ne_of_beq_eq_false root.2
    exact ⟨beq_eq_false_iff_ne.mpr fun e => a (by rw [e]; rfl), beq_eq_false_iff_ne.mpr fun e => b (by rw [e]; rfl)⟩
  rw [decide_eq_true (by omega), Bool.cond_true, BitVec.ule, decide_eq_false (by simp; omega), Bool.cond_false, r, Bool.cond_false]

theorem half_test (s : 2^31 ≤ x.toNat) : BitVec.ult (x &&& 0x7fffffff#32) 0x3f000000#32 = Nat.blt (x.toNat - 2^31) 0x3f000000 := by
  have := x.isLt
  rw [Bool.eq_iff_iff, Nat.blt_eq, BitVec.ult, AsIf.MathCore.mag_eq, decide_eq_true_eq, show (0x3f000000#32).toNat = 0x3f000000 from rfl]
  omega

theorem next_neg (s : 2^31 ≤ x.toNat) (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x4b000000) (soft : x ∉ hardWords)
    (ni : ∀ n : ℤ, real x ≠ n) : as_if_lgammaf_cr x = down x := by
  have f : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have T : (0:ℝ) < 2^149 := by positivity
  -- The magnitude is below `2^23`.
  have small : (val x).natAbs < 2^172 := by
    rw [(val_code x).1]
    calc value F.n (x.toNat % 2^31) < value F.n 0x4b000000 := value_strict h1
      _ = 2^172 := by decide +kernel
  obtain ⟨g, e, -⟩ := floor_word f small
  have fl : feq (floorf x) x = false := by
    rw [feq_eq g f, decide_eq_false]
    intro h
    refine ni (val x/2^149) ?_
    have : (val x : ℝ) = ((val x/2^149 : ℤ):ℝ)*2^149 := by exact_mod_cast (h.symm.trans e)
    unfold real; rw [div_eq_iff T.ne']; exact this
  rw [next_eq h0 (by omega) soft]
  unfold next down
  rw [decide_eq_false (by omega), Bool.cond_false, AsIf.Alg.ule_mag_f (by simpa using h1), Bool.cond_false, fl, Bool.and_false, Bool.cond_false, half_test s]

/-! ### The inputs above 0 -/

/-- A sweep, the listed inputs, and the error of the others. -/
theorem pos_core {S : Gen} {F : ℝ → ℝ} {Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} (hS : Models z.P S F)
    (H : strip z S Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop = true) (mg : z.margin = byPair 0 s k)
    (hF : F (mag c i) = lgam (mag c i)) (c0 : 1 ≤ c) (hi : i < 2^23) (lim : (c+63)*2^23 + i < 0x7c44af8e) (i0 : start*2^u ≤ i) (i1 : i < stop*2^u)
    (T : i ∈ hard → Right (word false c i))
    (M : ∀ ex ∈ cuts, ∀ t ∈ ex.2, t.1 = i → Lands (lgam (real (word false c i))) t.2.1 → Right (word false c i))
    (cost : i ∉ hard → Cost (asif_lgamma_pos_df ⟨word false c i, 0x00000000#32⟩) (mag c i) s k) : Right (word false c i) := by
  obtain ⟨S1, S2⟩ := strip_sound hS (weighs_pair mg) H
  have hc : c ≤ 191 := by omega
  have v := word_pos hc hi
  have t := word_nat (neg := false) hc hi
  rw [Bool.cond_false] at t
  have sp : spotOf (unitN c) (unitS c) (2^23) i = mag c i := rfl
  by_cases l : i ∈ listed hard cuts
  · rcases listed_cases l with l | ⟨ex, he, t, ht, e⟩
    · exact T l
    · have a := S2 ex he t ht
      rw [e, sp, hF, ← v] at a
      exact M ex he t ht e a
  by_cases h : word false c i ∈ hardWords
  · exact .inl h
  by_cases g : isRoot (word false c i) = true
  · exact .inr (.inl g)
  refine .inr (.inr ?_)
  rw [next_pos (by omega) (by omega) h (by simpa using g), v]
  have a := S1 i i0 i1 l
  rw [sp, hF, abs_zero, mul_zero, zero_add] at a
  exact rounds_pair (cost fun m => l (List.mem_append_left _ m)) a.1 le_rfl (le_trans (by norm_num) a.2.2) a.2.1

/-- The code gives the right result for the listed inputs. -/
theorem listed_pos (c0 : 1 ≤ c) (hi : i < 2^23) (lim : (c+63)*2^23 + i < 0x7c44af8e)
    (h : x = word false c i → x ∈ hardWords ∨ isRoot x = true ∨ Rounds (lgam (real x)) (sum (asif_lgamma_pos_df ⟨x, 0x00000000#32⟩)))
    (e : x = word false c i) : Right x := by
  have t := word_nat (neg := false) (b := c) (by omega) hi
  rw [Bool.cond_false, ← e] at t
  by_cases a : x ∈ hardWords
  · exact .inl a
  by_cases g : isRoot x = true
  · exact .inr (.inl g)
  refine .inr (.inr ?_)
  rw [next_pos (by omega) (by omega) a (by simpa using g)]
  exact ((h e).resolve_left a).resolve_left g

/-- **Part of a binade above 0.** -/
theorem pos_range {S : Gen} {F : ℝ → ℝ} {Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} (hS : Models z.P S F)
    (H : strip z S Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop = true) (mg : z.margin = byPair 0 s k)
    (hF : F (mag c i) = lgam (mag c i)) (T : hardAll n false c 0 hard = true) (M : codes false c 0 cuts = true) (c0 : 1 ≤ c)
    (w : fit c s k (start*2^u) (stop*2^u) = true) (e : ∀ y ∈ edge c, y < start*2^u ∨ stop*2^u ≤ y ∨ y ∈ hard)
    (hi : i < 2^23) (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) : Right (word false c i) := by
  have c1 : c < 134 := by
    unfold fit at w
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at w
    omega
  refine pos_core hS H mg hF c0 hi (by omega) i0 i1 (fun l => ?_) (fun ex he t ht g a => ?_) fun l => cost_fit w hi i0 i1 fun g => ?_
  · exact listed_pos c0 hi (by omega) (fun g => hardAll_pos T l g) rfl
  · exact listed_pos c0 hi (by omega) (fun _ => .inr (.inr (codes_pos M he ht (by rw [g, Nat.sub_zero]) a))) rfl
  · rcases e i g with h | h | h
    · omega
    · omega
    · exact l h

/-! ### Between -1/2 and 0 -/

theorem listed_neg {F : AsIf.MathCore.W} (hF : as_if_lgammaf_cr x = F)
    (h : x ∈ hardWords ∨ isRoot x = true ∨ Rounds (lgam (real x)) F) : Right x := by
  unfold Right; rwa [hF]

theorem not_int (c1 : c < 64) (hi : i < 2^23) (n : ℤ) : real (word true c i) ≠ n := by
  intro e
  rw [word_neg (by omega) hi] at e
  have a := mag_pos c i
  have b := mag_lt (n := 64) hi c1
  rw [div_self (by positivity)] at b
  have a : (n:ℝ) < 0 := by linarith
  have b : (-1:ℝ) < n := by linarith
  have a : n < 0 := by exact_mod_cast a
  have b : -1 < n := by exact_mod_cast b
  omega

/-- **Part of a binade between `-1/2` and 0.** -/
theorem neg_range {S : Gen} {F : ℝ → ℝ} {Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} (hS : Models z.P S F)
    (H : strip z S Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop = true) (mg : z.margin = byPair 0 14 k)
    (hF : F (mag c i) = lgam (-mag c i)) (T : hardAll n true c 0 hard = true) (M : codes true c 0 cuts = true) (c0 : 1 ≤ c) (c1 : c < 63)
    (w : fitN c k (stop*2^u) = true) (hi : i < 2^23) (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) : Right (word true c i) := by
  obtain ⟨S1, S2⟩ := strip_sound hS (weighs_pair mg) H
  have v := word_neg (b := c) (by omega) hi
  have t := word_nat (neg := true) (b := c) (by omega) hi
  rw [Bool.cond_true] at t
  have sp : spotOf (unitN c) (unitS c) (2^23) i = mag c i := rfl
  by_cases h : word true c i ∈ hardWords
  · exact .inl h
  have run := next_neg (x := word true c i) (by omega) (by omega) (by omega) h (not_int (by omega) hi)
  by_cases l : i ∈ listed hard cuts
  · refine listed_neg run ?_
    rcases listed_cases l with l | ⟨ex, he, t, ht, e⟩
    · exact hardAll_neg T l (by rw [Nat.sub_zero])
    · have a := S2 ex he t ht
      rw [e, sp, hF, ← v] at a
      exact .inr (.inr (codes_neg M he ht (by rw [e, Nat.sub_zero]) a))
  refine .inr (.inr ?_)
  rw [run]
  unfold down
  rw [Nat.blt_eq.mpr (by omega), Bool.cond_true, v]
  have a := S1 i i0 i1 l
  rw [sp, hF, abs_zero, Nat.cast_zero, mul_zero, zero_add] at a
  exact rounds_pair (cost_neg c1 w hi i1) a.1 le_rfl (le_trans (by norm_num) a.2.2) a.2.1

end AsIfReal.Lgamma
