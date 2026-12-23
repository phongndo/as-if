import AsIfReal.Exp2m1Value
import AsIfReal.Exp2m1Line
import AsIf.MathCore.Exp2m1Branch
import AsIf.MathCore.Exp2m1Table
import AsIf.MathCore.Exp2m1Ends
import AsIf.MathCore.Exp2m1Budget

/-!
The classes of inputs of `as_if_exp2m1f_cr`: the table, the ties at `x = -25` and `x = 25`, overflow,
and the patches, lines and spans with their point checks. `X = x*ln 2`, so `2^x - 1 = e^X - 1`.
-/

namespace AsIfReal.Exp2m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-! Small facts. -/

/-- A word with `val x = s*2^(149-g)` is `s/2^g`. -/
theorem shape_real {x : W} {g : ℕ} {s : ℤ} (hg : g ≤ 149) (e : val x = s*2^(149-g)) : real x = s/2^g := by
  unfold real
  rw [e, show (2:ℝ)^149 = 2^(149-g)*2^g by rw [← pow_add]; congr 1; omega]
  push_cast
  field_simp

theorem sign_of {s : ℤ} {g : ℕ} : (s:ℝ)*log 2/2^g < 0 ↔ s < 0 := by
  have L0 : (0:ℝ) < log 2 := by linarith [ln2_bounds.1]
  have G : (0:ℝ) < 2^g := by positivity
  constructor
  · intro h
    by_contra n
    have a : (0:ℝ) ≤ s := by exact_mod_cast not_lt.mp n
    have := div_nonneg (mul_nonneg a L0.le) G.le
    linarith
  · intro h
    have a : (s:ℝ) < 0 := by exact_mod_cast h
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos a L0) G

theorem half_under {X : ℝ} (h : |X| ≤ 1) : |X|/2 ≤ |exp X - 1| := by
  rcases le_or_gt 0 X with p | n
  · have a := above_line X
    rw [abs_of_nonneg p, abs_of_nonneg (show 0 ≤ exp X - 1 by linarith)]
    linarith
  · have x1 : -1 ≤ X := by have := (abs_le.mp h).1; linarith
    rw [abs_of_neg n, abs_of_neg (show exp X - 1 < 0 by linarith [exp_below n]), neg_sub]
    exact below_line n x1

/-- Away from 0 the value is large against `e^X` and against 1. -/
theorem far_away {X : ℝ} (h : 1732/10000 ≤ |X|) : 15/100*exp X ≤ |exp X - 1| ∧ 15/100 ≤ |exp X - 1| := by
  have b := (abs_le.mp (exp_bent (t := 1732/10000) (by norm_num) (by norm_num)).2).1
  have q : exp (-(1732/10000)) ≤ 85/100 := by linarith
  have E := exp_pos X
  rcases le_or_gt 0 X with p | n
  · rw [abs_of_nonneg p] at h
    have e1 : exp (-X) ≤ 85/100 := (exp_le_exp.mpr (by linarith)).trans q
    have e2 : exp X - 1 = exp X*(1 - exp (-X)) := by rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
    have a := above_line X
    have c : exp X*(15/100) ≤ exp X*(1 - exp (-X)) := mul_le_mul_of_nonneg_left (by linarith) E.le
    rw [abs_of_nonneg (show 0 ≤ exp X - 1 by linarith)]
    constructor <;> linarith
  · rw [abs_of_neg n] at h
    have e1 : exp X ≤ 85/100 := (exp_le_exp.mpr (by linarith)).trans q
    rw [abs_of_neg (show exp X - 1 < 0 by linarith [exp_below n])]
    constructor <;> linarith

theorem mix_abs {X : ℝ} {neg : Bool} (sign : neg = decide (X < 0)) :
    mixAt (AsIf.Expm1.mixOf neg) X = |exp X - 1| := by
  rcases lt_or_ge X 0 with n | p
  · rw [decide_eq_true n] at sign
    subst sign
    rw [mix_neg, abs_of_neg (show exp X - 1 < 0 by linarith [exp_below n]), neg_sub]
  · rw [decide_eq_false (not_lt.mpr p)] at sign
    subst sign
    rw [mix_pos, abs_of_nonneg (show 0 ≤ exp X - 1 by linarith [above_line X])]

theorem mix_diff (neg : Bool) (Y Z : ℝ) :
    |mixAt (AsIf.Expm1.mixOf neg) Y - mixAt (AsIf.Expm1.mixOf neg) Z| = |exp Y - exp Z| := by
  cases neg
  · rw [mix_pos, mix_pos, sub_sub_sub_cancel_right]
  · rw [mix_neg, mix_neg, sub_sub_sub_cancel_left, abs_sub_comm]

theorem mix_one (neg : Bool) : |((AsIf.Expm1.mixOf neg).a:ℝ)| + |((AsIf.Expm1.mixOf neg).b:ℝ)| = 1 ∧
    (AsIf.Expm1.mixOf neg).b = 0 := by
  cases neg <;> simp [AsIf.Expm1.mixOf]

theorem x_bound {g : ℕ} {z : ℤ} (g1 : 17 ≤ g) (hz : z.natAbs ≤ 2^24) : |(z:ℝ)*log 2/2^g| ≤ 89 := by
  have l := ln2_bounds
  have G0 : (0:ℝ) < 2^g := by positivity
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have a : |(z:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hz
  rw [abs_div, abs_mul, abs_of_pos G0, abs_of_pos L0, div_le_iff₀ G0]
  have g17 : (2:ℝ)^17 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
  calc |(z:ℝ)| * log 2 ≤ 2^24*0.6932 := mul_le_mul a l.2.le L0.le (by norm_num)
    _ ≤ 89*2^17 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left g17 (by norm_num)

theorem cond_abs (s : ℤ) : cond (decide (s < 0)) (-(s.natAbs : ℤ)) (s.natAbs : ℤ) = s := by
  by_cases h : s < 0
  · rw [decide_eq_true h, Bool.cond_true]; omega
  · rw [decide_eq_false h, Bool.cond_false]; omega

theorem ite_abs (s : ℤ) :
    (if decide (s < 0) = true then -((s.natAbs : ℕ) : ℝ) else ((s.natAbs : ℕ) : ℝ)) = s := by
  by_cases h : s < 0
  · rw [decide_eq_true h, ite_eq_left rfl, Nat.cast_natAbs, Int.cast_abs,
      abs_of_neg (show (s:ℝ) < 0 by exact_mod_cast h), neg_neg]
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, Nat.cast_natAbs, Int.cast_abs,
      abs_of_nonneg (show (0:ℝ) ≤ s by exact_mod_cast not_lt.mp h)]

/-- A subnormal word as `s/2^149`. -/
theorem sub_word {x : W} (pos : 0 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x00800000) :
    ∃ s : ℤ, s.natAbs = x.toNat % 2^31 ∧ val x = s*2^(149-149) ∧ AsIf.Exp.wordOf 149 s = x := by
  have v := val_signed x
  have lt := x.isLt
  rw [value_low (by omega)] at v
  refine ⟨if 2^31 ≤ x.toNat then -((x.toNat % 2^31 : ℕ) : ℤ) else ((x.toNat % 2^31 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · split <;> omega
  · rw [v]; simp
  · apply BitVec.eq_of_toNat_eq
    unfold AsIf.Exp.wordOf
    by_cases s : 2^31 ≤ x.toNat
    · rw [ite_eq_left s, decide_eq_true (show -((x.toNat % 2^31 : ℕ) : ℤ) < 0 by omega), Bool.cond_true,
        BitVec.toNat_ofNat]
      omega
    · rw [ite_eq_right s, decide_eq_false (show ¬ ((x.toNat % 2^31 : ℕ) : ℤ) < 0 by omega), Bool.cond_false,
        BitVec.toNat_ofNat]
      omega

/-! Rounding at the ends. -/

/-- A value at the midpoint `cut i`, `i` odd, rounds to the even neighbour `i+1`. -/
theorem nearest_tie {i : ℕ} {y : W} (hy : y.toNat = i + 1) (top : i + 1 ≤ 0x7f800000) (odd : i % 2 = 1)
    (s1 : mid (i-1) < mid i) (s2 : mid i < mid (i+1)) : Nearest (cut i) y := by
  have mono {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
    have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
    unfold cut; gcongr
  have lt {a b : ℕ} (h : mid a < mid b) : cut a < cut b := by
    have : (mid a : ℝ) < mid b := by exact_mod_cast h
    unfold cut; gcongr
  refine ⟨by omega, fun j _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hy] at h
    rcases Nat.lt_or_ge j i with c | c
    · exact .inl ((mono (show j ≤ i - 1 by omega)).trans_lt (lt s1))
    · have : j = i := by omega
      subst this
      exact .inr ⟨rfl, odd⟩
  · rw [hy]
    by_contra n
    have k := (lt s2).trans_le (mono (show i + 1 ≤ j by omega))
    rcases h with h | h
    · linarith
    · linarith [h.1]

set_option exponentiation.threshold 400 in
/-- Values from `2^128 - 1` on overflow. -/
theorem nearest_huge {v : ℝ} (h : (2:ℝ)^128 - 1 ≤ v) : Nearest v 0x7f800000#32 := by
  refine ⟨by decide, fun i hi => ⟨fun _ => .inl (lt_of_lt_of_le ?_ h), fun _ => hi⟩⟩
  have m1 : mid i + 2^253 ≤ 2^278 := by
    have := (mid_mono (show i ≤ 0x7f7fffff by omega)).trans
      (show mid 0x7f7fffff ≤ 2^278 - 2^253 by decide +kernel)
    omega
  have m2 : (mid i : ℝ) + 2^253 ≤ 2^278 := by exact_mod_cast m1
  unfold cut
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- `x ≤ -25`: the result is -1. At `x = -25` the value `2^-25 - 1` is a midpoint, and the even
neighbour is -1. -/
theorem low_case {x : W} (h1 : 2^31 ≤ x.toNat) (h2 : 0x41c80000 ≤ x.toNat % 2^31) :
    Rounds (exp (real x*log 2) - 1) 0xbf800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : val x ≤ -(25*2^149) := by
    have a := (val_code x).1
    have b := (val_code x).2.2 h1
    have : value F.n 0x41c80000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr h2
    rw [show value F.n 0x41c80000 = 25*2^149 by decide +kernel, ← a] at this
    omega
  have X : real x ≤ -25 := by
    unfold real
    rw [div_le_iff₀ T]
    have : (val x : ℝ) ≤ ((-(25*2^149) : ℤ) : ℝ) := by exact_mod_cast v
    refine this.trans (le_of_eq ?_)
    norm_num
  have L0 : (0:ℝ) < log 2 := by linarith [ln2_bounds.1]
  have a : exp (-(log 2*(25:ℕ))) = 1/2^25 := by
    rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  have p := exp_pos (real x*log 2)
  have c1 : cut 0x3f7fffff = 1 - 1/2^25 := by
    unfold cut
    rw [show mid 0x3f7fffff = 2^150-2^125 by decide +kernel, Nat.cast_sub (by norm_num)]
    norm_num
  have up : exp (real x*log 2) ≤ 1/2^25 := by
    rw [← a]
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right X L0.le
    push_cast
    linarith
  right
  refine ⟨by linarith, by decide, ?_⟩
  rw [neg_sub, show (0xbf800000#32 &&& 0x7fffffff#32 : W) = 0x3f800000#32 by decide]
  rcases eq_or_lt_of_le X with q | q
  · have e : exp (real x*log 2) = 1/2^25 := by
      rw [q, ← a]; congr 1; push_cast; ring
    rw [e, ← c1]
    exact nearest_tie (by decide) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · have up' : exp (real x*log 2) < 1/2^25 := by
      rw [← a]
      apply exp_lt_exp.mpr
      have := mul_lt_mul_of_pos_right q L0
      push_cast
      linarith
    have : (0:ℝ) < 1/2^24 := by positivity
    exact nearest_one (by linarith) (by linarith)

/-- `x ≥ 128`: overflow. -/
theorem high_case {x : W} (h1 : x.toNat < 2^31) (h2 : 0x43000000 ≤ x.toNat % 2^31) :
    Rounds (exp (real x*log 2) - 1) 0x7f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 128*2^149 ≤ val x := by
    have a := (val_code x).1
    have b := (val_code x).2.1 h1
    have : value F.n 0x43000000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr h2
    rw [show value F.n 0x43000000 = 128*2^149 by decide +kernel, ← a] at this
    omega
  have X : (128:ℝ) ≤ real x := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((128*2^149 : ℤ) : ℝ) ≤ (val x : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    norm_num
  have L0 : (0:ℝ) < log 2 := by linarith [ln2_bounds.1]
  have a : exp (log 2*(128:ℕ)) = 2^128 := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
  have e : (2:ℝ)^128 ≤ exp (real x*log 2) := by
    rw [← a]
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right X L0.le
    push_cast
    linarith
  have : (0:ℝ) < 2^128 - 1 := by norm_num
  exact .inl ⟨by linarith, nearest_huge (by linarith)⟩

/-- `x = 25`: `2^25 - 1` is the midpoint between `2^25 - 2` and `2^25`, and the result is the even `2^25`. -/
theorem tie_case : Rounds (exp (real 0x41c80000#32*log 2) - 1) (as_if_exp2m1f_cr 0x41c80000#32) := by
  have r : as_if_exp2m1f_cr 0x41c80000#32 = 0x4c000000#32 := by decide +kernel
  have v : real 0x41c80000#32 = 25 := by
    unfold real
    rw [show val 0x41c80000#32 = 25*2^149 by decide +kernel]
    norm_num
  have a : exp (log 2*(25:ℕ)) = 2^25 := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
  have c : cut 0x4bffffff = 2^25 - 1 := by
    unfold cut
    rw [show mid 0x4bffffff = 2^175 - 2^150 by decide +kernel, Nat.cast_sub (by norm_num)]
    norm_num
  rw [r, v, show (25:ℝ)*log 2 = log 2*(25:ℕ) by push_cast; ring, a]
  refine .inl ⟨by norm_num, ?_⟩
  rw [← c]
  exact nearest_tie (by decide) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

/-! Single inputs. -/

theorem near_point {g : ℕ} {s : ℤ} {y : W} (ne : s ≠ 0) (sy : 2^31 ≤ y.toNat ↔ s < 0)
    (ok : AsIf.Exp2m1.checkNear g s (y.toNat % 2^31) = true) : Rounds (exp ((s:ℝ)*log 2/2^g) - 1) y := by
  have L0 : (0:ℝ) < log 2 := by linarith [ln2_bounds.1]
  unfold AsIf.Exp2m1.checkNear at ok
  rw [← mag_eq] at ok
  have b := pnear_of_between (mix_one (decide (s < 0))).1.le ok
  have sg := sign_of (s := s) (g := g)
  exact signed_of_mix (decide_eq_decide.mpr sg.symm)
    (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') (by positivity)) (sy.trans sg.symm) b

theorem far_point {g : ℕ} {s : ℤ} {y : W} (g1 : 17 ≤ g) (g2 : g ≤ 60) (hs : s.natAbs ≤ 2^24) (ne : s ≠ 0)
    (sy : 2^31 ≤ y.toNat ↔ s < 0) (ok : AsIf.Exp2m1.checkFar g s (y.toNat % 2^31) = true) :
    Rounds (exp ((s:ℝ)*log 2/2^g) - 1) y := by
  have L0 : (0:ℝ) < log 2 := by linarith [ln2_bounds.1]
  unfold AsIf.Exp2m1.checkFar at ok
  rw [← mag_eq] at ok
  have b := pnearest_of_between ((x_bound g1 hs).trans (by norm_num)) (scale_of g1 g2 hs) ok
  have sg := sign_of (s := s) (g := g)
  exact signed_of_mix (decide_eq_decide.mpr sg.symm)
    (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') (by positivity)) (sy.trans sg.symm) b

/-- **The table.** -/
theorem table_case {x : W} (h : x ∈ AsIf.Exp2m1.hardWords) :
    Rounds (exp (real x*log 2) - 1) (as_if_exp2m1f_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Exp2m1.entries_ok x h
  unfold AsIf.Exp2m1.hardOk at ok
  extract_lets g m neg s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨e, g17⟩, g149⟩, sy⟩, b⟩ := ok
  have m0 : 2^23 ≤ m ∧ m < 2^24 := by omega
  have sm : s.natAbs = m ∧ (s < 0 ↔ neg = true) := by
    cases hn : neg <;> simp only [s, hn, Bool.cond_true, Bool.cond_false] <;> constructor <;>
      first | omega | (simp; omega) | simp
  have ne : s ≠ 0 := by omega
  have hX : real x*log 2 = s*log 2/2^g := by rw [shape_real g149 e]; ring
  have sy' : 2^31 ≤ (as_if_exp2m1f_cr x).toNat ↔ s < 0 := by
    rw [sm.2, ← sy, decide_eq_true_eq]
  rw [hX]
  cases hb : Nat.ble 26 g
  · rw [hb, Bool.cond_false] at b
    have c : g < 26 := by
      by_contra k
      rw [Nat.ble_eq.mpr (by omega)] at hb
      exact Bool.false_ne_true hb.symm
    exact far_point g17 (by omega) (by omega) ne sy' b
  · rw [hb, Bool.cond_true] at b
    exact near_point ne sy' b

/-! The lines: `|x| ≤ 2^-60`, subnormals included. -/

theorem line_case {x : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 60 ≤ g) (g2 : g ≤ 149) (m1 : 1 ≤ s.natAbs)
    (m2 : s.natAbs < 2^24) (big : g < 149 → 2^23 ≤ s.natAbs) (e : val x = s*2^(149-g))
    (w : AsIf.Exp.wordOf g s = x) (hard : x ∉ AsIf.Exp2m1.hardWords)
    (N : Rounds V (AsIf.Exp2m1.outcome x)) (err : |V - (exp (real x*log 2) - 1)| ≤ e2)
    (room : e2*2^g ≤ (if g < 75 then 305/100 else 86/100)*s.natAbs/2^48) :
    Rounds (exp (real x*log 2) - 1) (AsIf.Exp2m1.outcome x) := by
  have l := ln2_bounds
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have ne : s ≠ 0 := by omega
  have hX : real x*log 2 = s*log 2/2^g := by rw [shape_real g2 e]; ring
  rw [hX] at err ⊢
  have Xne : (s:ℝ)*log 2/2^g ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') G.ne'
  have M0 : (0:ℝ) ≤ s.natAbs := Nat.cast_nonneg _
  have M1 : (1:ℝ) ≤ s.natAbs := by exact_mod_cast m1
  have M2 : (s.natAbs:ℝ) < 2^24 := by exact_mod_cast m2
  have aX : |(s:ℝ)*log 2/2^g| = s.natAbs*log 2/2^g := by
    rw [abs_div, abs_mul, abs_of_pos L0, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  have small : e2 < |exp ((s:ℝ)*log 2/2^g) - 1| := by
    have X1 : |(s:ℝ)*log 2/2^g| ≤ 1 := by
      rw [aX, div_le_one G]
      have G60 : (2:ℝ)^60 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
      calc (s.natAbs:ℝ)*log 2 ≤ 2^24*1 := mul_le_mul M2.le (by linarith [l.2]) L0.le (by norm_num)
        _ ≤ 2^60 := by norm_num
        _ ≤ _ := G60
    have h := half_under X1
    rw [aX] at h
    have r : e2*2^g ≤ 305/100*s.natAbs/2^48 := by
      refine room.trans ?_
      split_ifs <;> linarith
    have ml := mul_le_mul_of_nonneg_left l.1.le M0
    have k : (s.natAbs:ℝ)*log 2/2^g/2*2^g = s.natAbs*log 2/2 := by
      field_simp
    have h' := mul_le_mul_of_nonneg_right h G.le
    have : e2*2^g < |exp ((s:ℝ)*log 2/2^g) - 1| *2^g := by linarith
    exact lt_of_mul_lt_mul_right this G.le
  have sg := sign_of (s := s) (g := g)
  have sy : 2^31 ≤ (AsIf.Exp2m1.outcome x).toNat ↔ s < 0 :=
    (sign_of_rounds Xne N (lt_of_le_of_lt err small)).trans sg
  by_cases listed : (g < 149 ∧ Power.key g s.natAbs (decide (s < 0)) ∈ AsIf.Exp2m1.left) ∨
      (g = 149 ∧ Power.key g s.natAbs (decide (s < 0)) ∈ AsIf.Exp2m1.lowLeft)
  · have p : Power.pointOk AsIf.Exp2m1.checkNear AsIf.Exp2m1.hardWords AsIf.Exp2m1.fast g s = true := by
      rcases listed with ⟨-, k⟩ | ⟨-, k⟩
      · have := Power.of_keys AsIf.Exp2m1.left_points m2 k
        rwa [cond_abs] at this
      · have := Power.of_keys AsIf.Exp2m1.low_points m2 k
        rwa [cond_abs] at this
    exact near_point ne sy (AsIf.Exp2m1.point_sound w hard p)
  · refine settle (neg := decide (s < 0)) (decide_eq_decide.mpr sg.symm) Xne N err small fun w' W hW hN => ?_
    exact line_step g1 g2 m1 m2 big (by rw [ite_abs]) (fun h k => listed (.inl ⟨h, k⟩))
      (fun h k => listed (.inr ⟨h, k⟩)) room hW hN

/-- `|x| < 2^-51`: the branch with one product. -/
theorem tiny_case {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x26000000)
    (hard : x ∉ AsIf.Exp2m1.hardWords) : Rounds (exp (real x*log 2) - 1) (AsIf.Exp2m1.outcome x) := by
  obtain ⟨V, N, err⟩ := tiny_val pos lt
  rw [← AsIf.Exp2m1.outcome_tiny lt] at N
  obtain ⟨g, s, g1, g2, m1, m2, big, e, w⟩ : ∃ (g : ℕ) (s : ℤ), 75 ≤ g ∧ g ≤ 149 ∧ 1 ≤ s.natAbs ∧
      s.natAbs < 2^24 ∧ (g < 149 → 2^23 ≤ s.natAbs) ∧ val x = s*2^(149-g) ∧ AsIf.Exp.wordOf g s = x := by
    by_cases n : 0x00800000 ≤ x.toNat % 2^31
    · obtain ⟨g, s, hg, -, -, s1, s2, e, w⟩ := AsIf.Exp.word_at n (by omega)
      exact ⟨g, s, by omega, by omega, by omega, s2, fun _ => s1, e, w⟩
    · obtain ⟨s, hs, e, w⟩ := sub_word pos (by omega)
      exact ⟨149, s, by omega, le_rfl, by omega, by omega, fun h => absurd h (lt_irrefl _), e, w⟩
  have G : (0:ℝ) < 2^g := by positivity
  have au : |real x| = s.natAbs/2^g := by
    rw [shape_real g2 e, abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  refine line_case (by omega) g2 m1 m2 big e w hard N err ?_
  rw [au, ite_eq_right (show ¬ g < 75 by omega),
    show 85/100*((s.natAbs:ℝ)/2^g)/2^48*2^g = 85/100*s.natAbs/2^48 by
      field_simp]
  have : (0:ℝ) ≤ s.natAbs := Nat.cast_nonneg _
  linarith

/-- `2^-60 < |x| ≤ 2^-36`: the branch near 0 on the lines. -/
theorem near_line_case {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 60 ≤ g) (g2 : g ≤ 74)
    (s1 : 2^23 ≤ s.natAbs) (s2 : s.natAbs < 2^24) (e : val x = s*2^(149-g)) (w : AsIf.Exp.wordOf g s = x)
    (hard : x ∉ AsIf.Exp2m1.hardWords) (o : AsIf.Exp2m1.outcome x = Power.near AsIf.Exp2m1.ln2 x) :
    Rounds (exp (real x*log 2) - 1) (AsIf.Exp2m1.outcome x) := by
  have size : (val x).natAbs = s.natAbs*2^(149-g) := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^98 ≤ (val x).natAbs := by
    rw [size]
    calc 2^98 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ s1
  have hi : (val x).natAbs ≤ 2^147 := by
    rw [size]
    calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2.le
      _ = 2^(24 + (149-g)) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, 149 - g = 21 + k := ⟨149 - g - 21, by omega⟩
  have dx : (2^21 : ℤ) ∣ val x := ⟨s*2^k, by rw [e, hk, pow_add]; ring⟩
  obtain ⟨V, N, err⟩ := near_val fx lo hi dx
  rw [← o] at N
  refine line_case g1 (by omega) (by omega) s2 (fun _ => s1) e w hard N err ?_
  have G : (0:ℝ) < 2^g := by positivity
  have au : |real x| = s.natAbs/2^g := by
    rw [shape_real (by omega) e, abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  rw [ite_eq_left (show g < 75 by omega), au]
  have G60 : (2:ℝ)^60 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
  have M0 : (0:ℝ) ≤ s.natAbs := Nat.cast_nonneg _
  have M2 : (s.natAbs:ℝ) < 2^24 := by exact_mod_cast s2
  have u0 : 0 ≤ (s.natAbs:ℝ)/2^g := div_nonneg M0 G.le
  have u1 : (s.natAbs:ℝ)/2^g ≤ 1/2^36 := by
    rw [div_le_iff₀ G]
    calc (s.natAbs:ℝ) ≤ 2^24 := M2.le
      _ = 1/2^36*2^60 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left G60 (by norm_num)
  have mu : (s.natAbs:ℝ) = (s.natAbs:ℝ)/2^g*2^g := (div_mul_cancel₀ _ G.ne').symm
  generalize (s.natAbs:ℝ)/2^g = u at u0 u1 mu ⊢
  rw [mu]
  have u2 : u^2 ≤ u*(1/2^36) := by rw [sq]; exact mul_le_mul_of_nonneg_left u1 u0
  have u10 : u^10 ≤ u := pow_le_of_le_one u0 (u1.trans (by norm_num)) (by norm_num)
  have u11 : u^11 ≤ u*(1/2^36) := by
    calc u^11 = u*u^10 := by ring
      _ ≤ u*u := mul_le_mul_of_nonneg_left u10 u0
      _ ≤ u*(1/2^36) := mul_le_mul_of_nonneg_left u1 u0
  have q : (304/100*u + 11*u^2)/2^48 + u^11/2^30 ≤ 305/100*u/2^48 := by linarith
  calc ((304/100*u + 11*u^2)/2^48 + u^11/2^30)*2^g ≤ 305/100*u/2^48*2^g := mul_le_mul_of_nonneg_right q G.le
    _ = _ := by ring

/-! The patches: `2^-36 < |x| ≤ 1/4`. -/

theorem patch_case {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 26 ≤ g) (g2 : g ≤ 59)
    (s1 : 2^23 ≤ s.natAbs) (s2 : s.natAbs < 2^24 ∨ (g = 26 ∧ s.natAbs ≤ 2^24)) (e : val x = s*2^(149-g))
    (w : AsIf.Exp.wordOf g s = x) (hard : x ∉ AsIf.Exp2m1.hardWords)
    (o : AsIf.Exp2m1.outcome x = Power.near AsIf.Exp2m1.ln2 x) :
    Rounds (exp (real x*log 2) - 1) (AsIf.Exp2m1.outcome x) := by
  have l := ln2_bounds
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have s2' : s.natAbs ≤ 2^24 := by omega
  have ne : s ≠ 0 := by omega
  have size : (val x).natAbs = s.natAbs*2^(149-g) := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^98 ≤ (val x).natAbs := by
    rw [size]
    calc 2^98 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ s1
  have hi : (val x).natAbs ≤ 2^147 := by
    rw [size]
    calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2'
      _ = 2^(24 + (149-g)) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, 149 - g = 21 + k := ⟨149 - g - 21, by omega⟩
  have dx : (2^21 : ℤ) ∣ val x := ⟨s*2^k, by rw [e, hk, pow_add]; ring⟩
  obtain ⟨V, N, err⟩ := near_val fx lo hi dx
  rw [← o] at N
  have hx := shape_real (by omega) e
  have hX : real x*log 2 = s*log 2/2^g := by rw [hx]; ring
  have au : |real x| = s.natAbs/2^g := by rw [hx, abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  rw [hX, au] at err
  rw [hX]
  have M1 : (2:ℝ)^23 ≤ s.natAbs := by exact_mod_cast s1
  have M2 : (s.natAbs:ℝ) ≤ 2^24 := by exact_mod_cast s2'
  have aX : |(s:ℝ)*log 2/2^g| = s.natAbs/2^g*log 2 := by
    rw [abs_div, abs_mul, abs_of_pos L0, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]; ring
  have sa : |(s:ℝ)/2^g| = s.natAbs/2^g := by rw [abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  have u0 : 0 < (s.natAbs:ℝ)/2^g := div_pos (by linarith) G
  have u4 : (s.natAbs:ℝ)/2^g ≤ 1/4 := by
    rw [div_le_iff₀ G]
    calc (s.natAbs:ℝ) ≤ 2^24 := M2
      _ = 1/4*2^26 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) g1) (by norm_num)
  generalize hu : (s.natAbs:ℝ)/2^g = u at err aX sa u0 u4
  -- The error of the branch against the value.
  have u2 : u^2 ≤ u*(1/4) := by rw [sq]; exact mul_le_mul_of_nonneg_left u4 u0.le
  have u10 : u^10 ≤ 1/2^20 := by
    calc u^10 ≤ (1/4)^10 := pow_le_pow_left₀ u0.le u4 10
      _ = 1/2^20 := by norm_num
  have u11 : u^11 ≤ u*(1/2^20) := by
    calc u^11 = u*u^10 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left u10 u0.le
  have E6 : (304/100*u + 11*u^2)/2^48 + u^11/2^30 ≤ 7*u/2^48 := by linarith
  have uL : u*log 2 ≤ 1/4 := by
    calc u*log 2 ≤ (1/4)*1 := mul_le_mul u4 (by linarith [l.2]) L0.le (by norm_num)
      _ = 1/4 := by norm_num
  have X1 : |(s:ℝ)*log 2/2^g| ≤ 1 := by rw [aX]; linarith
  have hb := half_under X1
  rw [aX] at hb
  have ul := mul_le_mul_of_nonneg_left l.1.le u0.le
  have small : (304/100*u + 11*u^2)/2^48 + u^11/2^30 < |exp ((s:ℝ)*log 2/2^g) - 1| := by linarith
  have Xne : (s:ℝ)*log 2/2^g ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') G.ne'
  have sg := sign_of (s := s) (g := g)
  have sy := (sign_of_rounds Xne N (lt_of_le_of_lt err small)).trans sg
  obtain ⟨r, mem, rg, rlo, rhi⟩ := AsIf.Exp2m1.find_patch g1 g2 s1 s2
  obtain ⟨swept, points⟩ := AsIf.Exp2m1.all_patches r mem
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := Power.of_pointRange points soft rlo rhi
    rw [rg] at p
    exact near_point ne sy (AsIf.Exp2m1.point_sound w hard p)
  have fit := List.all_eq_true.mp AsIf.Exp2m1.patches_fit r mem
  unfold AsIf.Exp2m1.patchFits AsIf.Exp2m1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨rh, rmul⟩, -⟩, -⟩, rsign⟩, rmix⟩, ok⟩, sz1, sz2, -⟩ := fit
  have ends := List.all_eq_true.mp AsIf.Exp2m1.patch_ends r mem
  unfold AsIf.Exp2m1.patchEndsOk at ends
  rw [Bool.and_eq_true] at ends
  have bud := List.all_eq_true.mp AsIf.Exp2m1.patches_budget r mem
  unfold AsIf.Exp2m1.patchBudget at bud
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bud
  obtain ⟨rK, bud⟩ := bud
  have neg : decide (r.hi ≤ 0) = decide (s < 0) := decide_eq_decide.mpr (by omega)
  rw [neg] at rmix
  refine settle (neg := decide (s < 0)) (decide_eq_decide.mpr sg.symm) Xne N err small fun w' W hW hN => ?_
  rw [← rmix] at hW ⊢
  obtain ⟨K0, r1, r2⟩ := prange_of_ends (m := r.mix) (by omega) (by omega) rlo rhi sz1 sz2 ends.1 ends.2
    (by rw [rmix]; exact straight _ _ _)
  rw [rg] at r1 r2
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have ma : mixAt r.mix ((s:ℝ)*log 2/2^g) = |exp ((s:ℝ)*log 2/2^g) - 1| := by
    rw [rmix]; exact mix_abs (decide_eq_decide.mpr sg.symm)
  -- The exponent of the patch, `mul*s/2^h`.
  have hmul : (r.mul:ℝ)*s/2^r.h = 799144290325165979/2^60*((s:ℝ)/2^g) := by
    rw [rmul, rh, rg, pow_add]; push_cast; ring
  have xa : |(r.mul:ℝ)*s/2^r.h| ≤ 7/10*u := by
    rw [hmul, abs_mul, abs_of_pos (show (0:ℝ) < 799144290325165979/2^60 by norm_num), sa]
    exact mul_le_mul_of_nonneg_right (by norm_num) u0.le
  have X3 : |(r.mul:ℝ)*s/2^r.h|^3/2^63 ≤ u/2^68 := by
    have a : |(r.mul:ℝ)*s/2^r.h|^3 ≤ (7/10*u)^3 := pow_le_pow_left₀ (abs_nonneg _) xa 3
    have b : u*u^2 ≤ u*(u*(1/4)) := mul_le_mul_of_nonneg_left u2 u0.le
    have c : u*(u*(1/4)) ≤ u*(1/4*(1/4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u4 (by norm_num)) u0.le
    have d : (7/10*u)^3 = 343/1000*(u*u^2) := by ring
    linarith
  have dX : |(r.mul:ℝ)*s/2^r.h - s*log 2/2^g| ≤ 27/100/2^60*u := by
    rw [hmul, show (799144290325165979:ℝ)/2^60*((s:ℝ)/2^g) - s*log 2/2^g =
      ((s:ℝ)/2^g)*((799144290325165979:ℝ)/2^60 - log 2) by ring, abs_mul, sa, abs_sub_comm]
    calc u*|log 2 - 799144290325165979/2^60| ≤ u*(27/100/2^60) := mul_le_mul_of_nonneg_left mul_tight u0.le
      _ = _ := by ring
  have d1 : 27/100/2^60*u ≤ 1 := by linarith
  have eX : exp ((s:ℝ)*log 2/2^g) ≤ 13/10 := exp_quarter (by
    have := le_abs_self ((s:ℝ)*log 2/2^g); rw [aX] at this; linarith)
  have dE := exp_sub_exp eX dX d1
  have dd : (27/100/2^60*u)^2 ≤ 27/100/2^60*u := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) d1
  have mD : |mixAt r.mix ((r.mul:ℝ)*s/2^r.h) - mixAt r.mix ((s:ℝ)*log 2/2^g)| ≤
      13/10*(2*(27/100/2^60*u)) := by
    rw [rmix, mix_diff]; linarith
  -- The budget of the patch, in real numbers.
  have bud' := (Rat.cast_lt (K := ℝ)).mpr bud
  push_cast at bud'
  have hA : ((AsIf.Exp2m1.patchTop r : ℚ) : ℝ) = ((max r.lo.natAbs (r.hi-1).natAbs : ℕ) : ℝ)/2^g := by
    unfold AsIf.Exp2m1.patchTop
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, rg]
  have uA : u ≤ ((AsIf.Exp2m1.patchTop r : ℚ) : ℝ) := by
    rw [hA, ← hu]
    have : s.natAbs ≤ max r.lo.natAbs (r.hi-1).natAbs := by omega
    have : (s.natAbs:ℝ) ≤ ((max r.lo.natAbs (r.hi-1).natAbs : ℕ) : ℝ) := by exact_mod_cast this
    exact div_le_div_of_nonneg_right this G.le
  generalize ((AsIf.Exp2m1.patchTop r : ℚ) : ℝ) = A at bud' uA
  have two : (2:ℝ)^((-r.K).toNat)*2^r.K = 1 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have h3 := mul_lt_mul_of_pos_right bud' K1
  rw [mul_assoc, two, mul_one] at h3
  have uA2 : u^2 ≤ A*A := by rw [sq]; exact mul_le_mul uA uA u0.le (u0.le.trans uA)
  have uA11 : u^11 ≤ A^11 := pow_le_pow_left₀ u0.le uA 11
  have mm := (mix_one (decide (s < 0))).1
  rw [← rmix] at mm
  refine ppatch_nearest (by omega) (xa.trans (by linarith)) ok swept rlo rhi soft K0 r1 r2 hW ?_ ?_ hN
  · rw [mm, one_mul]
    linarith
  · rw [ma] at r2
    linarith

/-! The spans: `1/4 < |x| < 128`, above `-25`. -/

theorem span_case {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 17 ≤ g) (g2 : g ≤ 25) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24) (edge : g = 25 → s.natAbs ≠ 2^23)
    (low : s < 0 → 19 ≤ g ∧ (g = 19 → -0xc7ffff ≤ s)) (e : val x = s*2^(149-g))
    (w : AsIf.Exp.wordOf g s = x) (soft25 : x ∉ AsIf.Exp2m1.skipWords)
    (o : AsIf.Exp2m1.outcome x = AsIf.Exp2m1.far x) :
    Rounds (exp (real x*log 2) - 1) (AsIf.Exp2m1.outcome x) := by
  have l := ln2_bounds
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have ne : s ≠ 0 := by omega
  have hx := shape_real (by omega) e
  have M1 : (2:ℝ)^23 ≤ s.natAbs := by exact_mod_cast s1
  have M2 : (s.natAbs:ℝ) < 2^24 := by exact_mod_cast s2
  have au : |real x| = s.natAbs/2^g := by rw [hx, abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  have hxv : (val x).natAbs ≤ 2^157 := by
    rw [e, Int.natAbs_mul, Int.natAbs_pow]
    calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2.le
      _ = 2^(24 + (149-g)) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have away : 1/4 ≤ |real x| := by
    rw [au, le_div_iff₀ G]
    calc (1/4:ℝ)*2^g ≤ 1/4*2^25 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) g2) (by norm_num)
      _ = 2^23 := by norm_num
      _ ≤ _ := M1
  have lo : -25 ≤ real x := by
    rcases le_or_gt 0 s with p | n
    · have a : (0:ℝ) ≤ s := by exact_mod_cast p
      have := div_nonneg a G.le
      rw [hx]; linarith
    · obtain ⟨g19, k⟩ := low n
      by_cases c : g = 19
      · have a : ((-0xc7ffff : ℤ) : ℝ) ≤ s := by exact_mod_cast k c
        rw [hx, c, le_div_iff₀ (by positivity)]
        norm_num at a ⊢
        linarith
      · have b : |real x| ≤ 16 := by
          rw [au, div_le_iff₀ G]
          calc (s.natAbs:ℝ) ≤ 2^24 := M2.le
            _ = 16*2^20 := by norm_num
            _ ≤ 16*2^g := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
        linarith [(abs_le.mp b).1]
  obtain ⟨V, N, err⟩ := far_val fx hxv lo away
  rw [← o] at N
  have hX : real x*log 2 = s*log 2/2^g := by rw [hx]; ring
  have lo' : -25*log 2 ≤ (s:ℝ)*log 2/2^g := by rw [← hX]; exact mul_le_mul_of_nonneg_right lo L0.le
  have away' : 1732/10000 ≤ |(s:ℝ)*log 2/2^g| := by
    rw [← hX, abs_mul, abs_of_pos L0]
    have := mul_le_mul_of_nonneg_right away L0.le
    linarith [l.1]
  rw [hX] at err ⊢
  obtain ⟨fa1, fa2⟩ := far_away away'
  have E0 := exp_pos ((s:ℝ)*log 2/2^g)
  have small : (18*exp ((s:ℝ)*log 2/2^g) + 101/100)/2^48 < |exp ((s:ℝ)*log 2/2^g) - 1| := by linarith
  have Xne : (s:ℝ)*log 2/2^g ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') G.ne'
  have sg := sign_of (s := s) (g := g)
  have sy := (sign_of_rounds Xne N (lt_of_le_of_lt err small)).trans sg
  obtain ⟨r, mem, rg, rlo, rhi⟩ := AsIf.Exp2m1.find_span g1 g2 s1 s2 edge low
  obtain ⟨swept, points⟩ := AsIf.Exp2m1.all_spans r mem
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := Power.of_pointRange points soft rlo rhi
    rw [rg] at p
    exact far_point g1 (by omega) s2.le ne sy (AsIf.Exp2m1.point_sound w soft25 p)
  have fit := List.all_eq_true.mp AsIf.Exp2m1.spans_fit r mem
  unfold AsIf.Exp2m1.spanFits AsIf.Exp2m1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨rr1, rr2⟩, rsign⟩, rmix⟩, ok⟩, sz1, sz2, -⟩, -⟩, rstep⟩ := fit
  have ends := List.all_eq_true.mp AsIf.Exp2m1.span_ends r mem
  unfold AsIf.Exp2m1.spanEndsOk at ends
  rw [Bool.and_eq_true] at ends
  have neg : decide (r.hi ≤ 0) = decide (s < 0) := decide_eq_decide.mpr (by omega)
  rw [neg] at rmix
  refine settle (neg := decide (s < 0)) (decide_eq_decide.mpr sg.symm) Xne N err small fun w' W hW hN => ?_
  rw [← rmix] at hW ⊢
  obtain ⟨K0, r1, r2⟩ := prange_of_ends (m := r.mix) (by omega) (by omega) rlo rhi sz1 sz2 ends.1 ends.2
    (by rw [rmix]; exact straight _ _ _)
  rw [rg] at r1 r2
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have ma : mixAt r.mix ((s:ℝ)*log 2/2^g) = |exp ((s:ℝ)*log 2/2^g) - 1| := by
    rw [rmix]; exact mix_abs (decide_eq_decide.mpr sg.symm)
  -- The exponent of the cells, `step*s/2^80`.
  have st0 : |(r.step:ℝ)*2^(20+g) - AsIf.Exp2m1.rate| ≤ 2^(19+g) := by
    have := (Nat.cast_le (α := ℝ)).mpr rstep
    rw [rg, Nat.cast_natAbs, Int.cast_abs] at this
    push_cast at this
    exact this
  have st : |(r.step:ℝ)/2^80 - (AsIf.Exp2m1.rate:ℝ)/2^(100+g)| ≤ 1/2^81 := by
    have e1 : (r.step:ℝ)/2^80 - (AsIf.Exp2m1.rate:ℝ)/2^(100+g) =
        ((r.step:ℝ)*2^(20+g) - AsIf.Exp2m1.rate)/2^(100+g) := by
      rw [show 100+g = 80 + (20+g) by ring, pow_add (2:ℝ) 80 (20+g)]
      field_simp
    have e2 : (2:ℝ)^(19+g)/2^(100+g) = 1/2^81 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; omega
    rw [e1, abs_div, abs_of_pos (show (0:ℝ) < 2^(100+g) by positivity), ← e2]
    exact div_le_div_of_nonneg_right st0 (by positivity)
  have sa : |(s:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast s2.le
  have sg2 : |(s:ℝ)/2^g| ≤ 2^24/2^17 := by
    rw [abs_div, abs_of_pos G]
    calc |(s:ℝ)|/2^g ≤ 2^24/2^g := div_le_div_of_nonneg_right sa G.le
      _ ≤ 2^24/2^17 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) g1)
  have dX : |(s:ℝ)*log 2/2^g - r.step*s/2^80| ≤ 1/2^56 := by
    have e3 : (s:ℝ)*log 2/2^g - r.step*s/2^80 = -((s:ℝ)*((r.step:ℝ)/2^80 - (AsIf.Exp2m1.rate:ℝ)/2^(100+g)) +
        (s:ℝ)/2^g*((AsIf.Exp2m1.rate:ℝ)/2^100 - log 2)) := by
      ring
    rw [e3, abs_neg]
    calc _ ≤ |(s:ℝ)*((r.step:ℝ)/2^80 - (AsIf.Exp2m1.rate:ℝ)/2^(100+g))| +
          |(s:ℝ)/2^g*((AsIf.Exp2m1.rate:ℝ)/2^100 - log 2)| := abs_add_le _ _
      _ = |(s:ℝ)| *|(r.step:ℝ)/2^80 - (AsIf.Exp2m1.rate:ℝ)/2^(100+g)| +
          |(s:ℝ)/2^g| *|(AsIf.Exp2m1.rate:ℝ)/2^100 - log 2| := by rw [abs_mul, abs_mul]
      _ ≤ 2^24*(1/2^81) + 2^24/2^17*(1/2^102) := add_le_add
          (mul_le_mul sa st (abs_nonneg _) (by positivity))
          (mul_le_mul sg2 (by rw [abs_sub_comm]; exact rate_tight) (abs_nonneg _) (by positivity))
      _ ≤ _ := by norm_num
  obtain ⟨-, xb2⟩ := abs_le.mp (x_bound g1 s2.le)
  obtain ⟨dXa1, dXa2⟩ := abs_le.mp dX
  have hb := (mix_one (decide (s < 0)))
  rw [← rmix] at hb
  have ha : |(r.mix.a:ℝ)| = 1 := by
    have := hb.1; rw [hb.2, Int.cast_zero, abs_zero, add_zero] at this; exact this
  have dE := exp_sub_exp (E := exp ((r.step:ℝ)*s/2^80)) le_rfl dX (by norm_num)
  have E1 := exp_pos ((r.step:ℝ)*s/2^80)
  have dE' : |exp ((r.step:ℝ)*s/2^80) - exp ((s:ℝ)*log 2/2^g)| ≤
      exp ((r.step:ℝ)*s/2^80)*(2/2^56) := by
    rw [abs_sub_comm]
    refine dE.trans (mul_le_mul_of_nonneg_left ?_ E1.le)
    norm_num
  have up : exp ((s:ℝ)*log 2/2^g) ≤ exp ((r.step:ℝ)*s/2^80)*(1 + 2/2^56) := by
    have := (abs_le.mp dE').1
    linarith
  refine pspan_nearest hb.2 ha ok swept rlo rhi soft (by linarith [l.2]) (by linarith) K0 r1 r2 hW ?_ ?_ hN
  · rw [rr1, rr2]
    push_cast
    linarith
  · rw [ma] at r2
    linarith

end AsIfReal.Exp2m1
