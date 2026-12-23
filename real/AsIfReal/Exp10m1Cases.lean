import AsIfReal.Exp10m1Value
import AsIfReal.Exp10m1Line
import AsIfReal.Exp2m1Cases
import AsIf.MathCore.Exp10m1Branch
import AsIf.MathCore.Exp10m1Table
import AsIf.MathCore.Exp10m1Ends
import AsIf.MathCore.Exp10m1Budget

/-!
The classes of inputs of `as_if_exp10m1f_cr`: the table, `x ≤ -8`, overflow, and the patches, lines and
spans with their point checks. `X = x*ln 10`, so `10^x - 1 = e^X - 1`.
-/

namespace AsIfReal.Exp10m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIfReal.Exp2m1 (shape_real half_under far_away mix_abs mix_diff mix_one cond_abs ite_abs sub_word
  nearest_huge exp_sub_exp signed_of_mix sign_of_rounds pnearest_of_between pspan_nearest)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

theorem sign_of {s : ℤ} {g : ℕ} : (s:ℝ)*log 10/2^g < 0 ↔ s < 0 := by
  have L0 : (0:ℝ) < log 10 := by linarith [ln10_bounds.1]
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

/-! The ends. -/

/-- `x ≤ -8`: `10^x - 1` is within `10^-8` of -1, and rounds to -1. -/
theorem low_case {x : W} (h1 : 2^31 ≤ x.toNat) (h2 : 0x41000000 ≤ x.toNat % 2^31) :
    Rounds (exp (real x*log 10) - 1) 0xbf800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : val x ≤ -(8*2^149) := by
    have a := (val_code x).1
    have b := (val_code x).2.2 h1
    have : value F.n 0x41000000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr h2
    rw [show value F.n 0x41000000 = 8*2^149 by decide +kernel, ← a] at this
    omega
  have X : real x ≤ -8 := by
    unfold real
    rw [div_le_iff₀ T]
    have : (val x : ℝ) ≤ ((-(8*2^149) : ℤ) : ℝ) := by exact_mod_cast v
    refine this.trans (le_of_eq ?_)
    norm_num
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  have up : exp (real x*log 10) < 1/2^25 := by
    have a : real x*log 10 ≤ -18 := by
      have := mul_le_mul_of_nonneg_right X L0.le
      linarith [l.1]
    have b : exp (-18) < 1/2^25 := by
      rw [exp_neg, ← one_div, div_lt_div_iff₀ (exp_pos _) (by norm_num), one_mul, one_mul]
      have e : exp (18:ℝ) = exp 1^18 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e]
      calc (2:ℝ)^25 < 2.7182818283^18 := by norm_num
        _ ≤ exp 1^18 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 18
    exact (exp_le_exp.mpr a).trans_lt b
  have p := exp_pos (real x*log 10)
  right
  refine ⟨by linarith, by decide, ?_⟩
  rw [neg_sub, show (0xbf800000#32 &&& 0x7fffffff#32 : W) = 0x3f800000#32 by decide]
  exact nearest_one (by linarith) (by linarith)

/-- `x ≥ 0x421a209b`, about 38.5318413: `10^x ≥ 2^128`, overflow. -/
theorem high_case {x : W} (h1 : x.toNat < 2^31) (h2 : 0x421a209b ≤ x.toNat % 2^31) :
    Rounds (exp (real x*log 10) - 1) 0x7f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0x9a209b*2^131 ≤ val x := by
    have a := (val_code x).1
    have b := (val_code x).2.1 h1
    have : value F.n 0x421a209b ≤ value F.n (x.toNat % 2^31) := value_le.mpr h2
    rw [show value F.n 0x421a209b = 0x9a209b*2^131 by decide +kernel, ← a] at this
    omega
  have X : (0x9a209b/2^18:ℝ) ≤ real x := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((0x9a209b*2^131 : ℤ) : ℝ) ≤ (val x : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    norm_num
  have t := ln10_bounds
  have t' := abs_le.mp ln10_near
  have b : (AsIf.Exp10.base : ℝ) = 2918873375210475425442079017697 := by unfold AsIf.Exp10.base; norm_num
  rw [b] at t'
  have l := abs_le.mp ln2_near
  have n : 128*(ln2 + 1/2^99) ≤ (2918873375210475425442079017697/2^100 - 1/2^96)*(0x9a209b/2^18) := by
    unfold ln2; norm_num
  have m : (2918873375210475425442079017697/2^100 - 1/2^96)*(0x9a209b/2^18) ≤ real x*log 10 := by
    rw [mul_comm (real x)]
    exact mul_le_mul (by linarith [t'.1]) X (by norm_num) (by linarith [t.1])
  have e : (2:ℝ)^128 ≤ exp (real x*log 10) := by
    calc (2:ℝ)^128 = exp (128*log 2) := by
          rw [show (128:ℝ)*log 2 = log 2*(128:ℕ) by push_cast; ring, exp_mul, exp_log (by norm_num),
            rpow_natCast]
      _ ≤ _ := exp_le_exp.mpr (by linarith [l.2])
  have : (0:ℝ) < 2^128 - 1 := by norm_num
  exact .inl ⟨by linarith, nearest_huge (by linarith)⟩

/-! Single inputs. -/

theorem near_point {g : ℕ} {s : ℤ} {y : W} (g27 : 27 ≤ g) (ne : s ≠ 0) (sy : 2^31 ≤ y.toNat ↔ s < 0)
    (ok : AsIf.Exp10m1.checkNear g s (y.toNat % 2^31) = true) : Rounds (exp ((s:ℝ)*log 10/2^g) - 1) y := by
  have L0 : (0:ℝ) < log 10 := by linarith [ln10_bounds.1]
  unfold AsIf.Exp10m1.checkNear at ok
  rw [← mag_eq] at ok
  have b := pnear_of_between (mix_one (decide (s < 0))).1.le g27 ok
  have sg := sign_of (s := s) (g := g)
  exact signed_of_mix (decide_eq_decide.mpr sg.symm)
    (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') (by positivity)) (sy.trans sg.symm) b

theorem far_point {g : ℕ} {s : ℤ} {y : W} (g1 : 18 ≤ g) (g2 : g ≤ 60) (hs : s.natAbs ≤ 2^24)
    (top : g = 18 → s.natAbs ≤ 0x9a209b) (ne : s ≠ 0) (sy : 2^31 ≤ y.toNat ↔ s < 0)
    (ok : AsIf.Exp10m1.checkFar g s (y.toNat % 2^31) = true) : Rounds (exp ((s:ℝ)*log 10/2^g) - 1) y := by
  have L0 : (0:ℝ) < log 10 := by linarith [ln10_bounds.1]
  unfold AsIf.Exp10m1.checkFar at ok
  rw [← mag_eq] at ok
  have b := pnearest_of_between (small_exponent g1 hs top) (scale_of g1 g2 hs) ok
  have sg := sign_of (s := s) (g := g)
  exact signed_of_mix (decide_eq_decide.mpr sg.symm)
    (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') (by positivity)) (sy.trans sg.symm) b

/-- **The table.** Its words lie between -8 and `0x421a209b`. -/
theorem table_case {x : W} (h : x ∈ AsIf.Exp10m1.hardWords) (lo : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x41000000)
    (hi : x.toNat < 2^31 → x.toNat % 2^31 < 0x421a209b) :
    Rounds (exp (real x*log 10) - 1) (as_if_exp10m1f_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Exp10m1.entries_ok x h
  unfold AsIf.Exp10m1.hardOk at ok
  extract_lets g m neg s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨e, g17⟩, g149⟩, sy⟩, b⟩ := ok
  have m0 : 2^23 ≤ m ∧ m < 2^24 := by omega
  have sm : s.natAbs = m ∧ (s < 0 ↔ neg = true) := by
    cases hn : neg <;> simp only [s, hn, Bool.cond_true, Bool.cond_false] <;> constructor <;>
      first | omega | (simp; omega) | simp
  have ne : s ≠ 0 := by omega
  have hX : real x*log 10 = s*log 10/2^g := by rw [shape_real g149 e]; ring
  have sy' : 2^31 ≤ (as_if_exp10m1f_cr x).toNat ↔ s < 0 := by
    rw [sm.2, ← sy, decide_eq_true_eq]
  have g18 : 18 ≤ g := by
    by_cases p : 2^31 ≤ x.toNat
    · have := lo p; omega
    · have := hi (by omega); omega
  have top : g = 18 → s.natAbs ≤ 0x9a209b := by
    intro g18'
    have := hi (by
      by_contra p
      have := lo (by omega)
      omega)
    omega
  rw [hX]
  cases hb : Nat.ble 27 g
  · rw [hb, Bool.cond_false] at b
    have c : g < 27 := by
      by_contra k
      rw [Nat.ble_eq.mpr (by omega)] at hb
      exact Bool.false_ne_true hb.symm
    exact far_point g18 (by omega) (by omega) top ne sy' b
  · rw [hb, Bool.cond_true] at b
    exact near_point (Nat.ble_eq.mp hb) ne sy' b

/-! The lines: `|x| < 2^-37`, subnormals included. -/

theorem line_case {x : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 61 ≤ g) (g2 : g ≤ 149) (m1 : 1 ≤ s.natAbs)
    (m2 : s.natAbs < 2^24) (big : g < 149 → 2^23 ≤ s.natAbs) (e : val x = s*2^(149-g))
    (w : AsIf.Exp.wordOf g s = x) (hard : x ∉ AsIf.Exp10m1.hardWords)
    (N : Rounds V (AsIf.Exp10m1.outcome x)) (err : |V - (exp (real x*log 10) - 1)| ≤ e2)
    (room : e2*2^g ≤ (if g < 77 then 1131/100 else 334/100)*s.natAbs/2^48) :
    Rounds (exp (real x*log 10) - 1) (AsIf.Exp10m1.outcome x) := by
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have ne : s ≠ 0 := by omega
  have hX : real x*log 10 = s*log 10/2^g := by rw [shape_real g2 e]; ring
  rw [hX] at err ⊢
  have Xne : (s:ℝ)*log 10/2^g ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') G.ne'
  have M0 : (0:ℝ) ≤ s.natAbs := Nat.cast_nonneg _
  have M1 : (1:ℝ) ≤ s.natAbs := by exact_mod_cast m1
  have M2 : (s.natAbs:ℝ) < 2^24 := by exact_mod_cast m2
  have aX : |(s:ℝ)*log 10/2^g| = s.natAbs*log 10/2^g := by
    rw [abs_div, abs_mul, abs_of_pos L0, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  have small : e2 < |exp ((s:ℝ)*log 10/2^g) - 1| := by
    have X1 : |(s:ℝ)*log 10/2^g| ≤ 1 := by
      rw [aX, div_le_one G]
      have G61 : (2:ℝ)^61 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
      calc (s.natAbs:ℝ)*log 10 ≤ 2^24*3 := mul_le_mul M2.le (by linarith [l.2]) L0.le (by norm_num)
        _ ≤ 2^61 := by norm_num
        _ ≤ _ := G61
    have h := half_under X1
    rw [aX] at h
    have r : e2*2^g ≤ 1131/100*s.natAbs/2^48 := by
      refine room.trans ?_
      split_ifs <;> linarith
    have ml := mul_le_mul_of_nonneg_left l.1.le M0
    have k : (s.natAbs:ℝ)*log 10/2^g/2*2^g = s.natAbs*log 10/2 := by
      field_simp
    have h' := mul_le_mul_of_nonneg_right h G.le
    have : e2*2^g < |exp ((s:ℝ)*log 10/2^g) - 1| *2^g := by linarith
    exact lt_of_mul_lt_mul_right this G.le
  have sg := sign_of (s := s) (g := g)
  have sy : 2^31 ≤ (AsIf.Exp10m1.outcome x).toNat ↔ s < 0 :=
    (sign_of_rounds Xne N (lt_of_le_of_lt err small)).trans sg
  by_cases listed : (g < 149 ∧ Power.key g s.natAbs (decide (s < 0)) ∈ AsIf.Exp10m1.left) ∨
      (g = 149 ∧ Power.key g s.natAbs (decide (s < 0)) ∈ AsIf.Exp10m1.lowLeft)
  · have p : Power.pointOk AsIf.Exp10m1.checkNear AsIf.Exp10m1.hardWords AsIf.Exp10m1.fast g s = true := by
      rcases listed with ⟨-, k⟩ | ⟨-, k⟩
      · have := Power.of_keys AsIf.Exp10m1.left_points m2 k
        rwa [cond_abs] at this
      · have := Power.of_keys AsIf.Exp10m1.low_points m2 k
        rwa [cond_abs] at this
    exact near_point (by omega) ne sy (AsIf.Exp10m1.point_sound w hard p)
  · refine settle (neg := decide (s < 0)) (decide_eq_decide.mpr sg.symm) Xne N err small fun w' W hW hN => ?_
    exact line_step g1 g2 m1 m2 big (by rw [ite_abs]) (fun h k => listed (.inl ⟨h, k⟩))
      (fun h k => listed (.inr ⟨h, k⟩)) room hW hN

/-- `|x| < 2^-53`: the branch with one product. -/
theorem tiny_case {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x25000000)
    (hard : x ∉ AsIf.Exp10m1.hardWords) : Rounds (exp (real x*log 10) - 1) (AsIf.Exp10m1.outcome x) := by
  obtain ⟨V, N, err⟩ := tiny_val pos lt
  rw [← AsIf.Exp10m1.outcome_tiny lt] at N
  obtain ⟨g, s, g1, g2, m1, m2, big, e, w⟩ : ∃ (g : ℕ) (s : ℤ), 77 ≤ g ∧ g ≤ 149 ∧ 1 ≤ s.natAbs ∧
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
  rw [au, ite_eq_right (show ¬ g < 77 by omega),
    show 334/100*((s.natAbs:ℝ)/2^g)/2^48*2^g = 334/100*s.natAbs/2^48 by
      field_simp]

/-- `2^-53 ≤ |x| < 2^-37`: the branch near 0 on the lines. -/
theorem near_line_case {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 61 ≤ g) (g2 : g ≤ 76)
    (s1 : 2^23 ≤ s.natAbs) (s2 : s.natAbs < 2^24) (e : val x = s*2^(149-g)) (w : AsIf.Exp.wordOf g s = x)
    (hard : x ∉ AsIf.Exp10m1.hardWords) (o : AsIf.Exp10m1.outcome x = Power.near AsIf.Exp10m1.ln10 x) :
    Rounds (exp (real x*log 10) - 1) (AsIf.Exp10m1.outcome x) := by
  have size : (val x).natAbs = s.natAbs*2^(149-g) := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^96 ≤ (val x).natAbs := by
    rw [size]
    calc 2^96 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ s1
  have hi : (val x).natAbs ≤ 2^146 := by
    rw [size]
    calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2.le
      _ = 2^(24 + (149-g)) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, 149 - g = 21 + k := ⟨149 - g - 21, by omega⟩
  have dx : (2^21 : ℤ) ∣ val x := ⟨s*2^k, by rw [e, hk, pow_add]; ring⟩
  have G : (0:ℝ) < 2^g := by positivity
  have au : |real x| = s.natAbs/2^g := by
    rw [shape_real (by omega) e, abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  have G61 : (2:ℝ)^61 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
  have M0 : (0:ℝ) ≤ s.natAbs := Nat.cast_nonneg _
  have M2 : (s.natAbs:ℝ) < 2^24 := by exact_mod_cast s2
  have u0 : 0 ≤ (s.natAbs:ℝ)/2^g := div_nonneg M0 G.le
  have u1 : (s.natAbs:ℝ)/2^g ≤ 1/2^37 := by
    rw [div_le_iff₀ G]
    calc (s.natAbs:ℝ) ≤ 2^24 := M2.le
      _ = 1/2^37*2^61 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left G61 (by norm_num)
  obtain ⟨V, N, err⟩ := near_val fx lo hi dx (c := 121) (.inl ⟨by rw [au]; linarith, rfl⟩)
  rw [← o] at N
  refine line_case g1 (by omega) (by omega) s2 (fun _ => s1) e w hard N err ?_
  rw [ite_eq_left (show g < 77 by omega), au]
  have mu : (s.natAbs:ℝ) = (s.natAbs:ℝ)/2^g*2^g := (div_mul_cancel₀ _ G.ne').symm
  generalize (s.natAbs:ℝ)/2^g = u at u0 u1 mu ⊢
  rw [mu]
  have u2 : u^2 ≤ u*(1/2^37) := by rw [sq]; exact mul_le_mul_of_nonneg_left u1 u0
  have u10 : u^10 ≤ (1/2^37)^10 := pow_le_pow_left₀ u0 u1 10
  have u11 : u^11 ≤ u*(1/2^37)^10 := by
    calc u^11 = u*u^10 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left u10 u0
  have q : (113/10*u + 121*u^2)/2^48 + 27/100000*u^11 ≤ 1131/100*u/2^48 := by linarith
  calc ((113/10*u + 121*u^2)/2^48 + 27/100000*u^11)*2^g ≤ 1131/100*u/2^48*2^g :=
        mul_le_mul_of_nonneg_right q G.le
    _ = _ := by ring

/-! The patches: `2^-37 ≤ |x| ≤ 1/8`. -/

theorem patch_case {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 27 ≤ g) (g2 : g ≤ 60)
    (s1 : 2^23 ≤ s.natAbs) (s2 : s.natAbs < 2^24 ∨ (g = 27 ∧ s.natAbs ≤ 2^24)) (e : val x = s*2^(149-g))
    (w : AsIf.Exp.wordOf g s = x) (hard : x ∉ AsIf.Exp10m1.hardWords)
    (o : AsIf.Exp10m1.outcome x = Power.near AsIf.Exp10m1.ln10 x) :
    Rounds (exp (real x*log 10) - 1) (AsIf.Exp10m1.outcome x) := by
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have s2' : s.natAbs ≤ 2^24 := by omega
  have ne : s ≠ 0 := by omega
  have size : (val x).natAbs = s.natAbs*2^(149-g) := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^96 ≤ (val x).natAbs := by
    rw [size]
    calc 2^96 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ s1
  have hi : (val x).natAbs ≤ 2^146 := by
    rw [size]
    calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2'
      _ = 2^(24 + (149-g)) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, 149 - g = 21 + k := ⟨149 - g - 21, by omega⟩
  have dx : (2^21 : ℤ) ∣ val x := ⟨s*2^k, by rw [e, hk, pow_add]; ring⟩
  have hx := shape_real (by omega) e
  have hX : real x*log 10 = s*log 10/2^g := by rw [hx]; ring
  have au : |real x| = s.natAbs/2^g := by rw [hx, abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨c, hc, c1⟩ : ∃ c : ℝ, ((|real x| ≤ 1/16 ∧ c = 121) ∨ c = 287) ∧
      (|real x| ≤ 1/16 → c = 121) := by
    by_cases h16 : |real x| ≤ 1/16
    · exact ⟨121, .inl ⟨h16, rfl⟩, fun _ => rfl⟩
    · exact ⟨287, .inr rfl, fun h => absurd h h16⟩
  have c2 : c ≤ 287 := by rcases hc with ⟨-, rfl⟩ | rfl <;> norm_num
  obtain ⟨V, N, err⟩ := near_val fx lo hi dx hc
  rw [← o] at N
  rw [hX, au] at err
  rw [hX]
  rw [au] at c1
  have M1 : (2:ℝ)^23 ≤ s.natAbs := by exact_mod_cast s1
  have M2 : (s.natAbs:ℝ) ≤ 2^24 := by exact_mod_cast s2'
  have aX : |(s:ℝ)*log 10/2^g| = s.natAbs/2^g*log 10 := by
    rw [abs_div, abs_mul, abs_of_pos L0, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]; ring
  have sa : |(s:ℝ)/2^g| = s.natAbs/2^g := by rw [abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  have u0 : 0 < (s.natAbs:ℝ)/2^g := div_pos (by linarith) G
  have u8 : (s.natAbs:ℝ)/2^g ≤ 1/8 := by
    rw [div_le_iff₀ G]
    calc (s.natAbs:ℝ) ≤ 2^24 := M2
      _ = 1/8*2^27 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) g1) (by norm_num)
  generalize hu : (s.natAbs:ℝ)/2^g = u at err aX sa u0 u8 c1
  -- The error of the branch against the value.
  have c0 : 0 ≤ c := by rcases hc with ⟨-, rfl⟩ | rfl <;> norm_num
  have u2 : u^2 ≤ u*(1/8) := by rw [sq]; exact mul_le_mul_of_nonneg_left u8 u0.le
  have u10 : u^10 ≤ 1/2^30 := by
    calc u^10 ≤ (1/8)^10 := pow_le_pow_left₀ u0.le u8 10
      _ = 1/2^30 := by norm_num
  have u11 : u^11 ≤ u*(1/2^30) := by
    calc u^11 = u*u^10 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left u10 u0.le
  have cu : c*u^2 ≤ 287*(u*(1/8)) := mul_le_mul c2 u2 (by positivity) (by norm_num)
  have E48 : (113/10*u + c*u^2)/2^48 + 27/100000*u^11 ≤ 120*u/2^48 := by linarith
  have uL : u*log 10 ≤ 29/100 := by
    calc u*log 10 ≤ (1/8)*2.3026 := mul_le_mul u8 l.2.le L0.le (by norm_num)
      _ ≤ _ := by norm_num
  have X1 : |(s:ℝ)*log 10/2^g| ≤ 1 := by rw [aX]; linarith
  have hb := half_under X1
  rw [aX] at hb
  have ul := mul_le_mul_of_nonneg_left l.1.le u0.le
  have small : (113/10*u + c*u^2)/2^48 + 27/100000*u^11 < |exp ((s:ℝ)*log 10/2^g) - 1| := by linarith
  have Xne : (s:ℝ)*log 10/2^g ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') G.ne'
  have sg := sign_of (s := s) (g := g)
  have sy := (sign_of_rounds Xne N (lt_of_le_of_lt err small)).trans sg
  obtain ⟨r, mem, rg, rlo, rhi⟩ := AsIf.Exp10m1.find_patch g1 g2 s1 s2
  obtain ⟨swept, points⟩ := AsIf.Exp10m1.all_patches r mem
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := Power.of_pointRange points soft rlo rhi
    rw [rg] at p
    exact near_point g1 ne sy (AsIf.Exp10m1.point_sound w hard p)
  have fit := List.all_eq_true.mp AsIf.Exp10m1.patches_fit r mem
  unfold AsIf.Exp10m1.patchFits AsIf.Exp2m1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨rh, rmul⟩, -⟩, -⟩, rsign⟩, rmix⟩, ok⟩, sz1, sz2, -⟩ := fit
  have ends := List.all_eq_true.mp AsIf.Exp10m1.patch_ends r mem
  unfold AsIf.Exp10m1.patchEndsOk at ends
  rw [Bool.and_eq_true] at ends
  have bud := List.all_eq_true.mp AsIf.Exp10m1.patches_budget r mem
  unfold AsIf.Exp10m1.patchBudget at bud
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bud
  obtain ⟨rK, bud⟩ := bud
  have neg : decide (r.hi ≤ 0) = decide (s < 0) := decide_eq_decide.mpr (by omega)
  rw [neg] at rmix
  refine settle (neg := decide (s < 0)) (decide_eq_decide.mpr sg.symm) Xne N err small fun w' W hW hN => ?_
  rw [← rmix] at hW ⊢
  obtain ⟨K0, r1, r2⟩ := prange_of_ends (m := r.mix) (by omega) (by omega) rlo rhi sz1 sz2
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) ends.1 ends.2
    (by rw [rmix]; exact straight _ _ _)
  rw [rg] at r1 r2
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have ma : mixAt r.mix ((s:ℝ)*log 10/2^g) = |exp ((s:ℝ)*log 10/2^g) - 1| := by
    rw [rmix]; exact mix_abs (decide_eq_decide.mpr sg.symm)
  -- The exponent of the patch, `mul*s/2^h`.
  have hmul : (r.mul:ℝ)*s/2^r.h = 2654699869899991814/2^60*((s:ℝ)/2^g) := by
    rw [rmul, rh, rg, pow_add]; push_cast; ring
  have xa : |(r.mul:ℝ)*s/2^r.h| ≤ 2303/1000*u := by
    rw [hmul, abs_mul, abs_of_pos (show (0:ℝ) < 2654699869899991814/2^60 by norm_num), sa]
    exact mul_le_mul_of_nonneg_right (by norm_num) u0.le
  have X3 : |(r.mul:ℝ)*s/2^r.h|^3/2^61 ≤ u^2/2^54 := by
    have a : |(r.mul:ℝ)*s/2^r.h|^3 ≤ (2303/1000*u)^3 := pow_le_pow_left₀ (abs_nonneg _) xa 3
    have b : u*u^2 ≤ u^2*(1/8) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left u8 (by positivity)
    have d : (2303/1000*u)^3 = (2303/1000)^3*(u*u^2) := by ring
    have f : (2303/1000:ℝ)^3 ≤ 13 := by norm_num
    have g' : (2303/1000)^3*(u*u^2) ≤ 13*(u^2*(1/8)) := mul_le_mul f b (by positivity) (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [sq_nonneg u]
  have dX : |(r.mul:ℝ)*s/2^r.h - s*log 10/2^g| ≤ 28/100/2^60*u := by
    rw [hmul, show (2654699869899991814:ℝ)/2^60*((s:ℝ)/2^g) - s*log 10/2^g =
      ((s:ℝ)/2^g)*((2654699869899991814:ℝ)/2^60 - log 10) by ring, abs_mul, sa, abs_sub_comm]
    calc u*|log 10 - 2654699869899991814/2^60| ≤ u*(28/100/2^60) := mul_le_mul_of_nonneg_left mul_tight u0.le
      _ = _ := by ring
  have d1 : 28/100/2^60*u ≤ 1 := by linarith
  have eX : exp ((s:ℝ)*log 10/2^g) ≤ 134/100 := exp_29 (by
    have := le_abs_self ((s:ℝ)*log 10/2^g); rw [aX] at this; linarith)
  have dE := exp_sub_exp eX dX d1
  have dd : (28/100/2^60*u)^2 ≤ 28/100/2^60*u := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) d1
  have mD : |mixAt r.mix ((r.mul:ℝ)*s/2^r.h) - mixAt r.mix ((s:ℝ)*log 10/2^g)| ≤
      134/100*(2*(28/100/2^60*u)) := by
    rw [rmix, mix_diff]; linarith
  -- The budget of the patch, in real numbers.
  have hA : ((AsIf.Exp10m1.patchTop r : ℚ) : ℝ) = ((max r.lo.natAbs (r.hi-1).natAbs : ℕ) : ℝ)/2^g := by
    unfold AsIf.Exp10m1.patchTop
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, rg]
  have uA : u ≤ ((AsIf.Exp10m1.patchTop r : ℚ) : ℝ) := by
    rw [hA, ← hu]
    have : s.natAbs ≤ max r.lo.natAbs (r.hi-1).natAbs := by omega
    have : (s.natAbs:ℝ) ≤ ((max r.lo.natAbs (r.hi-1).natAbs : ℕ) : ℝ) := by exact_mod_cast this
    exact div_le_div_of_nonneg_right this G.le
  -- The coefficient of `A^2` in the budget is at least `c + 1`.
  obtain ⟨cA, hcA, bud'⟩ : ∃ cA : ℝ, c + 1 ≤ cA ∧
      (4*(114/10*((AsIf.Exp10m1.patchTop r : ℚ) : ℝ) + cA*(((AsIf.Exp10m1.patchTop r : ℚ) : ℝ)*
        ((AsIf.Exp10m1.patchTop r : ℚ) : ℝ))) + 2^50*27/100000*((AsIf.Exp10m1.patchTop r : ℚ) : ℝ)^11)*
        2^(-r.K).toNat < (r.rel : ℝ) := by
    have rb := (Rat.cast_lt (K := ℝ)).mpr bud
    split_ifs at rb with h16
    · push_cast at rb
      refine ⟨122, ?_, by linarith⟩
      have := (Rat.cast_le (K := ℝ)).mpr h16
      push_cast at this
      rw [c1 (by linarith)]; norm_num
    · push_cast at rb
      exact ⟨288, by linarith, by linarith⟩
  generalize ((AsIf.Exp10m1.patchTop r : ℚ) : ℝ) = A at bud' uA
  have two : (2:ℝ)^((-r.K).toNat)*2^r.K = 1 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have h3 : 4*(114/10*A + cA*(A*A)) + 2^50*27/100000*A^11 < r.rel*2^r.K := by
    calc _ = (4*(114/10*A + cA*(A*A)) + 2^50*27/100000*A^11)*(2^(-r.K).toNat*2^r.K) := by
          rw [two, mul_one]
      _ = (4*(114/10*A + cA*(A*A)) + 2^50*27/100000*A^11)*2^(-r.K).toNat*2^r.K := by ring
      _ < _ := mul_lt_mul_of_pos_right bud' K1
  have uA2 : u^2 ≤ A*A := by rw [sq]; exact mul_le_mul uA uA u0.le (u0.le.trans uA)
  have uA11 : u^11 ≤ A^11 := pow_le_pow_left₀ u0.le uA 11
  have cuA : (c + 1)*u^2 ≤ cA*(A*A) := mul_le_mul hcA uA2 (by positivity) (by linarith)
  have mm := (mix_one (decide (s < 0))).1
  rw [← rmix] at mm
  refine ppatch_wide (by omega) (xa.trans (by linarith)) ok swept rlo rhi soft K0 r1 r2 hW ?_ ?_ hN
  · rw [mm, one_mul]
    linarith [sq_nonneg u]
  · rw [ma] at r2
    linarith

/-! The spans: `1/8 < |x|`, `-8 < x < 0x421a209b`. -/

/-- The exponent of an input of the spans is at most 89. -/
theorem exponent_89 {g : ℕ} {z : ℤ} (g1 : 18 ≤ g) (hz : z.natAbs ≤ 2^24) (top : g = 18 → z.natAbs ≤ 0x9a209b) :
    |(z:ℝ)*log 10/2^g| ≤ 89 := by
  have l := ln10_bounds
  have G0 : (0:ℝ) < 2^g := by positivity
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  rw [abs_div, abs_mul, abs_of_pos G0, abs_of_pos L0, div_le_iff₀ G0]
  rcases Nat.lt_or_ge g 19 with g18 | g19
  · have e : g = 18 := by omega
    have : |(z:ℝ)| ≤ 0x9a209b := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast top e
    rw [e]
    calc |(z:ℝ)| * log 10 ≤ 0x9a209b*2.3026 := mul_le_mul this (by linarith [l.2]) L0.le (by norm_num)
      _ ≤ _ := by norm_num
  · have : |(z:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hz
    have g' : (2:ℝ)^19 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g19
    calc |(z:ℝ)| * log 10 ≤ 2^24*2.3026 := mul_le_mul this (by linarith [l.2]) L0.le (by norm_num)
      _ ≤ 89*2^19 := by norm_num
      _ ≤ _ := by gcongr

theorem span_case {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 18 ≤ g) (g2 : g ≤ 26) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24) (edge : g = 26 → s.natAbs ≠ 2^23) (high : 0 < s → g = 18 → s < 0x9a209b)
    (low : s < 0 → 21 ≤ g) (e : val x = s*2^(149-g)) (w : AsIf.Exp.wordOf g s = x)
    (hard : x ∉ AsIf.Exp10m1.hardWords) (o : AsIf.Exp10m1.outcome x = AsIf.Exp10m1.far x) :
    Rounds (exp (real x*log 10) - 1) (AsIf.Exp10m1.outcome x) := by
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have ne : s ≠ 0 := by omega
  have hx := shape_real (by omega) e
  have M1 : (2:ℝ)^23 ≤ s.natAbs := by exact_mod_cast s1
  have M2 : (s.natAbs:ℝ) < 2^24 := by exact_mod_cast s2
  have au : |real x| = s.natAbs/2^g := by rw [hx, abs_div, abs_of_pos G, Nat.cast_natAbs, Int.cast_abs]
  have top : g = 18 → s.natAbs ≤ 0x9a209b := by
    intro h; have := high (by by_contra n; have := low (by omega); omega) h; omega
  -- `|x| ≤ 2^(e-1)` for `e = 25 - g`.
  have size : (val x).natAbs ≤ 2^(148 + (25 - g)) := by
    rw [e, Int.natAbs_mul, Int.natAbs_pow]
    calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2.le
      _ = 2^(24 + (149-g)) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have away : 1/8 ≤ |real x| := by
    rw [au, le_div_iff₀ G]
    calc (1/8:ℝ)*2^g ≤ 1/8*2^26 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) g2) (by norm_num)
      _ = 2^23 := by norm_num
      _ ≤ _ := M1
  have h6 : |real x| ≤ 2^6 := by
    rw [au, div_le_iff₀ G]
    calc (s.natAbs:ℝ) ≤ 2^24 := M2.le
      _ = 2^6*2^18 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) g1) (by norm_num)
  have lo : -8 ≤ real x := by
    rcases le_or_gt 0 s with p | n
    · have a : (0:ℝ) ≤ s := by exact_mod_cast p
      have := div_nonneg a G.le
      rw [hx]; linarith
    · have b : |real x| ≤ 8 := by
        rw [au, div_le_iff₀ G]
        calc (s.natAbs:ℝ) ≤ 2^24 := M2.le
          _ = 8*2^21 := by norm_num
          _ ≤ 8*2^g := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (low n)) (by norm_num)
      linarith [(abs_le.mp b).1]
  obtain ⟨V, N, err⟩ := far_val fx (e := 25 - g) (by omega) size lo away h6
  rw [← o] at N
  have hX : real x*log 10 = s*log 10/2^g := by rw [hx]; ring
  have away' : 1732/10000 ≤ |(s:ℝ)*log 10/2^g| := by
    rw [← hX, abs_mul, abs_of_pos L0]
    have := mul_le_mul_of_nonneg_right away L0.le
    linarith [l.1]
  rw [hX] at err ⊢
  obtain ⟨fa1, fa2⟩ := far_away away'
  have E0 := exp_pos ((s:ℝ)*log 10/2^g)
  have P7 : (2:ℝ)^(25 - g) ≤ 128 := by
    calc (2:ℝ)^(25 - g) ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 128 := by norm_num
  have q3 : (2:ℝ)^(25 - g)*exp ((s:ℝ)*log 10/2^g) ≤ 128*exp ((s:ℝ)*log 10/2^g) :=
    mul_le_mul_of_nonneg_right P7 E0.le
  have small : ((22 + 5*2^(25 - g))*exp ((s:ℝ)*log 10/2^g) + 102/100)/2^48 <
      |exp ((s:ℝ)*log 10/2^g) - 1| := by linarith
  have Xne : (s:ℝ)*log 10/2^g ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ne) L0.ne') G.ne'
  have sg := sign_of (s := s) (g := g)
  have sy := (sign_of_rounds Xne N (lt_of_le_of_lt err small)).trans sg
  obtain ⟨r, mem, rg, rlo, rhi⟩ := AsIf.Exp10m1.find_span g1 g2 s1 s2 edge high low
  obtain ⟨swept, points⟩ := AsIf.Exp10m1.all_spans r mem
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := Power.of_pointRange points soft rlo rhi
    rw [rg] at p
    exact far_point g1 (by omega) s2.le top ne sy (AsIf.Exp10m1.point_sound w hard p)
  have fit := List.all_eq_true.mp AsIf.Exp10m1.spans_fit r mem
  unfold AsIf.Exp10m1.spanFits AsIf.Exp2m1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rr1, rr2⟩, rsign⟩, rmix⟩, ok⟩, sz1, sz2, -⟩, -⟩, -⟩, rstep⟩ := fit
  have ends := List.all_eq_true.mp AsIf.Exp10m1.span_ends r mem
  unfold AsIf.Exp10m1.spanEndsOk at ends
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at ends
  obtain ⟨⟨e1, e2⟩, e3⟩ := ends
  have ta : r.g = 18 → r.lo.natAbs ≤ 0x9a209b := fun h => by
    rcases e3 with n | ⟨p, q⟩
    · exact absurd h n
    · omega
  have tb : r.g = 18 → (r.hi-1).natAbs ≤ 0x9a209b := fun h => by
    rcases e3 with n | ⟨p, q⟩
    · exact absurd h n
    · omega
  have neg : decide (r.hi ≤ 0) = decide (s < 0) := decide_eq_decide.mpr (by omega)
  rw [neg] at rmix
  refine settle (neg := decide (s < 0)) (decide_eq_decide.mpr sg.symm) Xne N err small fun w' W hW hN => ?_
  rw [← rmix] at hW ⊢
  obtain ⟨K0, r1, r2⟩ := prange_of_ends (m := r.mix) (by omega) (by omega) rlo rhi sz1 sz2 ta tb e1 e2
    (by rw [rmix]; exact straight _ _ _)
  rw [rg] at r1 r2
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have ma : mixAt r.mix ((s:ℝ)*log 10/2^g) = |exp ((s:ℝ)*log 10/2^g) - 1| := by
    rw [rmix]; exact mix_abs (decide_eq_decide.mpr sg.symm)
  -- The exponent of the cells, `step*s/2^80`.
  have st0 : |(r.step:ℝ)*2^(20+g) - AsIf.Exp10m1.rate| ≤ 2^(19+g) := by
    have := (Nat.cast_le (α := ℝ)).mpr rstep
    rw [rg, Nat.cast_natAbs, Int.cast_abs] at this
    push_cast at this
    exact this
  have st : |(r.step:ℝ)/2^80 - (AsIf.Exp10m1.rate:ℝ)/2^(100+g)| ≤ 1/2^81 := by
    have e1 : (r.step:ℝ)/2^80 - (AsIf.Exp10m1.rate:ℝ)/2^(100+g) =
        ((r.step:ℝ)*2^(20+g) - AsIf.Exp10m1.rate)/2^(100+g) := by
      rw [show 100+g = 80 + (20+g) by ring, pow_add (2:ℝ) 80 (20+g)]
      field_simp
    have e2 : (2:ℝ)^(19+g)/2^(100+g) = 1/2^81 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; omega
    rw [e1, abs_div, abs_of_pos (show (0:ℝ) < 2^(100+g) by positivity), ← e2]
    exact div_le_div_of_nonneg_right st0 (by positivity)
  have sa : |(s:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast s2.le
  have sg2 : |(s:ℝ)/2^g| ≤ 2^24/2^18 := by
    rw [abs_div, abs_of_pos G]
    calc |(s:ℝ)|/2^g ≤ 2^24/2^g := div_le_div_of_nonneg_right sa G.le
      _ ≤ 2^24/2^18 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) g1)
  have dX : |(s:ℝ)*log 10/2^g - r.step*s/2^80| ≤ 1/2^56 := by
    have e3 : (s:ℝ)*log 10/2^g - r.step*s/2^80 = -((s:ℝ)*((r.step:ℝ)/2^80 - (AsIf.Exp10m1.rate:ℝ)/2^(100+g)) +
        (s:ℝ)/2^g*((AsIf.Exp10m1.rate:ℝ)/2^100 - log 10)) := by
      ring
    rw [e3, abs_neg]
    calc _ ≤ |(s:ℝ)*((r.step:ℝ)/2^80 - (AsIf.Exp10m1.rate:ℝ)/2^(100+g))| +
          |(s:ℝ)/2^g*((AsIf.Exp10m1.rate:ℝ)/2^100 - log 10)| := abs_add_le _ _
      _ = |(s:ℝ)| *|(r.step:ℝ)/2^80 - (AsIf.Exp10m1.rate:ℝ)/2^(100+g)| +
          |(s:ℝ)/2^g| *|(AsIf.Exp10m1.rate:ℝ)/2^100 - log 10| := by rw [abs_mul, abs_mul]
      _ ≤ 2^24*(1/2^81) + 2^24/2^18*(3/10/2^100) := add_le_add
          (mul_le_mul sa st (abs_nonneg _) (by positivity))
          (mul_le_mul sg2 (by rw [abs_sub_comm]; exact rate_tight) (abs_nonneg _) (by positivity))
      _ ≤ _ := by norm_num
  obtain ⟨-, xb2⟩ := abs_le.mp (exponent_89 g1 s2.le top)
  obtain ⟨dXa1, dXa2⟩ := abs_le.mp dX
  have hb := (mix_one (decide (s < 0)))
  rw [← rmix] at hb
  have ha : |(r.mix.a:ℝ)| = 1 := by
    have := hb.1; rw [hb.2, Int.cast_zero, abs_zero, add_zero] at this; exact this
  have dE := exp_sub_exp (E := exp ((r.step:ℝ)*s/2^80)) le_rfl dX (by norm_num)
  have E1 := exp_pos ((r.step:ℝ)*s/2^80)
  have dE' : |exp ((r.step:ℝ)*s/2^80) - exp ((s:ℝ)*log 10/2^g)| ≤
      exp ((r.step:ℝ)*s/2^80)*(2/2^56) := by
    rw [abs_sub_comm]
    refine dE.trans (mul_le_mul_of_nonneg_left ?_ E1.le)
    norm_num
  have up : exp ((s:ℝ)*log 10/2^g) ≤ exp ((r.step:ℝ)*s/2^80)*(1 + 2/2^56) := by
    have := (abs_le.mp dE').1
    linarith
  have xlo : -(8*(23026/10000)) ≤ (s:ℝ)*log 10/2^g := by
    rw [← hX]; linarith [mul_nonneg (show 0 ≤ real x + 8 by linarith) L0.le, l.2]
  -- `(22 + 5*2^e)*e^X` against `0.988*r1/4*e^X'`, `r1 = 96 + 21*2^e`.
  have r1e : (r.r1:ℝ) = 96 + 21*2^(25 - g) := by rw [rr1, AsIf.Exp10m1.r1Of, rg]; norm_num
  have q1 : (22 + 5*(2:ℝ)^(25 - g))*exp ((s:ℝ)*log 10/2^g) ≤
      (22 + 5*2^(25 - g))*(exp ((r.step:ℝ)*s/2^80)*(1 + 2/2^56)) :=
    mul_le_mul_of_nonneg_left up (by positivity)
  have q4 : 0 ≤ (2:ℝ)^(25 - g)*exp ((r.step:ℝ)*s/2^80) := by positivity
  refine pspan_nearest hb.2 ha ok swept rlo rhi soft (by linarith) (by linarith) K0 r1 r2 hW ?_ ?_ hN
  · rw [r1e, rr2]
    push_cast
    linarith
  · rw [ma] at r2
    linarith

end AsIfReal.Exp10m1
