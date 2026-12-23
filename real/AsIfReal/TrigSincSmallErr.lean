import AsIfReal.TrigSincSmallWalk
import AsIfReal.TgammaSine

/-!
The error of `sincf`'s small branch, `2^-13 ≤ x < 2^-5`: `smallBody x` is the rounded sum of a pair within
`0.7*2^-43` of `sin(πx)/(πx)` (and within `0.7*2^-46` below `2^-6`). The pair operations follow `Softplus.Rel`; the
polynomial `1 + C3 v + c5 v^2 + c7 v^3` of the C code differs from the series by `(C3+1/6)v + (c5-1/120)v^2 +
(c7+1/5040)v^3 - v^4/9!`, with the exact values of the constant words.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.TrigSinc AsIfReal.Softsign
open AsIfReal.Softplus (Rel)
open Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-- The constant words of the small branch. -/
theorem small_words : (finite 0xb9500d01#32 ∧ finite 0x3c088889#32 ∧ finite 0xbe2aaaab#32 ∧ finite 0x31aaaab0#32 ∧
    finite 0x3f800000#32) ∧ val 0xb9500d01#32 = -13634817*2^113 ∧ val 0x3c088889#32 = 8947849*2^119 ∧
    val 0xbe2aaaab#32 = -11184811*2^123 ∧ val 0x31aaaab0#32 = 11184816*2^98 ∧ val 0x3f800000#32 = 2^149 := by
  unfold finite; decide +kernel

theorem real_of {w : W} {n : ℤ} {e : ℕ} (h : val w = n*2^(149-e)) (e1 : e ≤ 149) : real w = n/2^e := by
  unfold real; rw [h]; push_cast
  rw [show (2:ℝ)^149 = 2^(149-e)*2^e by rw [← pow_add]; congr 1; omega]
  field_simp

theorem fneg_c7 : fneg 0x39500d01#32 = 0xb9500d01#32 := by decide

/-- `smallBody` with its operations named. -/
theorem small_unfold (x : W) : smallBody x = fadd
    (asif_df_add_f (asif_df_mul (asif_df_add (asif_df_mul (asif_df_add_f (asif_df_mul_f
      (asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x) (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x))
      0xb9500d01#32) 0x3c088889#32) (asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x)
      (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x))) ⟨0xbe2aaaab#32, 0x31aaaab0#32⟩)
      (asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x) (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x)))
      0x3f800000#32).hi
    (asif_df_add_f (asif_df_mul (asif_df_add (asif_df_mul (asif_df_add_f (asif_df_mul_f
      (asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x) (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x))
      0xb9500d01#32) 0x3c088889#32) (asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x)
      (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x))) ⟨0xbe2aaaab#32, 0x31aaaab0#32⟩)
      (asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x) (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x)))
      0x3f800000#32).lo := by
  unfold smallBody; rw [fneg_c7]; rfl

/-- The polynomial of the C code against the series, for `0 < v ≤ (π/32)^2`. -/
theorem poly_near {v : ℝ} (v0 : 0 < v) :
    |(1 + (((v*(-13634817/2^36) + 8947849/2^30)*v + (-11184811/2^26 + 11184816/2^51))*v)) - (1 - gS v)| ≤
      16/3/2^51*v + 7/15/2^30*v^2 + 944/5040/2^36*v^3 + v^4/362880 := by
  have e : (1 + (((v*(-13634817/2^36) + 8947849/2^30)*v + (-11184811/2^26 + 11184816/2^51))*v)) - (1 - gS v) =
      16/3/2^51*v + 7/15/2^30*v^2 - 944/5040/2^36*v^3 - v^4/362880 := by unfold gS; ring
  rw [e]
  have p3 : 0 ≤ v^3 := by positivity
  have p4 : 0 ≤ v^4 := by positivity
  have p2 : 0 ≤ v^2 := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-- The whole error for `v ≤ V`. -/
theorem total_le {v V E : ℝ} (v0 : 0 ≤ v) (vV : v ≤ V)
    (h : 1.05/2^48 + (16/3/2^51*V + 7/15/2^30*V^2 + 944/5040/2^36*V^3 + V^4/362880) + 2*V^5/39916800 ≤ E) :
    1.05/2^48 + (16/3/2^51*v + 7/15/2^30*v^2 + 944/5040/2^36*v^3 + v^4/362880) + 2*v^5/39916800 ≤ E := by
  refine le_trans ?_ h
  have b2 := pow_le_pow_left₀ v0 vV 2
  have b3 := pow_le_pow_left₀ v0 vV 3
  have b4 := pow_le_pow_left₀ v0 vV 4
  have b5 := pow_le_pow_left₀ v0 vV 5
  linarith

/-- **The pair of the small branch.** -/
theorem small_near {x : W} (fx : finite x) (lo : 1/2^13 ≤ real x) (hi : real x < 1/2^5) :
    ∃ q : DF, smallBody x = fadd q.hi q.lo ∧ Ok q ∧
      |dv q - Real.sin (π*real x)/(π*real x)| ≤ 7/10/2^43 ∧
      (real x < 1/2^6 → |dv q - Real.sin (π*real x)/(π*real x)| ≤ 7/10/2^46) := by
  obtain ⟨⟨f7, f5, f3, f3l, f1⟩, v7, v5, v3, v3l, v1⟩ := small_words
  have r7 : real 0xb9500d01#32 = -13634817/2^36 := by
    rw [real_of (n := -13634817) (e := 36) (by rw [v7]) (by norm_num)]; norm_num
  have r5 : real 0x3c088889#32 = 8947849/2^30 := by
    rw [real_of (n := 8947849) (e := 30) (by rw [v5]) (by norm_num)]; norm_num
  have r3 : real 0xbe2aaaab#32 = -11184811/2^26 := by
    rw [real_of (n := -11184811) (e := 26) (by rw [v3]) (by norm_num)]; norm_num
  have r3l : real 0x31aaaab0#32 = 11184816/2^51 := by
    rw [real_of (n := 11184816) (e := 51) (by rw [v3l]) (by norm_num)]; norm_num
  have r1 : real 0x3f800000#32 = 1 := by
    rw [real_of (n := 1) (e := 0) (by rw [v1]; norm_num) (by norm_num)]; norm_num
  have x0 : 0 < real x := lt_of_lt_of_le (by norm_num) lo
  obtain ⟨-, T2⟩ := AsIfReal.Tgamma.angle_rel fx (by rw [abs_of_pos x0]; linarith) (by rw [abs_of_pos x0]; linarith)
  rw [small_unfold]
  generalize asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x)
    (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ x) = t2 at T2 ⊢
  have g3 := pi_gt_three
  have g4 := pi_lt_d4
  have u0 : 0 < π*real x := by positivity
  have u1 : π*real x ≤ 3.1416/32 := by nlinarith
  have u2 : 3/2^13 ≤ π*real x := by nlinarith
  generalize hv : (π*real x)^2 = v at T2
  have vlo : 9/2^26 ≤ v := by rw [← hv]; nlinarith
  have vhi : v ≤ 0.0096385 := by rw [← hv]; nlinarith
  have v0 : 0 < v := lt_of_lt_of_le (by norm_num) vlo
  -- `v*c7`
  have A := T2.mulf (q := 0xb9500d01#32) f7 (Q := real 0xb9500d01#32) (ε := 0)
    (by rw [_root_.sub_self, abs_zero, zero_div, zero_mul]) (by norm_num) (by norm_num) (by norm_num)
    (by rw [r7, abs_of_neg (by linarith)]; linarith) (by rw [r7, abs_of_neg (by linarith)]; linarith)
    (τ := 12.64) (by norm_num)
  rw [r7] at A
  -- `+ c5`
  have B := A.addf (q := 0x3c088889#32) f5 (by norm_num)
    (by rw [r5, abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith)
    (by rw [r5, abs_of_neg (by linarith), abs_of_pos (by norm_num)]; linarith) (τ := 1.02)
    (by rw [r5, abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith)
  rw [r5] at B
  set V2 := v*(-13634817/2^36) + 8947849/2^30 with hV2
  have b2l : 0.0083314 ≤ V2 := by rw [hV2]; linarith
  have b2h : V2 ≤ 0.0083334 := by rw [hV2]; linarith
  -- `*v`
  have m3l : 0.0083314*(9/2^26) ≤ V2*v := mul_le_mul b2l vlo (by norm_num) (by linarith)
  have m3h : V2*v ≤ 0.0083334*0.0096385 := mul_le_mul b2h vhi v0.le (by norm_num)
  have C := B.mul T2 (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith) (τ := 17.66) (by norm_num)
  set V3 := V2*v with hV3
  -- `+ C3`
  have ok3 : Ok ⟨0xbe2aaaab#32, 0x31aaaab0#32⟩ := ⟨f3, f3l, by dsimp only; rw [r3, r3l]; norm_num⟩
  have D3 : Rel ⟨0xbe2aaaab#32, 0x31aaaab0#32⟩ (-11184811/2^26 + 11184816/2^51) 0 :=
    ⟨ok3, by unfold dv; dsimp only; rw [r3, r3l, _root_.sub_self, abs_zero]; positivity⟩
  have D := C.add D3 (by norm_num) (by norm_num)
    (by rw [abs_of_pos (by linarith), abs_of_neg (by norm_num), abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith), abs_of_neg (by norm_num)]; linarith) (τ := 3.05)
    (by rw [abs_of_pos (by linarith), abs_of_neg (by norm_num), abs_of_neg (by linarith)]; linarith)
  set V4 := V3 + (-11184811/2^26 + 11184816/2^51) with hV4
  have b4l : 0.1665 ≤ -V4 := by rw [hV4]; linarith
  have b4h : -V4 ≤ 0.1666667 := by rw [hV4]; linarith
  -- `*v`
  have m5l : 0.1665*(9/2^26) ≤ (-V4)*v := mul_le_mul b4l vlo (by norm_num) (by linarith)
  have m5h : (-V4)*v ≤ 0.1666667*0.0096385 := mul_le_mul b4h vhi v0.le (by norm_num)
  have n5 : V4*v = -((-V4)*v) := by ring
  have E := D.mul T2 (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_neg (by linarith), n5]; linarith) (by rw [abs_of_neg (by linarith), n5]; linarith)
    (τ := 19.69) (by norm_num)
  set V5 := V4*v with hV5
  -- `+ 1`
  have F := E.addf (q := 0x3f800000#32) f1 (by norm_num)
    (by rw [r1, abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith)
    (by rw [r1, abs_of_neg (by linarith), abs_of_pos (by norm_num)]; linarith) (τ := 1.05)
    (by rw [r1, abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith)
  rw [r1] at F
  refine ⟨_, rfl, F.ok, ?_⟩
  -- the value
  have S := sinc_series u0 (by linarith)
  rw [hv] at S
  have P := poly_near v0
  rw [← hV2, ← hV3, ← hV4, ← hV5] at P
  have W1 : |V5 + 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have R := F.err.trans (mul_le_mul_of_nonneg_left W1 (by norm_num))
  rw [mul_one] at R
  generalize dv (asif_df_add_f (asif_df_mul (asif_df_add (asif_df_mul (asif_df_add_f (asif_df_mul_f t2 0xb9500d01#32)
      0x3c088889#32) t2) ⟨0xbe2aaaab#32, 0x31aaaab0#32⟩) t2) 0x3f800000#32) = d at R ⊢
  have key : |d - Real.sin (π*real x)/(π*real x)| ≤ 1.05/2^48 + (16/3/2^51*v + 7/15/2^30*v^2 + 944/5040/2^36*v^3 +
      v^4/362880) + 2*v^5/39916800 := by
    have e : d - Real.sin (π*real x)/(π*real x) = (d - (V5 + 1)) + ((1 + V5) - (1 - gS v)) +
        ((1 - Real.sin (π*real x)/(π*real x)) - gS v) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add R P)) S)
  refine ⟨key.trans (total_le v0.le vhi (by norm_num)), fun h6 => key.trans (total_le (V := 0.0024097) v0.le ?_ (by norm_num))⟩
  have u6 : π*real x ≤ 3.1416/64 := by nlinarith
  rw [← hv]; nlinarith

end AsIfReal.TrigSinc
