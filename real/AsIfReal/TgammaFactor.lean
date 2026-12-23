import AsIfReal.TgammaPos
import AsIf.MathCore.RsqrtTools
import AsIf.MathCore.TgammaCode

/-!
The factors of `asif_tgamma_pos_df`.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg Softsign AsIfReal.Erf
open AsIfReal.Softplus (Rel)

set_option maxRecDepth 10000

/-! ### The factors -/

/-- A pair `y` with `n ≤ y.hi < n+1`, for which every `y - j` is a word. -/
structure Whole (y : DF) (n : ℕ) : Prop where
  ok : Ok y
  lo : (n:ℝ) ≤ real y.hi
  hi : real y.hi < n+1
  whole : ∀ j, 1 ≤ j → j ≤ n → Fits F (val y.hi + val y.lo - (j:Int)*2^149)
  above : (n:ℝ) ≤ dv y
  below : dv y ≤ n+1

theorem Whole.factor {y : DF} {n : ℕ} (w : Whole y n) (n43 : n < 44) {j : ℕ} (j1 : 1 ≤ j) (jn : j ≤ n) {q : W} (fq : finite q)
    (vq : val q = -((j:Int)*2^149)) : finite (asif_df_add_f y q).hi ∧ finite (asif_df_add_f y q).lo ∧ val (asif_df_add_f y q).lo = 0 ∧
      real (asif_df_add_f y q).hi = dv y - j := by
  have jn' : (j:ℝ) ≤ n := by exact_mod_cast jn
  have n' : (n:ℝ) ≤ 43 := by exact_mod_cast (by omega : n ≤ 43)
  have j1' : (1:ℝ) ≤ j := by exact_mod_cast j1
  have T : (0:ℝ) < 2^149 := by positivity
  have hj : (j:Int)*2^149 ≤ val y.hi := by
    have : (j:ℝ)*2^149 ≤ val y.hi := by
      have := jn'.trans w.lo
      unfold real at this; rwa [le_div_iff₀ T] at this
    exact_mod_cast this
  have top : val y.hi ≤ 2^155 := by
    have : (val y.hi : ℝ) ≤ 2^155 := by
      have := w.hi.le
      unfold real at this; rw [div_le_iff₀ T] at this
      refine this.trans ?_
      calc ((n:ℝ)+1)*2^149 ≤ 64*2^149 := by gcongr; linarith
        _ = _ := by norm_num
    exact_mod_cast this
  have j0 : (2:Int)^149 ≤ (j:Int)*2^149 := le_mul_of_one_le_left (by positivity) (by exact_mod_cast j1)
  have order : (val y.lo).natAbs ≤ (val y.hi + val q).natAbs ∨ val y.hi + val q = 0 := by
    obtain ⟨m, s, e, hm, norm, -⟩ := mantissa w.ok.hi
    have ok := w.ok.small
    have small : 2^24*(val y.lo).natAbs ≤ (val y.hi).natAbs := by
      have : (2:ℝ)^24*((val y.lo).natAbs : ℝ) ≤ (val y.hi).natAbs := by
        unfold real at ok
        rw [abs_div, abs_div, abs_int, abs_int, abs_of_pos T] at ok
        have := (div_le_iff₀ T).mp ok
        rw [mul_assoc, div_mul_cancel₀ _ T.ne'] at this
        linarith
      exact_mod_cast this
    have p150 : (2:Int)^150 = 2*2^149 := by norm_num
    have s149 : s ≤ 149 := by
      by_contra q
      have : 2^23*2^150 ≤ m*2^s := Nat.mul_le_mul (norm.resolve_left (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      have : (2:ℕ)^155 < 2^23*2^150 := by norm_num
      omega
    have low : (val y.lo).natAbs < 2^s := by
      have a : 2^24*(val y.lo).natAbs < 2^24*2^s := lt_of_le_of_lt (small.trans e.le) (Nat.mul_lt_mul_of_pos_right hm (by positivity))
      exact lt_of_mul_lt_mul_left a (by positivity)
    have div : ((2^s : ℕ) : Int) ∣ val y.hi + val q := by
      rw [vq]
      refine dvd_add ?_ (dvd_neg.mpr (dvd_mul_of_dvd_right ?_ _))
      · rw [← Int.dvd_natAbs, e]; exact_mod_cast Dvd.intro_left m rfl
      · exact_mod_cast pow_dvd_pow 2 s149
    by_cases z : val y.hi + val q = 0
    · exact .inr z
    · left
      have := Int.le_of_dvd (Int.natAbs_pos.mpr z |> Int.natCast_pos.mpr) (Int.dvd_natAbs.mpr div)
      omega
  have r1 : |real y.hi| ≤ 2^60 := by
    rw [abs_of_nonneg (by linarith [w.lo])]; have := w.hi; norm_num; linarith
  have rq : real q = -j := by unfold real; rw [vq, div_eq_iff T.ne']; push_cast; ring
  have r2 : |real q| ≤ 2^60 := by rw [rq, abs_neg, abs_of_nonneg (by linarith)]; norm_num; linarith
  have p := shift_pair w.ok fq (by rw [vq, ← sub_eq_add_neg]; exact fits_sub w.ok.hi hj (top.trans (by norm_num))) r1 r2 order
  obtain ⟨a, b⟩ := pair_single p (by rw [vq, ← sub_eq_add_neg]; exact w.whole j j1 jn)
  refine ⟨p.hi, p.lo, b, ?_⟩
  unfold dv real
  rw [a, vq]; push_cast; rw [div_eq_iff T.ne', sub_mul, add_mul, div_mul_cancel₀ _ T.ne', div_mul_cancel₀ _ T.ne']; ring

theorem neg_int {j : ℕ} (h : j < 64) : finite (fneg (ofInt (BitVec.ofNat 32 j))) ∧ val (fneg (ofInt (BitVec.ofNat 32 j))) = -((j:Int)*2^149) := by
  obtain ⟨a, b⟩ := ofInt_small h
  exact ⟨finite_neg a, by rw [show val (fneg (ofInt (BitVec.ofNat 32 j))) = -val _ from neg_val _, b]⟩

theorem half_word : finite (fneg 0x3f000000#32) ∧ val (fneg 0x3f000000#32) = -2^148 := ⟨by unfold finite; decide, by decide +kernel⟩

/-- The argument of the polynomial is exact. -/
theorem Whole.place {y : DF} {n : ℕ} (w : Whole y n) (n1 : 1 ≤ n) (n43 : n < 44) :
    Ok (place y n) ∧ dv (place y n) = dv y - n - 1/2 := by
  obtain ⟨a, b, c, d⟩ := w.factor n43 n1 le_rfl (neg_int (by omega)).1 (neg_int (by omega)).2
  unfold Tgamma.place
  generalize asif_df_add_f y (fneg (ofInt (BitVec.ofNat 32 n))) = t at *
  have h : real (fneg 0x3f000000#32) = -1/2 := by unfold real; rw [half_word.2]; push_cast; norm_num
  have p := shift_word (x := t.hi) (l := t.lo) a b c half_word.1 (by
    rw [d, abs_le]; constructor <;> [linarith [w.above]; (norm_num; linarith [w.below])]) (by rw [h, abs_le]; constructor <;> norm_num)
  obtain ⟨o, e⟩ := ok_of_pair p
  refine ⟨o, ?_⟩
  rw [e, half_word.2]
  unfold real at d
  push_cast
  rw [add_div, d]; norm_num; ring

end AsIfReal.Tgamma
