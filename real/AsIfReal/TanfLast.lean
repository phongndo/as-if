import AsIfReal.TanfExact
import AsIfReal.Expm1

/-!
`tanf` for all finite inputs, from the sweeps of the 140 binades.
-/

namespace AsIfReal.Tanf
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Tanf Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Signs and tiny inputs -/

theorem rounds_flip {v : ℝ} {y : W} (R : Rounds v y) : Rounds (-v) (y ^^^ 0x80000000#32) := by
  have f := Sincos.flip_toNat y true
  rw [show Sincos.signWord true = 0x80000000#32 from rfl] at f
  have lt := y.isLt
  rcases R with ⟨p, N⟩ | ⟨n, s, N⟩
  · have top := N.1
    rw [decide_eq_false (by omega : ¬ 2^31 ≤ y.toNat)] at f
    simp only [Bool.xor_true, Bool.not_false, ↓reduceIte] at f
    right
    refine ⟨by linarith, by omega, ?_⟩
    rw [neg_neg, show (y ^^^ 0x80000000#32) &&& 0x7fffffff#32 = y from BitVec.eq_of_toNat_eq (by rw [mag_eq, f]; omega)]
    exact N
  · rw [decide_eq_true s] at f
    simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at f
    left
    refine ⟨by linarith, ?_⟩
    rwa [show y ^^^ 0x80000000#32 = y &&& 0x7fffffff#32 from BitVec.eq_of_toNat_eq (by rw [mag_eq, f]; omega)]

theorem sign_word (x : W) : x &&& 0x80000000#32 = cond (decide (2^31 ≤ x.toNat)) 0x80000000#32 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [sign_eq]
  have := x.isLt
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, Bool.cond_true]; change _ = 2^31; omega
  · rw [decide_eq_false h, Bool.cond_false]; change _ = 0; omega

theorem abs_real (x : W) : |real x| = (value F.n (x.toNat%2^31) : ℝ)/2^149 := by
  rw [← (val_code x).1]
  unfold real
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), Nat.cast_natAbs, Int.cast_abs]

theorem mag_word (x : W) : real (x &&& 0x7fffffff#32) = |real x| := by
  have m := mag_eq x
  have c := (val_code (x &&& 0x7fffffff#32)).2.1 (by omega)
  have a := abs_real (x &&& 0x7fffffff#32)
  rw [m, Nat.mod_mod, ← abs_real x] at a
  rw [← a, abs_of_nonneg]
  unfold real
  have : (0:ℝ) ≤ val (x &&& 0x7fffffff#32) := by exact_mod_cast c
  positivity

theorem real_sign (x : W) : real x = cond (decide (2^31 ≤ x.toNat)) (-real (x &&& 0x7fffffff#32)) (real (x &&& 0x7fffffff#32)) := by
  have c := (val_code x).2
  rw [mag_word]
  have T : (0:ℝ) < 2^149 := by positivity
  by_cases h : 2^31 ≤ x.toNat
  · have n : (val x:ℝ) ≤ 0 := by exact_mod_cast c.2 h
    have n' : real x ≤ 0 := div_nonpos_of_nonpos_of_nonneg n T.le
    rw [decide_eq_true h, Bool.cond_true, abs_of_nonpos n', neg_neg]
  · have n : (0:ℝ) ≤ val x := by exact_mod_cast c.1 (by omega)
    have n' : 0 ≤ real x := div_nonneg n T.le
    rw [decide_eq_false h, Bool.cond_false, abs_of_nonneg n']

/-- The tangent of a small number is nearer to it than half a unit in the last place. -/
theorem tan_small {X : ℝ} (x0 : 0 < |X|) (x1 : |X| < 1/2^12) : |tan X - X| < |X|/2^25 := by
  have cosl := one_sub_sq_div_two_le_cos (x := X)
  have x2 : X^2 < 1/2^24 := by rw [← sq_abs]; calc |X|^2 < (1/2^12)^2 := by gcongr
                                                _ = _ := by norm_num
  have sq0 := sq_nonneg X
  have c0 : 1 - 1/2^25 ≤ cos X := by linarith
  have cp : 0 < cos X := by linarith
  have cu := cos_le_one X
  have s := sin_bound (x := X) (by linarith)
  have cb : 1 - cos X ≤ X^2/2 := by linarith
  have n : |sin X - X*cos X| ≤ |X| *(X^2/3 + X^2/100) := by
    have e : sin X - X*cos X = (sin X - (X - X^3/6)) + (X*(1-cos X) - X^3/6) := by ring
    have h1 : |X*(1-cos X) - X^3/6| ≤ |X| *(X^2/3) := by
      have : X*(1-cos X) - X^3/6 = X*((1-cos X) - X^2/6) := by ring
      rw [this, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith
    have h2 : |sin X - (X - X^3/6)| ≤ |X| *(X^2/100) := by
      refine s.trans ?_
      have e4 : |X|^5/100 = |X| *(X^2*X^2/100) := by
        have : |X|^5 = |X| *(|X|^2*|X|^2) := by ring
        rw [this, sq_abs]; ring
      rw [e4]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have : X^2*X^2 ≤ X^2*1 := mul_le_mul_of_nonneg_left (by linarith) sq0
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have t : tan X - X = (sin X - X*cos X)/cos X := by rw [tan_eq_sin_div_cos]; field_simp
  rw [t, abs_div, abs_of_pos cp, div_lt_iff₀ cp]
  refine lt_of_le_of_lt n ?_
  rw [show |X|/2^25*cos X = |X| *(cos X/2^25) by ring]
  refine mul_lt_mul_of_pos_left ?_ x0
  linarith

/-! ### The whole function -/

theorem tests (x : W) : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 ≤ x.toNat % 2^31) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = decide (x.toNat % 2^31 < 0x39800000) := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.ule, mag_eq]; rfl
  · rw [BitVec.ult, mag_eq]; rfl

theorem of_binades (H : ∀ t < 140, ∃ skip, Swept t skip ∧ skipOk keys t skip = true) {x : W} (fx : finite x) :
    (real x = 0 ∧ as_if_tanf_cr x = x) ∨ Rounds (tan (real x)) (as_if_tanf_cr x) := by
  have top : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_inf] at fx
  rw [tanf_shape, (tests x).1, (tests x).2, decide_eq_false (by omega), Bool.cond_false]
  by_cases c : x.toNat % 2^31 < 0x39800000
  · rw [decide_eq_true c, Bool.cond_true]
    have a := abs_real x
    by_cases z : x.toNat % 2^31 = 0
    · left
      rw [z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div, abs_eq_zero] at a
      exact ⟨a, rfl⟩
    · right
      have T : (0:ℝ) < 2^149 := by positivity
      refine Expm1.rounds_self (by omega) top (tan_small ?_ ?_)
      · rw [a]
        have : value F.n 0 < value F.n (x.toNat%2^31) := value_strict (by omega)
        have : (0:ℝ) < value F.n (x.toNat%2^31) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) this
        positivity
      · rw [a, div_lt_iff₀ T]
        have : value F.n (x.toNat%2^31) < 2^137 := by
          rw [show 2^137 = value F.n 0x39800000 by decide +kernel]; exact value_strict c
        have : (value F.n (x.toNat%2^31) : ℝ) < ((2^137 : ℕ) : ℝ) := by exact_mod_cast this
        refine this.trans_le ?_
        norm_num
  · right
    rw [decide_eq_false c, Bool.cond_false, sign_out]
    have m := mag_eq x
    obtain ⟨skip, S, run⟩ := H ((x &&& 0x7fffffff#32).toNat/2^23 - 115) (by omega)
    have R := binade_rounds S run (x := x &&& 0x7fffffff#32) (by omega) (by omega) (by omega)
    rw [real_sign x, sign_word]
    by_cases h : 2^31 ≤ x.toNat
    · rw [decide_eq_true h, Bool.cond_true, Bool.cond_true, tan_neg]; exact rounds_flip R
    · rw [decide_eq_false h, Bool.cond_false, Bool.cond_false, BitVec.xor_zero]; exact R

/-- Infinities and NaN give the default NaN. -/
theorem of_special {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_tanf_cr x = 0x7fc00000#32 := by
  rw [tanf_shape, (tests x).1, decide_eq_true h, Bool.cond_true]
  have lt := x.isLt
  rcases (by omega : x.toNat = 0x7f800000 ∨ x.toNat = 0xff800000 ∨ 0x7f800000 < x.toNat % 2^31) with c | c | c
  · rw [show x = 0x7f800000#32 from BitVec.eq_of_toNat_eq c]; decide +kernel
  · rw [show x = 0xff800000#32 from BitVec.eq_of_toNat_eq c]; decide +kernel
  · have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left c
    change EFT.Lane.add x (EFT.Lane.neg x) = _
    unfold EFT.Lane.add
    rw [nan]
    generalize Fused.read F (EFT.Lane.neg x).toNat = r
    cases r <;> rfl

end AsIfReal.Tanf
