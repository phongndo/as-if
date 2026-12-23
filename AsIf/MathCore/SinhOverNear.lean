import AsIf.MathCore.SinhOverMain
import AsIf.MathCore.SinhNear
import AsIf.MathCore.SinhFar

/-! The error of `as_if_sinh_over_xf_cr` for `|x| ≤ 1/2`. -/

namespace AsIf.SinhOver
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi

set_option exponentiation.threshold 500

/-- The operations of `series`. The square is in registers 0 and 1, the result in registers 74 and 76. -/
def program : List Op := [
  .const 0x2b573f9f#32, .const 0x2f309231#32, .fused 0 2 3, .const 0x32d7322b#32, .fused 0 4 5,
  .const 0x3638ef1d#32, .fused 0 6 7, .const 0x39500d01#32, .const 0xac3a682a#32, .mul 0 8,
  .twoSum 9 11, .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .const 0x3c088889#32,
  .const 0xafeeeef0#32, .mul 15 0, .neg 20, .fused 15 0 21, .fused 17 0 22, .fused 15 1 23,
  .add 20 24, .sub 25 20, .sub 24 26, .twoSum 18 25, .twoSum 19 27, .add 29 30, .add 28 32,
  .sub 33 28, .sub 32 34, .add 35 31, .add 33 36, .sub 37 33, .sub 36 38, .const 0x3e2aaaab#32,
  .const 0xb1aaaaab#32, .mul 37 0, .neg 42, .fused 37 0 43, .fused 39 0 44, .fused 37 1 45,
  .add 42 46, .sub 47 42, .sub 46 48, .twoSum 40 47, .twoSum 41 49, .add 51 52, .add 50 54,
  .sub 55 50, .sub 54 56, .add 57 53, .add 55 58, .sub 59 55, .sub 58 60, .mul 59 0, .neg 62,
  .fused 59 0 63, .fused 61 0 64, .fused 59 1 65, .add 62 66, .sub 67 62, .sub 66 68,
  .const 0x3f800000#32, .twoSum 67 70, .add 72 69, .add 71 73, .sub 74 71, .sub 73 75]

/-- `1/(2i+1)!` in units of `2^-100`. -/
def coeffs : List Nat := 2^100 :: Sinh.coeffs

theorem analysis : check (2^90) program (start 158 134)
    (close (2^90) (190*2^106) (2^160*105/100) 71 73 74 coeffs) = true := by decide +kernel

theorem series_eq (y : DF) : series y =
    ⟨get (run program [y.hi, y.lo]) 74, get (run program [y.hi, y.lo]) 76⟩ := by
  obtain ⟨h, l⟩ := y
  dsimp only
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  have h0 : h = get (run program [h, l]) 0 := (get_run program (l := [h, l]) (show 0 < 2 by decide)).symm
  have h1 : l = get (run program [h, l]) 1 := (get_run program (l := [h, l]) (show 1 < 2 by decide)).symm
  have c := consts_run (p := program) (l := [h, l])
  rw [show [h, l].length = 2 from rfl] at s c
  generalize run program [h, l] = R at *
  subst h0 h1
  simp only [program, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [series, asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, s]

theorem series_bound {y : DF} (fh : finite y.hi) (fl : finite y.lo) (hh : Within (rv y.hi) (2^158/2^160))
    (hl : Within (rv y.lo) (2^134/2^160)) :
    Exp.Pair (series y).hi (series y).lo ∧
      Within (rv (series y).hi + rv (series y).lo - Exp2.series coeffs (rv y.hi + rv y.lo)) (190/64/2^48) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_sound (b := 75) (c := 76) fh fl hh hl analysis
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [series_eq]
  dsimp only
  clear s
  generalize get (run program [h, l]) 74 = a at *
  generalize get (run program [h, l]) 76 = c at *
  exact ⟨key.1, key.2.2.mono (by decide +kernel)⟩

/-- The square of an argument up to `1/2`, and the polynomial there. -/
theorem near_pair {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148) :
    Exp.Pair (series (asif_df_2prod a a)).hi (series (asif_df_2prod a a)).lo ∧
      Within (rv (series (asif_df_2prod a a)).hi + rv (series (asif_df_2prod a a)).lo -
        Exp2.series coeffs (rv a*rv a)) (190/64/2^48) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := square_pair (n := 1) fa (Nat.le_trans (by decide) lo) (by decide) hi
  have b1 := Exp.rv_bound s5
  have b2 := Exp.rv_bound (w := fmaf a a (fneg (fmul a a))) (e := 123) (by omega)
  have t := series_bound (y := asif_df_2prod a a) s1 s2 (b1.mono (by decide +kernel)) (b2.mono (by decide +kernel))
  rw [show rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a from s3] at t
  exact t

end AsIf.SinhOver
