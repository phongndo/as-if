import AsIf.MathCore.TanhOverMain
import AsIf.MathCore.TanhfTail
import AsIf.MathCore.SinhNear
import AsIf.MathCore.SinhFar

/-! The error of `as_if_tanh_over_xf_cr` for `|x| ≤ 1/4`. -/

namespace AsIf.TanhOver
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi

set_option exponentiation.threshold 500

/-- The operations of `series`. The square is in registers 0 and 1, the result in registers 74 and 76. -/
def program : List Op := [
  .const 0xbabed1b2#32, .const 0x3b6b69e8#32, .fused 0 2 3, .const 0xbc11371b#32, .fused 0 4 5,
  .const 0x3cb327a4#32, .fused 0 6 7, .const 0xbd5d0dd1#32, .const 0x300bc8bc#32, .mul 0 8,
  .twoSum 9 11, .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .const 0x3e088889#32,
  .const 0xb1eeeeef#32, .mul 15 0, .neg 20, .fused 15 0 21, .fused 17 0 22, .fused 15 1 23,
  .add 20 24, .sub 25 20, .sub 24 26, .twoSum 18 25, .twoSum 19 27, .add 29 30, .add 28 32,
  .sub 33 28, .sub 32 34, .add 35 31, .add 33 36, .sub 37 33, .sub 36 38, .const 0xbeaaaaab#32,
  .const 0x322aaaab#32, .mul 37 0, .neg 42, .fused 37 0 43, .fused 39 0 44, .fused 37 1 45,
  .add 42 46, .sub 47 42, .sub 46 48, .twoSum 40 47, .twoSum 41 49, .add 51 52, .add 50 54,
  .sub 55 50, .sub 54 56, .add 57 53, .add 55 58, .sub 59 55, .sub 58 60, .mul 59 0, .neg 62,
  .fused 59 0 63, .fused 61 0 64, .fused 59 1 65, .add 62 66, .sub 67 62, .sub 66 68,
  .const 0x3f800000#32, .twoSum 67 70, .add 72 69, .add 71 73, .sub 74 71, .sub 73 75]

/-- The size of the coefficients of `tanh x/x` in `x^2`, in units of `2^-100`. -/
def coeffs : List Nat := [
  1267650600228229401496703205376,
  422550200076076467165567735125,
  169020080030430586866227094050,
  68412889536126666112520490449,
  27722870269541524829910264103,
  11235485839444688362151315247,
  4553563261657756736480636206,
  1845489334578500044372462970]

/-- The error for squares up to `1/64`, and up to `1/16`. -/
theorem analysis : check (2^90) program (start 154 130)
    (closeNeg (2^90) (200*2^106) (2^160*103/100) 71 73 74 coeffs false) = true := by decide +kernel
theorem analysis_wide : check (2^90) program (start 156 132)
    (closeNeg (2^90) (2000*2^106) (2^160*103/100) 71 73 74 coeffs false) = true := by decide +kernel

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

theorem series_bound {E e gap : Nat} {y : DF} (fh : finite y.hi) (fl : finite y.lo) (hh : Within (rv y.hi) (2^E/2^160))
    (hl : Within (rv y.lo) (2^e/2^160))
    (ok : check (2^90) program (start E e) (closeNeg (2^90) gap (2^160*103/100) 71 73 74 coeffs false) = true) :
    Exp.Pair (series y).hi (series y).lo ∧
      Within (rv (series y).hi + rv (series y).lo - Exp2.series coeffs (-(rv y.hi + rv y.lo))) ((gap : Rat)/2^160) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_neg (b := 75) (c := 76) fh fl hh hl ok
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [series_eq]
  dsimp only
  clear s ok
  generalize get (run program [h, l]) 74 = a at *
  generalize get (run program [h, l]) 76 = c at *
  exact ⟨key.1, key.2.2⟩

/-- The square of an argument up to `1/4`, and the polynomial there. -/
theorem near_pair {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^147) :
    Exp.Pair (series (asif_df_2prod a a)).hi (series (asif_df_2prod a a)).lo ∧
      Within (rv (series (asif_df_2prod a a)).hi + rv (series (asif_df_2prod a a)).lo -
        Exp2.series coeffs (-(rv a*rv a))) (2000/64/2^48) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := square_pair (n := 2) fa (Nat.le_trans (by decide) lo) (by decide) hi
  have b1 := Exp.rv_bound s5
  have b2 := Exp.rv_bound (w := fmaf a a (fneg (fmul a a))) (e := 121) (by omega)
  have t := series_bound (y := asif_df_2prod a a) s1 s2 (b1.mono (by decide +kernel)) (b2.mono (by decide +kernel))
    analysis_wide
  rw [show rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a from s3] at t
  exact ⟨t.1, t.2.mono (by decide +kernel)⟩

/-- The same up to `1/8`, with a smaller error. -/
theorem near_small {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^146) :
    Within (rv (series (asif_df_2prod a a)).hi + rv (series (asif_df_2prod a a)).lo -
      Exp2.series coeffs (-(rv a*rv a))) (200/64/2^48) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := square_pair (n := 3) fa (Nat.le_trans (by decide) lo) (by decide) hi
  have b1 := Exp.rv_bound s5
  have b2 := Exp.rv_bound (w := fmaf a a (fneg (fmul a a))) (e := 119) (by omega)
  have t := series_bound (y := asif_df_2prod a a) s1 s2 (b1.mono (by decide +kernel)) (b2.mono (by decide +kernel)) analysis
  rw [show rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a from s3] at t
  exact t.2.mono (by decide +kernel)

end AsIf.TanhOver
