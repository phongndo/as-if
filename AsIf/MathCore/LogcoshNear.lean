import AsIf.MathCore.LogcoshMain
import AsIf.MathCore.TanhfTail
import AsIf.MathCore.SinhNear
import AsIf.MathCore.SinhFar

/-! The error of `as_if_logcoshf_cr` for `2^-13 ≤ |x| ≤ 1/8`. -/

namespace AsIf.Logcosh
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi


set_option exponentiation.threshold 500

/-- The operations of `tail`. The square is in registers 0 and 1, the result in registers 59 and 61. -/
def program : List Op := [
  .const 0x39957817#32, .const 0xba419ece#32, .fused 0 2 3, .const 0x3b0f52ea#32, .fused 0 4 5,
  .const 0xbbdd0dd1#32, .fused 0 6 7, .const 0x3cb60b61#32, .const 0xb013e93f#32, .mul 0 8,
  .twoSum 9 11, .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .const 0xbdaaaaab#32,
  .const 0x312aaaab#32, .mul 15 0, .neg 20, .fused 15 0 21, .fused 17 0 22, .fused 15 1 23,
  .add 20 24, .sub 25 20, .sub 24 26, .twoSum 18 25, .twoSum 19 27, .add 29 30, .add 28 32,
  .sub 33 28, .sub 32 34, .add 35 31, .add 33 36, .sub 37 33, .sub 36 38, .const 0x3f000000#32,
  .const 0x00000000#32, .mul 37 0, .neg 42, .fused 37 0 43, .fused 39 0 44, .fused 37 1 45,
  .add 42 46, .sub 47 42, .sub 46 48, .twoSum 40 47, .twoSum 41 49, .add 51 52, .add 50 54,
  .sub 55 50, .sub 54 56, .add 57 53, .add 55 58, .sub 59 55, .sub 58 60]

/-- The size of the coefficients of `log (cosh x)/x^2` in `x^2`, in units of `2^-100`. -/
def sizes : List Nat := [
  633825300114114700748351602688,
  105637550019019116791391933781,
  28170013338405097811037849008,
  8551611192015833264065061306,
  2772287026954152482991026410,
  936290486620390696845942937,
  325254518689839766891474015,
  115343083411156252773278936]

theorem analysis : check (2^90) program (start 154 130)
    (closeNeg (2^90) (260*2^106) (2^160*51/100) 55 58 59 sizes false) = true := by decide +kernel

theorem tail_eq (y : DF) : tail y =
    ⟨get (run program [y.hi, y.lo]) 59, get (run program [y.hi, y.lo]) 61⟩ := by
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
  simp only [tail, asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, s]

theorem tail_bound {y : DF} (fh : finite y.hi) (fl : finite y.lo) (hh : Within (rv y.hi) (2^154/2^160))
    (hl : Within (rv y.lo) (2^130/2^160)) :
    Exp.Pair (tail y).hi (tail y).lo ∧ Within (rv (tail y).hi) (51/100) ∧
      Within (rv (tail y).hi + rv (tail y).lo - Exp2.series sizes (-(rv y.hi + rv y.lo))) (260/64/2^48) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_neg (b := 60) (c := 61) fh fl hh hl analysis
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [tail_eq]
  dsimp only
  clear s
  generalize get (run program [h, l]) 59 = a at *
  generalize get (run program [h, l]) 61 = c at *
  exact ⟨key.1, key.2.1.mono (by decide +kernel), key.2.2.mono (by decide +kernel)⟩

/-- The square and the tail. -/
theorem tail_near {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^146) :
    let y := asif_df_2prod a a
    (finite y.hi ∧ finite y.lo ∧ rv y.hi + rv y.lo = rv a*rv a ∧ 2^24*(val y.lo).natAbs ≤ (val y.hi).natAbs) ∧
      Exp.Pair (tail y).hi (tail y).lo ∧ Within (rv (tail y).hi) (51/100) ∧
      Within (rv (tail y).hi + rv (tail y).lo - Exp2.series sizes (-(rv a*rv a))) (260/64/2^48) := by
  dsimp only
  obtain ⟨s1, s2, s3, s4, s5⟩ := square_pair (n := 3) fa (Nat.le_trans (by decide) lo) (by decide) hi
  have b1 := Exp.rv_bound s5
  have b2 := Exp.rv_bound (w := fmaf a a (fneg (fmul a a))) (e := 119) (by omega)
  have t := tail_bound (y := asif_df_2prod a a) s1 s2 (b1.mono (by decide +kernel)) (b2.mono (by decide +kernel))
  rw [show rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a from s3] at t
  exact ⟨⟨s1, s2, s3, s4⟩, t⟩

/-- `product a` is `a^2` times the series, up to `8.1/2^48` of `a^2`. -/
theorem product_near {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^146) :
    finite (product a).hi ∧ finite (product a).lo ∧ Within (rv (product a).hi) (52/100*(rv a*rv a)) ∧
      Within (rv (product a).lo) (rv a*rv a/2^24) ∧
      Within (rv (product a).hi + rv (product a).lo - rv a*rv a*Exp2.series sizes (-(rv a*rv a)))
        ((65/10 + 260/64)/2^48*(rv a*rv a)) := by
  obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 3) lo hi (by decide) (by decide)
  have sq : rv a*rv a = A*A := by rcases sign with e | e <;> rw [e] <;> grind
  have y1 : 1/2^26 ≤ rv a*rv a := by
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ A - 1/2^13 by grind) (show 0 ≤ A + 1/2^13 by grind)
    grind
  have y2 : rv a*rv a ≤ 1/64 := by
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ 1/8 - A by grind) (show 0 ≤ 1/8 + A by grind)
    grind
  clear sign sq A1 A2
  obtain ⟨⟨s1, s2, s3, s4⟩, p, ph, ps⟩ := tail_near fa lo hi
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have pl : Within (rv (tail (asif_df_2prod a a)).lo) (51/100/2^24) := by
    have := thin_word p.ratio 1 (B := 51/100) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  unfold product
  generalize asif_df_2prod a a = z at *
  generalize rv a*rv a = y at *
  generalize Exp2.series sizes (-y) = q at *
  generalize tail z = t at *
  have r24 : Within (rv z.lo) (10001/10000*y/2^24) ∧ Within (rv z.hi) (10001/10000*y) := by
    have h := natAbs_cases (val z.lo)
    have k := natAbs_cases (val z.hi)
    have c := Rat.natCast_le_natCast.mpr s4
    push_cast at c
    have l0 : (0:Rat) ≤ ((val z.lo).natAbs : Nat) := Rat.natCast_nonneg
    have h0 : (0:Rat) ≤ ((val z.hi).natAbs : Nat) := Rat.natCast_nonneg
    unfold rv at s3 ⊢
    unfold Within
    rcases h with h | h <;> rcases k with k | k <;> rw [h] at c l0 <;> rw [k] at c h0 <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
  obtain ⟨wl, wh⟩ := r24
  have r := dfmul_near (X := 5101/10000*y) s1 s2 p.hi p.lo ((wh.mul ph).mono (by grind))
    ((wl.mul ph).mono (by grind)) ((wh.mul pl).mono (by grind)) ((wl.mul pl).mono (by grind))
    (by grind) (by grind)
  dsimp only at r
  change let r := asif_df_mul z t
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - rv z.hi*rv t.hi) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo - (rv z.hi + rv z.lo)*(rv t.hi + rv t.lo)) _ at r
  dsimp only at r
  generalize asif_df_mul z t = r at *
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  have whp := wh.mul ph
  have e2 := (show Within y y by unfold Within; constructor <;> grind).mul ps
  rw [s3] at r5
  refine ⟨r1, r2, ?_, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [show rv r.hi + rv r.lo - y*q = (rv r.hi + rv r.lo - y*(rv t.hi + rv t.lo)) +
      y*(rv t.hi + rv t.lo - q) by grind]
    refine (r5.add e2).mono ?_
    rw [hu]; grind

/-- The series is close to `1/2`. -/
theorem series_low {x : Rat} (h : 0 ≤ x) (h' : x ≤ 1/64) : 49/100 ≤ Exp2.series sizes (-x) := by
  have step {c : Nat} {l : List Nat} {B C : Rat} (b : Within (Exp2.series l (-x)) B) (hc : (c : Rat)/2^100 ≤ C) (B0 : 0 ≤ B) :
      Within (Exp2.series (c::l) (-x)) (C + B/64) := by
    simp only [Exp2.series]
    have m := (show Within (-x) (1/64) by constructor <;> grind).mul b
    have p : (0:Rat) ≤ (c : Rat)/2^100 := by
      have := Rat.natCast_nonneg (a := c); have k : (0:Rat) < 2^100 := by decide +kernel
      grind
    unfold Within at *
    constructor <;> grind
  have z : Within (Exp2.series [] (-x)) 0 := by constructor <;> exact Rat.le_refl
  have t : Within (Exp2.series [105637550019019116791391933781, 28170013338405097811037849008, 8551611192015833264065061306, 2772287026954152482991026410, 936290486620390696845942937, 325254518689839766891474015, 115343083411156252773278936] (-x)) _ := (step (step (step (step (step (step (step z (C := 1/10000) (by decide +kernel) (by decide +kernel)) (C := 1/3800) (by decide +kernel) (by decide +kernel)) (C := 1/1300) (by decide +kernel) (by decide +kernel)) (C := 1/450) (by decide +kernel) (by decide +kernel)) (C := 1/140) (by decide +kernel) (by decide +kernel)) (C := 1/44) (by decide +kernel) (by decide +kernel)) (C := 1/11) (by decide +kernel) (by decide +kernel))
  unfold sizes
  rw [Exp2.series]
  have e : ((633825300114114700748351602688 : Nat) : Rat)/2^100 = 1/2 := by decide +kernel
  rw [e]
  have m := (show Within (-x) (1/64) by constructor <;> grind).mul t
  unfold Within at m
  grind

/-- **The result near 0 is one rounding** of a number close to `a^2*(1/2 - a^2/12 + ...)`. -/
theorem near_sum {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^146) :
    ∃ S : Nat, (near a).toNat = round F (2^0) (S*2^0) ∧
      Within ((S : Rat)/2^149 - rv a*rv a*Exp2.series sizes (-(rv a*rv a)))
        ((65/10 + 260/64)/2^48*(rv a*rv a)) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := product_near fa lo hi
  have y0 : 1/2^26 ≤ rv a*rv a := by
    obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 3) lo hi (by decide) (by decide)
    have sq : rv a*rv a = A*A := by rcases sign with e | e <;> rw [e] <;> grind
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ A - 1/2^13 by grind) (show 0 ≤ A + 1/2^13 by grind)
    grind
  have y1 : rv a*rv a ≤ 1/64 := by
    obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 3) lo hi (by decide) (by decide)
    have sq : rv a*rv a = A*A := by rcases sign with e | e <;> rw [e] <;> grind
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ 1/8 - A by grind) (show 0 ≤ 1/8 + A by grind)
    grind
  have series0 := series_low (show 0 ≤ rv a*rv a by grind) y1
  have p := Rat.mul_nonneg (show 0 ≤ rv a*rv a by grind) (show 0 ≤ Exp2.series sizes (-(rv a*rv a)) - 49/100 by grind)
  unfold near
  generalize product a = d at *
  generalize rv a*rv a = y at *
  generalize Exp2.series sizes (-y) = s at *
  have pos : 0 < rv d.hi + rv d.lo := by unfold Within at d5; grind
  have e : ((val d.hi + val d.lo : Int) : Rat)/2^149 = rv d.hi + rv d.lo := by unfold rv; push_cast; grind
  have k : 0 < val d.hi + val d.lo := by
    rw [← e] at pos
    apply Rat.intCast_lt_intCast.mp
    push_cast at pos ⊢; grind
  refine ⟨(val d.hi + val d.lo).natAbs, ?_, ?_⟩
  · rw [add_code d1 d2 (by omega), ite_eq_right (by omega), Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  · rw [show (((val d.hi + val d.lo).natAbs : Nat) : Rat) = ((val d.hi + val d.lo : Int) : Rat) by
      rw [← Rat.intCast_natCast]; congr 1; omega, e]
    exact d5

end AsIf.Logcosh
