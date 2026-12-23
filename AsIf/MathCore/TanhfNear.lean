import AsIf.MathCore.TanhfMain
import AsIf.MathCore.TanhfTail
import AsIf.MathCore.SinhNear
import AsIf.MathCore.SinhFar

/-! The error of `as_if_tanhf_cr` for `|x| < 1/8`. -/

namespace AsIf.Tanhf
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi
open AsIf.Exp2 (series)

set_option exponentiation.threshold 500

/-- The operations of `tail`. The square is in registers 0 and 1, the result in registers 79 and 81. -/
def program : List Op := [
  .const 0xbabed1b2#32, .const 0x3b6b69e8#32, .fused 0 2 3, .const 0xbc11371b#32, .fused 0 4 5,
  .const 0x3cb327a4#32, .const 0x3002c110#32, .mul 0 6, .twoSum 7 9, .add 11 8, .add 10 12,
  .sub 13 10, .sub 12 14, .const 0xbd5d0dd1#32, .const 0x300bc8bd#32, .mul 13 0, .neg 18,
  .fused 13 0 19, .fused 15 0 20, .fused 13 1 21, .add 18 22, .sub 23 18, .sub 22 24,
  .twoSum 16 23, .twoSum 17 25, .add 27 28, .add 26 30, .sub 31 26, .sub 30 32, .add 33 29,
  .add 31 34, .sub 35 31, .sub 34 36, .const 0x3e088889#32, .const 0xb1eeeeef#32, .mul 35 0,
  .neg 40, .fused 35 0 41, .fused 37 0 42, .fused 35 1 43, .add 40 44, .sub 45 40, .sub 44 46,
  .twoSum 38 45, .twoSum 39 47, .add 49 50, .add 48 52, .sub 53 48, .sub 52 54, .add 55 51,
  .add 53 56, .sub 57 53, .sub 56 58, .const 0xbeaaaaab#32, .const 0x322aaaab#32, .mul 57 0,
  .neg 62, .fused 57 0 63, .fused 59 0 64, .fused 57 1 65, .add 62 66, .sub 67 62, .sub 66 68,
  .twoSum 60 67, .twoSum 61 69, .add 71 72, .add 70 74, .sub 75 70, .sub 74 76, .add 77 73,
  .add 75 78, .sub 79 75, .sub 78 80]

/-- The size of the coefficients of `(tanh x - x)/x^3` in `x^2`, in units of `2^-100`. -/
def coeffs : List Nat := [
  422550200076076467165567735125,
  169020080030430586866227094050,
  68412889536126666112520490449,
  27722870269541524829910264103,
  11235485839444688362151315247,
  4553563261657756736480636206,
  1845489334578500044372462970]

theorem analysis : check (2^90) program (start 154 130)
    (closeNeg (2^90) (150*2^106) (2^160*34/100) 75 78 79 coeffs true) = true := by decide +kernel

theorem tail_eq (y : DF) : tail y =
    ⟨get (run program [y.hi, y.lo]) 79, get (run program [y.hi, y.lo]) 81⟩ := by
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
    Exp.Pair (tail y).hi (tail y).lo ∧ Within (rv (tail y).hi) (34/100) ∧
      Within (rv (tail y).hi + rv (tail y).lo - -series coeffs (-(rv y.hi + rv y.lo))) (150/64/2^48) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_neg (b := 80) (c := 81) (m := true) fh fl hh hl analysis
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [tail_eq]
  dsimp only
  clear s
  generalize get (run program [h, l]) 79 = a at *
  generalize get (run program [h, l]) 81 = c at *
  exact ⟨key.1, key.2.1.mono (by decide +kernel), key.2.2.mono (by decide +kernel)⟩

/-- **The result near 0 is one rounding** of a number close to `a - a^3*(1/3 - 2*a^2/15 + ...)`. -/
theorem sum_near {a : W} (fa : finite a) (lo : 2^137 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^146)
    (pos : 0 ≤ rv a) : Exp.Pair (sum a).hi (sum a).lo ∧
      Within (rv (sum a).hi + rv (sum a).lo - (rv a - rv a*rv a*rv a*series coeffs (-(rv a*rv a)))) (23/10/2^48*rv a) := by
  obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 3) (Nat.le_trans (by decide) lo) hi (by decide) (by decide)
  have eA : rv a = A := by rcases sign with e | e <;> grind
  obtain ⟨s1, s2, s3, s4, s5⟩ := square_pair (n := 3) fa (Nat.le_trans (by decide) lo) (by decide) hi
  have b1 := Exp.rv_bound s5
  have b2 := Exp.rv_bound (w := fmaf a a (fneg (fmul a a))) (e := 119) (by omega)
  have T := tail_bound (y := asif_df_2prod a a) s1 s2 (b1.mono (by decide +kernel)) (b2.mono (by decide +kernel))
  have s3 : rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a := s3
  have s4 : 2^24*(val (asif_df_2prod a a).lo).natAbs ≤ (val (asif_df_2prod a a).hi).natAbs := s4
  have s1 : finite (asif_df_2prod a a).hi := s1
  have s2 : finite (asif_df_2prod a a).lo := s2
  rw [s3] at T
  unfold sum delta
  generalize asif_df_2prod a a = y at *
  rw [eA] at T s3 pos ⊢
  obtain ⟨p, ph, ps⟩ := T
  generalize series coeffs (-(A*A)) = q at *
  generalize tail y = t at *
  clear lo hi b1 b2 s5 sign
  have z : finite 0x00000000#32 ∧ rv 0x00000000#32 = 0 := ⟨by unfold finite; decide, by decide +kernel⟩
  have hu : u = 8388609 / 140737488355328 := rfl
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have AA : 1/2^26 ≤ A*A := by
    have := Rat.mul_nonneg (show 0 ≤ A - 1/2^13 by grind) (show 0 ≤ A + 1/2^13 by grind)
    grind
  have A3 : 1/2^39 ≤ A*A*A := by
    have := Rat.mul_nonneg (show 0 ≤ A*A - 1/2^26 by grind) (show 0 ≤ A by grind)
    grind
  have A4 : A*A*A ≤ 1/64*A := by
    have := Rat.mul_nonneg (show 0 ≤ 1/8 - A by grind) (show 0 ≤ 1/8 + A by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1/64 - A*A by grind) (show 0 ≤ A by grind)
    grind
  -- The words of the square.
  have r24 : Within (rv y.lo) (10001/10000*(A*A)/2^24) ∧ Within (rv y.hi) (10001/10000*(A*A)) := by
    have h := natAbs_cases (val y.lo)
    have k := natAbs_cases (val y.hi)
    have c := Rat.natCast_le_natCast.mpr s4
    push_cast at c
    have l0 : (0:Rat) ≤ ((val y.lo).natAbs : Nat) := Rat.natCast_nonneg
    have h0 : (0:Rat) ≤ ((val y.hi).natAbs : Nat) := Rat.natCast_nonneg
    unfold rv at s3 ⊢
    unfold Within
    rcases h with h | h <;> rcases k with k | k <;> rw [h] at c l0 <;> rw [k] at c h0 <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
  obtain ⟨wl, wh⟩ := r24
  have up {z B : Rat} (h : Within z B) : Within (A*z) (B*A) := by
    have a := Rat.mul_le_mul_of_nonneg_left h.1 (show 0 ≤ A by grind)
    have b := Rat.mul_le_mul_of_nonneg_left h.2 (show 0 ≤ A by grind)
    constructor <;> grind
  have uh := up wh
  have ul := up wl
  have none : Within ((0:Rat)*rv y.hi) 0 ∧ Within ((0:Rat)*rv y.lo) 0 := by
    rw [Rat.zero_mul, Rat.zero_mul]; exact ⟨⟨by grind, by grind⟩, by grind, by grind⟩
  -- `a^3`.
  have m := dfmul_near (X := 10001/10000*(A*A*A)) fa z.1 s1 s2 (by rw [eA]; exact uh.mono (by grind))
    (by rw [z.2]; exact none.1.mono (by grind)) (by rw [eA]; exact ul.mono (by grind))
    (by rw [z.2]; exact none.2.mono (by grind)) (by grind) (by grind)
  rw [eA, z.2, Rat.add_zero, s3] at m
  dsimp only at m
  change let r := asif_df_mul ⟨a, 0x00000000#32⟩ y
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - A*rv y.hi) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo - A*(A*A)) _ at m
  dsimp only at m
  generalize asif_df_mul ⟨a, 0x00000000#32⟩ y = w at *
  obtain ⟨m1, m2, m3, m4, m5⟩ := m
  rw [show A*(A*A) = A*A*A by grind] at m5
  have pl : Within (rv t.lo) (34/100/2^24) := by
    have := thin_word p.ratio 1 (B := 34/100) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  generalize A*A*A = Y at *
  have wz : Within (rv w.hi) (10002/10000*Y) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have wzl : Within (rv w.lo) (112/100*Y/2^24) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  -- The product with the polynomial.
  have r := dfmul_near (X := 39/100*Y) m1 m2 p.hi p.lo ((wz.mul ph).mono (by grind))
    ((wzl.mul ph).mono (by grind)) ((wz.mul pl).mono (by grind)) ((wzl.mul pl).mono (by grind))
    (by grind) (by grind)
  dsimp only at r
  change let r := asif_df_mul w t
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - rv w.hi*rv t.hi) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo - (rv w.hi + rv w.lo)*(rv t.hi + rv t.lo)) _ at r
  dsimp only at r
  generalize asif_df_mul w t = r at *
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  have whp := wz.mul ph
  have wq : Within (rv t.hi + rv t.lo) (3401/10000) := by
    unfold Within at ph pl ⊢; constructor <;> grind
  have e1 := m5.mul wq
  have e2 := (show Within Y Y by unfold Within; constructor <;> grind).mul ps
  have d3 : Within (rv r.hi) (40/100*Y) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have d4 : Within (rv r.lo) (45/100*Y/2^24) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have d5 : Within (rv r.hi + rv r.lo - -(Y*q)) (12/2^48*Y) := by
    have split : rv r.hi + rv r.lo - -(Y*q) = (rv r.hi + rv r.lo - (rv w.hi + rv w.lo)*(rv t.hi + rv t.lo)) +
        ((rv w.hi + rv w.lo - Y)*(rv t.hi + rv t.lo) + Y*(rv t.hi + rv t.lo - -q)) := by grind
    rw [split]
    refine (r5.add (e1.add e2)).mono ?_
    rw [hu]; grind
  clear r3 r4 r5 e1 e2 wq whp wz wzl m3 m4 m5 uh ul wl wh ps ph pl up none s3 s4 AA
  generalize Y*q = C at *
  obtain ⟨dh, dl⟩ := r
  dsimp only at *
  have s := add_tight (S := A + 40/100*Y) (T := 45/100*Y/2^24) fa z.1 r1 r2
    (by rw [eA]; constructor <;> grind) (by unfold Within at *; constructor <;> grind)
    (by rw [z.2]; constructor <;> decide +kernel) (by unfold Within at *; constructor <;> grind)
    (by rw [eA]; unfold Within at *; constructor <;> grind) (by rw [z.2]; unfold Within at *; constructor <;> grind)
    (by grind) (by grind) (by grind) (by grind) (by left; rw [eA]; unfold Within at d3; grind)
  dsimp only at s
  refine ⟨s.1, ?_⟩
  have s := s.2
  rw [z.2, eA] at s
  generalize asif_df_add ⟨a, 0x00000000#32⟩ ⟨dh, dl⟩ = r at *
  unfold Within at *
  constructor <;> grind

end AsIf.Tanhf
