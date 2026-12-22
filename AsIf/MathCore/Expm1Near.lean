import AsIf.MathCore.Expm1Tail
import AsIf.MathCore.Expm1Main
import AsIf.MathCore.TanpiDiv
import AsIf.MathCore.LogfOdd

/-! The error of `as_if_expm1f_cr` for `|x| ≤ 1/4`. -/

namespace AsIf.Hyp
open MathCore Real32 Model EFT.Lane Tanpi

set_option exponentiation.threshold 500

/-- A product of two pairs. `X` bounds the product of the high words. -/
theorem dfmul_near {ah al bh bl : W} {X : Rat} (f1 : finite ah) (f2 : finite al) (f3 : finite bh)
    (f4 : finite bl) (hp : Within (rv ah * rv bh) X) (h1 : Within (rv al * rv bh) (X/2^24))
    (h2 : Within (rv ah * rv bl) (X/2^24)) (h3 : Within (rv al * rv bl) (X/2^48)) (t : tiny ≤ X/2^70)
    (big : X ≤ 2^80) :
    let r := asif_df_mul ⟨ah, al⟩ ⟨bh, bl⟩
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - rv ah * rv bh) (6*u*X) ∧
      Within (rv r.lo) (11/10*u*X) ∧
      Within (rv r.hi + rv r.lo - (rv ah + rv al) * (rv bh + rv bl)) (122/10*u^2*X) := by
  dsimp only [asif_df_mul, asif_df_2prod]
  have t0 : 0 ≤ tiny := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨g1, n1⟩ := mul_near f1 f3 hp (by grind)
  generalize fmul ah bh = p at *
  have vn : rv (fneg p) = -rv p := rv_neg p
  obtain ⟨g2, n2⟩ := fma_near (c := fneg p) (B := u*X + tiny) f1 f3 (finite_neg g1)
    (by rw [vn]; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  rw [vn] at n2
  generalize fmaf ah bh (fneg p) = e at *
  obtain ⟨g3, n3⟩ := fma_near (c := e) (B := X/2^24 + (u*X + tiny) + (u*(u*X+tiny) + tiny)) f2 f3 g2
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fmaf al bh e = d at *
  obtain ⟨g4, n4⟩ := fma_near (c := d) (B := 301/100*u*X) f1 f4 g3
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fmaf ah bl d = c at *
  have r := fast_near (S := X + 6*u*X) (T := 302/100*u*X) g1 g4
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind)
  dsimp only at r
  generalize asif_df_fast2sum p c = r at *
  have split : (rv ah + rv al) * (rv bh + rv bl) =
      rv ah * rv bh + rv al * rv bh + rv ah * rv bl + rv al * rv bl := by grind
  rw [split]
  generalize rv ah * rv bh = P at *
  generalize rv al * rv bh = P1 at *
  generalize rv ah * rv bl = P2 at *
  generalize rv al * rv bl = P3 at *
  obtain ⟨k1, k2, r1, r2, r3⟩ := r
  rw [hu] at *
  unfold Within at *
  refine ⟨k1, k2, ?_, ?_, ?_⟩ <;> constructor <;> grind

/-! Between rational bounds and integers. -/

theorem natAbs_cases (x : Int) : ((x.natAbs : Nat) : Rat) = x ∨ ((x.natAbs : Nat) : Rat) = -x := by
  rcases Int.le_total 0 x with h | h
  · left; rw [← Rat.intCast_natCast]; congr 1; omega
  · right; rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; congr 1; omega

theorem natAbs_le {w : W} {B : Rat} (h : Within (rv w) B) : ((val w).natAbs : Rat) ≤ B*2^149 := by
  unfold rv Within at h
  rcases natAbs_cases (val w) with e | e <;> rw [e] <;> grind

theorem le_natAbs {w : W} {B : Rat} (h : B ≤ rv w ∨ rv w ≤ -B) : B*2^149 ≤ ((val w).natAbs : Rat) := by
  unfold rv at h
  have p : (0:Rat) ≤ ((val w).natAbs : Nat) := Rat.natCast_nonneg
  rcases natAbs_cases (val w) with e | e <;> rw [e] at p ⊢ <;> grind

/-- The magnitude `A` of a word `x` with `2^-n ≤ |x| ≤ 2^-m`. -/
theorem magnitude {x : W} {n m : Nat} (lo : 2^(149-n) ≤ (val x).natAbs) (hi : (val x).natAbs ≤ 2^(149-m))
    (hn : n ≤ 149) (hm : m ≤ 149) : ∃ A : Rat, (rv x = A ∨ rv x = -A) ∧ 1/2^n ≤ A ∧ A ≤ 1/2^m ∧
      A*2^149 = ((val x).natAbs : Nat) := by
  have pw (n : Nat) : (0:Rat) < 2^n := Rat.pow_pos (by decide)
  have split {k : Nat} (h : k ≤ 149) : (2:Rat)^149 = 2^(149-k)*2^k := by
    have := congrArg (fun n : Nat => (n : Rat)) (Nat.pow_sub_mul_pow 2 h)
    push_cast at this
    exact this.symm
  refine ⟨((val x).natAbs : Nat)/2^149, ?_, ?_, ?_, ?_⟩
  · unfold rv
    rcases natAbs_cases (val x) with e | e <;> rw [e]
    · left; rfl
    · right; grind
  · have h := Rat.natCast_le_natCast.mpr lo
    push_cast at h
    rw [split hn]
    have a := pw (149-n)
    have b := pw n
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    generalize (2:Rat)^(149-n) = P at *
    generalize (2:Rat)^n = Q at *
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.mpr b) (Rat.inv_pos.mpr a)))
    grind
  · have h := Rat.natCast_le_natCast.mpr hi
    push_cast at h
    rw [split hm]
    have a := pw (149-m)
    have b := pw m
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    generalize (2:Rat)^(149-m) = P at *
    generalize (2:Rat)^m = Q at *
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.mpr b) (Rat.inv_pos.mpr a)))
    grind
  · have := pw 149
    grind

end AsIf.Hyp

namespace AsIf.Expm1
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi
open AsIf.Exp2 (series)

/-- The operations of `tail`. The argument is in register 0, and the result in registers 118 and 120. -/
def program : List Op := [
  .const 0x3493f27e#32, .const 0x3638ef1d#32, .fused 0 2 3, .const 0x37d00d01#32, .fused 0 4 5,
  .const 0x39500d01#32, .const 0xac3fcbfd#32, .mul 0 6, .twoSum 7 9, .add 11 8, .add 10 12,
  .sub 13 10, .sub 12 14, .const 0x3ab60b61#32, .const 0xae13e93f#32, .mul 13 0, .neg 18,
  .fused 13 0 19, .fused 15 0 20, .add 18 21, .sub 22 18, .sub 21 23, .twoSum 16 22,
  .twoSum 17 24, .add 26 27, .add 25 29, .sub 30 25, .sub 29 31, .add 32 28, .add 30 33,
  .sub 34 30, .sub 33 35, .const 0x3c088889#32, .const 0xafeeeeef#32, .mul 34 0, .neg 39,
  .fused 34 0 40, .fused 36 0 41, .add 39 42, .sub 43 39, .sub 42 44, .twoSum 37 43,
  .twoSum 38 45, .add 47 48, .add 46 50, .sub 51 46, .sub 50 52, .add 53 49, .add 51 54,
  .sub 55 51, .sub 54 56, .const 0x3d2aaaab#32, .const 0xb0aaaaab#32, .mul 55 0, .neg 60,
  .fused 55 0 61, .fused 57 0 62, .add 60 63, .sub 64 60, .sub 63 65, .twoSum 58 64,
  .twoSum 59 66, .add 68 69, .add 67 71, .sub 72 67, .sub 71 73, .add 74 70, .add 72 75,
  .sub 76 72, .sub 75 77, .const 0x3e2aaaab#32, .const 0xb1aaaaab#32, .mul 76 0, .neg 81,
  .fused 76 0 82, .fused 78 0 83, .add 81 84, .sub 85 81, .sub 84 86, .twoSum 79 85,
  .twoSum 80 87, .add 89 90, .add 88 92, .sub 93 88, .sub 92 94, .add 95 91, .add 93 96,
  .sub 97 93, .sub 96 98, .const 0x3f000000#32, .const 0x00000000#32, .mul 97 0, .neg 102,
  .fused 97 0 103, .fused 99 0 104, .add 102 105, .sub 106 102, .sub 105 107, .twoSum 100 106,
  .twoSum 101 108, .add 110 111, .add 109 113, .sub 114 109, .sub 113 115, .add 116 112,
  .add 114 117, .sub 118 114, .sub 117 119]

/-- `1/(i+2)!` in units of `2^-100`. -/
def coeffs : List Nat := (inverse.drop 2).take 9

theorem analysis : check (2^90) program (start 158 0)
    (close (2^90) (62*2^108) (2^160*55/100) 114 117 118 coeffs) = true := by decide +kernel

/-- The same for `|x| ≤ 1/8`. -/
theorem analysis' : check (2^90) program (start 157 0)
    (close (2^90) (49*2^108) (2^160*55/100) 114 117 118 coeffs) = true := by decide +kernel

theorem tail_eq (x : W) : tail x =
    ⟨get (run program [x, 0#32]) 118, get (run program [x, 0#32]) 120⟩ := by
  have h := steps_run (p := program) (l := [x, 0#32])
    (by rw [show [x, 0#32].length = 2 from rfl]; decide)
  have h0 : x = get (run program [x, 0#32]) 0 := (get_run program (l := [x, 0#32]) (show 0 < 2 by decide)).symm
  have c := consts_run (p := program) (l := [x, 0#32])
  rw [show [x, 0#32].length = 2 from rfl] at h c
  generalize run program [x, 0#32] = R at *
  subst h0
  simp only [program, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [tail, asif_df_add, asif_df_mul_f, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

theorem tail_bound {x : W} (fx : finite x) {E gap : Nat} (hi : Within (rv x) (2^E/2^160))
    (ok : check (2^90) program (start E 0) (close (2^90) gap (2^160*55/100) 114 117 118 coeffs) = true) :
    Exp.Pair (tail x).hi (tail x).lo ∧ Within (rv (tail x).hi) (55/100) ∧
      Within (rv (tail x).hi + rv (tail x).lo - series coeffs (rv x)) ((gap : Rat)/2^160) := by
  have h := steps_run (p := program) (l := [x, 0#32])
    (by rw [show [x, 0#32].length = 2 from rfl]; decide)
  rw [show [x, 0#32].length = 2 from rfl] at h
  have z : rv 0#32 = 0 := by decide +kernel
  have f0 : finite 0#32 := by unfold finite; decide
  have key := tail_sound (E := E) (e := 0) (b := 119) (c := 120) fx f0 hi
    (by rw [z]; constructor <;> decide +kernel) ok
    (by generalize run program [x, 0#32] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h; simp only [h])
    (by generalize run program [x, 0#32] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h; simp only [h])
    (by generalize run program [x, 0#32] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h; simp only [h])
  rw [z, Rat.add_zero] at key
  rw [tail_eq]
  clear h
  generalize get (run program [x, 0#32]) 118 = a at *
  generalize get (run program [x, 0#32]) 120 = c at *
  exact ⟨key.1, key.2.1.mono (by decide +kernel), key.2.2⟩

/-- The error of the tail in units of `2^-48`. -/
def tailError (x : W) : Rat := if (val x).natAbs ≤ 2^146 then 49/16 else 62/16

/-- The tail as a pair: about `1/2 + x/6 + ...`. -/
theorem tail_near {x : W} (fx : finite x) (hi : (val x).natAbs ≤ 2^147) :
    Exp.Pair (tail x).hi (tail x).lo ∧ Within (rv (tail x).hi) (55/100) ∧
      Within (rv (tail x).hi + rv (tail x).lo - series coeffs (rv x)) (tailError x/2^48) := by
  unfold tailError
  split
  · next h =>
    have b := Exp.rv_bound h
    rw [show (2:Rat)^146/2^149 = 2^157/2^160 by decide +kernel] at b
    have t := tail_bound fx b analysis'
    exact ⟨t.1, t.2.1, t.2.2.mono (by decide +kernel)⟩
  · have b := Exp.rv_bound hi
    rw [show (2:Rat)^147/2^149 = 2^158/2^160 by decide +kernel] at b
    have t := tail_bound fx b analysis
    exact ⟨t.1, t.2.1, t.2.2.mono (by decide +kernel)⟩

theorem tailError_range (x : W) : 0 ≤ tailError x ∧ tailError x ≤ 4 := by
  unfold tailError; split <;> constructor <;> decide +kernel

/-- `delta x` is `x^2` times the series, up to `(7.3 + tailError x)/2^48` of `x^2`. -/
theorem delta_near {x : W} (fx : finite x) (lo : 2^124 ≤ (val x).natAbs) (hi : (val x).natAbs ≤ 2^147) :
    finite (delta x).hi ∧ finite (delta x).lo ∧ Within (rv (delta x).hi) (56/100*(rv x*rv x)) ∧
      Within (rv (delta x).lo) (rv x*rv x/2^24) ∧
      Within (rv (delta x).hi + rv (delta x).lo - rv x*rv x*series coeffs (rv x)) ((73/10 + tailError x)/2^48*(rv x*rv x)) := by
  obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 25) (m := 2) lo hi (by decide) (by decide)
  have sq : rv x*rv x = A*A := by rcases sign with e | e <;> rw [e] <;> grind
  have y1 : 1/2^50 ≤ rv x*rv x := by
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ A - 1/2^25 by grind) (show 0 ≤ A + 1/2^25 by grind)
    grind
  have y2 : rv x*rv x ≤ 1/16 := by
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ 1/4 - A by grind) (show 0 ≤ 1/4 + A by grind)
    grind
  clear sign sq A1 A2
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨p, ph, ps⟩ := tail_near fx hi
  obtain ⟨T0, T1⟩ := tailError_range x
  generalize tailError x = T at *
  have pl : Within (rv (tail x).lo) (55/100/2^24) := by
    have := thin_word p.ratio 1 (B := 55/100) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  unfold delta
  have e : asif_df_2prod x x = ⟨fmul x x, fmaf x x (fneg (fmul x x))⟩ := rfl
  rw [e]
  obtain ⟨g1, n1⟩ := mul_near (B := rv x*rv x) fx fx (by unfold Within; constructor <;> grind) (by grind)
  generalize fmul x x = a at *
  have vn : rv (fneg a) = -rv a := rv_neg a
  obtain ⟨g2, n2⟩ := fma_near (c := fneg a) (B := u*(rv x*rv x) + tiny) fx fx (finite_neg g1)
    (by rw [vn]; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  rw [vn] at n2
  generalize fmaf x x (fneg a) = b at *
  generalize series coeffs (rv x) = q at *
  generalize tail x = t at *
  obtain ⟨th, tl⟩ := t
  dsimp only at *
  generalize rv x*rv x = y at *
  have wa : Within (rv a) (10001/10000*y) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have wb : Within (rv b) (10001/10000*y/2^24) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have we : Within (rv a + rv b - y) (101/100/2^48*y) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have r := dfmul_near (X := 5502/10000*y) g1 g2 p.hi p.lo ((wa.mul ph).mono (by grind))
    ((wb.mul ph).mono (by grind)) ((wa.mul pl).mono (by grind)) ((wb.mul pl).mono (by grind))
    (by grind) (by grind)
  dsimp only at r
  generalize asif_df_mul ⟨a, b⟩ ⟨th, tl⟩ = r at *
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  have whp := wa.mul ph
  have wq : Within (rv th + rv tl) (5501/10000) := by
    unfold Within at ph pl ⊢; constructor <;> grind
  have e1 := we.mul wq
  have e2 := (show Within y y by unfold Within; constructor <;> grind).mul ps
  refine ⟨r1, r2, ?_, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · have split : rv r.hi + rv r.lo - y*q = (rv r.hi + rv r.lo - (rv a + rv b)*(rv th + rv tl)) +
        ((rv a + rv b - y)*(rv th + rv tl) + y*(rv th + rv tl - q)) := by grind
    rw [split]
    refine (r5.add (e1.add e2)).mono ?_
    rw [hu]; grind

/-- **The result near 0 is one rounding** of a number close to `x + x^2*(1/2 + x/6 + ...)`. -/
theorem near_sum {x : W} (fx : finite x) (lo : 2^124 ≤ (val x).natAbs) (hi : (val x).natAbs ≤ 2^147) :
    ∃ S : Int, S ≠ 0 ∧ (near x).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      round F 1 S.natAbs ≤ 0x7f800000 ∧
      Within ((S : Rat)/2^149 - (rv x + rv x*rv x*series coeffs (rv x))) ((73/10 + tailError x)/2^48*(rv x*rv x)) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := delta_near fx lo hi
  obtain ⟨A, sign, A1, A2, eA⟩ := magnitude (n := 25) (m := 2) lo hi (by decide) (by decide)
  have sq : rv x*rv x = A*A := by rcases sign with e | e <;> rw [e] <;> grind
  have y1 : 0 ≤ rv x*rv x := by rw [sq]; exact Rat.mul_nonneg (by grind) (by grind)
  have y2 : rv x*rv x ≤ A/4 := by
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ 1/4 - A by grind)
    grind
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have tA : tiny ≤ A/2^100 := by grind
  have hu : u = 8388609 / 140737488355328 := rfl
  unfold near
  generalize delta x = d at *
  generalize rv x*rv x = y at *
  clear sq
  have s := two_near (S := 115/100*A) fx d1 (by unfold Within at *; rcases sign with e | e <;> constructor <;> grind)
    (by unfold Within at *; constructor <;> grind)
    (by unfold Within at *; rcases sign with e | e <;> constructor <;> grind)
  dsimp only at s
  generalize asif_df_2sum x d.hi = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  have big : 8/10*A ≤ rv s.hi ∨ rv s.hi ≤ -(8/10*A) := by
    rw [hu] at *; unfold Within at *
    rcases sign with e | e
    · left; grind
    · right; grind
  have b1 := le_natAbs big
  have b2 := natAbs_le (B := A/2^20) (w := s.lo) (by rw [hu] at *; unfold Within at *; constructor <;> grind)
  have b3 := natAbs_le (B := A/2^20) (w := d.lo) (by unfold Within at *; constructor <;> grind)
  have b4 := natAbs_le (B := 1) (w := s.hi) (by
    rw [hu] at *; unfold Within at *; rcases sign with e | e <;> constructor <;> grind)
  have pos : 0 < A*2^149 := Rat.mul_pos (by grind) (by decide +kernel)
  have k1 : 32*((val s.lo).natAbs + (val d.lo).natAbs) ≤ (val s.hi).natAbs := by
    apply Rat.natCast_le_natCast.mp; push_cast; grind
  have k2 : 0 < (val s.hi).natAbs := by
    apply Rat.natCast_lt_natCast.mp; push_cast; grind
  have k3 : (val s.hi).natAbs ≤ 2^149 := by
    apply Rat.natCast_le_natCast.mp; push_cast; grind
  have key := LogTools.rto_sum s1 s2 d2 k1 (by omega) (Nat.le_trans k3 (Nat.pow_le_pow_right (by decide) (by decide)))
  refine ⟨_, key.1, key.2.1, key.2.2, ?_⟩
  have e : ((val s.hi + val s.lo + val d.lo : Int) : Rat)/2^149 = rv x + rv d.hi + rv d.lo := by
    rw [← s3]; unfold rv; push_cast; grind
  rw [e]
  unfold Within at *
  constructor <;> grind

end AsIf.Expm1
