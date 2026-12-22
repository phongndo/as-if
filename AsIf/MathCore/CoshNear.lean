import AsIf.MathCore.CoshMain
import AsIf.MathCore.SinhNear

/-! The error of `as_if_coshf_cr` for `|x| ≤ 1/2`. -/

namespace AsIf.Cosh
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi
open AsIf.Exp2 (series)

set_option exponentiation.threshold 500

/-- The operations of `tail`. The square is in registers 0 and 1, the result in registers 57 and 59. -/
def program : List Op := [
  .const 0x310f76c7#32, .const 0x3493f27e#32, .fused 0 2 3, .const 0x37d00d01#32, .fused 0 4 5,
  .const 0x3ab60b61#32, .const 0xae13e93f#32, .mul 0 6, .twoSum 7 9, .add 11 8, .add 10 12,
  .sub 13 10, .sub 12 14, .const 0x3d2aaaab#32, .const 0xb0aaaaab#32, .mul 13 0, .neg 18,
  .fused 13 0 19, .fused 15 0 20, .fused 13 1 21, .add 18 22, .sub 23 18, .sub 22 24,
  .twoSum 16 23, .twoSum 17 25, .add 27 28, .add 26 30, .sub 31 26, .sub 30 32, .add 33 29,
  .add 31 34, .sub 35 31, .sub 34 36, .const 0x3f000000#32, .const 0x00000000#32, .mul 35 0,
  .neg 40, .fused 35 0 41, .fused 37 0 42, .fused 35 1 43, .add 40 44, .sub 45 40, .sub 44 46,
  .twoSum 38 45, .twoSum 39 47, .add 49 50, .add 48 52, .sub 53 48, .sub 52 54, .add 55 51,
  .add 53 56, .sub 57 53, .sub 56 58]

/-- `1/(2i+2)!` in units of `2^-100`. -/
def coeffs : List Nat := [633825300114114700748351602688, 52818775009509558395695966891, 1760625833650318613189865563,
  31439747029469975235533314, 349330522549666391505926, 2646443352648987814439]

theorem analysis : check (2^90) program (start 158 134)
    (close (2^90) (2000*2^106) (2^160*60/100) 53 56 57 coeffs) = true := by decide +kernel

/-- The same for squares of at most `1/16`. -/
theorem analysis' : check (2^90) program (start 156 132)
    (close (2^90) (190*2^106) (2^160*60/100) 53 56 57 coeffs) = true := by decide +kernel

theorem tail_eq (y : DF) : tail y =
    ⟨get (run program [y.hi, y.lo]) 57, get (run program [y.hi, y.lo]) 59⟩ := by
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

theorem tail_bound {y : DF} (fh : finite y.hi) (fl : finite y.lo) {E e gap : Nat}
    (hh : Within (rv y.hi) (2^E/2^160)) (hl : Within (rv y.lo) (2^e/2^160))
    (ok : check (2^90) program (start E e) (close (2^90) gap (2^160*60/100) 53 56 57 coeffs) = true) :
    Exp.Pair (tail y).hi (tail y).lo ∧ Within (rv (tail y).hi) (60/100) ∧
      Within (rv (tail y).hi + rv (tail y).lo - series coeffs (rv y.hi + rv y.lo)) ((gap : Rat)/2^160) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_sound (E := E) (e := e) (b := 58) (c := 59) fh fl hh hl ok
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [tail_eq]
  dsimp only
  clear s
  generalize get (run program [h, l]) 57 = a at *
  generalize get (run program [h, l]) 59 = c at *
  exact ⟨key.1, key.2.1.mono (by decide +kernel), key.2.2⟩

/-- The error of the tail in units of `2^-48`. -/
def tailError (a : W) : Rat := if (val a).natAbs ≤ 2^147 then 297/100 else 3125/100

/-- The square and the tail. -/
theorem tail_near {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148) :
    let y := asif_df_2prod a a
    (finite y.hi ∧ finite y.lo ∧ rv y.hi + rv y.lo = rv a*rv a ∧ 2^24*(val y.lo).natAbs ≤ (val y.hi).natAbs) ∧
      Exp.Pair (tail y).hi (tail y).lo ∧ Within (rv (tail y).hi) (60/100) ∧
      Within (rv (tail y).hi + rv (tail y).lo - series coeffs (rv a*rv a)) (tailError a/2^48) := by
  dsimp only
  have lo' : 2^129 ≤ (val a).natAbs := Nat.le_trans (by decide) lo
  have go {n E gap : Nat} (n4 : n ≤ 10) (hi : (val a).natAbs ≤ 2^(149-n)) (hE : E = 160 - 2*n)
      (ok : check (2^90) program (start E (E-24)) (close (2^90) gap (2^160*60/100) 53 56 57 coeffs) = true)
      (room : (gap:Rat)/2^160 ≤ tailError a/2^48) :
      (finite (asif_df_2prod a a).hi ∧ finite (asif_df_2prod a a).lo ∧
        rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a ∧
        2^24*(val (asif_df_2prod a a).lo).natAbs ≤ (val (asif_df_2prod a a).hi).natAbs) ∧
      Exp.Pair (tail (asif_df_2prod a a)).hi (tail (asif_df_2prod a a)).lo ∧
      Within (rv (tail (asif_df_2prod a a)).hi) (60/100) ∧
      Within (rv (tail (asif_df_2prod a a)).hi + rv (tail (asif_df_2prod a a)).lo - series coeffs (rv a*rv a))
        (tailError a/2^48) := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := square_pair fa lo' n4 hi
    have b1 := Exp.rv_bound s5
    have b2 := Exp.rv_bound (w := fmaf a a (fneg (fmul a a))) (e := 125-2*n) (by
      have c := Nat.pow_add 2 24 (125-2*n)
      rw [show 24 + (125-2*n) = 149-2*n by omega] at c
      omega)
    have k {i : Nat} : (2:Rat)^(i+11)/2^160 = 2^i/2^149 := by
      have e := congrArg (fun n : Nat => (n : Rat)) (Nat.pow_add 2 i 11)
      push_cast at e
      rw [e]
      have : (2:Rat)^160 = 2^149*2^11 := by decide +kernel
      rw [this]
      generalize (2:Rat)^i = z
      have : (0:Rat) < 2^149 := by decide +kernel
      grind
    have t := tail_bound (y := asif_df_2prod a a) (E := E) (e := E-24) s1 s2
      (by rw [show E = (149-2*n)+11 by omega, k]; exact b1)
      (by rw [show E-24 = (125-2*n)+11 by omega, k]; exact b2) ok
    refine ⟨⟨s1, s2, s3, s4⟩, t.1, t.2.1, ?_⟩
    have t := t.2.2
    rw [show rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a from s3] at t
    exact t.mono room
  by_cases h : (val a).natAbs ≤ 2^147
  · exact go (n := 2) (E := 156) (by decide) h rfl analysis'
      (by unfold tailError; rw [ite_eq_left h]; decide +kernel)
  · exact go (n := 1) (E := 158) (by decide) hi rfl analysis
      (by unfold tailError; rw [ite_eq_right h]; decide +kernel)

/-- `delta a` is `a^2` times the series, up to `(7.4 + tailError a)/2^48` of `a^2`. -/
theorem delta_near {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148) :
    finite (delta a).hi ∧ finite (delta a).lo ∧ Within (rv (delta a).hi) (61/100*(rv a*rv a)) ∧
      Within (rv (delta a).lo) (rv a*rv a/2^24) ∧
      Within (rv (delta a).hi + rv (delta a).lo - rv a*rv a*series coeffs (rv a*rv a))
        ((74/10 + tailError a)/2^48*(rv a*rv a)) := by
  obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 1) lo hi (by decide) (by decide)
  have sq : rv a*rv a = A*A := by rcases sign with e | e <;> rw [e] <;> grind
  have y1 : 1/2^26 ≤ rv a*rv a := by
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ A - 1/2^13 by grind) (show 0 ≤ A + 1/2^13 by grind)
    grind
  have y2 : rv a*rv a ≤ 1/4 := by
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ 1/2 - A by grind) (show 0 ≤ 1/2 + A by grind)
    grind
  clear sign sq A1 A2
  obtain ⟨⟨s1, s2, s3, s4⟩, p, ph, ps⟩ := tail_near fa lo hi
  have T0 : 0 ≤ tailError a := by unfold tailError; split <;> decide +kernel
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have pl : Within (rv (tail (asif_df_2prod a a)).lo) (60/100/2^24) := by
    have := thin_word p.ratio 1 (B := 60/100) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  unfold delta
  generalize tailError a = E at *
  generalize asif_df_2prod a a = z at *
  generalize rv a*rv a = y at *
  generalize series coeffs y = q at *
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
  have r := dfmul_near (X := 6001/10000*y) s1 s2 p.hi p.lo ((wh.mul ph).mono (by grind))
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

/-- **The result near 0 is one rounding** of a number close to `1 + a^2*(1/2 + a^2/24 + ...)`. -/
theorem near_sum {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148) :
    ∃ S : Int, S ≠ 0 ∧ (near a).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      Within ((S : Rat)/2^149 - (1 + rv a*rv a*series coeffs (rv a*rv a)))
        ((74/10 + tailError a)/2^48*(rv a*rv a)) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := delta_near fa lo hi
  have range : 0 ≤ rv a*rv a ∧ rv a*rv a ≤ 1/4 := by
    obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 1) lo hi (by decide) (by decide)
    have sq : rv a*rv a = A*A := by rcases sign with e | e <;> rw [e] <;> grind
    rw [sq]
    have := Rat.mul_nonneg (show 0 ≤ 1/2 - A by grind) (show 0 ≤ 1/2 + A by grind)
    exact ⟨Rat.mul_nonneg (by grind) (by grind), by grind⟩
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 := ⟨by unfold finite; decide, by decide +kernel⟩
  unfold near
  generalize delta a = d at *
  generalize rv a*rv a = y at *
  have s := two_near (S := 116/100) one.1 d1 (by rw [one.2]; unfold Within at *; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind)
  dsimp only at s
  rw [one.2] at s
  generalize asif_df_2sum 0x3f800000#32 d.hi = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  have big : 8/10 ≤ rv s.hi ∨ rv s.hi ≤ -(8/10) := by
    left; rw [hu] at *; unfold Within at *; grind
  have b1 := le_natAbs big
  have b2 := natAbs_le (B := 1/2^20) (w := s.lo) (by rw [hu] at *; unfold Within at *; constructor <;> grind)
  have b3 := natAbs_le (B := 1/2^20) (w := d.lo) (by unfold Within at *; constructor <;> grind)
  have b4 := natAbs_le (B := 2) (w := s.hi) (by
    rw [hu] at *; unfold Within at *; constructor <;> grind)
  have pos : (0:Rat) < 2^149 := by decide +kernel
  have k1 : 32*((val s.lo).natAbs + (val d.lo).natAbs) ≤ (val s.hi).natAbs := by
    apply Rat.natCast_le_natCast.mp; push_cast; grind
  have k2 : 0 < (val s.hi).natAbs := by
    apply Rat.natCast_lt_natCast.mp; push_cast; grind
  have k3 : (val s.hi).natAbs ≤ 2^150 := by
    apply Rat.natCast_le_natCast.mp; push_cast; grind
  have key := LogTools.rto_sum s1 s2 d2 k1 (by omega) (Nat.le_trans k3 (Nat.pow_le_pow_right (by decide) (by decide)))
  refine ⟨_, key.1, key.2.1, ?_⟩
  have e : ((val s.hi + val s.lo + val d.lo : Int) : Rat)/2^149 = 1 + rv d.hi + rv d.lo := by
    rw [← s3]; unfold rv; push_cast; grind
  rw [e]
  unfold Within at *
  constructor <;> grind

end AsIf.Cosh
