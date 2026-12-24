import AsIf.Machine.Math32.DivRange
import AsIf.Machine.Math32.SineRange
import AsIf.MathCore.Reduce

/-!
# The cotangent in the reflection formula of `digammaf`

The code of x86-64 selects `pi cot(pi r)` or its negative with `vblendvps`. For a NaN the selected
word would have another sign than the word of the C source. `picot` excludes a NaN. Here `r` is `x -
rintf x`, whose absolute value is in `[2^-26, 1/2]`. The kernel evaluates 14 intervals, five below
`1/128`, five up to `1/4` and four up to `1/2`.
-/

namespace AsIf.Machine.Math32.DigammaCall

open AsIf.MathCore Range32 Sine

section
open EFT EFT.Lane Grid Alg

theorem zero_val : finite 0#32 ∧ val 0#32 = 0 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

theorem first_code : value F.n 0x32800000 = 2^123 := by decide +kernel

/-- The distance to the nearest integer. It is exact. -/
theorem distance {x : W} (h : Span.Is x [(0xb2800000, 0xcaffffff)])
    (n : feq (fsub x (rintf x)) 0#32 = false) :
    Span.Is (fabsf (fsub x (rintf x))) [(0x32800000, 0x3f000000)] := by
  have b := is_one.mp h
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have top := Reflect.last_code
  have high := increasing F.nt (show x.toNat % 2^31 < 0x4b000000 by omega)
  have low := Reflect.code_le (show 0x32800000 ≤ x.toNat % 2^31 by omega)
  rw [Reflect.big_code] at high
  rw [first_code] at low
  have ex : val x = -(value F.n (x.toNat % 2^31) : Int) := by
    rw [val_signed, ite_eq_left (by omega)]
  obtain ⟨q, fw, ew, l, u⟩ : ∃ q : Int, finite (rintf x) ∧ val (rintf x) = q*2^149 ∧
      2*val x - 2^149 ≤ 2*(q*2^149) ∧ 2*(q*2^149) ≤ 2*val x + 2^149 := by
    have b := nearestInt_bounds (val x) (d := 2^149) (Nat.pow_pos (by decide))
    have e : rintf x = ofInteger (nearestInt (val x) (2^149)) (decide (F.sign ≤ x.toNat)) := by
      unfold rintf integral
      exact ite_eq_left (show x.toNat % F.sign < F.inf from fx)
    generalize nearestInt (val x) (2^149) = q at b e
    have w := Reflect.whole (q := q) (by omega) (decide (F.sign ≤ x.toNat))
    rw [← e] at w
    exact ⟨q, w.1, w.2, by omega, by omega⟩
  have near : val x - q*2^149 = val x ∨ 2^148 ≤ value F.n (x.toNat % 2^31) := by
    rcases (show q = 0 ∨ q ≤ -1 ∨ 1 ≤ q by omega) with c | c | c
    · left; rw [c]; omega
    · right; omega
    · right; omega
  have dx (e : Nat) (c : e ≤ x.toNat % 2^31 / 2^23 - 1) : ((2^e : Nat) : Int) ∣ val x := by
    rw [ex]
    exact Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 c) (Nat.dvd_mul_left _ _)))
  have dv (e : Nat) (c : e ≤ x.toNat % 2^31 / 2^23 - 1) :
      ((2^e : Nat) : Int) ∣ val x - q*2^149 :=
    Int.dvd_sub (dx e c) (Int.dvd_mul_of_dvd_right (Reflect.pow_dvd (by omega)))
  obtain ⟨fr, er⟩ := fsub_exact (a := x) fx fw (by
    rw [ew]
    exact fits_of_multiple (i := x.toNat % 2^31) (dv _ (Nat.le_refl _))
      (Nat.lt_of_le_of_lt (by omega) (magnitude_lt F _)) (by omega))
  rw [ew] at er
  have ne : val (fsub x (rintf x)) ≠ 0 := fun z =>
    Bool.false_ne_true (n.symm.trans ((feq_iff fr zero_val.1).mpr (z.trans zero_val.2.symm)))
  have small : (val (fsub x (rintf x))).natAbs ≤ 2^148 := by rw [er]; omega
  have big : 2^123 ≤ (val (fsub x (rintf x))).natAbs := by
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x3f000000 with g | g
    · have := increasing F.nt g
      rw [Reflect.half_code] at this
      rw [er]
      omega
    · have d := dv 125 (by omega)
      rw [← er] at d
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d))
      omega
  have ev : (val (fsub x (rintf x))).natAbs =
      value F.n ((fsub x (rintf x)).toNat % 2^31) := by
    rw [val_signed]
    split <;> omega
  rw [ev] at big small
  refine is_one.mpr ?_
  show _ ≤ (fsub x (rintf x) &&& 0x7fffffff#32).toNat ∧
    (fsub x (rintf x) &&& 0x7fffffff#32).toNat ≤ _
  rw [abs_toNat]
  constructor
  · refine Nat.le_of_not_lt fun l => ?_
    have := increasing F.nt l
    rw [first_code] at this
    omega
  · refine Nat.le_of_not_lt fun l => ?_
    have := increasing F.nt l
    rw [Reflect.half_code] at this
    omega

end

def isNumber : Abs → Bool
  | .any => false
  | .num _ _ => true

theorem isNumber_sound {A : Abs} {a : W} (h : A.Has a) (k : isNumber A = true) :
    isNaN32 a = false := by
  cases A with
  | any => cases k
  | num _ _ => exact h.1

abbrev piDf : DF := ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩

/-- `pi c/s` is a number for the pairs `s` and `c` in these intervals. -/
def cot (S C : Range32.Pair) : Bool :=
  isNumber (mulPair (only piDf) (divPair C S)).hi

theorem cot_sound {S C : Range32.Pair} {s c : DF} (hs : S.Has s) (hc : C.Has c)
    (k : cot S C = true) : isNaN32 (asif_df_mul piDf (asif_df_div c s)).hi = false :=
  isNumber_sound (mulPair_has (only_has piDf) (divPair_has hc hs)).1 k

def quarter (a b : Nat) : Bool := (angle (one a b)).use fun H L => turns H fun jf =>
  cot (range ⟨H, L⟩ (fneg jf) (sine jf) (cosine jf)).1
    (range ⟨H, L⟩ (fneg jf) (sine jf) (cosine jf)).2

def half (a b : Nat) : Bool := (angle (subRange (point 0x3f000000#32) (one a b))).use fun H L =>
  turns H fun jf => cot (range ⟨H, L⟩ (fneg jf) (sine jf) (cosine jf)).2
    (range ⟨H, L⟩ (fneg jf) (sine jf) (cosine jf)).1

variable {r : W} {a b : Nat}

theorem quarter_sound (h : quarter a b = true) (h0 : a ≤ r.toNat) (h1 : r.toNat ≤ b) :
    isNaN32 (asif_df_mul piDf (asif_df_div (asif_mc_sincos_reduced (asif_df_mul_f piDf r)).2
      (asif_mc_sincos_reduced (asif_df_mul_f piDf r)).1)).hi = false := by
  have t := mulWord_has (only_has piDf) (one_has h0 h1)
  unfold quarter angle at h
  rw [Pair.use_eq] at h
  have h := turns_sound t.1 h
  rw [source]
  have s := range_has t (fneg (rintf (fmul (asif_df_mul_f piDf r).hi 0x41a2f983#32)))
    (sine (rintf (fmul (asif_df_mul_f piDf r).hi 0x41a2f983#32)))
    (cosine (rintf (fmul (asif_df_mul_f piDf r).hi 0x41a2f983#32)))
  exact cot_sound s.1 s.2 h

theorem half_sound (h : half a b = true) (h0 : a ≤ r.toNat) (h1 : r.toNat ≤ b) :
    isNaN32 (asif_df_mul piDf (asif_df_div
      (asif_mc_sincos_reduced (asif_df_mul_f piDf (fsub 0x3f000000#32 r))).1
      (asif_mc_sincos_reduced (asif_df_mul_f piDf (fsub 0x3f000000#32 r))).2)).hi = false := by
  have t := mulWord_has (only_has piDf)
    (subRange_has (point_has 0x3f000000#32) (one_has h0 h1))
  unfold half angle at h
  rw [Pair.use_eq] at h
  have h := turns_sound t.1 h
  rw [source]
  have s := range_has t
    (fneg (rintf (fmul (asif_df_mul_f piDf (fsub 0x3f000000#32 r)).hi 0x41a2f983#32)))
    (sine (rintf (fmul (asif_df_mul_f piDf (fsub 0x3f000000#32 r)).hi 0x41a2f983#32)))
    (cosine (rintf (fmul (asif_df_mul_f piDf (fsub 0x3f000000#32 r)).hi 0x41a2f983#32)))
  exact cot_sound s.2 s.1 h

/-- Below `1/128`: intervals of four powers of two, from `2^-26` on. -/
def powers : List Nat := [0x347fffff, 0x367fffff, 0x387fffff, 0x3a7fffff, 0x3bffffff]

/-- Up to `1/4`: one interval for each power of two. -/
def octaves : List Nat := [0x3c7fffff, 0x3cffffff, 0x3d7fffff, 0x3dffffff, 0x3e800000]

theorem powers_number : sweep quarter 0x32800000 powers = true := by decide +kernel
theorem octaves_number : sweep quarter 0x3c000000 octaves = true := by decide +kernel
theorem wide_number : sweep half 0x3e800001 wide = true := by decide +kernel

theorem quarter_number (h : Span.Is r [(0x32800000, 0x3e800000)]) :
    isNaN32 (asif_df_mul piDf (asif_df_div (asif_mc_sincos_reduced (asif_df_mul_f piDf r)).2
      (asif_mc_sincos_reduced (asif_df_mul_f piDf r)).1)).hi = false := by
  have g := is_one.mp h
  rcases Nat.lt_or_ge r.toNat 0x3c000000 with s | s
  · exact sweep_sound (fun _ _ => quarter_sound) powers 0x32800000 powers_number g.1
      (Nat.lt_of_lt_of_le s (by decide +kernel))
  · exact sweep_sound (fun _ _ => quarter_sound) octaves 0x3c000000 octaves_number s
      (Nat.lt_of_le_of_lt g.2 (by decide +kernel))

theorem half_number (h : Span.Is r [(0x3e800001, 0x3f000000)]) :
    isNaN32 (asif_df_mul piDf (asif_df_div
      (asif_mc_sincos_reduced (asif_df_mul_f piDf (fsub 0x3f000000#32 r))).1
      (asif_mc_sincos_reduced (asif_df_mul_f piDf (fsub 0x3f000000#32 r))).2)).hi = false := by
  have g := is_one.mp h
  rcases Nat.lt_or_ge r.toNat 0x3f000000 with s | s
  · exact sweep_sound (fun _ _ => half_sound) wide 0x3e800001 wide_number g.1
      (Nat.lt_of_lt_of_le s (by decide +kernel))
  · rw [show r = 0x3f000000#32 from BitVec.eq_of_toNat_eq (Nat.le_antisymm g.2 s)]
    decide +kernel

theorem numbers {w : W} (h : isNaN32 w = false) :
    Span.Is w [(0, 0x7f800000), (0x80000000, 0xff800000)] := by
  have l := w.isLt
  have h : ¬ 0x7f800000 < w.toNat % 2^31 := of_decide_eq_false h
  unfold Span.Is
  rw [Span.mem, Span.mem, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff,
    Span.within_iff]
  omega

/-- For `digammaf`, with the conditions on `x` as a `cond`, so that `word_cases` can use it on each
path. -/
theorem picot (x : W) : Span.Is (cond (BitVec.ule 0xb2800000#32 x &&
      BitVec.ult x 0xcb000000#32 && !feq (fsub x (rintf x)) 0#32)
    (cond (fle (fabsf (fsub x (rintf x))) 0x3e800000#32)
      (asif_df_mul ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (asif_df_div
        (asif_mc_sincos_reduced
          (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (fabsf (fsub x (rintf x))))).2
        (asif_mc_sincos_reduced
          (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (fabsf (fsub x (rintf x))))).1)).hi
      (asif_df_mul ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (asif_df_div
        (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩
          (fsub 0x3f000000#32 (fabsf (fsub x (rintf x)))))).1
        (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩
          (fsub 0x3f000000#32 (fabsf (fsub x (rintf x)))))).2)).hi) 0#32)
      [(0, 0x7f800000), (0x80000000, 0xff800000)] := by
  cases c : BitVec.ule 0xb2800000#32 x && BitVec.ult x 0xcb000000#32 &&
      !feq (fsub x (rintf x)) 0#32 with
  | false => rw [Bool.cond_false]; unfold Span.Is; decide +kernel
  | true =>
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at c
    obtain ⟨⟨c0, c1⟩, c2⟩ := c
    have c0 : 0xb2800000 ≤ x.toNat := of_decide_eq_true c0
    have c1 : x.toNat < 0xcb000000 := of_decide_eq_true c1
    have d := distance (is_one.mpr ⟨c0, by omega⟩) c2
    rw [Bool.cond_true]
    generalize fabsf (fsub x (rintf x)) = r at d ⊢
    cases e : fle r 0x3e800000#32 with
    | true => exact numbers (quarter_number (d.yes (c := .test .fle 0x3e800000 []) rfl
        (by decide +kernel) e))
    | false => exact numbers (half_number (d.no (c := .test .fle 0x3e800000 []) rfl
        (by decide +kernel) e))

end AsIf.Machine.Math32.DigammaCall
