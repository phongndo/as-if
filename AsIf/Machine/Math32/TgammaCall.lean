import AsIf.Machine.Math32.Bessel
import AsIf.Machine.Math32.GammaCall
import AsIf.Machine.Math32.HardCases
import AsIf.Machine.Math32.LgammaCall
import AsIf.Machine.Math32.PairRange

/-!
# `as_if_tgammaf_cr` for a small argument

For `2^-53 <= |x| < 2^-26` the function rounds `1/x` and corrects the last place with the sign of
what is left. Here the sum that is left is a name, `rest x`, so that a proof about the program does
not unfold it on each path.
-/

namespace AsIf.Machine.Math32.TgammaCall

open AsIf.MathCore Grid Format Range32 AsIf.Machine.Sym

/-! ## A small argument -/

/-- `1/(2^64 x)`, rounded. -/
def quot (x : W) : W := fdiv 0x3f800000#32 (fmul x 0x5f800000#32)

/-- `2^64 x (Γ(x) - quot x)`, without the terms from `x^3` on. -/
def rest (x : W) : DF :=
  let xs : W := fmul x 0x5f800000#32
  let r : W := fmaf (fneg (quot x)) xs 0x3f800000#32
  let egx : DF := asif_df_mul_f ⟨0x3f13c468#32, 0x32127677#32⟩ x
  asif_df_add (asif_df_add (asif_df_2sum r (fneg egx.hi)) ⟨fneg egx.lo, 0#32⟩)
    (asif_df_2prod (fmul 0x3f7d32c6#32 x) x)

/-- The sum as `word_cases` writes it. -/
theorem rest_is (x : W) :
    asif_df_add
      (asif_df_add
        {
          hi :=
            fsub (fnmaf (fdiv 0x3f800000#32 (fmul x 0x5f800000#32)) (fmul x 0x5f800000#32)
              0x3f800000#32)
              (asif_df_mul_f { hi := 0x3f13c468#32, lo := 0x32127677#32 } x).hi,
          lo :=
            fadd
              (fsub (fneg (asif_df_mul_f { hi := 0x3f13c468#32, lo := 0x32127677#32 } x).hi)
                (fsub
                  (fsub (fnmaf (fdiv 0x3f800000#32 (fmul x 0x5f800000#32)) (fmul x 0x5f800000#32)
                    0x3f800000#32)
                    (asif_df_mul_f { hi := 0x3f13c468#32, lo := 0x32127677#32 } x).hi)
                  (fnmaf (fdiv 0x3f800000#32 (fmul x 0x5f800000#32)) (fmul x 0x5f800000#32)
                    0x3f800000#32)))
              (fsub (fnmaf (fdiv 0x3f800000#32 (fmul x 0x5f800000#32)) (fmul x 0x5f800000#32)
                0x3f800000#32)
                (fsub
                  (fsub (fnmaf (fdiv 0x3f800000#32 (fmul x 0x5f800000#32)) (fmul x 0x5f800000#32)
                    0x3f800000#32)
                    (asif_df_mul_f { hi := 0x3f13c468#32, lo := 0x32127677#32 } x).hi)
                  (fsub
                    (fsub (fnmaf (fdiv 0x3f800000#32 (fmul x 0x5f800000#32)) (fmul x 0x5f800000#32)
                      0x3f800000#32)
                      (asif_df_mul_f { hi := 0x3f13c468#32, lo := 0x32127677#32 } x).hi)
                    (fnmaf (fdiv 0x3f800000#32 (fmul x 0x5f800000#32)) (fmul x 0x5f800000#32)
                      0x3f800000#32)))) }
        { hi := fneg (asif_df_mul_f { hi := 0x3f13c468#32, lo := 0x32127677#32 } x).lo, lo := 0#32
          })
      { hi := fmul (fmul x 0x3f7d32c6#32) x,
        lo := fmaf (fmul x 0x3f7d32c6#32) x (fneg (fmul (fmul x 0x3f7d32c6#32) x)) } = rest x := by
  word_cases [quot, rest, asif_df_2sum, asif_df_2prod]

/-- Half of the last place of `quot x`. -/
def step (x : W) : W := (quot x &&& 0x7f800000#32) - 0xc000000#32

/-- What is left, less half of the last place, is positive. -/
def above_half (x : W) : Bool :=
  let d : DF := asif_df_add_f (rest x)
    (fneg (fmul (step x) (fmul x 0x5f800000#32 &&& 0x7fffffff#32)))
  flt 0#32 d.hi || (feq d.hi 0#32 && flt 0#32 d.lo)

/-- What is left, and half of the last place below, is negative. -/
def below_half (x : W) : Bool :=
  let half : W := cond ((quot x &&& 0x7fffff#32) == 0#32) (fmul (step x) 0x3f000000#32) (step x)
  let d : DF := asif_df_add_f (rest x) (fmul half (fmul x 0x5f800000#32 &&& 0x7fffffff#32))
  flt d.hi 0#32 || (feq d.hi 0#32 && flt d.lo 0#32)

/-- The result for a small argument. -/
def small (x : W) : W :=
  let mag : W := (quot x &&& 0x7fffffff#32) + 0x20000000#32
  (quot x &&& 0x80000000#32) |||
    cond (above_half x) (mag + 1#32) (cond (below_half x) (mag - 1#32) mag)

set_option maxRecDepth 50000 in
theorem main_small {x : W}
    (h : Span.Is x [(0x25000000, 0x327fffff), (0xa5000000, 0xb27fffff)]) :
    Tgammaf.main x = small x := by
  word_cases [Tgammaf.main, small, above_half, below_half, step, quot, rest, GammaCall.in_place]

/-! ## A tiny argument

For `|x| < 2^-53` the function is `1/x` rounded. The program divides by the fraction of `x`, with
its sign, and adds to the exponent field.
-/

theorem fin {a : W} (h : a.toNat % 2^31 < 0x7f800000) : EFT.Lane.finite a := by
  unfold EFT.Lane.finite; rwa [EFT.Lane.F_sign, EFT.Lane.F_inf]

theorem nonzero {a : W} (h : a.toNat % 2^31 ≠ 0) : EFT.Lane.val a ≠ 0 :=
  mt (Range32.val_zero_iff a).mp (by rwa [EFT.Lane.F_sign])

theorem quotient_number {a b : W} (ha : EFT.Lane.finite a) (hb : EFT.Lane.finite b)
    (nb : EFT.Lane.val b ≠ 0) : isNaN32 (fdiv a b) = false := by
  obtain ⟨e, pos⟩ := Range32.div_code ha hb nb
  have m := (round_correct EFT.Lane.F pos
    (value EFT.Lane.F.n (a.toNat % EFT.Lane.F.sign) * 2^EFT.Lane.F.q)).1
  have i : EFT.Lane.F.inf = 0x7f800000 := EFT.Lane.F_inf
  have k := (packed (f := EFT.Lane.F) (decide (EFT.Lane.F.sign ≤ a.toNat) ^^
    decide (EFT.Lane.F.sign ≤ b.toNat)) (Nat.lt_of_le_of_lt m EFT.Lane.F.room)).1
  rw [← e] at k
  refine decide_eq_false fun h => ?_
  have h : 0x7f800000 < (Real32.div a b).toNat % EFT.Lane.F.sign := h
  rw [k] at h
  omega

theorem fraction (u : W) : (u &&& 0x7fffff#32).toNat = u.toNat % 2^23 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 23

theorem above (u : W) : isNaN32 (fdiv 0x3f800000#32 ((u &&& 0x7fffff#32) + 0x3f800000#32)) =
    false := by
  have e : ((u &&& 0x7fffff#32) + 0x3f800000#32).toNat = u.toNat % 2^23 + 0x3f800000 := by
    rw [BitVec.toNat_add, fraction, BitVec.toNat_ofNat]; omega
  exact quotient_number (fin (by decide)) (fin (by rw [e]; omega)) (nonzero (by rw [e]; omega))

theorem below (u : W) : isNaN32 (fdiv 0x3f800000#32 ((u &&& 0x7fffff#32) - 0x40800000#32)) =
    false := by
  have e : ((u &&& 0x7fffff#32) - 0x40800000#32).toNat = u.toNat % 2^23 + 0xbf800000 := by
    rw [BitVec.toNat_sub, fraction, BitVec.toNat_ofNat]; omega
  exact quotient_number (fin (by decide)) (fin (by rw [e]; omega)) (nonzero (by rw [e]; omega))

theorem sign_zero {x : W} (h : BitVec.ult x 0x80000000#32 = true) : x &&& 0x80000000#32 = 0#32 := by
  have h : x.toNat < 2^31 := of_decide_eq_true h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  have m : ∀ i < 32, (0x80000000#32).getLsbD i = decide (i = 31) := by decide
  rw [m i hi]
  by_cases e : i = 31
  · rw [e, BitVec.getLsbD, Nat.testBit_lt_two_pow h, Bool.false_and]
  · rw [decide_eq_false e, Bool.and_false]

theorem sign_one {x : W} (h : BitVec.ult x 0x80000000#32 = false) :
    x &&& 0x80000000#32 = 0x80000000#32 := by
  have h : ¬ x.toNat < 2^31 := of_decide_eq_false h
  have l := x.isLt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have m : ∀ i < 32, (0x80000000#32).getLsbD i = decide (i = 31) := by decide
  rw [m i hi]
  by_cases e : i = 31
  · rw [e, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
      show x.toNat / 2^31 = 1 by omega]
    rfl
  · rw [decide_eq_false e, Bool.and_false]

theorem signed (x : W) : x &&& 0x807fffff#32 = (x &&& 0x7fffff#32) + (x &&& 0x80000000#32) := by
  have e (a b : W) : (x &&& a) &&& (x &&& b) = (x &&& x) &&& (a &&& b) := by ac_rfl
  have none : (x &&& 0x7fffff#32) &&& (x &&& 0x80000000#32) = 0#32 := by
    rw [e]; exact BitVec.and_zero
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ none, ← BitVec.and_or_distrib_left]
  rfl

theorem signed_zero {x : W} (h : BitVec.ult x 0x80000000#32 = true) :
    x &&& 0x807fffff#32 = x &&& 0x7fffff#32 := by
  rw [signed, sign_zero h, BitVec.add_zero]

theorem signed_one {x : W} (h : BitVec.ult x 0x80000000#32 = false) :
    x &&& 0x807fffff#32 = (x &&& 0x7fffff#32) - 0x80000000#32 := by
  rw [signed, sign_one h]; exact (BitVec.sub_eq_add_neg _ 0x80000000#32).symm

/-- A fraction with the sign and the exponent of `-1`. -/
theorem fraction_one (u : W) : (u &&& 0x7fffff#32) - 0x80000000#32 ||| 0x3f800000#32 =
    (u &&& 0x7fffff#32) - 0x40800000#32 := by
  have none : (u &&& 0x7fffff#32) &&& 0x80000000#32 = 0#32 := by
    rw [BitVec.and_assoc]; exact BitVec.and_zero
  have rest : (u &&& 0x7fffff#32) &&& 0xbf800000#32 = 0#32 := by
    rw [BitVec.and_assoc]; exact BitVec.and_zero
  rw [show (u &&& 0x7fffff#32) - 0x80000000#32 = (u &&& 0x7fffff#32) + 0x80000000#32 from
      BitVec.sub_eq_add_neg _ 0x80000000#32,
    show (u &&& 0x7fffff#32) - 0x40800000#32 = (u &&& 0x7fffff#32) + 0xbf800000#32 from
      BitVec.sub_eq_add_neg _ 0x40800000#32,
    BitVec.add_eq_or_of_and_eq_zero _ _ none, BitVec.add_eq_or_of_and_eq_zero _ _ rest,
    BitVec.or_assoc]
  rfl

theorem xor_field {x : W} (h : BitVec.ult (x &&& 0x7fffffff#32) 0x40000000#32 = true) :
    (x >>> 23 &&& 255#32) ^^^ 127#32 = 127#32 - (x >>> 23 &&& 255#32) := by
  have h : (x &&& 0x7fffffff#32).toNat < 2^30 := of_decide_eq_true h
  rw [Range32.abs_toNat] at h
  have small : (x >>> 23 &&& 255#32).toNat < 128 := by rw [GammaCall.field]; omega
  have g := Bessel.xor_all ⟨_, small⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using g

/-- `quot x` is a number, so that its bits are the same on the two CPUs. -/
theorem small_number {x : W}
    (h : Span.Is x [(0x25000000, 0x327fffff), (0xa5000000, 0xb27fffff)]) :
    isNaN32 (quot x) = false := by
  cases s : BitVec.ult x 0x80000000#32 with
  | true =>
    have g := h.yes (T := [(0x25000000, 0x327fffff)]) (c := .test .ult 0x80000000 []) rfl
      (by decide +kernel) s
    have m := is_one.mp (within_set (T := [(0x45000000, 0x527fffff)])
      (mulRange_has (hull_has g) (point_has 0x5f800000#32)).span (by decide +kernel))
    exact quotient_number (fin (by decide)) (fin (by omega)) (nonzero (by omega))
  | false =>
    have g := h.no (T := [(0xa5000000, 0xb27fffff)]) (c := .test .ult 0x80000000 []) rfl
      (by decide +kernel) s
    have m := is_one.mp (within_set (T := [(0xc5000000, 0xd27fffff)])
      (mulRange_has (hull_has g) (point_has 0x5f800000#32)).span (by decide +kernel))
    exact quotient_number (fin (by decide)) (fin (by omega)) (nonzero (by omega))

/-- `2^64 x` is a number. -/
theorem scaled_number {x : W}
    (h : Span.Is x [(0x25000000, 0x327fffff), (0xa5000000, 0xb27fffff)]) :
    isNaN32 (fmul x 0x5f800000#32) = false := by
  cases s : BitVec.ult x 0x80000000#32 with
  | true =>
    have g := h.yes (T := [(0x25000000, 0x327fffff)]) (c := .test .ult 0x80000000 []) rfl
      (by decide +kernel) s
    exact (within_set (T := [(0x45000000, 0x527fffff)])
      (mulRange_has (hull_has g) (point_has 0x5f800000#32)).span (by decide +kernel)).number
      (by decide +kernel)
  | false =>
    have g := h.no (T := [(0xa5000000, 0xb27fffff)]) (c := .test .ult 0x80000000 []) rfl
      (by decide +kernel) s
    exact (within_set (T := [(0xc5000000, 0xd27fffff)])
      (mulRange_has (hull_has g) (point_has 0x5f800000#32)).span (by decide +kernel)).number
      (by decide +kernel)

/-- A float in a register whose value is known at the cut. The upper half is not known. -/
theorem same_low {u w : W64} {e : W} (h : lo w = e) : Tag.s.Same u w ↔ Tag.s.Same u (up e) := by
  subst h
  show (lo u = lo w ∨ isNaN32 (lo u) = true ∧ isNaN32 (lo w) = true) ↔
    (lo u = lo (up (lo w)) ∨ isNaN32 (lo u) = true ∧ isNaN32 (lo (up (lo w))) = true)
  rw [lo_up]

theorem set_sign (a : W) : a ||| 0x80000000#32 = fneg (a &&& 0x7fffffff#32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show _ = ((a &&& 0x7fffffff#32) ^^^ 0x80000000#32).getLsbD i
  rw [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  have m : ∀ i < 32, (0x7fffffff#32).getLsbD i = !(0x80000000#32).getLsbD i := by decide
  rw [m i hi]
  cases a.getLsbD i <;> cases (0x80000000#32).getLsbD i <;> rfl

theorem add_negative (v : DF) (a b : W) :
    asif_df_add_f v (fnmul a b) = asif_df_add_f v (fneg (fmul a b)) := by
  rcases Exps.neg_forms a b with h | ⟨n, n'⟩
  · rw [h]
  · unfold asif_df_add_f asif_df_2sum
    dsimp only
    rw [Exps.sum_nan n, Exps.sum_nan n', Exps.less_nan n, Exps.less_nan n']

/-- x86 sets the sign of one factor for a negative product. -/
theorem negative_left (v : DF) (a b : W) : asif_df_add_f v (fmul (a ||| 0x80000000#32) b) =
    asif_df_add_f v (fneg (fmul (a &&& 0x7fffffff#32) b)) := by
  rw [set_sign, ← add_negative]
  rfl
theorem negative_right (v : DF) (a b : W) : asif_df_add_f v (fmul b (a ||| 0x80000000#32)) =
    asif_df_add_f v (fneg (fmul (a &&& 0x7fffffff#32) b)) := by
  rw [fmul_comm]
  exact negative_left v a b

/-- The number of leading zeros fits in a byte. The program changes only this byte. -/
theorem clz_high (x : W) : clz x &&& 0xffffff00#32 = 0#32 := by
  unfold clz
  have h : 31 - x.toNat.log2 < 32 := by omega
  generalize 31 - x.toNat.log2 = n at h ⊢
  have m : ∀ n < 32, BitVec.ofNat 32 n &&& 0xffffff00#32 = 0#32 := by decide +kernel
  exact m n h

open EFT EFT.Lane Alg in
/-- The compilers test for an integer with the order. The rounding `floorf x` is not above `x`. -/
theorem floor_below {x : W} (h : BitVec.ult (x &&& 0x7fffffff#32) 0x4b000000#32 = true) :
    flt (floorf x) x = !feq (floorf x) x := by
  obtain ⟨fx, -, b⟩ := LgammaCall.whole_values h
  rw [flt_eq b.1 fx, feq_eq b.1 fx, b.2, ← decide_not]
  refine decide_eq_decide.mpr ?_
  omega

open EFT EFT.Lane Alg in
theorem floor_not_above {x : W} (h : BitVec.ult (x &&& 0x7fffffff#32) 0x4b000000#32 = true) :
    flt x (floorf x) = false := by
  obtain ⟨fx, -, b⟩ := LgammaCall.whole_values h
  rw [flt_eq fx b.1, b.2]
  refine decide_eq_false ?_
  omega

end AsIf.Machine.Math32.TgammaCall
