import AsIfReal.Hypot1
import AsIf.MathCore.Sqrt1pm1Listed
import AsIf.MathCore.Sqrt1pm1PosClear
import AsIf.MathCore.Sqrt1pm1NegClear

/-!
`sqrt(1+x)-1` on real numbers.
-/

namespace AsIfReal.Sqrt1pm1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Sqrt1pm1
open AsIfReal.Softsign AsIfReal.Hypot1

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W}

/-- The square root of `1+x`. -/
theorem root_real (fx : finite x) (lo : -1 + 1/2^24 ≤ real x) (hi : real x ≤ 2^126 - 2^102) :
    Ok (rootPair x) ∧ 0 < dv (rootPair x) ∧ 0 < √(1+real x) ∧
      |dv (rootPair x) - √(1+real x)| ≤ (7/2^48 + 1/2^70) * √(1+real x) := by
  obtain ⟨one, r1⟩ := real_one
  have ax : |real x| ≤ 2^126 - 2^102 := abs_le.mpr ⟨by norm_num at *; linarith, hi⟩
  obtain ⟨o, e⟩ := two_real one fx (by rw [r1, abs_one]; norm_num at *; linarith)
  rw [r1] at e
  unfold rootPair
  generalize asif_df_2sum 0x3f800000#32 x = z at *
  have zs := abs_le.mp o.small
  have dz : dv z = real z.hi + real z.lo := rfl
  have zp : 0 ≤ real z.hi := by
    by_contra n
    rw [abs_of_neg (not_le.mp n)] at zs
    norm_num at *; linarith
  rw [abs_of_nonneg zp] at zs
  obtain ⟨ov, V0, Z0, sq⟩ := df_sqrt_real o (by norm_num at *; linarith) (by norm_num at *; linarith)
  rw [e] at Z0 sq
  have T0 : 0 < √(1+real x) := Real.sqrt_pos.mpr Z0
  refine ⟨ov, V0, T0, ?_⟩
  have rel := sqrt_rel V0.le T0 (c := 14/2^48) (by norm_num) (by norm_num)
    (by rw [Real.sq_sqrt Z0.le]; exact sq)
  refine rel.trans (mul_le_mul_of_nonneg_right (by norm_num) T0.le)

/-- The high part of the root. -/
theorem root_hi {V : DF} {T : ℝ} (o : Ok V) (T0 : 0 < T)
    (e : |dv V - T| ≤ (7/2^48 + 1/2^70) * T) :
    (1-1/2^23)*T ≤ real V.hi ∧ real V.hi ≤ (1+1/2^23)*T := by
  have s := abs_le.mp o.small
  have e := abs_le.mp e
  have d : dv V = real V.hi + real V.lo := rfl
  have p : 0 ≤ real V.hi := by
    by_contra n
    rw [abs_of_neg (not_le.mp n)] at s
    norm_num at *; linarith
  rw [abs_of_nonneg p] at s
  constructor <;> norm_num at * <;> linarith

/-- The result for `x ≥ 16`. -/
theorem large_real (fx : finite x) (lo : 16 ≤ real x) (hi : real x ≤ 2^126 - 2^102) :
    Ok (large x) ∧ |dv (large x) - (√(1+real x) - 1)| ≤ 12/2^48 * (√(1+real x) - 1) := by
  obtain ⟨o, V0, T0, e⟩ := root_real fx (by norm_num; linarith) hi
  have big : 412/100 ≤ √(1+real x) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have top : √(1+real x) ≤ 2^63 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    norm_num at *; linarith
  obtain ⟨one, r1⟩ := real_one
  unfold large
  generalize rootPair x = V at *
  generalize √(1+real x) = T at *
  obtain ⟨h1, h2⟩ := root_hi o T0 e
  have m1 : real (fneg 0x3f800000#32) = -1 := by rw [real_neg, r1]
  have H : |real V.hi| = real V.hi := abs_of_nonneg (by norm_num at *; linarith)
  have G : |real V.hi + -1| = real V.hi - 1 := by
    rw [← sub_eq_add_neg]; exact abs_of_nonneg (by norm_num at *; linarith)
  have s := o.small
  rw [H] at s
  obtain ⟨o2, t, _, _, t2, t3⟩ := addf_real o.hi o.lo (by rw [H]; norm_num at *; linarith)
    (show finite (fneg 0x3f800000#32) from finite_neg one) (by rw [m1, H, abs_neg, abs_one]; norm_num at *; linarith)
    (by rw [m1, H, G]; norm_num at *; linarith)
  refine ⟨o2, ?_⟩
  rw [m1] at t2 t3
  rw [G] at t2
  have a := abs_add_le (dv (asif_df_add_f V (fneg 0x3f800000#32)) - (dv V + -1)) (dv V - T)
  rw [show dv (asif_df_add_f V (fneg 0x3f800000#32)) - (dv V + -1) + (dv V - T) =
    dv (asif_df_add_f V (fneg 0x3f800000#32)) - (T - 1) by ring] at a
  norm_num at *; linarith

/-- The result for the other `x` with `|x| ≥ 2^-15`. -/
theorem middle_real (fx : finite x) (lo : -1 + 1/2^24 ≤ real x) (hi : real x ≤ 16)
    (ax : 1/2^30 ≤ |real x|) : Ok (middle x) ∧
      |dv (middle x) - (√(1+real x) - 1)| ≤ 11/2^48 * |√(1+real x) - 1| := by
  obtain ⟨o, V0, T0, e⟩ := root_real fx lo (by norm_num at *; linarith)
  have top : √(1+real x) ≤ 4124/1000 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    norm_num at *; linarith
  have T2 : √(1+real x) * √(1+real x) = 1 + real x :=
    Real.mul_self_sqrt (by norm_num at *; linarith)
  obtain ⟨one, r1⟩ := real_one
  unfold middle
  generalize rootPair x = V at *
  generalize √(1+real x) = T at *
  obtain ⟨h1, h2⟩ := root_hi o T0 e
  have H : |real V.hi| = real V.hi := abs_of_nonneg (by norm_num at *; linarith)
  have G : |real V.hi + 1| = real V.hi + 1 := abs_of_nonneg (by norm_num at *; linarith)
  have s := o.small
  rw [H] at s
  obtain ⟨o2, t, _, _, t2, t3⟩ := addf_real o.hi o.lo (by rw [H]; norm_num at *; linarith)
    one (by rw [r1, H, abs_one]; norm_num at *; linarith)
    (by rw [r1, H, G]; norm_num at *; linarith)
  rw [r1] at t2 t3
  rw [G] at t2
  have a := abs_add_le (dv (asif_df_add_f V 0x3f800000#32) - (dv V + 1)) (dv V - T)
  rw [show dv (asif_df_add_f V 0x3f800000#32) - (dv V + 1) + (dv V - T) =
    dv (asif_df_add_f V 0x3f800000#32) - (T + 1) by ring] at a
  generalize asif_df_add_f V 0x3f800000#32 = D at *
  have De : |dv D - (T+1)| ≤ 745/100/2^48*(T+1) := by norm_num at *; linarith
  have De' := abs_le.mp De
  have ds := abs_le.mp o2.small
  have dD : dv D = real D.hi + real D.lo := rfl
  have Dp : 0 ≤ real D.hi := by
    by_contra n
    rw [abs_of_neg (not_le.mp n)] at ds
    norm_num at *; linarith
  rw [abs_of_nonneg Dp] at ds
  have fz : finite 0#32 := by unfold finite; decide +kernel
  have xh : |real x| ≤ 2^30 := abs_le.mpr ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩
  obtain ⟨o3, q⟩ := df_div_real (z := 0#32) fx fz (by decide +kernel) o2
    (by norm_num at *; linarith) (by norm_num at *; linarith) ax xh
  refine ⟨o3, ?_⟩
  generalize asif_df_div ⟨x, 0#32⟩ D = Q at *
  -- `x = (T-1)*(T+1)`.
  obtain ⟨y, hy⟩ : ∃ y, y = T - 1 := ⟨_, rfl⟩
  have xy : real x = y*(T+1) := by rw [hy]; linarith
  rw [← hy]
  have Tp : 0 < T+1 := by linarith
  have DT : (1 - 1/2^40)*(T+1) ≤ dv D := by norm_num at *; linarith
  have key : |dv D * (dv Q - y)| ≤ (1047/100/2^48)*(T+1) * |y| := by
    have b := abs_add_le (dv D * dv Q - real x) ((T+1 - dv D)*y)
    rw [show dv D * dv Q - real x + (T+1-dv D)*y = dv D * (dv Q - y) by rw [xy]; ring,
      abs_mul (T+1-dv D), abs_sub_comm (T+1)] at b
    have c := mul_le_mul_of_nonneg_right De (abs_nonneg y)
    rw [xy, abs_mul, abs_of_pos Tp] at q
    rw [xy] at b
    have w : 0 ≤ |y| * (T+1) := by positivity
    norm_num [-abs_mul, -abs_nonneg] at b c q w ⊢; linarith
  rw [abs_mul, abs_of_pos (by norm_num at *; linarith : 0 < dv D)] at key
  have low := mul_le_mul_of_nonneg_right DT (abs_nonneg (dv Q - y))
  have : (T+1) * ((1 - 1/2^40)*|dv Q - y|) ≤ (T+1) * (1047/100/2^48*|y|) := by linarith
  have := le_of_mul_le_mul_left this Tp
  have := abs_nonneg y
  norm_num [-abs_nonneg] at *; linarith

/-- Half of a word that is not close to the subnormal range. -/
theorem half_word (h : 2^24 ≤ x.toNat % 2^31) (fx : finite x) :
    finite (fmul 0x3f000000#32 x) ∧ real (fmul 0x3f000000#32 x) = real x/2 := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have half : finite 0x3f000000#32 := by unfold finite; decide +kernel
  have v := (val_code x).1
  have e : value F.n (x.toNat % 2^31) = 2*value F.n (x.toNat % 2^31 - 2^23) := by
    rw [value_fields (by omega), value_fields (c := x.toNat % 2^31 - 2^23) (by omega)]
    rw [show (x.toNat % 2^31 - 2^23) % 2^23 = x.toNat % 2^31 % 2^23 by omega,
      show x.toNat % 2^31 / 2^23 - 1 = ((x.toNat % 2^31 - 2^23)/2^23 - 1) + 1 by omega, Nat.pow_succ]
    ring
  rw [e] at v
  obtain ⟨y, hy, m⟩ : ∃ y : ℤ, val x = 2*y ∧ y.natAbs = value F.n (x.toNat % 2^31 - 2^23) :=
    ⟨val x/2, by omega, by omega⟩
  obtain ⟨f, r⟩ := mul_exact (y := y) half fx (by
    rw [hy, show val 0x3f000000#32 = 2^148 by decide +kernel]; ring)
    ⟨_, by rw [F_inf]; omega, m.symm⟩
  refine ⟨f, ?_⟩
  unfold real
  rw [show val (fmul 0x3f000000#32 x) = y from r, hy]
  push_cast; ring

/-- Making a word odd moves it by at most one unit. -/
theorem odd_step {t e : W} (ft : finite t) :
    ∃ w, oddF x t e = fadd x w ∧ finite w ∧ |real w - real t| ≤ 1/2^23 * |real t| + 1/2^149 := by
  have p : (0:ℝ) < 2^149 := by positivity
  have triv : |real t - real t| ≤ 1/2^23 * |real t| + 1/2^149 := by rw [_root_.sub_self, abs_zero]; positivity
  have fin : t.toNat % 2^31 < 0x7f800000 := by unfold finite at ft; rwa [F_sign, F_inf] at ft
  -- A neighbour of an even word that is not zero.
  have near {w : W} {k : ℕ} (sign : w.toNat / 2^31 = t.toNat / 2^31)
      (h : (w.toNat % 2^31 = k+1 ∧ t.toNat % 2^31 = k) ∨ (w.toNat % 2^31 = k ∧ t.toNat % 2^31 = k+1))
      : |real w - real t| ≤ 1/2^23 * |real t| + 1/2^149 := by
    have cw := val_code w
    have ct := val_code t
    have lw := w.isLt
    have lt := t.isLt
    have st : value F.n (k+1) = value F.n k + spacing F.n k := step (n := F.n) (by decide) k
    have d : (val w - val t).natAbs = spacing F.n k := by
      by_cases s : 2^31 ≤ t.toNat
      · have := cw.2.2 (by omega); have := ct.2.2 s
        rcases h with h | h <;> rw [h.1] at cw <;> rw [h.2] at ct <;> omega
      · have := cw.2.1 (by omega); have := ct.2.1 (by omega)
        rcases h with h | h <;> rw [h.1] at cw <;> rw [h.2] at ct <;> omega
    have low : value F.n k ≤ (val t).natAbs := by
      rcases h with h | h <;> rw [h.2] at ct <;> omega
    have u : (val w - val t).natAbs * 2^23 ≤ (val t).natAbs + 2^23 := by
      rw [d]
      rcases Real32.spacing_le k with one | le
      · rw [one]; omega
      · omega
    have u : ((val w - val t).natAbs * 2^23 : ℝ) ≤ (val t).natAbs + 2^23 := by exact_mod_cast u
    rw [← abs_int, ← abs_int] at u
    unfold real
    rw [← sub_div, abs_div, abs_div, abs_of_pos p, div_le_iff₀ p, ← Int.cast_sub]
    field_simp
    linarith
  unfold oddF
  cases (!(feq e 0#32)) with
  | false => exact ⟨t, rfl, ft, triv⟩
  | true =>
  cases g : (((t &&& 1#32) == 0#32) && ((t &&& 0x7fffffff#32) != 0#32)) with
  | false => exact ⟨t, rfl, ft, triv⟩
  | true =>
  rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at g
  have even : t.toNat % 2 = 0 := by
    have := congrArg BitVec.toNat g.1
    rw [and_low _ (k := 1) rfl] at this
    simpa using this
  have ne : t.toNat % 2^31 ≠ 0 := by
    intro z
    apply g.2
    apply BitVec.eq_of_toNat_eq
    rw [mag_eq, z]; rfl
  have lt := t.isLt
  have inf : t.toNat % 2^31 + 1 < 0x7f800000 := by omega
  cases ((flt 0#32 t) == (flt 0#32 e)) with
  | true =>
    have c : (t + 1#32).toNat = t.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]; omega
    exact ⟨t + 1#32, rfl, by unfold finite; rw [F_sign, F_inf, c]; omega,
      near (k := t.toNat % 2^31) (by rw [c]; omega) (.inl ⟨by rw [c]; omega, rfl⟩)⟩
  | false =>
    have c : (t - 1#32).toNat = t.toNat - 1 := by
      rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl]; omega
    exact ⟨t - 1#32, rfl, by unfold finite; rw [F_sign, F_inf, c]; omega,
      near (k := t.toNat % 2^31 - 1) (by rw [c]; omega) (.inr ⟨by rw [c]; omega, by omega⟩)⟩

/-- The first terms of the series, and the size of the rest. -/
theorem series {X : ℝ} (h : |X| ≤ 1/2^15) :
    |1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)) - √(1+X)| ≤ 1/2^60 * |X| := by
  have b := abs_le.mp h
  have T2 : (√(1+X))^2 = 1+X := Real.sq_sqrt (by norm_num at *; linarith)
  have T1 : 1/2 ≤ √(1+X) := Real.le_sqrt_of_sq_le (by norm_num at *; linarith)
  have X2 : X^2 ≤ 1/2^30 := by
    rw [← sq_abs]
    calc |X|^2 ≤ (1/2^15)^2 := by gcongr
      _ = _ := by norm_num
  have x2 := sq_nonneg X
  have c1 : |X/16 - 5*X^2/128| ≤ 1/16 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have c1' := abs_le.mp c1
  have P0 : 0 ≤ 1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)) := by
    have : -(X^2) ≤ X^2*(-1/8 + (X/16 - 5*X^2/128)) := by nlinarith
    norm_num at *; linarith
  refine root_close P0 (by linarith) ?_
  rw [T2, show (1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)))^2 - (1+X) =
    X*(X^2*(X^2*(-7/128 + (7/512*X - 5/1024*X^2 + 25/16384*(X*X^2))))) by ring, abs_mul]
  have X3 : |X*X^2| ≤ 1/2^30 := by
    rw [abs_mul, abs_of_nonneg x2]
    calc |X| *X^2 ≤ 1*(1/2^30) := mul_le_mul (h.trans (by norm_num)) X2 x2 (by norm_num)
      _ = _ := by norm_num
  have X3 := abs_le.mp X3
  have r : |-7/128 + (7/512*X - 5/1024*X^2 + 25/16384*(X*X^2))| ≤ 1/16 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have inner : |X^2*(X^2*(-7/128 + (7/512*X - 5/1024*X^2 + 25/16384*(X*X^2))))| ≤ 1/2^64 := by
    rw [abs_mul, abs_mul, abs_of_nonneg x2]
    calc X^2*(X^2*_) ≤ 1/2^30*(1/2^30*(1/16)) := by gcongr
      _ = _ := by norm_num
  have a0 := abs_nonneg X
  calc |X| * _ ≤ |X| *(1/2^64) := mul_le_mul_of_nonneg_left inner a0
    _ ≤ 1/2^60*|X| *(1/2) := by norm_num; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left T1 (by positivity)

/-- The coefficient of `x^2`. -/
theorem coef_real (fx : finite x) (lo : 1/2^26 ≤ |real x|) (hi : |real x| ≤ 1/2^15) :
    Ok (coef x) ∧ |dv (coef x) - (-1/8 + (real x/16 - 5*(real x)^2/128))| ≤ 1/2^41 ∧
      |dv (coef x)| ≤ 1 ∧ 1/9 ≤ |real (coef x).hi| ∧ |real (coef x).hi| ≤ 1/7 := by
  have fc {w : W} (h : w.toNat % 2^31 < 0x7f800000) : finite w := by
    unfold finite; rwa [F_sign, F_inf]
  have k1 : real (fneg 0x3e000000#32) = -1/8 := by
    rw [real_neg]; unfold real; rw [show val 0x3e000000#32 = 2^146 by decide +kernel]
    push_cast; norm_num
  have k2 : real (fneg 0x3d200000#32) = -5/128 := by
    rw [real_neg]; unfold real; rw [show val 0x3d200000#32 = 5*2^142 by decide +kernel]
    push_cast; norm_num
  have k3 : real 0x3d800000#32 = 1/16 := by
    unfold real; rw [show val 0x3d800000#32 = 2^145 by decide +kernel]; push_cast; norm_num
  have f1 : finite (fneg 0x3e000000#32) := finite_neg (fc (by decide))
  have f2 : finite (fneg 0x3d200000#32) := finite_neg (fc (by decide))
  have f3 : finite 0x3d800000#32 := fc (by decide)
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  obtain ⟨g1, e1⟩ := mul_real f2 fx (by
    rw [k2, abs_mul]; norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨g2, e2⟩ := mul_real f3 fx (by
    rw [k3, abs_mul]; norm_num [-abs_nonneg] at *; linarith)
  unfold coef
  rw [k2, ← hX] at e1
  rw [k3, ← hX] at e2
  rw [← hX] at lo hi ⊢
  generalize fmul (fneg 0x3d200000#32) x = a at *
  generalize fmul 0x3d800000#32 x = b at *
  clear k2 k3 f2 f3 fc
  have A : |-5/128*X| = 5/128*|X| := by rw [abs_mul]; norm_num
  have B : |1/16*X| = 1/16*|X| := by rw [abs_mul]; norm_num
  rw [A] at e1
  rw [B] at e2
  have n1 := abs_near e1
  have n2 := abs_near e2
  rw [A] at n1
  rw [B] at n2
  have a0 := abs_nonneg X
  have aX : |real a * X| ≤ 1/2^19*|X| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [-abs_nonneg] at *; linarith) a0
  have a3 : |(real a - -5/128*X)*X| ≤ 1/2^30*|X| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [-abs_nonneg] at *; linarith) a0
  have t1 := abs_add_le (real a * X) (real b)
  obtain ⟨g3, e3⟩ := fma_real g1 fx g2 (by rw [← hX]; norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  rw [← hX] at e3
  have n3 := abs_near e3
  generalize fmaf a x b = c at *
  clear g1 g2 hX fx
  have ce : |real c - (X/16 - 5*X^2/128)| ≤ 1/2^26*|X| := by
    have a1 := abs_add_le (real c - (real a*X + real b)) ((real a - -5/128*X)*X)
    have a2 := abs_add_le (real c - (real a*X + real b) + (real a - -5/128*X)*X) (real b - 1/16*X)
    rw [show real c - (real a*X + real b) + (real a - -5/128*X)*X + (real b - 1/16*X) =
      real c - (X/16 - 5*X^2/128) by ring] at a2
    clear A B
    generalize |real a*X + real b| = r1 at *
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have cs : |real c| ≤ 1/2^18 := by
    clear A B a3 ce
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  clear e1 e2 e3 n1 n2 n3 aX a3 t1 A B
  obtain ⟨o4, e4⟩ := two_real f1 g3 (by rw [k1]; norm_num [-abs_nonneg] at *; linarith)
  rw [k1] at e4
  generalize asif_df_2sum (fneg 0x3e000000#32) c = C at *
  have cs' := abs_le.mp cs
  have Cs := abs_le.mp o4.small
  have dC : dv C = real C.hi + real C.lo := rfl
  have Cn : real C.hi ≤ 0 := by
    by_contra n
    rw [abs_of_pos (not_le.mp n)] at Cs
    norm_num at *; linarith
  rw [abs_of_nonpos Cn] at Cs ⊢
  refine ⟨o4, ?_, ?_, ?_, ?_⟩
  · rw [e4, show -1/8 + real c - (-1/8 + (X/16 - 5*X^2/128)) = real c - (X/16 - 5*X^2/128) by ring]
    refine ce.trans ?_; norm_num [-abs_nonneg] at *; linarith
  · rw [e4, abs_le]; constructor <;> norm_num at * <;> linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- The terms after `x/2`. -/
theorem tail_real (fx : finite x) (lo : 1/2^26 ≤ |real x|) (hi : |real x| ≤ 1/2^15) :
    Ok (tail x) ∧ |dv (tail x) - (real x)^2*(-1/8 + (real x/16 - 5*(real x)^2/128))| ≤
      1/2^40 * (real x)^2 ∧ |real (tail x).hi| ≤ 1/4 * (real x)^2 := by
  obtain ⟨o4, ce, C1, Ch⟩ := coef_real fx lo hi
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  have X0 := sq_nonneg X
  have X2 : |X*X| = X^2 := by rw [← sq, abs_of_nonneg X0]
  unfold tail
  rw [← hX] at lo hi ce ⊢
  generalize coef x = C at *
  have L2 : 1/2^52 ≤ X^2 := by
    rw [← sq_abs]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) lo 2)
  have H2 : X^2 ≤ 1/2^30 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg X) hi 2).trans (by norm_num)
  -- The square.
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real fx fx (by rw [← hX, X2]; norm_num at *; linarith)
  rw [← hX] at p3 p4 p5
  rw [X2] at p4 p5
  generalize asif_df_2prod x x = P at *
  have p4' := abs_le.mp p4
  have Ph : |real P.hi| = real P.hi := abs_of_nonneg (by norm_num at p4' L2 ⊢; linarith)
  have ph1 : real P.hi ≤ 7/6*X^2 := by norm_num at p4' L2 ⊢; linarith
  have ph2 : 9/10*X^2 ≤ real P.hi := by norm_num at p4' L2 ⊢; linarith
  -- The product.
  have M1 : |real P.hi * real C.hi| ≤ 1/6 * X^2 := by
    rw [abs_mul, Ph]
    calc real P.hi * |real C.hi| ≤ (7/6*X^2) * (1/7) :=
          mul_le_mul ph1 Ch.2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have M2 : 1/10 * X^2 ≤ |real P.hi * real C.hi| := by
    rw [abs_mul, Ph]
    calc 1/10 * X^2 = (9/10*X^2)*(1/9) := by ring
      _ ≤ _ := mul_le_mul ph2 Ch.1 (by norm_num) (by rw [← Ph]; positivity)
  obtain ⟨o5, e5⟩ := df_mul_real p1 p2 o4.hi o4.lo
    (by rw [Ph]; clear M1 M2 ce hi lo; norm_num at p5 ph2 L2 ⊢; linarith)
    (o4.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (M1.trans (by norm_num at H2 ⊢; linarith)) (le_trans (by norm_num at L2 ⊢; linarith) M2)
  refine ⟨o5, ?_⟩
  generalize asif_df_mul P C = Q at *
  have total : |dv Q - X^2*(-1/8 + (X/16 - 5*X^2/128))| ≤ 1/2^40 * X^2 := by
    have a1 := abs_add_le (dv Q - dv P * dv C) ((dv P - X*X)*dv C)
    have a2 := abs_add_le (dv Q - dv P * dv C + (dv P - X*X)*dv C)
      (X^2*(dv C - (-1/8 + (X/16 - 5*X^2/128))))
    rw [show dv Q - dv P * dv C + (dv P - X*X)*dv C + X^2*(dv C - (-1/8 + (X/16 - 5*X^2/128))) =
      dv Q - X^2*(-1/8 + (X/16 - 5*X^2/128)) by ring] at a2
    have a3 : |(dv P - X*X)*dv C| ≤ 1/2^150 := by
      rw [abs_mul]
      calc _ ≤ 1/2^150*1 := mul_le_mul p3 C1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have a4 : |X^2*(dv C - (-1/8 + (X/16 - 5*X^2/128)))| ≤ X^2*(1/2^41) := by
      rw [abs_mul, abs_of_nonneg X0]
      exact mul_le_mul_of_nonneg_left ce X0
    generalize |dv Q - X^2*(-1/8 + (X/16 - 5*X^2/128))| = g0 at *
    generalize |dv Q - dv P * dv C + (dv P - X*X)*dv C| = g1 at *
    generalize |X^2*(dv C - (-1/8 + (X/16 - 5*X^2/128)))| = g2 at *
    generalize |(dv P - X*X)*dv C| = g3 at *
    generalize |real P.hi * real C.hi| = g4 at *
    norm_num at a1 a2 a3 a4 e5 M1 L2 ⊢; linarith
  refine ⟨total, ?_⟩
  have small : |X^2*(-1/8 + (X/16 - 5*X^2/128))| ≤ X^2*(1/7) := by
    rw [abs_mul, abs_of_nonneg X0]
    refine mul_le_mul_of_nonneg_left ?_ X0
    have hi := abs_le.mp hi
    rw [abs_le]; constructor <;> norm_num at hi H2 ⊢ <;> linarith
  have n5 := abs_near total
  have s5 := o5.small
  have t5 := abs_add_le (dv Q) (-real Q.lo)
  rw [abs_neg, show dv Q + -real Q.lo = real Q.hi by unfold dv; ring] at t5
  generalize |X^2*(-1/8 + (X/16 - 5*X^2/128))| = g0 at *
  norm_num [-abs_nonneg] at n5 s5 t5 small ⊢; linarith

/-- The result for `|x| < 2^-15`. -/
theorem small_real (fx : finite x) (c : 2^24 ≤ x.toNat % 2^31) (lo : 1/2^26 ≤ |real x|)
    (hi : |real x| ≤ 1/2^15) : ∃ a b, small x = fadd a b ∧ finite a ∧ finite b ∧
      |real a + real b - (√(1+real x) - 1)| ≤ 5/2^48 * |√(1+real x) - 1| := by
  obtain ⟨oq, qe, qh⟩ := tail_real fx lo hi
  obtain ⟨fh, eh⟩ := half_word c fx
  have ser := series hi
  unfold small
  rw [rto_eq]
  generalize tail x = q at *
  generalize fmul 0x3f000000#32 x = h at *
  generalize √(1+real x) = T at *
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  rw [← hX] at lo hi qe qh eh ser
  have H2 : X^2 ≤ 1/2^15*|X| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have x2 := sq_nonneg X
  have qs := oq.small
  have ah : |real h| = 1/2*|X| := by rw [eh, abs_div]; norm_num; ring
  obtain ⟨o1, e1⟩ := two_real fh oq.hi (by rw [ah]; norm_num [-abs_nonneg] at *; linarith)
  have s1 := o1.small
  have t1 := abs_add_le (dv (asif_df_2sum h q.hi)) (-real (asif_df_2sum h q.hi).lo)
  rw [abs_neg, show dv (asif_df_2sum h q.hi) + -real (asif_df_2sum h q.hi).lo =
    real (asif_df_2sum h q.hi).hi by unfold dv; ring] at t1
  have t2 := abs_add_le (real h) (real q.hi)
  rw [← e1] at t2
  generalize asif_df_2sum h q.hi = S at *
  have Sl : |real S.lo| ≤ 1/2^24*(51/100*|X|) := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨o2, e2⟩ := two_real o1.lo oq.lo (by norm_num [-abs_nonneg] at *; linarith)
  have s2 := o2.small
  have t3 := abs_add_le (dv (asif_df_2sum S.lo q.lo)) (-real (asif_df_2sum S.lo q.lo).lo)
  rw [abs_neg, show dv (asif_df_2sum S.lo q.lo) + -real (asif_df_2sum S.lo q.lo).lo =
    real (asif_df_2sum S.lo q.lo).hi by unfold dv; ring] at t3
  have t4 := abs_add_le (real S.lo) (real q.lo)
  rw [← e2] at t4
  generalize asif_df_2sum S.lo q.lo = t at *
  have th : |real t.hi| ≤ 1/2^24*(52/100*|X|) := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨w, we, fw, wd⟩ := odd_step (x := S.hi) (e := t.lo) o2.hi
  refine ⟨S.hi, w, we, o1.hi, fw, ?_⟩
  have dS : dv S = real S.hi + real S.lo := rfl
  have dt : dv t = real t.hi + real t.lo := rfl
  have dq : dv q = real q.hi + real q.lo := rfl
  have a1 := abs_add_le (real w - real t.hi) (-real t.lo)
  have a2 := abs_add_le (real w - real t.hi + -real t.lo)
    (dv q - X^2*(-1/8 + (X/16 - 5*X^2/128)))
  have a3 := abs_add_le (real w - real t.hi + -real t.lo +
    (dv q - X^2*(-1/8 + (X/16 - 5*X^2/128)))) (1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)) - T)
  rw [show real w - real t.hi + -real t.lo + (dv q - X^2*(-1/8 + (X/16 - 5*X^2/128))) +
    (1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)) - T) = real S.hi + real w - (T - 1) by
      linarith] at a3
  rw [abs_neg] at a1
  -- The size of the result.
  have y : 49/100*|X| ≤ |T - 1| := by
    have b1 := abs_add_le (T-1) (1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)) - T)
    have b2 := abs_add_le (T-1 + (1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)) - T))
      (-(X^2*(-1/8 + (X/16 - 5*X^2/128))))
    rw [show T-1 + (1 + X/2 + X^2*(-1/8 + (X/16 - 5*X^2/128)) - T) +
      -(X^2*(-1/8 + (X/16 - 5*X^2/128))) = X/2 by ring, abs_neg] at b2
    have b3 : |X^2*(-1/8 + (X/16 - 5*X^2/128))| ≤ X^2*(1/7) := by
      rw [abs_mul, abs_of_nonneg x2]
      refine mul_le_mul_of_nonneg_left ?_ x2
      have hi := abs_le.mp hi
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    have b4 : |X/2| = 1/2*|X| := by rw [abs_div]; norm_num; ring
    rw [b4] at b2
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-! The sweeps. -/

/-- A word with a sign. -/
theorem real_code (x : W) : (x.toNat < 2^31 → real x = |real x|) ∧
    (2^31 ≤ x.toNat → real x = -|real x|) := by
  have p : (0:ℝ) < 2^149 := by positivity
  have c := (val_code x).2
  constructor <;> intro h
  · have : (0:ℝ) ≤ val x := by exact_mod_cast c.1 h
    exact (abs_of_nonneg (div_nonneg this p.le)).symm
  · have : (val x : ℝ) ≤ 0 := by exact_mod_cast c.2 h
    unfold real
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg this p.le), neg_neg]

/-- The scaled magnitude in the units of the curves. -/
theorem fields (h : 2^23 ≤ x.toNat % 2^31) :
    |real x| * ((2^(150 - x.toNat % 2^31 / 2^23) : ℕ) : ℝ) =
      ((2^(x.toNat % 2^31 / 2^23 - 150) : ℕ) : ℝ) * ((2^23 + x.toNat % 2^23 : ℕ) : ℝ) := by
  have m := abs_fields h
  generalize x.toNat % 2^31 / 2^23 = b at *
  generalize 2^23 + x.toNat % 2^23 = n at *
  have P : (0:ℝ) < 2^b := by positivity
  have key : (2:ℝ)^(150-b) * 2^b = 2^(b-150) * 2^150 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  push_cast
  apply mul_right_cancel₀ P.ne'
  rw [mul_assoc, key]
  linear_combination (2:ℝ)^(b-150) * m

theorem curved_pos (h : 2^23 ≤ x.toNat % 2^31) (s : x.toNat < 2^31) :
    Curved (curvePos (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23) (√(1+real x) - 1) := by
  have m := fields h
  rw [(real_code x).1 s]
  generalize x.toNat % 2^31 / 2^23 = b at *
  generalize 2^23 + x.toNat % 2^23 = n at *
  have a := abs_nonneg (real x)
  unfold Curved curvePos Curve.S
  simp only [Bool.false_eq_true, ite_false]
  push_cast at m ⊢
  rw [sub_add_cancel, Real.sq_sqrt (by linarith)]
  linarith

theorem curved_neg (h : 2^23 ≤ x.toNat % 2^31) (s : 2^31 ≤ x.toNat)
    (hi : x.toNat % 2^31 < 0x3f800000) (one : |real x| ≤ 1) :
    Curved (curveNeg (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23) (1 - √(1+real x)) := by
  have m := fields h
  rw [(real_code x).2 s]
  have b : x.toNat % 2^31 / 2^23 - 150 = 0 := by omega
  rw [b] at m
  generalize x.toNat % 2^31 / 2^23 = b at *
  generalize 2^23 + x.toNat % 2^23 = n at *
  unfold Curved curveNeg Curve.S
  simp only [Bool.false_eq_true, ite_false, ite_true]
  push_cast at m ⊢
  refine ⟨?_, by linarith [Real.sqrt_nonneg (1 + -|real x|)]⟩
  rw [sub_sub_cancel, Real.sq_sqrt (by linarith)]
  linarith

/-- The arithmetic returns the sum of two words that is close to the result. -/
theorem rest_real (fx : finite x) (c : 0x33000000 ≤ x.toNat % 2^31) (lo : -1 + 1/2^24 ≤ real x)
    (hi : real x ≤ 2^126 - 2^102) : ∃ a b, rest x = fadd a b ∧ finite a ∧ finite b ∧
      |real a + real b - (√(1+real x) - 1)| ≤ 12/2^48 * |√(1+real x) - 1| := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have low := (abs_between (x := x) c fin.le).1
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at low
  have low : 1/2^25 ≤ |real x| := le_trans (le_of_eq (by norm_num)) low
  have y0 := abs_nonneg (√(1+real x) - 1)
  unfold rest
  by_cases s : x.toNat % 2^31 < 0x38000000
  · have up := (abs_between (x := x) (Nat.zero_le _) s.le).2
    rw [show value F.n 0x38000000 = 2^134 by decide +kernel] at up
    have up : |real x| ≤ 1/2^15 := up.trans (le_of_eq (by norm_num))
    rw [mag_ult_t (by simpa using s), cond_t]
    obtain ⟨a, b, e, fa, fb, h⟩ := small_real fx (by omega) (le_trans (by norm_num) low) up
    exact ⟨a, b, e, fa, fb, h.trans (mul_le_mul_of_nonneg_right (by norm_num) y0)⟩
  rw [mag_ult_f (by simp; omega), cond_f]
  have f16 : finite 0x41800000#32 := by unfold finite; decide +kernel
  have test : fle 0x41800000#32 x = true ↔ 16 ≤ real x := by
    rw [fle_iff f16 fx, show val 0x41800000#32 = 2^153 by decide +kernel]
    unfold real
    rw [le_div_iff₀ (by positivity), show (16:ℝ)*2^149 = ((2^153 : ℤ) : ℝ) by push_cast; norm_num,
      Int.cast_le]
  by_cases big : 16 ≤ real x
  · have pos : x.toNat < 2^31 := by
      by_contra n
      have := (real_code x).2 (by omega)
      have := abs_nonneg (real x)
      linarith
    rw [test.mpr big, sign_test, decide_eq_false (by omega), Bool.not_false, Bool.true_and, cond_t]
    obtain ⟨o, h⟩ := large_real fx big hi
    refine ⟨_, _, rfl, o.hi, o.lo, h.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  · rw [Bool.eq_false_iff.mpr (mt test.mp big), Bool.and_false, cond_f]
    obtain ⟨o, h⟩ := middle_real fx lo (not_le.mp big).le (le_trans (by norm_num) low)
    exact ⟨_, _, rfl, o.hi, o.lo, h.trans (mul_le_mul_of_nonneg_right (by norm_num) y0)⟩

/-- The margin of the sweep is larger than the error of the arithmetic. -/
theorem arithmetic (fx : finite x) (c : 0x33000000 ≤ x.toNat % 2^31) (lo : -1 + 1/2^24 ≤ real x)
    (hi : real x ≤ 2^126 - 2^102) (y0 : √(1+real x) - 1 ≠ 0)
    (far : ∀ i, ((125 : ℕ):ℝ)/10/2^48 * |√(1+real x) - 1| ≤ |(|√(1+real x) - 1|) - cut i|) :
    Rounds (√(1+real x) - 1) (rest x) := by
  obtain ⟨a, b, e, fa, fb, h⟩ := rest_real fx c lo hi
  rw [e]
  have y0 := abs_pos.mpr y0
  generalize √(1+real x) - 1 = y at *
  have lt : |real a + real b - y| < ((125 : ℕ):ℝ)/10/2^48 * |y| :=
    lt_of_le_of_lt h (mul_lt_mul_of_pos_right (by norm_num) y0)
  have ne : real a + real b ≠ 0 := by
    intro z
    rw [z, zero_sub, abs_neg] at h
    norm_num at h; linarith
  exact rounds_far (nearest_sum fa fb ne) lt far (by norm_num; linarith)

theorem finite_of (h : x.toNat % 2^31 < 0x7f800000) : finite x := by
  unfold finite; rwa [F_sign, F_inf]

theorem positive_input (lo : 0x33000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Rounds (√(1+real x) - 1) (as_if_sqrt1pm1f_cr x) := by
  have fx := finite_of (x := x) (by omega)
  have ra := (real_code x).1 (by omega)
  have low := (abs_between (x := x) (i := 0x33000000) (by omega) (by omega : _ ≤ 0x7f800000)).1
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at low
  have low : 1/2^25 ≤ real x := by rw [ra]; exact le_trans (le_of_eq (by norm_num)) low
  have y0 : 0 < √(1+real x) - 1 := by
    have : 1 < √(1+real x) := Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
    linarith
  have cur := curved_pos (x := x) (by omega) (by omega)
  by_cases h : x ∈ hardWords ∨
      ∃ u ∈ runsPos, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip
  · obtain ⟨s, p⟩ := point_pos lo hi h
    rw [show (as_if_sqrt1pm1f_cr x).toNat % 2^31 = (as_if_sqrt1pm1f_cr x).toNat by omega] at p
    exact .inl ⟨y0, nearest_point (Nat.pow_pos (by norm_num)) y0 cur p⟩
  push Not at h
  obtain ⟨u, hu, e, m0, m1⟩ := covered_run runsPos_cover (b := x.toNat % 2^31 / 2^23)
    (m := 2^23 + x.toNat % 2^23) (by omega) (by omega) (by omega) (by omega)
  rw [← e] at cur
  have far := curve_far (List.all_eq_true.mp runsPos_ok u hu) (by norm_num) (pos_run hu) m0 m1
    (h.2 u hu e) y0 cur
  by_cases huge : 0x7e800000 ≤ x.toNat
  · -- Here `sqrt(1+x)-1` and `sqrt x` differ by less than 1.
    rw [of_huge huge hi]
    have big := (abs_between (x := x) (i := 0x7e800000) (by omega) (by omega : _ ≤ 0x7f800000)).1
    rw [show value F.n 0x7e800000 = 2^275 by decide +kernel, ← ra] at big
    have big : 2^126 ≤ real x := le_trans (le_of_eq (by norm_num)) big
    have near := sqrt_nearest fx (by linarith)
    have r0 := Real.sqrt_nonneg (real x)
    have r2 := Real.sq_sqrt (show 0 ≤ real x by linarith)
    have t0 := Real.sqrt_nonneg (1+real x)
    have t2 := Real.sq_sqrt (show 0 ≤ 1+real x by linarith)
    have rb : 2^63 ≤ √(real x) := Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by norm_num)) big)
    have b1 : √(real x) ≤ √(1+real x) := Real.sqrt_le_sqrt (by linarith)
    have b2 : √(1+real x) ≤ √(real x) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith
    refine .inl ⟨y0, nearest_far near (ε := ((125 : ℕ):ℝ)/10/2^48 * (√(1+real x) - 1)) ?_ far⟩
    generalize √(real x) = r at *
    generalize √(1+real x) = t at *
    rw [abs_lt]
    constructor <;> norm_num at rb ⊢ <;> linarith
  · rw [ordinary (by omega) (by omega) (by omega) h.1]
    have up := (abs_between (x := x) (j := 0x7e7fffff) (Nat.zero_le _) (by omega)).2
    rw [show value F.n 0x7e7fffff = 2^275 - 2^251 by decide +kernel, ← ra,
      Nat.cast_sub (by norm_num)] at up
    refine arithmetic fx (by omega) (by norm_num at *; linarith)
      (up.trans (le_of_eq (by norm_num))) y0.ne' fun i => ?_
    rw [abs_of_pos y0]
    exact far i

theorem negative_input (s : 2^31 ≤ x.toNat) (lo : 0x33000000 ≤ x.toNat % 2^31)
    (hi : x.toNat % 2^31 < 0x3f800000) : Rounds (√(1+real x) - 1) (as_if_sqrt1pm1f_cr x) := by
  have fx := finite_of (x := x) (by omega)
  have ra := (real_code x).2 s
  have size := abs_between (x := x) (j := 0x3f7fffff) lo (by omega)
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel,
    show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, Nat.cast_sub (by norm_num)] at size
  have low : 1/2^25 ≤ |real x| := le_trans (le_of_eq (by norm_num)) size.1
  have up : |real x| ≤ 1 - 1/2^24 := size.2.trans (le_of_eq (by norm_num))
  have y0 : 0 < 1 - √(1+real x) := by
    have : √(1+real x) < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [ra]; norm_num at *; linarith)
    linarith
  have ya : |√(1+real x) - 1| = 1 - √(1+real x) := by rw [abs_sub_comm]; exact abs_of_pos y0
  have cur := curved_neg (x := x) (by omega) s hi (up.trans (by norm_num))
  by_cases h : x ∈ hardWords ∨
      ∃ u ∈ runsNeg, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip
  · obtain ⟨t, p⟩ := point_neg s lo hi h
    refine rounds_of_abs (x := x) (.inr ⟨by rw [ra]; norm_num at *; linarith, by linarith⟩) ?_ ?_
    · have := x.isLt; omega
    · rw [ya]
      exact nearest_point (Nat.pow_pos (by norm_num)) y0 cur (by rwa [mag_eq])
  push Not at h
  obtain ⟨u, hu, e, m0, m1⟩ := covered_run runsNeg_cover (b := x.toNat % 2^31 / 2^23)
    (m := 2^23 + x.toNat % 2^23) (by omega) (by omega) (by omega) (by omega)
  rw [← e] at cur
  have far := curve_far (List.all_eq_true.mp runsNeg_ok u hu) (by norm_num) (neg_run hu) m0 m1
    (h.2 u hu e) y0 cur
  rw [ordinary lo (by omega) (fun _ => hi) h.1]
  refine arithmetic fx lo (by rw [ra]; norm_num at *; linarith) (by rw [ra]; norm_num at *; linarith)
    (by linarith) fun i => ?_
  rw [ya]
  exact far i

/-! Small inputs. -/

/-- The result and `x/2`. -/
theorem half_bounds {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) :
    (t/2 - t^2/2 ≤ √(1+t) - 1 ∧ √(1+t) - 1 < t/2) ∧
      (t/2 < 1 - √(1-t) ∧ 1 - √(1-t) ≤ t/2 + t^2/2) := by
  have t2 : 0 < t^2 := by positivity
  have t3 : t^3 ≤ t^2 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
  have t4 : t^4 ≤ t^2 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
  have t30 : 0 < t^3 := by positivity
  have a1 : 1 + t/2 - t^2/2 ≤ √(1+t) := Real.le_sqrt_of_sq_le (by
    rw [show (1 + t/2 - t^2/2)^2 = 1 + t - 3/4*t^2 - t^3/2 + t^4/4 by ring]; linarith)
  have a2 : √(1+t) < 1 + t/2 := (Real.sqrt_lt' (by linarith)).mpr (by
    rw [show (1 + t/2)^2 = 1 + t + t^2/4 by ring]; linarith)
  have a3 : √(1-t) < 1 - t/2 := (Real.sqrt_lt' (by linarith)).mpr (by
    rw [show (1 - t/2)^2 = 1 - t + t^2/4 by ring]; linarith)
  have a4 : 1 - t/2 - t^2/2 ≤ √(1-t) := Real.le_sqrt_of_sq_le (by
    rw [show (1 - t/2 - t^2/2)^2 = 1 - t - 3/4*t^2 + t^3/2 + t^4/4 by ring]; linarith)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Rounding where the words are multiples of `2^-149`. -/
theorem nearest_unit {y : ℝ} {w : W} {c : ℕ} (hw : w.toNat = c) (hc : c ≤ 2^23)
    (lo : 2*(c:ℝ) - 1 < y*2^150) (hi : y*2^150 < 2*c + 1) : Nearest y w := by
  have P : (0:ℝ) < 2^150 := by positivity
  have low {i : ℕ} (h : i < 2^24-1) : cut i * 2^150 = 2*i+1 := by
    unfold cut
    rw [div_mul_cancel₀ _ P.ne']
    unfold mid
    rw [value_low (by omega), value_low (by omega)]
    push_cast; ring
  refine ⟨by omega, fun i _ => ⟨fun h => .inl ?_, fun h => ?_⟩⟩
  · refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ lo) P.le
    rw [low (by omega)]
    have : (i:ℝ) + 1 ≤ c := by exact_mod_cast (by omega : i+1 ≤ c)
    linarith
  · by_contra n
    have m : cut c ≤ cut i := by
      unfold cut
      have : (mid c : ℝ) ≤ mid i := by exact_mod_cast mid_mono (by omega)
      gcongr
    have : y < cut c := lt_of_mul_lt_mul_right (by rw [low (by omega)]; exact hi) P.le
    rcases h with h | h <;> linarith

/-- Subnormal numbers and the smallest normal numbers. -/
theorem tiny_input (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x1000000) :
    Rounds (√(1+real x) - 1) (as_if_sqrt1pm1f_cr x) := by
  have w := of_tiny lo hi
  have a := abs_code x
  have lx := x.isLt
  rw [value_low (by omega)] at a
  generalize hk : x.toNat % 2^31 = k at *
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have k2 : (k:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : k ≤ 2^24)
  have t0 : 0 < |real x| := by rw [a]; positivity
  have t1 : |real x| ≤ 1/2^125 := by
    rw [a, div_le_iff₀ (by positivity)]; refine k2.trans (le_of_eq (by norm_num))
  have scale : |real x| *2^149 = k := by rw [a, div_mul_cancel₀ _ (by positivity)]
  have two : (2:ℝ)^150 = 2^149*2 := by norm_num
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := half_bounds t0 (t1.trans (by norm_num))
  have sq : |real x|^2/2*2^150 ≤ 1/4 := by
    have := mul_le_mul t1 (scale.le.trans k2) (by positivity) (by positivity)
    rw [two]
    calc |real x|^2/2*(2^149*2) = |real x| * (|real x| *2^149) := by ring
      _ ≤ _ := this.trans (by norm_num)
  have half : |real x|/2*2^150 = k := by rw [two, ← scale]; ring
  have P : (0:ℝ) < 2^150 := by positivity
  by_cases s : 2^31 ≤ x.toNat
  · rw [ite_eq_left s] at w
    rw [(real_code x).2 s, ← sub_eq_add_neg]
    generalize |real x| = t at *
    have g1 := mul_lt_mul_of_pos_right b3 P
    have g2 := mul_le_mul_of_nonneg_right b4 P.le
    rw [add_mul, half] at g2
    rw [half] at g1
    obtain ⟨c, hc⟩ : ∃ c, c = (k+1)/2 := ⟨_, rfl⟩
    have c1 : 2*(c:ℝ) ≤ k+1 := by exact_mod_cast (by omega : 2*c ≤ k+1)
    have c2 : (k:ℝ) ≤ 2*c := by exact_mod_cast (by omega : k ≤ 2*c)
    refine .inr ⟨by linarith, by omega, ?_⟩
    rw [neg_sub]
    exact nearest_unit (c := c) (by rw [mag_eq]; omega) (by omega) (by linarith) (by linarith)
  · rw [ite_eq_right s] at w
    rw [(real_code x).1 (by omega)]
    generalize |real x| = t at *
    have g1 := mul_lt_mul_of_pos_right b2 P
    have g2 := mul_le_mul_of_nonneg_right b1 P.le
    rw [sub_mul, half] at g2
    rw [half] at g1
    obtain ⟨c, hc⟩ : ∃ c, c = k/2 := ⟨_, rfl⟩
    have c1 : 2*(c:ℝ) ≤ k := by exact_mod_cast (by omega : 2*c ≤ k)
    have c2 : (k:ℝ) ≤ 2*c+1 := by exact_mod_cast (by omega : k ≤ 2*c+1)
    have pos : 0 < t/2 - t^2/2 := by
      have : t^2 ≤ t*(1/2^125) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left t1 t0.le
      norm_num at this; linarith
    refine .inl ⟨by linarith, ?_⟩
    exact nearest_unit (c := c) (by omega) (by omega) (by linarith) (by linarith)

/-- Inputs that are halved. -/
theorem half_input (lo : 0x1000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x33000000) :
    Rounds (√(1+real x) - 1) (as_if_sqrt1pm1f_cr x) := by
  have fx := finite_of (x := x) (by omega)
  obtain ⟨fw, e⟩ := half_word (by omega) fx
  have a := abs_code x
  have low := (abs_between (x := x) lo (by omega : _ ≤ 0x7f800000)).1
  rw [show value F.n 0x1000000 = 2^24 by decide +kernel] at low
  have t0 : 0 < |real x| := lt_of_lt_of_le (by positivity) low
  have up : |real x| < 1/2^25 := by
    have v : value F.n (x.toNat % 2^31) < 2^124 := by
      rw [← show value F.n 0x33000000 = 2^124 by decide +kernel]; exact value_strict hi
    have v : (value F.n (x.toNat % 2^31) : ℝ) < 2^124 := by exact_mod_cast v
    rw [a, div_lt_iff₀ (by positivity)]; refine lt_of_lt_of_eq v ?_; norm_num
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := half_bounds t0 (up.le.trans (by norm_num))
  have sq : |real x|^2 < |real x| *(1/2^25) := by
    rw [pow_two]; exact mul_lt_mul_of_pos_left up t0
  rw [of_half lo hi]
  refine rounds_close fw ?_
  rw [e, abs_div, abs_two]
  by_cases s : 2^31 ≤ x.toNat
  · have r := (real_code x).2 s
    generalize |real x| = t at *
    rw [r, ← sub_eq_add_neg, abs_lt]
    constructor <;> linarith
  · have r := (real_code x).1 (by omega)
    generalize |real x| = t at *
    rw [r, abs_lt]
    constructor <;> linarith

/-- **`as_if_sqrt1pm1f_cr` is correctly rounded.** For every finite input `x ≥ -1`, normal or
subnormal, the result is the binary32 number nearest to the real number `sqrt(1+x)-1`, ties to
even. A zero gives the same zero. -/
theorem _root_.AsIfReal.sqrt1pm1f_correct (fx : finite x) (dom : -1 ≤ real x) :
    (real x = 0 ∧ as_if_sqrt1pm1f_cr x = x) ∨ Rounds (√(1+real x) - 1) (as_if_sqrt1pm1f_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have a := abs_code x
  have lx := x.isLt
  have sp := of_special
  by_cases z : x.toNat % 2^31 = 0
  · left
    rw [z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div, abs_eq_zero] at a
    refine ⟨a, ?_⟩
    rcases (by omega : x.toNat = 0 ∨ x.toNat = 2^31) with h | h
    · rw [show x = 0#32 from BitVec.eq_of_toNat_eq h]; exact sp.1
    · rw [show x = 0x80000000#32 from BitVec.eq_of_toNat_eq h]; exact sp.2.1
  right
  by_cases c1 : x.toNat % 2^31 < 0x1000000
  · exact tiny_input z c1
  by_cases c2 : x.toNat % 2^31 < 0x33000000
  · exact half_input (by omega) c2
  by_cases s : x.toNat < 2^31
  · exact positive_input (by omega) (by omega)
  by_cases c3 : x.toNat % 2^31 < 0x3f800000
  · exact negative_input (by omega) (by omega) c3
  -- Only `-1` is left.
  have r := (real_code x).2 (by omega)
  have c4 : x.toNat % 2^31 = 0x3f800000 := by
    by_contra n
    have v := value_strict (show 0x3f800000 < x.toNat % 2^31 by omega)
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at v
    have v : (2:ℝ)^149 < value F.n (x.toNat % 2^31) := by exact_mod_cast v
    have : 1 < |real x| := by rw [a, lt_div_iff₀ (by positivity), one_mul]; exact v
    linarith
  have m1 : |real x| = 1 := by
    rw [a, c4, show value F.n 0x3f800000 = 2^149 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity)]
  have xe : x = 0xbf800000#32 := BitVec.eq_of_toNat_eq (by
    rw [show (0xbf800000#32).toNat = 2^31 + 0x3f800000 from rfl]; omega)
  have f1 : as_if_sqrt1pm1f_cr x = x := by rw [xe]; exact sp.2.2.1
  rw [f1]
  refine rounds_close fx ?_
  rw [m1, r, m1, add_neg_cancel, Real.sqrt_zero]
  norm_num

/-- The remaining inputs: `+inf` gives `+inf`, everything below `-1` the default NaN, and a NaN
gives a NaN. -/
theorem _root_.AsIfReal.sqrt1pm1f_special : as_if_sqrt1pm1f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_sqrt1pm1f_cr 0xff800000#32 = 0x7fc00000#32 ∧
    (∀ x : W, finite x → real x < -1 → as_if_sqrt1pm1f_cr x = 0x7fc00000#32) ∧
    ∀ x : W, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_sqrt1pm1f_cr x).toNat % 2^31 := by
  refine ⟨of_special.2.2.2, of_below (by decide) (by decide), fun x fx h => ?_, fun x h => by
    rw [of_nan h]; exact nan_add h⟩
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have a := abs_code x
  have s : 2^31 ≤ x.toNat := (real_sign x).2 (by linarith)
  refine of_below ?_ fin.le
  by_contra n
  have v := value_le.mpr (show x.toNat % 2^31 ≤ 0x3f800000 by omega)
  rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at v
  have v : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^149 := by exact_mod_cast v
  have : |real x| ≤ 1 := by rw [a, div_le_iff₀ (by positivity), one_mul]; exact v
  have := (real_code x).2 s
  linarith

end AsIfReal.Sqrt1pm1
