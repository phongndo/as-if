import AsIfReal.DigammaScale
import AsIfReal.Log2
import AsIf.MathCore.DigammaTiny

/-! `digammaf` below `2^-26` in magnitude: `-1/x - 0.5772156…`. The error before the scaling. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Rsqrt1p (ok_parts)
open AsIfReal.Trigamma (pair_one)
open AsIf.Digamma (split small tinyOk smallK_sound)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The input -/

theorem split_decode (x : W) : split x = ((127#32 <<< 23) ||| ((Log2.decode (AsIf.Digamma.mag x)).1 &&& 0x7fffff#32),
    (Log2.decode (AsIf.Digamma.mag x)).2) := by
  unfold split Log2.decode
  dsimp only
  generalize AsIf.Digamma.mag x = a
  cases BitVec.ult a 0x800000#32
  · rfl
  · rw [Bool.cond_true, Bool.cond_true]
    generalize a <<< (clz a - 8#32).toNat = b
    refine Prod.ext ?_ rfl
    dsimp only
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [frac_eq, frac_eq, or_eq_add (k := 23) (by rw [frac_eq]; omega) (by decide), frac_eq]
    have : (127#32 <<< 23 : W).toNat = 127*2^23 := by decide
    omega

/-- The fields of a small input. -/
structure Tiny (x : W) (m p : ℕ) : Prop where
  m1 : m < 2^23
  size : |real x| = (1 + (m:ℝ)/2^23)/2^p
  sigCode : (split x).1.toNat = 127*2^23 + m
  sigFin : finite (split x).1
  sigReal : real (split x).1 = 1 + (m:ℝ)/2^23
  ex : (split x).2.toInt = -(p:ℤ)
  p0 : 27 ≤ p
  p1 : p ≤ 128
  field : p ≤ 126 → x.toNat % 2^31 = (127-p)*2^23 + m
  low : 127 ≤ p → (x.toNat % 2^31)*2^(p-126) = 2^23 + m

theorem tiny_of {x : W} (h0 : 0x200000 < x.toNat % 2^31) (h1 : x.toNat % 2^31 < 0x32800000) : ∃ m p, Tiny x m p := by
  have mx : (AsIf.Digamma.mag x).toNat = x.toNat % 2^31 := by unfold AsIf.Digamma.mag; exact mag_eq x
  obtain ⟨e, m, d⟩ := Log2.decoded (x := AsIf.Digamma.mag x) (by omega) (by omega)
  have b := d.bound
  have w := congrArg BitVec.toNat d.word
  rw [mx] at w
  have low := d.low
  have high := d.high
  have va := d.valid
  unfold Log2.word at w
  unfold Log2.valid at va
  -- The exponent.
  have fields : (-126 ≤ e → x.toNat % 2^31 = (e+127).toNat*2^23 + m) ∧
      (e < -126 → (x.toNat % 2^31)*2^(-126-e).toNat = 2^23 + m) := by
    constructor
    · intro c
      rw [ite_eq_left c, toNat_small (by have : (e+127).toNat ≤ 254 := by omega
                                         omega)] at w
      exact w
    · intro c
      rw [ite_eq_right (by omega)] at w
      have dv : 2^(-126-e).toNat ∣ 2^23+m := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at va
        rcases va with va | va
        · omega
        · exact Nat.dvd_of_mod_eq_zero va
      have : (2^23+m)/2^(-126-e).toNat ≤ 2^23+m := Nat.div_le_self _ _
      rw [toNat_small (by omega)] at w
      rw [w]; exact Nat.div_mul_cancel dv
  have e0 : -128 ≤ e := by
    by_contra c
    have := fields.2 (by omega)
    have q : 2^3 ≤ 2^(-126-e).toNat := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_left (x.toNat % 2^31) q
    omega
  have e1 : e ≤ -27 := by
    by_contra c
    have := fields.1 (by omega)
    have : 101 ≤ (e+127).toNat := by omega
    omega
  have s1 : (split x).1.toNat = 127*2^23 + m := by
    rw [split_decode]; dsimp only
    rw [or_eq_add (k := 23) (by rw [d.frac]; exact b) (by decide), d.frac]
    have : (127#32 <<< 23 : W).toNat = 127*2^23 := by decide
    omega
  have value : real (split x).1 = 1 + (m:ℝ)/2^23 := by
    unfold real
    rw [val_signed, ite_eq_right (by omega), s1, show (127*2^23 + m) % 2^31 = 127*2^23 + m by omega, value_fields (by omega),
      show (127*2^23 + m) % 2^23 = m by omega, show (127*2^23 + m)/2^23 - 1 = 126 by omega]
    push_cast; field_simp; ring
  refine ⟨m, (-e).toNat, b, ?_, s1, by unfold finite; rw [s1, F_sign, F_inf]; omega, value, ?_, by omega, by omega, fun c => ?_, fun c => ?_⟩
  · have r := Log2.decoded_value d
    rw [show real (AsIf.Digamma.mag x) = |real x| from mag_real x] at r
    rw [r, show e = -((-e).toNat : ℤ) by omega, zpow_neg, zpow_natCast, show (- -(((-e).toNat : ℕ) : ℤ)).toNat = (-e).toNat by omega]
    rfl
  · rw [split_decode]; dsimp only; rw [d.exp]; omega
  · rw [fields.1 (by omega)]; congr 2; omega
  · rw [show (-e).toNat - 126 = (-126-e).toNat by omega]; exact fields.2 (by omega)

theorem low_of {M : AsIf.Stirling.Model} {y : ℝ} {c : ℤ} (a : Near 80 M 0 y) (h : c*2^80 ≤ M.lo*10^7) : (c:ℝ)/10^7 ≤ y := by
  have l := a.lower (by norm_num)
  have h : (c:ℝ)*2^80 ≤ M.lo*10^7 := by exact_mod_cast h
  have : (c:ℝ)*2^80 ≤ (y*10^7)*2^80 := by
    calc _ ≤ (M.lo:ℝ)*10^7 := h
      _ ≤ (y*2^80)*10^7 := by gcongr
      _ = _ := by ring
  exact (div_le_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right this (by positivity))

theorem high_of {M : AsIf.Stirling.Model} {y : ℝ} {c : ℤ} (a : Near 80 M 0 y) (h : c*2^80 ≤ ((AsIf.Stirling.Model.mk [] 0).axpy (-1) M).lo*10^7) : (c:ℝ)/10^7 ≤ -y := by
  have z : Near 80 ⟨[], 0⟩ 0 0 := by unfold Near; simp [ev]
  have := low_of (z.axpy (-1) a) h
  push_cast at this; linarith

/-- `digamma` next to 1. -/
theorem near_gamma {t : ℝ} (h : |t| ≤ 1/2^26) : -(5772158/10^7) ≤ digamma (1+t) ∧ digamma (1+t) ≤ -(5772156/10^7) := by
  have L := fun t ht => log_two (P := 80) t ht
  have a := psi_near (v := 0) (K := 1) (P := 80) (n := 9) (e := 3) (N := 2^26) (H := 0) (A := 2^26-1) (G := 0) (by norm_num) L (by decide) (by decide)
    (by decide +kernel) (by norm_num)
  have b := psi_near (v := 0) (K := 1) (P := 80) (n := 9) (e := 3) (N := 2^26) (H := 0) (A := 2^26+1) (G := 0) (by norm_num) L (by decide) (by decide)
    (by decide +kernel) (by norm_num)
  have a1 := low_of (c := -5772158) a (by decide +kernel)
  have b1 := high_of (c := 5772156) b (by decide +kernel)
  clear a b L
  have tb := abs_le.mp h
  have m1 := digamma_mono (x := (((2^26-1 : ℕ):ℝ) + ((0:ℤ):ℝ)*0)/((2^26 : ℕ):ℝ)) (y := 1+t) (by norm_num) (by norm_num at *; linarith)
  have m2 := digamma_mono (x := 1+t) (y := (((2^26+1 : ℕ):ℝ) + ((0:ℤ):ℝ)*0)/((2^26 : ℕ):ℝ)) (by norm_num at *; linarith) (by norm_num at *; linarith)
  generalize digamma ((((2^26-1 : ℕ):ℝ) + ((0:ℤ):ℝ)*0)/((2^26 : ℕ):ℝ)) = Y at *
  generalize digamma ((((2^26+1 : ℕ):ℝ) + ((0:ℤ):ℝ)*0)/((2^26 : ℕ):ℝ)) = Z at *
  generalize digamma (1+t) = D at *
  push_cast at a1 b1
  constructor <;> linarith

variable {x : W} {m p : ℕ}

/-- The sign of the input. -/
noncomputable def sgn (x : W) : ℝ := if 2^31 ≤ x.toNat then -1 else 1

/-- The value of the function times `2^-p`. -/
theorem tiny_value (h : Tiny x m p) : real x ≠ 0 ∧ |real x| ≤ 1/2^26 ∧ real x = sgn x * |real x| ∧
    digamma (real x) = digamma (1 + real x) + -(sgn x * (1/(1 + (m:ℝ)/2^23)*2^p)) := by
  have M0 : (0:ℝ) ≤ (m:ℝ)/2^23 := by positivity
  have M1 : (m:ℝ)/2^23 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast h.m1.le
  have big : (2:ℝ)^27 ≤ 2^p := pow_le_pow_right₀ one_le_two h.p0
  have pos : 0 < |real x| := by rw [h.size]; positivity
  have ne : real x ≠ 0 := abs_pos.mp pos
  have up : |real x| ≤ 1/2^26 := by
    rw [h.size, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at *; linarith
  have sg : real x = sgn x * |real x| := by
    unfold sgn
    have k := (val_code x).2
    have T : (0:ℝ) < 2^149 := by positivity
    split
    · have : val x ≤ 0 := k.2 (by omega)
      have : real x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) T.le
      rw [abs_of_nonpos this]; ring
    · have : 0 ≤ val x := k.1 (by omega)
      have : 0 ≤ real x := div_nonneg (by exact_mod_cast this) T.le
      rw [abs_of_nonneg this]; ring
  refine ⟨ne, up, sg, ?_⟩
  have np : ∀ n : ℕ, real x ≠ -n := by
    intro n e
    rcases Nat.eq_zero_or_pos n with rfl | c
    · exact ne (by rw [e]; simp)
    · have : (1:ℝ) ≤ n := by exact_mod_cast c
      rw [e, abs_neg, abs_of_nonneg (by linarith)] at up; norm_num at up; linarith
  rw [add_comm 1, digamma_add_one np]
  have inv : 1/real x = sgn x * (1/(1 + (m:ℝ)/2^23)*2^p) := by
    rw [sg, h.size]
    unfold sgn; split <;> field_simp
  rw [inv]; ring

theorem gamma_word {u : ℝ} (h0 : -(5772158/10^7) ≤ u) (h1 : u ≤ -(5772156/10^7)) : Is ⟨0xbf13c468#32, 0x31e4127a#32⟩ u (2/10^7) := by
  have a : val 0xbf13c468#32 = -9684072*2^125 := by decide +kernel
  have b : val 0x31e4127a#32 = 14946938*2^98 := by decide +kernel
  have r1 : real 0xbf13c468#32 = -9684072/2^24 := by unfold real; rw [a]; push_cast; norm_num
  have r2 : real 0x31e4127a#32 = 14946938/2^51 := by unfold real; rw [b]; push_cast; norm_num
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, ?_⟩
  · dsimp only; rw [r1, r2, abs_of_pos (by norm_num), abs_of_neg (by norm_num)]; norm_num
  · unfold dv; dsimp only; rw [r1, r2, abs_le]
    constructor <;> norm_num at * <;> linarith

/-- The scale of the constant. -/
theorem scale_word (h : Tiny x m p) (hp : p ≤ 50) : finite (((split x).2 + 127#32) <<< 23) ∧ real (((split x).2 + 127#32) <<< 23) = 1/2^p := by
  have e := h.ex
  have p0 := h.p0
  have c : (((split x).2 + 127#32) <<< 23 : W).toNat = (127-p)*2^23 := by
    have k : (split x).2.toNat = 2^32 - p := by
      rw [BitVec.toInt_eq_toNat_cond] at e
      have := (split x).2.isLt
      split at e <;> omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, k, show (127#32 : W).toNat = 127 from rfl, Nat.shiftLeft_eq]
    omega
  generalize (((split x).2 + 127#32) <<< 23 : W) = q at *
  refine ⟨by unfold finite; rw [c, F_sign, F_inf]; omega, ?_⟩
  unfold real
  rw [val_signed, ite_eq_right (by omega), c, show (127-p)*2^23 % 2^31 = (127-p)*2^23 by omega,
    value_fields (by omega), show (127-p)*2^23 % 2^23 = 0 by omega, show (127-p)*2^23/2^23 - 1 = 126 - p by omega,
    div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [one_mul, mul_assoc, ← pow_add, show (8388608:ℝ) = 2^23 by norm_num, ← pow_add]
  congr 1; omega

/-- **The error before the scaling.** -/
theorem small_near (h : Tiny x m p) : |dv (small x) - digamma (real x)/2^p| ≤ 12/2^48 * |digamma (real x)/2^p| ∧ Ok (small x) ∧
    (∃ y, Pair y (small x)) ∧ 1/4 ≤ |digamma (real x)/2^p| ∧ |digamma (real x)/2^p| ≤ 2 := by
  obtain ⟨ne, up, sg, val⟩ := tiny_value h
  obtain ⟨g0, g1⟩ := near_gamma up
  generalize digamma (1 + real x) = u at *
  have M0 : (0:ℝ) ≤ (m:ℝ)/2^23 := by positivity
  have M1 : (m:ℝ)/2^23 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast h.m1.le
  have T : (0:ℝ) < 2^p := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1/2^p := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have Q1 : Q ≤ 1/2^27 := by rw [hQ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h.p0)
  -- The quotient.
  have rs := h.sigReal
  have D := pair_one.div (E := 706/100/2^48*(1/real (split x).1)) (is_word h.sigFin) (by norm_num) (by rw [rs]; positivity)
    (by rw [rs]; positivity) (by norm_num) (by norm_num) (by rw [rs]; norm_num; linarith) (by rw [rs]; norm_num; linarith) (by
      rw [abs_one, div_eq_mul_one_div _ (real (split x).1)]
      refine mul_le_mul_of_nonneg_right ?_ (by rw [rs]; positivity)
      norm_num)
  have N := (df_div_low pair_one.1 (is_word h.sigFin).1 (by dsimp only; rw [rs]; norm_num; linarith) (by dsimp only; rw [rs]; norm_num; linarith)
    (by dsimp only; rw [Hypot1.real_one.2]; norm_num) (by dsimp only; rw [Hypot1.real_one.2]; norm_num)).2.1
  rw [rs] at D
  obtain ⟨g, hg⟩ : ∃ g, g = 1/(1 + (m:ℝ)/2^23) := ⟨_, rfl⟩
  have G0 : 1/2 ≤ g := by rw [hg, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have G1 : g ≤ 1 := by rw [hg, div_le_one (by linarith)]; linarith
  rw [← hg] at D val
  have Y : digamma (real x)/2^p = -(sgn x * g) + u*Q := by rw [val, hQ]; field_simp; ring
  rw [Y]
  have F : Is (AsIf.Digamma.flip (!(x &&& 0x80000000#32 != 0)) (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨(split x).1, 0#32⟩)) (-(sgn x * g))
      (706/100/2^48*g) ∧ ∃ y, Pair y (AsIf.Digamma.flip (!(x &&& 0x80000000#32 != 0)) (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨(split x).1, 0#32⟩)) := by
    rw [sign_test]
    unfold sgn AsIf.Digamma.flip
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, ite_eq_left s, Bool.not_true, Bool.cond_false, show -(-1*g) = g by ring]; exact ⟨D, N⟩
    · rw [decide_eq_false s, ite_eq_right s, Bool.not_false, Bool.cond_true, one_mul]
      obtain ⟨y, N⟩ := N
      exact ⟨D.neg, _, pair_negative N⟩
  have as : |-(sgn x * g)| = g := by
    unfold sgn; split
    · rw [show -(-1*g) = g by ring, abs_of_pos (by linarith)]
    · rw [one_mul, abs_neg, abs_of_pos (by linarith)]
  have au : |u*Q| = -u*Q := by rw [abs_mul, abs_of_neg (by linarith), abs_of_pos Q0]
  have uq0 : 5772156/10^7*Q ≤ -u*Q := by gcongr; linarith
  have uq1 : -u*Q ≤ 5772158/10^7*Q := by gcongr; linarith
  have t1 := abs_add_le (-(sgn x * g)) (u*Q)
  have t2 := abs_add_le (-(sgn x * g) + u*Q) (-(u*Q))
  rw [add_neg_cancel_right, abs_neg (u*Q)] at t2
  rw [as, au] at t1 t2
  have b0 : 1/4 ≤ |-(sgn x * g) + u*Q| := by norm_num [-abs_nonneg] at *; linarith
  have b1 : |-(sgn x * g) + u*Q| ≤ 2 := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨F, y, N⟩ := F
  have mg : (AsIf.Digamma.mag x).toNat = x.toNat % 2^31 := by unfold AsIf.Digamma.mag; exact mag_eq x
  unfold small
  dsimp only
  generalize AsIf.Digamma.flip (!(x &&& 0x80000000#32 != 0)) (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨(split x).1, 0#32⟩) = V at *
  have m1 := h.m1
  by_cases c : p ≤ 50
  · -- The constant is added.
    have f := h.field (by omega)
    have t : BitVec.ule 0x26800000#32 (AsIf.Digamma.mag x) = true := by
      rw [BitVec.ule, mg, decide_eq_true_eq, f, show (0x26800000#32 : W).toNat = 77*2^23 by decide]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
    rw [t, Bool.cond_true]
    obtain ⟨fq, rq⟩ := scale_word h c
    have Q2 : 1/2^50 ≤ Q := by rw [hQ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two c)
    have P := (gamma_word g0 g1).mulf fq (E := 3/10^7*Q) (by rw [abs_of_neg (by linarith)]; norm_num at *; linarith)
      (by rw [rq, ← hQ, abs_of_neg (show u < 0 by linarith), abs_of_pos Q0]; norm_num at *; linarith)
      (by rw [rq, ← hQ, abs_of_neg (show u < 0 by linarith), abs_of_pos Q0]; norm_num at *; linarith)
      (by rw [rq, ← hQ, abs_of_neg (show u < 0 by linarith), abs_of_pos Q0]; norm_num at *; linarith)
    rw [rq, ← hQ] at P
    have S := F.add P (E := 12/2^48 * |-(sgn x * g) + u*Q|) (by rw [as]; norm_num at *; linarith) (by rw [au]; norm_num at *; linarith)
      (by rw [as, au]; norm_num [-abs_nonneg] at *; linarith) (by rw [as, au]; norm_num at *; linarith)
      (by rw [as, au]; norm_num [-abs_nonneg] at *; linarith)
    refine ⟨S.2, S.1, ?_, b0, b1⟩
    have q1 := ok_parts F.1
    have q2 := ok_parts P.1
    have v1 := abs_near F.2
    have v2 := abs_near P.2
    have v3 := abs_near ((abs_sub_comm _ _).trans_le F.2)
    rw [as] at v1 v3
    rw [au] at v2
    have o1 := F.1.small
    have o2 := P.1.small
    have w1 := abs_add_le (dv V) (-real V.lo)
    have r3 : |real V.hi| ≤ (1+1/2^20) ∧ 49/100 ≤ |real V.hi| := by
      constructor <;> norm_num [-abs_nonneg] at * <;> linarith [q1.1, q1.2.1]
    generalize asif_df_mul_f ⟨0xbf13c468#32, 0x31e4127a#32⟩ (((split x).2 + 127#32) <<< 23) = U at *
    have r4 : |real U.hi| ≤ 1/2^27 := by norm_num [-abs_nonneg] at *; linarith [q2.1, q2.2.1]
    have r5 := abs_add_le (real V.hi + real U.hi) (-real U.hi)
    rw [add_neg_cancel_right, abs_neg] at r5
    exact df_add_pair (L := 1/2^23) F.1.hi F.1.lo P.1.hi P.1.lo (by norm_num [-abs_nonneg] at *; linarith)
      (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  · have t : BitVec.ule 0x26800000#32 (AsIf.Digamma.mag x) = false := by
      rw [BitVec.ule, mg, decide_eq_false_iff_not, show (0x26800000#32 : W).toNat = 77*2^23 by decide]
      by_cases d : p ≤ 126
      · rw [h.field d]
        have : (127-p)*2^23 ≤ 76*2^23 := Nat.mul_le_mul_right _ (by omega)
        omega
      · have := h.low (by omega)
        have q : 1 ≤ 2^(p-126) := Nat.one_le_two_pow
        have := Nat.mul_le_mul_left (x.toNat % 2^31) q
        omega
    rw [t, Bool.cond_false]
    have Q2 : Q ≤ 1/2^51 := by rw [hQ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    refine ⟨?_, F.1, ⟨y, N⟩, b0, b1⟩
    have t3 := abs_add_le (dv V - -(sgn x * g)) (-(u*Q))
    rw [abs_neg, au, show dv V - -(sgn x * g) + -(u*Q) = dv V - (-(sgn x * g) + u*Q) by ring] at t3
    have := F.2
    norm_num [-abs_nonneg] at *; linarith

end AsIfReal.Digamma
