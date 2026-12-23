import AsIfReal.Math64.Rounded
import AsIf.Math64.Source.Base
import AsIf.Float64.Codes

/-!
The binary64 operations of `AsIf/Math64/C.lean` as statements about real numbers. For finite
operands each `*_rounded` theorem says that the result is one rounding of the exact value. The
`*_error` theorems bound the error of a result in range. Exact cases follow: sign operations,
comparisons, Sterbenz subtraction, TwoSum, FastTwoSum, TwoProd and powers of two.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {a b c y : W64} {v : ℝ}

/-! Quotients and roots in any format. Nothing here unfolds the numbers of binary64. -/

theorem nearest_quotient (f : Format) {i j : ℕ} (hj : 0 < value f.n j) :
    Nearest f (point f i / point f j) (round f (value f.n j) (value f.n i * 2^f.q)) := by
  have n := nearest_round f hj (value f.n i * 2^f.q)
  have q : (0:ℝ) < 2^f.q := by positivity
  unfold point
  rwa [div_div_div_cancel_right₀ q.ne', ← mul_div_mul_right _ _ q.ne', ← Nat.cast_ofNat (R := ℝ),
    ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem nearest_sqrt (f : Format) {x r : ℕ} (cuts : RootRNE f.n f.q x r) (hr : r ≤ f.inf) :
    Nearest f (√(point f x)) r := by
  refine ⟨hr, fun i _ => ?_⟩
  have q : (0:ℝ) < (2^(f.q+1))^2 := by positivity
  have c0 := (cut_pos (f := f) i).le
  have k1 : (cut f i)^2*(2^(f.q+1))^2 = (midpoint4 f.n i : ℕ) := by
    unfold cut midpoint4
    rw [div_pow, div_mul_cancel₀ _ q.ne']
    push_cast; rfl
  have k2 : point f x*(2^(f.q+1))^2 = (4*radicand f.n f.q x : ℕ) := by
    unfold point radicand
    have : (2:ℝ)^f.q ≠ 0 := by positivity
    rw [pow_succ]
    push_cast
    field_simp
    ring
  have lt : cut f i < √(point f x) ↔ midpoint4 f.n i < 4*radicand f.n f.q x := by
    rw [Real.lt_sqrt c0, ← mul_lt_mul_iff_left₀ q, k1, k2, Nat.cast_lt]
  have eq : cut f i = √(point f x) ↔ midpoint4 f.n i = 4*radicand f.n f.q x := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (point_nonneg x) c0, eq_comm, ← mul_left_inj' q.ne',
      k1, k2, Nat.cast_inj]
  rw [cuts i, lt, eq]

/-! Each operation is one rounding. -/

theorem rounded_of_pack {s : Bool} {i : ℕ} (enc : y.toNat = Format.binary64.pack s i)
    (near : Nearest .binary64 |v| i) (pos : 0 < v → s = false) (neg : v < 0 → s = true) :
    Rounded64 v y := by
  have lt : i < Format.binary64.sign := lt_of_le_of_lt near.1 Format.binary64.room
  obtain ⟨m, e⟩ := Format.packed s lt
  rw [← enc] at m e
  have e : decide (2^63 ≤ y.toNat) = s := e
  have m : y.toNat % 2^63 = i := m
  refine ⟨by rw [m]; exact near, fun p => ?_, fun p => ?_⟩
  · rw [pos p] at e; simpa using e
  · rw [neg p] at e; simpa using e

private theorem pack_false (f : Format) (i : ℕ) : i = f.pack false i := by simp [Format.pack]

private theorem negative_of {x : ℤ} {z : Bool} {d : ℝ} (hd : 0 < d) :
    (0 < (x:ℝ)/d → Fused.negative x z = false) ∧ ((x:ℝ)/d < 0 → Fused.negative x z = true) := by
  unfold Fused.negative
  constructor <;> intro h
  · have : (0:ℝ) < x := by by_contra n; exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp n) hd.le))
    have : 0 < x := by exact_mod_cast this
    simp [show ¬ x < 0 by omega, show x ≠ 0 by omega]
  · have : (x:ℝ) < 0 := by by_contra n; exact absurd h (not_lt.mpr (div_nonneg (not_lt.mp n) hd.le))
    have : x < 0 := by exact_mod_cast this
    simp [this]

private theorem abs_int (x : ℤ) {d : ℝ} (hd : 0 < d) : |(x:ℝ)/d| = (x.natAbs : ℝ)/d := by
  rw [abs_div, abs_of_pos hd, Nat.cast_natAbs, Int.cast_abs]

private theorem rounded_of_int {x : ℤ} {z : Bool} {i : ℕ} {d : ℝ} (hd : 0 < d)
    (enc : y.toNat = Format.binary64.pack (Fused.negative x z) i)
    (near : Nearest .binary64 ((x.natAbs : ℝ)/d) i) : Rounded64 ((x:ℝ)/d) y :=
  rounded_of_pack enc (by rw [abs_int x hd]; exact near) (negative_of hd).1 (negative_of hd).2

theorem store_rounded (x : ℤ) (z : Bool) : Rounded64 (x/2^1074) (Float64.store x z) := by
  refine rounded_of_int (two_pow_pos 1074) (Float64.stored x z) ?_
  have := nearest_round .binary64 (show 0 < 1 by decide) x.natAbs
  rwa [Nat.cast_one, one_mul] at this

/-- `x` counts products of two units of the format. -/
theorem write_rounded (x : ℤ) (z : Bool) : Rounded64 (x/(2^F.q*2^F.q))
    (BitVec.ofNat 64 (Fused.write F .nearest 0x7ff8000000000000 (.finite x z))) := by
  refine rounded_of_int (mul_pos (two_pow_pos F.q) (two_pow_pos F.q)) (write_code x z) ?_
  have := nearest_round .binary64 (EFT.Product.positive F) x.natAbs
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem dadd_rounded (ha : finite a) (hb : finite b) :
    Rounded64 (real64 a + real64 b) (dadd a b) := by
  have e : real64 a + real64 b = ((Float64.val a + Float64.val b : ℤ) : ℝ)/2^1074 := by
    unfold real64; push_cast; ring
  rw [e]
  unfold dadd Float64.add
  rw [read_val ha, read_val hb]
  exact store_rounded _ _

theorem real64_neg (a : W64) : real64 (Float64.neg a) = -real64 a := by
  unfold real64; rw [neg_val]; push_cast; ring

theorem dsub_rounded (ha : finite a) (hb : finite b) :
    Rounded64 (real64 a - real64 b) (dsub a b) := by
  have := dadd_rounded ha (finite_neg hb)
  rwa [real64_neg, ← sub_eq_add_neg] at this

theorem real64_unit (a : W64) : real64 a = (Float64.val a : ℝ)/2^F.q := rfl

theorem dmul_rounded (ha : finite a) (hb : finite b) :
    Rounded64 (real64 a * real64 b) (dmul a b) := by
  have e : real64 a * real64 b = ((Float64.val a * Float64.val b : ℤ) : ℝ)/(2^F.q*2^F.q) := by
    rw [real64_unit, real64_unit, Int.cast_mul, div_mul_div_comm]
  rw [e]
  unfold dmul Float64.mul
  rw [read_val ha, read_val hb]
  exact write_rounded _ _

theorem dfma_rounded (ha : finite a) (hb : finite b) (hc : finite c) :
    Rounded64 (real64 a * real64 b + real64 c) (dfma a b c) := by
  have e : real64 a * real64 b + real64 c =
      ((Float64.val a * Float64.val b + Float64.val c * (2^F.q : ℕ) : ℤ) : ℝ)/(2^F.q*2^F.q) := by
    rw [real64_unit, real64_unit, real64_unit, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, add_div, div_mul_div_comm,
      mul_div_mul_right _ _ (two_pow_pos F.q).ne']
  rw [e]
  unfold dfma fused
  rw [read_val ha, read_val hb, read_val hc]
  exact write_rounded _ _

/-- The codes of a finite operand. -/
private theorem code_zero : real64 a = 0 ↔ a.toNat % 2^63 = 0 := by
  rw [← abs_eq_zero, (real64_code a).1]
  constructor
  · intro h
    by_contra n
    have := point_lt (f := .binary64) (show 0 < a.toNat % 2^63 by omega)
    rw [point_zero] at this
    linarith
  · intro h; rw [h, point_zero]

theorem val_ne (h : real64 a ≠ 0) : Float64.val a ≠ 0 := by
  rintro e; exact h (by rw [real64, e]; simp)

/-- For a nonzero word the sign bit is the sign. -/
private theorem sign_iff (h : real64 a ≠ 0) : F.sign ≤ a.toNat ↔ real64 a < 0 := by
  obtain ⟨-, p, n⟩ := real64_code a
  exact ⟨fun s => lt_of_le_of_ne (n s) h, fun s => by by_contra c; linarith [p (not_le.mp c)]⟩

theorem ddiv_rounded (ha : finite a) (hb : finite b) (nb : real64 b ≠ 0) :
    Rounded64 (real64 a / real64 b) (ddiv a b) := by
  obtain ⟨form, dp⟩ := div_code ha hb (val_ne nb)
  rw [show ddiv a b = Float64.div a b from rfl]
  refine rounded_of_pack form ?_ ?_ ?_
  · rw [abs_div, (real64_code a).1, (real64_code b).1]
    exact nearest_quotient F dp
  · intro p
    have z : real64 a ≠ 0 := by rintro h; rw [h, zero_div] at p; exact lt_irrefl _ p
    rcases div_pos_iff.mp p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [decide_eq_false (mt (sign_iff z).mp (not_lt.mpr h1.le)),
        decide_eq_false (mt (sign_iff nb).mp (not_lt.mpr h2.le))]; rfl
    · rw [decide_eq_true ((sign_iff z).mpr h1), decide_eq_true ((sign_iff nb).mpr h2)]; rfl
  · intro p
    have z : real64 a ≠ 0 := by rintro h; rw [h, zero_div] at p; exact lt_irrefl _ p
    rcases div_neg_iff.mp p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [decide_eq_false (mt (sign_iff z).mp (not_lt.mpr h1.le)),
        decide_eq_true ((sign_iff nb).mpr h2)]; rfl
    · rw [decide_eq_true ((sign_iff z).mpr h1),
        decide_eq_false (mt (sign_iff nb).mp (not_lt.mpr h2.le))]; rfl

/-- The square root of a zero is that zero. That of a negative number is a NaN. -/
theorem dsqrt_rounded (ha : finite a) (pa : 0 ≤ real64 a) :
    Rounded64 (√(real64 a)) (dsqrt a) := by
  have root0 := Real.sqrt_nonneg (real64 a)
  rw [show dsqrt a = Float64.sqrt a from rfl]
  by_cases z : real64 a = 0
  · rw [sqrt_zero (code_zero.mp z), z, Real.sqrt_zero, ← z]
    exact rounded_self ha
  · have pos : 0 < real64 a := lt_of_le_of_ne pa (Ne.symm z)
    have sign : a.toNat < F.sign := not_le.mp (mt (sign_iff z).mp (not_lt.mpr pa))
    have ma := (real64_code a).1
    have na : a.toNat ≠ 0 := fun h => z (code_zero.mpr (by rw [h]; rfl))
    have fa : a.toNat < F.inf := by
      have := ha
      unfold finite at this
      rwa [Nat.mod_eq_of_lt sign] at this
    obtain ⟨form, cuts, fin⟩ := sqrt_code fa na
    rw [form] at fin
    generalize root F.n F.q a.toNat F.last = r at form cuts fin
    have n := nearest_sqrt F cuts fin.le
    rw [abs_of_pos pos, Nat.mod_eq_of_lt (show a.toNat < 2^63 from sign)] at ma
    refine rounded_of_pack (form.trans (pack_false F r)) ?_ (fun _ => rfl)
      (fun h => absurd h (not_lt.mpr root0))
    rw [abs_of_nonneg root0, ma]
    exact n

/-! The error of a result in range. An addition has no underflow. -/

theorem dadd_spec (ha : finite a) (hb : finite b) (r : |real64 a + real64 b| ≤ 2^1023) :
    finite (dadd a b) ∧
      |real64 (dadd a b) - (real64 a + real64 b)| ≤ |real64 a + real64 b|/2^53 := by
  have h := dadd_rounded ha hb
  exact ⟨h.finite r, h.error_int (h.finite r) (n := Float64.val a + Float64.val b) (by
    unfold real64; rw [Int.cast_add, add_div])⟩

theorem dsub_spec (ha : finite a) (hb : finite b) (r : |real64 a - real64 b| ≤ 2^1023) :
    finite (dsub a b) ∧
      |real64 (dsub a b) - (real64 a - real64 b)| ≤ |real64 a - real64 b|/2^53 := by
  have h := dsub_rounded ha hb
  exact ⟨h.finite r, h.error_int (h.finite r) (n := Float64.val a - Float64.val b) (by
    unfold real64; rw [Int.cast_sub, sub_div])⟩

theorem dmul_spec (ha : finite a) (hb : finite b) (r : |real64 a * real64 b| ≤ 2^1023) :
    finite (dmul a b) ∧
      |real64 (dmul a b) - real64 a * real64 b| ≤ |real64 a * real64 b|/2^53 + tiny := by
  have h := dmul_rounded ha hb
  exact ⟨h.finite r, h.error (h.finite r)⟩

theorem dfma_spec (ha : finite a) (hb : finite b) (hc : finite c)
    (r : |real64 a * real64 b + real64 c| ≤ 2^1023) : finite (dfma a b c) ∧
      |real64 (dfma a b c) - (real64 a * real64 b + real64 c)| ≤
        |real64 a * real64 b + real64 c|/2^53 + tiny := by
  have h := dfma_rounded ha hb hc
  exact ⟨h.finite r, h.error (h.finite r)⟩

theorem ddiv_spec (ha : finite a) (hb : finite b) (nb : real64 b ≠ 0)
    (r : |real64 a / real64 b| ≤ 2^1023) : finite (ddiv a b) ∧
      |real64 (ddiv a b) - real64 a / real64 b| ≤ |real64 a / real64 b|/2^53 + tiny := by
  have h := ddiv_rounded ha hb nb
  exact ⟨h.finite r, h.error (h.finite r)⟩

/-- A square root of a finite number never underflows or overflows. -/
theorem dsqrt_spec (ha : finite a) (h : 0 ≤ real64 a) : finite (dsqrt a) ∧
    |real64 (dsqrt a) - √(real64 a)| ≤ √(real64 a)/2^53 := by
  have r := dsqrt_rounded ha h
  have top : |real64 a| ≤ (2^512)^2 := by
    have := (rounded_self ha).finite_iff.mp ha
    rw [← pow_mul, show 512*2 = 1024 from rfl]
    have : (0:ℝ) < 2^970 := by positivity
    linarith
  have s0 := Real.sqrt_nonneg (real64 a)
  have s1 : √(real64 a) ≤ 2^512 := by
    rw [abs_of_nonneg h] at top
    exact Real.sqrt_le_iff.mpr ⟨by positivity, top⟩
  have f := r.finite (by
    rw [abs_of_nonneg s0]
    exact s1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  rcases h.eq_or_lt with z | p
  · rw [← z, Real.sqrt_zero] at r ⊢
    have := (r.exact finite_zero real64_zero.symm).2
    rw [this]
    simp
  · have least : (1/2^537)^2 ≤ real64 a := by
      have v : 0 < Float64.val a := by
        have : (0:ℝ) < Float64.val a := by
          unfold real64 at p
          exact (div_pos_iff_of_pos_right (by positivity)).mp p
        exact_mod_cast this
      have v : (1:ℝ) ≤ Float64.val a := by exact_mod_cast v
      unfold real64
      rw [div_pow, one_pow, ← pow_mul]
      gcongr
    have low : 1/2^537 ≤ √(real64 a) := Real.le_sqrt_of_sq_le least
    have e := r.error_normal f (by
      rw [abs_of_nonneg s0]
      refine le_trans ?_ low
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rwa [abs_of_nonneg s0] at e

/-! Sign operations, without a rounding. -/

theorem finite_dneg : finite (dneg a) ↔ finite a :=
  ⟨fun h => by
    have := finite_neg h
    rwa [show Float64.neg (dneg a) = a by
      unfold dneg Float64.neg; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]] at this,
    finite_neg⟩

theorem real64_dneg (a : W64) : real64 (dneg a) = -real64 a := real64_neg a

private theorem abs_code (a : W64) : (dabs a).toNat = a.toNat % 2^63 := by
  unfold dabs
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem finite_dabs : finite (dabs a) ↔ finite a := by
  rw [finite_code, finite_code, abs_code, Nat.mod_mod]

theorem real64_dabs (a : W64) : real64 (dabs a) = |real64 a| := by
  have m := (real64_code (dabs a)).1
  have p := (real64_code (dabs a)).2.1 (by rw [abs_code]; exact Nat.mod_lt _ (by decide))
  rw [abs_of_nonneg p, abs_code, Nat.mod_mod, ← (real64_code a).1] at m
  exact m

/-! Comparisons of finite words are comparisons of real numbers. `Float64.compare_nan` and
`Float64.compare_inf` have the other words: a NaN gives `false` everywhere. -/

private theorem real64_lt : Float64.val a < Float64.val b ↔ real64 a < real64 b := by
  rw [real64_unit, real64_unit, div_lt_div_iff_of_pos_right (two_pow_pos _), Int.cast_lt]

theorem dlt_iff (ha : finite a) (hb : finite b) : dlt a b = true ↔ real64 a < real64 b :=
  (Float64.lt_iff ha hb).trans real64_lt

theorem dle_iff (ha : finite a) (hb : finite b) : dle a b = true ↔ real64 a ≤ real64 b := by
  rw [← not_lt, ← real64_lt, not_lt]
  exact Float64.le_iff ha hb

theorem deq_iff (ha : finite a) (hb : finite b) : deq a b = true ↔ real64 a = real64 b := by
  rw [real64_unit, real64_unit, div_left_inj₀ (two_pow_pos _).ne', Int.cast_inj]
  exact Float64.eq_iff ha hb

/-! Exact results. -/

/-- **Sterbenz subtraction**, for operands of either sign. The two conditions say that the operands
have one sign and are within a factor of two. -/
theorem dsub_exact (ha : finite a) (hb : finite b) (h1 : |real64 a - real64 b| ≤ |real64 a|)
    (h2 : |real64 a - real64 b| ≤ |real64 b|) :
    finite (dsub a b) ∧ real64 (dsub a b) = real64 a - real64 b := by
  have cast (x : ℤ) : |(x:ℝ)/2^F.q| = (x.natAbs : ℝ)/2^F.q := abs_int x (two_pow_pos _)
  have e : real64 a - real64 b = ((Float64.val a - Float64.val b : ℤ) : ℝ)/2^F.q := by
    rw [real64_unit, real64_unit, Int.cast_sub, sub_div]
  rw [e, real64_unit, cast, cast, div_le_div_iff_of_pos_right (two_pow_pos _), Nat.cast_le] at h1 h2
  have fit : EFT.Fits F (Float64.val a - Float64.val b) := by
    obtain ⟨i, hi, vi⟩ := Float64.fits ha
    obtain ⟨j, hj, vj⟩ := Float64.fits hb
    obtain ⟨k, hk, vk⟩ := EFT.sterbenz F hi hj (by omega) (by omega)
    exact ⟨k, hk, by rw [vk, vi, vj]; unfold distance; omega⟩
  obtain ⟨f, v⟩ := (Float64.sub_result ha hb).exact fit
  exact ⟨f, by rw [e, real64_unit, ← v]; rfl⟩

theorem sterbenz (ha : finite a) (hb : finite b) (h1 : real64 b/2 ≤ real64 a)
    (h2 : real64 a ≤ 2*real64 b) :
    finite (dsub a b) ∧ real64 (dsub a b) = real64 a - real64 b := by
  have pb : 0 ≤ real64 b := by linarith
  have pa : 0 ≤ real64 a := by linarith
  refine dsub_exact ha hb ?_ ?_ <;> rw [abs_le, abs_of_nonneg (by assumption)] <;>
    constructor <;> linarith

/-- **A product with a power of two** is exact when the result is a normal number. -/
theorem dmul_pow (ha : finite a) (hb : finite b) {e : ℤ} (eb : real64 b = 2^e)
    (r : |real64 a * 2^e| ≤ 2^1023) (n : (2:ℝ)^(-1022:ℤ) ≤ |real64 a * 2^e| ∨ 0 ≤ e) :
    finite (dmul a b) ∧ real64 (dmul a b) = real64 a * 2^e := by
  have h := dmul_rounded ha hb
  rw [eb] at h
  have two : (2:ℝ) ≠ 0 := by norm_num
  obtain ⟨m, k, ea, hm, hk, -, -⟩ := mantissa ha
  refine h.exact_of (m := m) (e := k+e) (by rw [ea, zpow_add₀ two, mul_assoc]) hm.le ?_ r
  rcases n with n | n
  · by_contra c
    have small : |real64 a * 2^e| < 2^(-1022:ℤ) := by
      have p : (0:ℝ) < 2^(k+e) := by positivity
      have hm : |(m:ℝ)| < 2^(53:ℤ) := by
        rw [← Int.cast_abs]; exact_mod_cast hm
      have step : (2:ℝ)^(k+e) ≤ 2^(-1075:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [ea, mul_assoc, ← zpow_add₀ two, abs_mul, abs_of_pos p]
      calc |(m:ℝ)| * 2^(k+e) < 2^(53:ℤ) * 2^(k+e) := mul_lt_mul_of_pos_right hm p
        _ ≤ 2^(53:ℤ) * 2^(-1075:ℤ) := mul_le_mul_of_nonneg_left step (by positivity)
        _ = 2^(-1022:ℤ) := by rw [← zpow_add₀ two]; norm_num
    linarith
  · omega

/-- With underflow the error is at most `2^-1075`. This holds for every result in range. -/
theorem dmul_pow_error (ha : finite a) (hb : finite b) {e : ℤ} (eb : real64 b = 2^e)
    (r : |real64 a * 2^e| ≤ 2^1023) :
    finite (dmul a b) ∧ |real64 (dmul a b) - real64 a * 2^e| ≤ tiny := by
  have h := dmul_rounded ha hb
  rw [eb] at h
  refine ⟨h.finite r, ?_⟩
  by_cases n : (2:ℝ)^(-1022:ℤ) ≤ |real64 a * 2^e|
  · rw [(dmul_pow ha hb eb r (.inl n)).2, sub_self, abs_zero]
    exact tiny_pos.le
  · have two : (2:ℝ) ≠ 0 := by norm_num
    refine (h.error_pow (h.finite r) (e := -1021) le_rfl ((not_le.mp n).le.trans ?_)).trans (le_of_eq ?_)
    · exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rw [tiny, one_div, ← zpow_natCast, ← zpow_neg]; norm_num

end AsIfReal.Math64
