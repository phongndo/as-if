import AsIfReal.Math64.Ops
import AsIf.Float.Exact32

/-!
Conversions between binary64, binary32 and integers, and rounding to an integral value, as
statements about real numbers. `real` is the value of a binary32 word.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {a : W64} {x : W}

/-! From an integer. -/

theorem dofInteger_rounded (n : ℤ) (z : Bool) : Rounded64 n (dofInteger n z) := by
  have h := store_rounded (n*2^1074) z
  have e : ((n*2^1074 : ℤ) : ℝ)/2^1074 = n := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _ (two_pow_pos _).ne']
  rwa [e] at h

theorem dofInteger_exact {n : ℤ} (h : |n| ≤ 2^53) (z : Bool) :
    finite (dofInteger n z) ∧ real64 (dofInteger n z) = n := by
  refine (dofInteger_rounded n z).exact_of (m := n) (e := 0) (by simp) h (by norm_num) ?_
  have : |(n:ℝ)| ≤ 2^53 := by rw [← Int.cast_abs]; exact_mod_cast h
  exact this.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `(double)i` for each integer type. The ones of 32 bits are exact, and every result is finite. -/
theorem i64d_rounded (i : W64) : Rounded64 i.toInt (i64d i) := dofInteger_rounded _ _

theorem u64d_rounded (i : W64) : Rounded64 i.toNat (u64d i) := dofInteger_rounded i.toNat _

theorem i64d_finite (i : W64) : finite (i64d i) := by
  refine (i64d_rounded i).finite ?_
  have h := BitVec.toInt_lt (x := i)
  have l := BitVec.le_toInt (x := i)
  have : |i.toInt| ≤ 2^63 := by rw [abs_le]; constructor <;> omega
  have : |(i.toInt:ℝ)| ≤ 2^63 := by rw [← Int.cast_abs]; exact_mod_cast this
  exact this.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem u64d_finite (i : W64) : finite (u64d i) := by
  refine (u64d_rounded i).finite ?_
  have : (i.toNat:ℝ) ≤ 2^64 := by exact_mod_cast i.isLt.le
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact this.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem i64d_exact {i : W64} (h : |i.toInt| ≤ 2^53) :
    finite (i64d i) ∧ real64 (i64d i) = i.toInt := dofInteger_exact h _

theorem u64d_exact {i : W64} (h : i.toNat ≤ 2^53) :
    finite (u64d i) ∧ real64 (u64d i) = i.toNat := by
  have := dofInteger_exact (n := i.toNat) (by rw [abs_of_nonneg (by omega)]; exact_mod_cast h) false
  rwa [Int.cast_natCast] at this

theorem i32d_exact (i : W) : finite (i32d i) ∧ real64 (i32d i) = i.toInt := by
  refine dofInteger_exact ?_ _
  have h := BitVec.toInt_lt (x := i)
  have l := BitVec.le_toInt (x := i)
  rw [abs_le]; constructor <;> omega

theorem u32d_exact (i : W) : finite (u32d i) ∧ real64 (u32d i) = i.toNat := by
  have := i.isLt
  have := dofInteger_exact (n := i.toNat) (by rw [abs_of_nonneg (by omega)]; omega) false
  rwa [Int.cast_natCast] at this

/-! To an integral value. -/

/-- Rounding of a real number toward zero. -/
noncomputable def truncate (v : ℝ) : ℤ := if 0 ≤ v then ⌊v⌋ else ⌈v⌉

private theorem tdiv_real (x : ℤ) {d : ℕ} (hd : 0 < d) : x.tdiv d = truncate ((x:ℝ)/d) := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have pd : (0:ℤ) < d := by exact_mod_cast hd
  unfold truncate
  split_ifs with h
  · have hx : 0 ≤ x := by
      by_contra n
      have : (x:ℝ) < 0 := by exact_mod_cast not_le.mp n
      exact absurd h (not_le.mpr (div_neg_of_neg_of_pos this p))
    rw [Int.tdiv_eq_ediv_of_nonneg hx, eq_comm, Int.floor_eq_iff, le_div_iff₀ p, div_lt_iff₀ p]
    have a := Int.ediv_mul_le x pd.ne'
    have b := Int.lt_ediv_add_one_mul_self x pd
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · have hx : x < 0 := by
      by_contra n
      have : (0:ℝ) ≤ x := by exact_mod_cast not_lt.mp n
      exact h (div_nonneg this p.le)
    rw [← neg_neg x, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega), eq_comm, Int.ceil_eq_iff,
      lt_div_iff₀ p, div_le_iff₀ p]
    have a := Int.ediv_mul_le (-x) pd.ne'
    have b := Int.lt_ediv_add_one_mul_self (-x) pd
    generalize -x / (d:ℤ) = q at *
    have a : (q:ℝ)*d ≤ -x := by exact_mod_cast a
    have b : (-x:ℝ) < (q+1)*d := by exact_mod_cast b
    push_cast
    constructor <;> linarith

private theorem ediv_real (x : ℤ) {d : ℕ} (hd : 0 < d) : x / d = ⌊(x:ℝ)/d⌋ := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have pd : (0:ℤ) < d := by exact_mod_cast hd
  rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ p, div_lt_iff₀ p]
  have a := Int.ediv_mul_le x pd.ne'
  have b := Int.lt_ediv_add_one_mul_self x pd
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

private theorem nearestInt_real (x : ℤ) {d : ℕ} (hd : 0 < d) :
    |(x:ℝ)/d - nearestInt x d| ≤ 1/2 ∧ (|(x:ℝ)/d - nearestInt x d| = 1/2 → nearestInt x d % 2 = 0) := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have pd : (0:ℤ) < d := by exact_mod_cast hd
  have key : 2*|x - nearestInt x d * d| ≤ d ∧
      (2*|x - nearestInt x d * d| = d → nearestInt x d % 2 = 0) := by
    have e := Int.emod_add_mul_ediv x d
    have l := Int.emod_nonneg x pd.ne'
    have u := Int.emod_lt_of_pos x pd
    unfold nearestInt
    dsimp only
    generalize x % (d:ℤ) = r at *
    generalize x / (d:ℤ) = q at *
    split_ifs with h
    · rw [show x - (q+1)*d = r - d by rw [← e]; ring, abs_of_nonpos (by omega)]
      constructor
      · rcases h with h | h <;> omega
      · intro g; rcases h with h | h <;> omega
    · rw [show x - q*d = r by rw [← e]; ring, abs_of_nonneg l]
      constructor <;> omega
  have e : |(x:ℝ)/d - nearestInt x d| = (|x - nearestInt x d * d| : ℤ)/d := by
    rw [Int.cast_abs, ← abs_of_pos p, ← abs_div, abs_of_pos p]
    congr 1
    push_cast
    field_simp
  have k1 : (2:ℝ)*(|x - nearestInt x d * d| : ℤ) ≤ d := by exact_mod_cast key.1
  rw [e]
  refine ⟨by rw [div_le_div_iff₀ p (by norm_num)]; linarith, fun h => key.2 ?_⟩
  rw [div_eq_div_iff p.ne' (by norm_num)] at h
  have : (2:ℝ)*(|x - nearestInt x d * d| : ℤ) = d := by linarith
  exact_mod_cast this

/-- An integer closer than 1 to a finite word is itself the value of a word. -/
private theorem integral_exact (ha : finite a) {n : ℤ} (near : |real64 a - n| < 1) (z : Bool) :
    finite (dofInteger n z) ∧ real64 (dofInteger n z) = n := by
  obtain ⟨m, e, ea, hm, -, -, -⟩ := mantissa ha
  rcases le_or_gt 0 e with pos | neg
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k := ⟨e.toNat, by omega⟩
    have i : real64 a = ((m*2^k : ℤ) : ℝ) := by rw [ea, zpow_natCast]; push_cast; rfl
    have : n = m*2^k := by
      rw [i, ← Int.cast_sub, ← Int.cast_abs] at near
      have : |m*2^k - n| < 1 := by exact_mod_cast near
      have := Int.abs_lt_one_iff.mp this
      omega
    exact (dofInteger_rounded n z).exact ha (by rw [i, this])
  · refine dofInteger_exact ?_ z
    have hm : |(m:ℝ)| ≤ 2^53 - 1 := by
      have : |m| ≤ 2^53 - 1 := by omega
      rw [← Int.cast_abs]; exact_mod_cast this
    have h : |real64 a| ≤ 2^53 - 1 := by
      have p : (2:ℝ)^e ≤ 1 := by
        rw [← zpow_zero (2:ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) neg.le
      rw [ea, abs_mul, abs_of_pos (zpow_pos (show (0:ℝ) < 2 by norm_num) e)]
      exact (mul_le_of_le_one_right (abs_nonneg _) p).trans hm
    have : |(n:ℝ)| < 2^53 := by
      have := abs_sub_abs_le_abs_sub (n:ℝ) (real64 a)
      rw [abs_sub_comm] at this
      linarith
    rw [← Int.cast_abs] at this
    have : |n| < 2^53 := by exact_mod_cast this
    exact this.le

private theorem dintegral_eq (ha : finite a) (f : ℤ → ℤ) :
    dintegral f a = dofInteger (f (Float64.val a)) (decide (F.sign ≤ a.toNat)) := by
  unfold dintegral
  exact ite_eq_left ha

private theorem real64_nat (a : W64) : real64 a = (Float64.val a : ℝ)/(2^F.q : ℕ) := by
  rw [real64_unit, Nat.cast_pow, Nat.cast_ofNat]

private theorem unit_pos : 0 < 2^F.q := EFT.Product.positive F

/-- **`rint`**: the nearest integer, and the even one in the middle of two. -/
theorem drint_spec (ha : finite a) : ∃ n : ℤ, finite (drint a) ∧ real64 (drint a) = n ∧
    |real64 a - n| ≤ 1/2 ∧ (|real64 a - n| = 1/2 → n % 2 = 0) := by
  have h := nearestInt_real (Float64.val a) unit_pos
  rw [← real64_nat] at h
  have e := integral_exact ha (lt_of_le_of_lt h.1 (by norm_num)) (decide (F.sign ≤ a.toNat))
  have d : drint a = _ := dintegral_eq ha _
  rw [d]
  exact ⟨_, e.1, e.2, h.1, h.2⟩

theorem dfloor_spec (ha : finite a) : finite (dfloor a) ∧ real64 (dfloor a) = ⌊real64 a⌋ := by
  have h := ediv_real (Float64.val a) unit_pos
  rw [← real64_nat] at h
  have d : dfloor a = _ := dintegral_eq ha _
  rw [d, ← h]
  refine integral_exact ha ?_ _
  have := Int.floor_le (real64 a)
  have := Int.lt_floor_add_one (real64 a)
  change |real64 a - ((Float64.val a / ((2^F.q : ℕ) : ℤ) : ℤ) : ℝ)| < 1
  rw [h, abs_lt]
  constructor <;> linarith

theorem truncate_near (v : ℝ) : |v - truncate v| < 1 := by
  unfold truncate
  rw [abs_lt]
  split_ifs
  · have := Int.floor_le v
    have := Int.lt_floor_add_one v
    constructor <;> linarith
  · have := Int.le_ceil v
    have := Int.ceil_lt_add_one v
    constructor <;> linarith

theorem truncate_int (n : ℤ) : truncate (n:ℝ) = n := by unfold truncate; split_ifs <;> simp

private theorem tdiv_eq (a : W64) : (Float64.val a).tdiv (2^1074) = truncate (real64 a) := by
  rw [real64_nat, ← tdiv_real _ unit_pos]
  rfl

theorem dtrunc_spec (ha : finite a) :
    finite (dtrunc a) ∧ real64 (dtrunc a) = truncate (real64 a) := by
  have d : dtrunc a = _ := dintegral_eq ha _
  rw [d, tdiv_eq]
  exact integral_exact ha (truncate_near _) _

/-! To an integer. The model reduces a value out of range, and C has no meaning for it. -/

theorem d2i64_spec (lo : -2^63 ≤ truncate (real64 a)) (hi : truncate (real64 a) < 2^63) :
    (d2i64 a).toInt = truncate (real64 a) := by
  unfold d2i64
  rw [tdiv_eq, BitVec.toInt_ofInt]
  generalize truncate (real64 a) = n at *
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem d2i32_spec (lo : -2^31 ≤ truncate (real64 a)) (hi : truncate (real64 a) < 2^31) :
    (d2i32 a).toInt = truncate (real64 a) := by
  unfold d2i32
  rw [tdiv_eq, BitVec.toInt_ofInt]
  generalize truncate (real64 a) = n at *
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- A word with an integral value, such as a result of `drint`. -/
theorem d2i64_int {n : ℤ} (h : real64 a = n) (lo : -2^63 ≤ n) (hi : n < 2^63) :
    (d2i64 a).toInt = n := by
  have e : truncate (real64 a) = n := by rw [h, truncate_int]
  rw [d2i64_spec (by rwa [e]) (by rwa [e]), e]

theorem d2i32_int {n : ℤ} (h : real64 a = n) (lo : -2^31 ≤ n) (hi : n < 2^31) :
    (d2i32 a).toInt = n := by
  have e : truncate (real64 a) = n := by rw [h, truncate_int]
  rw [d2i32_spec (by rwa [e]) (by rwa [e]), e]

/-! Between the two formats. -/

/-- **`(double)x` is exact** for a finite binary32 word. -/
theorem f2d_exact (hx : EFT.Lane.finite x) : finite (f2d x) ∧ real64 (f2d x) = real x := by
  have form : f2d x = Float64.store (EFT.Lane.val x * (2^(1074-149) : ℕ))
      (decide (EFT.Lane.F.sign ≤ x.toNat)) := by
    unfold f2d
    rw [EFT.Lane.read_val hx]
    rfl
  have two : (2:ℝ) ≠ 0 := by norm_num
  have h := store_rounded (EFT.Lane.val x * (2^(1074-149) : ℕ)) (decide (EFT.Lane.F.sign ≤ x.toNat))
  have e : ((EFT.Lane.val x * (2^(1074-149) : ℕ) : ℤ) : ℝ)/2^1074 = real x := by
    unfold real
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
      show (2:ℝ)^1074 = 2^149*2^(1074-149) by rw [← pow_add],
      mul_div_mul_right _ _ (two_pow_pos _).ne']
  rw [e, ← form] at h
  obtain ⟨m, s, v, hm, -, hs⟩ := EFT.Lane.mantissa hx
  have key (k : ℤ) (hk : |k| ≤ 2^24) (ek : EFT.Lane.val x = k*2^s) :
      finite (f2d x) ∧ real64 (f2d x) = real x := by
    have form : real x = k*2^((s:ℤ)-149) := by
      unfold real
      rw [ek, zpow_sub₀ two, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        mul_div_assoc]
      norm_cast
    refine h.exact_of form (hk.trans (by norm_num)) (by omega) ?_
    have hk : |(k:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs]; exact_mod_cast hk
    have p : (0:ℝ) < 2^((s:ℤ)-149) := by positivity
    rw [form, abs_mul, abs_of_pos p]
    calc _ ≤ (2:ℝ)^24*2^(104:ℤ) := mul_le_mul hk
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) p.le (by positivity)
      _ = 2^128 := by rw [show (104:ℤ) = (104:ℕ) from rfl, zpow_natCast, ← pow_add]
      _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rcases le_total 0 (EFT.Lane.val x) with p | n
  · exact key m (by rw [abs_of_nonneg (by omega)]; omega) (by
      have : ((m*2^s : ℕ) : ℤ) = m*2^s := by push_cast; rfl
      rw [← this, ← v]; omega)
  · exact key (-m) (by rw [abs_neg, abs_of_nonneg (by omega)]; omega) (by
      have : ((m*2^s : ℕ) : ℤ) = m*2^s := by push_cast; rfl
      rw [neg_mul, ← this, ← v]; omega)

/-- Zeros keep their sign, infinities too, and a NaN gives the word `0x7ff8000000000000`. -/
theorem f2d_special : f2d 0#32 = 0#64 ∧ f2d 0x80000000#32 = 0x8000000000000000#64 ∧
    f2d 0x7f800000#32 = posInf ∧ f2d 0xff800000#32 = negInf := by decide +kernel

theorem f2d_nan (h : 0x7f800000 < x.toNat % 2^31) : f2d x = 0x7ff8000000000000#64 := by
  have : Fused.read .binary32 x.toNat = .nan := by
    unfold Fused.read
    dsimp only
    exact ite_eq_left h
  unfold f2d
  rw [this]

/-- **`(float)a` is one rounding** of the value to binary32. The sign bit is the one of `a`, also for
a zero result. -/
theorem d2f_code (ha : finite a) :
    Nearest .binary32 |real64 a| ((d2f a).toNat % 2^31) ∧
      (2^31 ≤ (d2f a).toNat ↔ 2^63 ≤ a.toNat) := by
  have n := nearest_round .binary32 (show 0 < 2^(1074-149) from Nat.pow_pos (by decide))
    (Float64.val a).natAbs
  have e : (((Float64.val a).natAbs : ℕ) : ℝ)/((2^(1074-149) : ℕ)*2^Format.binary32.q) = |real64 a| := by
    rw [real64_unit, abs_div, abs_of_pos (two_pow_pos _), Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow,
      Nat.cast_ofNat, show Format.binary32.q = 149 from rfl, ← pow_add]
    rfl
  rw [e] at n
  have sign : Fused.negative (Float64.val a) (decide (F.sign ≤ a.toNat)) = decide (F.sign ≤ a.toNat) := by
    obtain ⟨-, p, q⟩ := real64_code a
    unfold Fused.negative
    rcases lt_trichotomy (Float64.val a) 0 with c | c | c
    · have : real64 a < 0 := by
        rw [real64_unit]; exact div_neg_of_neg_of_pos (by exact_mod_cast c) (two_pow_pos _)
      have : F.sign ≤ a.toNat := by by_contra k; linarith [p (not_le.mp k)]
      simp [c, this]
    · simp [c]
    · have : 0 < real64 a := by
        rw [real64_unit]; exact div_pos (by exact_mod_cast c) (two_pow_pos _)
      have : ¬ F.sign ≤ a.toNat := fun k => by linarith [q k]
      simp [c.le, c.ne', this]
  have form : (d2f a).toNat = Format.binary32.pack (decide (F.sign ≤ a.toNat))
      (round .binary32 (2^(1074-149)) (Float64.val a).natAbs) := by
    unfold d2f
    rw [show Fused.read .binary64 a.toNat = _ from Float64.read_val ha]
    dsimp only
    rw [sign, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have b := n.1
    have r := Format.binary32.room
    have two : Format.binary32.sign + Format.binary32.sign = 2^32 := by decide
    unfold Format.pack
    split <;> omega
  have lt := lt_of_le_of_lt n.1 Format.binary32.room
  obtain ⟨m, s⟩ := Format.packed (decide (F.sign ≤ a.toNat)) lt
  rw [← form] at m s
  have m : (d2f a).toNat % 2^31 = _ := m
  exact ⟨by rw [m]; exact n, decide_eq_decide.mp s⟩

theorem d2f_rounds (ha : finite a) (ne : real64 a ≠ 0) : Rounds32 (real64 a) (d2f a) := by
  obtain ⟨n, s⟩ := d2f_code ha
  obtain ⟨-, p, q⟩ := real64_code a
  have lt := (d2f a).isLt
  rcases lt_or_gt_of_ne ne with c | c
  · have h : 2^63 ≤ a.toNat := by by_contra k; linarith [p (not_le.mp k)]
    have h := s.mpr h
    refine .inr ⟨c, h, ?_⟩
    rw [abs_of_neg c] at n
    have e : (d2f a).toNat % 2^31 = (d2f a).toNat - 2^31 := by omega
    rwa [e] at n
  · have h : ¬ 2^63 ≤ a.toNat := fun k => by linarith [q k]
    have h := mt s.mp h
    refine .inl ⟨c, ?_⟩
    rwa [abs_of_pos c, Nat.mod_eq_of_lt (not_le.mp h)] at n

theorem d2f_special : d2f 0#64 = 0#32 ∧ d2f 0x8000000000000000#64 = 0x80000000#32 ∧
    d2f posInf = 0x7f800000#32 ∧ d2f negInf = 0xff800000#32 := by decide +kernel

theorem d2f_nan (h : isNaN a) : d2f a = 0x7fc00000#32 := by
  unfold d2f
  rw [show Fused.read .binary64 a.toNat = .nan from read_nan h]

end AsIfReal.Math64
