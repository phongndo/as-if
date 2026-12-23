import AsIf.Math64.Powf
import AsIfReal.Math64.Convert
import AsIfReal.Math64.ExpCore
import AsIfReal.Math64.LogCore
import AsIfReal.Math64.PowfNear

/-!
The fast path of `powf`, `kernels/math64/powf.h`, as real numbers: `t` is within `2^-51` of
`y * log x`, and `asif_m64_exp_near t` is within `2^-44` of `exp t`, both relative.
-/

namespace AsIfReal.Math64.PowfFast
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- `exp` of two close numbers. -/
theorem exp_close {s t d : ℝ} (h : |s - t| ≤ d) (d1 : d ≤ 1) :
    |exp s - exp t| ≤ (d + d^2) * exp t := by
  have q := abs_exp_sub_one_sub_id_le (h.trans d1)
  have sq : (s - t)^2 ≤ d^2 := by rw [← sq_abs]; gcongr
  have e : exp s - exp t = (exp (s - t) - 1) * exp t := by
    rw [sub_mul, ← exp_add, sub_add_cancel, one_mul]
  rw [e, abs_mul, abs_of_pos (exp_pos t)]
  gcongr
  calc |exp (s - t) - 1| = |(exp (s - t) - 1 - (s - t)) + (s - t)| := by congr 1; ring
    _ ≤ (s - t)^2 + |s - t| := (abs_add_le _ _).trans (by gcongr)
    _ ≤ _ := by linarith

/-! The constants. -/

theorem scale_const : finite 0x40671547652b82fe#64 ∧
    184.6649 ≤ real64 0x40671547652b82fe#64 ∧ real64 0x40671547652b82fe#64 ≤ 184.665 ∧
    |real64 0x40671547652b82fe#64 * (log 2/128) - 1| ≤ 1/2^50 := by
  have c : real64 0x40671547652b82fe#64 = 0x171547652b82fe/2^45 := by
    rw [ExpCore.const (m := 0x171547652b82fe) (k := 1029) (n := 45) (by decide +kernel)
      (by norm_num)]
    norm_num
  have l := abs_le.mp ExpTable.ln2_near
  unfold ExpTable.ln2 at l
  rw [c]
  refine ⟨by unfold finite; decide, by norm_num, by norm_num, abs_le.mpr ?_⟩
  norm_num at l ⊢
  constructor <;> linarith [l.1, l.2]

theorem step_const : finite 0x3f762e42fefa39ef#64 ∧
    |real64 0x3f762e42fefa39ef#64 - log 2/128| ≤ 1/2^60 := by
  have c : real64 0x3f762e42fefa39ef#64 = 0x162e42fefa39ef/2^60 := by
    rw [ExpCore.const (m := 0x162e42fefa39ef) (k := 1014) (n := 60) (by decide +kernel)
      (by norm_num)]
    norm_num
  have l := abs_le.mp ExpTable.ln2_near
  unfold ExpTable.ln2 at l
  rw [c]
  refine ⟨by unfold finite; decide, abs_le.mpr ?_⟩
  norm_num at l ⊢
  constructor <;> linarith [l.1, l.2]

/-! The exponential. -/

/-- The reduction `t = n * log 2/128 + r`. -/
theorem reduce {t : W64} (ft : finite t) (h : |real64 t| ≤ 104) :
    let k := drint (dmul t 0x40671547652b82fe#64)
    let r := dfma k (dneg 0x3f762e42fefa39ef#64) t
    ∃ n : ℤ, (d2i32 k).toInt = n ∧ |(n:ℝ)| ≤ 19300 ∧ finite r ∧ |real64 r| ≤ 0.00271 ∧
      |real64 r - (real64 t - n * (log 2/128))| ≤ 1/2^45 := by
  dsimp only
  obtain ⟨fc, c1, c2, c3⟩ := scale_const
  obtain ⟨fl, l1⟩ := step_const
  have T := tiny_le (k := 300) (by norm_num)
  have b1 : |real64 t * real64 0x40671547652b82fe#64| ≤ 19206 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ real64 0x40671547652b82fe#64)]
    refine (mul_le_mul h c2 (by linarith) (by norm_num)).trans ?_
    norm_num
  have big : (2:ℝ)^20 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fq, eq⟩ := dmul_spec ft fc (b1.trans (le_trans (by norm_num) big))
  obtain ⟨n, fk, hk, near, -⟩ := drint_spec fq
  have eq : |real64 (dmul t 0x40671547652b82fe#64) - real64 t * real64 0x40671547652b82fe#64| ≤
      1/2^30 := by
    refine eq.trans ((add_le_add (div_le_div_of_nonneg_right b1 (by positivity)) T).trans ?_)
    norm_num
  generalize real64 (dmul t 0x40671547652b82fe#64) = q at *
  generalize dmul t 0x40671547652b82fe#64 = w at *
  have eq := abs_le.mp eq
  have near := abs_le.mp near
  have b := abs_le.mp b1
  have hn : |(n:ℝ)| ≤ 19300 := by
    rw [abs_le]
    norm_num at eq near b ⊢
    constructor <;> linarith [eq.1, eq.2, near.1, near.2, b.1, b.2]
  have nz : -2^31 ≤ n ∧ n < 2^31 := by
    have := abs_le.mp hn
    constructor
    · have : ((-2^31 : ℤ) : ℝ) ≤ n := by push_cast; linarith [this.1]
      exact_mod_cast this
    · have : (n:ℝ) < ((2^31 : ℤ) : ℝ) := by push_cast; linarith [this.2]
      exact_mod_cast this
  refine ⟨n, d2i32_int hk nz.1 nz.2, hn, ?_⟩
  -- The exact remainder.
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = real64 t - n * (log 2/128) := ⟨_, rfl⟩
  have small : |ρ| ≤ 0.0027078 := by
    have e : ρ * real64 0x40671547652b82fe#64 = (real64 t * real64 0x40671547652b82fe#64 - q) +
        (q - n) - n * (real64 0x40671547652b82fe#64 * (log 2/128) - 1) := by rw [hρ]; ring
    have m : |n * (real64 0x40671547652b82fe#64 * (log 2/128) - 1)| ≤ 19300 * (1/2^50) := by
      rw [abs_mul]; gcongr
    have m := abs_le.mp m
    have p : |ρ * real64 0x40671547652b82fe#64| ≤ 0.500001 := by
      rw [e, abs_le]
      norm_num at m eq near ⊢
      constructor <;> linarith [m.1, m.2, eq.1, eq.2, near.1, near.2]
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ real64 0x40671547652b82fe#64)] at p
    have : |ρ| * 184.6649 ≤ 0.500001 := le_trans (by gcongr) p
    norm_num at this ⊢
    linarith
  have x1 : |real64 (drint w) * real64 (dneg 0x3f762e42fefa39ef#64) + real64 t - ρ| ≤
      19300 * (1/2^60) := by
    rw [hk, real64_dneg, hρ, show (n:ℝ) * -real64 0x3f762e42fefa39ef#64 + real64 t -
      (real64 t - n * (log 2/128)) = -(n * (real64 0x3f762e42fefa39ef#64 - log 2/128)) by ring,
      abs_neg, abs_mul]
    gcongr
  have x2 := ExpCore.size_near x1 small
  obtain ⟨fr, er⟩ := dfma_spec fk (finite_dneg.mpr fl) ft
    (x2.trans (le_trans (by norm_num) big))
  have er := er.trans ((add_le_add (div_le_div_of_nonneg_right x2 (by positivity)) T).trans
    (show _ ≤ (1:ℝ)/2^54 by norm_num))
  have total := ExpCore.near_trans er x1
  refine ⟨fr, (ExpCore.size_near total small).trans (by norm_num), ?_⟩
  rw [← hρ]
  exact total.trans (by norm_num)

/-- The table index and the exponent. -/
theorem split_word {w : W} {n : ℤ} (h : w.toInt = n) (lo : -19300 ≤ n) (hi : n ≤ 19300) :
    ((w &&& 127#32).toNat : ℤ) = n % 128 ∧ (w &&& 127#32).toNat < 128 ∧
      ((BitVec.signExtend 64 (w.sshiftRight 7 + 1023#32)).toNat : ℤ) = n / 128 + 1023 := by
  have a : (w &&& 127#32).toNat = w.toNat % 128 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 7
  have t := BitVec.toInt_eq_toNat_cond w
  have l := w.isLt
  have s : (w.sshiftRight 7).toInt = n / 128 := by
    rw [BitVec.toInt_sshiftRight, h, Int.shiftRight_eq_div_pow]; rfl
  have c : (1023#32).toInt = 1023 := by decide
  have e : (BitVec.signExtend 64 (w.sshiftRight 7 + 1023#32)).toInt = n / 128 + 1023 := by
    rw [BitVec.toInt_signExtend_of_le (by decide),
      AsIf.Math64.PowfNear.add_int (by omega) (by omega), s, c]
  refine ⟨?_, by omega, ?_⟩
  · rw [a, ← h, t]; split <;> omega
  · have t := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 (w.sshiftRight 7 + 1023#32))
    have l := (BitVec.signExtend 64 (w.sshiftRight 7 + 1023#32)).isLt
    rw [e] at t
    split at t <;> omega

/-- `2^(j/128)` for the index of a table. -/
theorem entry_range {j : ℕ} (h : j < 128) :
    1 ≤ (2:ℝ)^((j:ℝ)/128) ∧ (2:ℝ)^((j:ℝ)/128) ≤ 2 := by
  have : (j:ℝ) ≤ 128 := by exact_mod_cast h.le
  constructor
  · exact one_le_rpow (by norm_num) (by positivity)
  · calc (2:ℝ)^((j:ℝ)/128) ≤ 2^(1:ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one (by norm_num)]; exact this)
      _ = 2 := rpow_one 2

/-- **`asif_m64_exp_near`.** -/
theorem exp_near_spec {t : W64} (ft : finite t) (h : |real64 t| ≤ 104) :
    finite (asif_m64_exp_near t) ∧ 0 < real64 (asif_m64_exp_near t) ∧
      |real64 (asif_m64_exp_near t) - exp (real64 t)| ≤ 1/2^44 * exp (real64 t) := by
  obtain ⟨n, hn, n1, fr, r1, r2⟩ := reduce ft h
  unfold asif_m64_exp_near
  dsimp only at fr r1 r2 hn ⊢
  generalize dfma (drint (dmul t 0x40671547652b82fe#64)) (dneg 0x3f762e42fefa39ef#64) t = r at *
  generalize d2i32 (drint (dmul t 0x40671547652b82fe#64)) = w at *
  have n2 : -19300 ≤ n ∧ n ≤ 19300 := by
    have := abs_le.mp n1
    constructor
    · have : ((-19300 : ℤ) : ℝ) ≤ n := by push_cast; exact this.1
      exact_mod_cast this
    · have : (n:ℝ) ≤ ((19300 : ℤ) : ℝ) := by push_cast; exact this.2
      exact_mod_cast this
  obtain ⟨j1, j2, e1⟩ := split_word hn n2.1 n2.2
  have z : real64 0x0000000000000000#64 = 0 := real64_zero
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ExpCore.core_spec fr finite_zero r1
    (by rw [z, abs_zero]; positivity) j2
  rw [z, add_zero] at h4
  obtain ⟨fp, vp⟩ := real64_pow (j := BitVec.signExtend 64 (w.sshiftRight 7 + 1023#32))
    (by omega) (by omega)
  rw [e1, add_sub_cancel_right] at vp
  generalize BitVec.signExtend 64 (w.sshiftRight 7 + 1023#32) <<< 52 = b at *
  obtain ⟨T1, T2⟩ := entry_range j2
  generalize asif_m64_exp_core r 0x0000000000000000#64 (w &&& 127#32) = p at *
  -- The exact value.
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = real64 t - n * (log 2/128) := ⟨_, rfl⟩
  rw [← hρ] at r2
  have value : exp (real64 t) =
      (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) * exp ρ * 2^(n/128) := by
    have s : (n:ℝ) = 128 * ((n/128 : ℤ) : ℝ) + ((w &&& 127#32).toNat : ℝ) := by
      have : n = 128 * (n/128) + ((w &&& 127#32).toNat : ℤ) := by omega
      exact_mod_cast this
    rw [rpow_def_of_pos (by norm_num), ← exp_add, ← rpow_intCast, rpow_def_of_pos (by norm_num),
      ← exp_add, hρ]
    congr 1
    rw [s]
    ring
  have ρ1 : |ρ| ≤ 0.0028 := by
    have := ExpCore.size_near (by rwa [abs_sub_comm] at r2 : |ρ - real64 r| ≤ 1/2^45) r1
    exact this.trans (by norm_num)
  have E0 : 0.99 ≤ exp ρ := by
    have := add_one_le_exp ρ
    linarith [(abs_le.mp ρ1).1]
  have m := exp_close r2 (by norm_num)
  generalize (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) = T at *
  obtain ⟨P, hP⟩ : ∃ P, P = T * exp ρ := ⟨_, rfl⟩
  have TP : T * 0.99 ≤ P := by rw [hP]; gcongr
  have P0 : 0.99 ≤ P := by norm_num at TP ⊢; linarith
  have m2 : |T * exp (real64 r) - P| ≤ (1/2^45 + (1/2^45)^2) * P := by
    rw [hP, ← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ T)]
    calc T * _ ≤ T * ((1/2^45 + (1/2^45)^2) * exp ρ) := by gcongr
      _ = _ := by ring
  have m3 : |real64 p.hi + real64 p.lo - T * exp (real64 r)| ≤ 17/2^74 * 2 * P := by
    refine h4.trans ?_
    have : T ≤ 2 * P := by norm_num at TP; linarith
    calc 17/2^74 * T ≤ 17/2^74 * (2 * P) := by gcongr
      _ = _ := by ring
  have m4 := ExpCore.near_trans m3 m2
  have big : (2:ℝ)^20 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have s1 : |real64 p.hi + real64 p.lo| ≤ 2.1 := by
    have := abs_le.mp h3
    rw [abs_le]
    norm_num at this h1 h2 ⊢
    constructor <;> linarith [this.1, this.2]
  obtain ⟨fs, es⟩ := dadd_spec f1 f2 (s1.trans (le_trans (by norm_num) big))
  have es : |real64 (dadd p.hi p.lo) - (real64 p.hi + real64 p.lo)| ≤ 2.2/2^53 * P := by
    refine es.trans ?_
    refine (div_le_div_of_nonneg_right s1 (by positivity)).trans ?_
    calc (2.1:ℝ)/2^53 ≤ 2.2/2^53 * 0.99 := by norm_num
      _ ≤ 2.2/2^53 * P := by gcongr
  have m5 := ExpCore.near_trans es m4
  have m6 : |real64 (dadd p.hi p.lo) - P| ≤ 1/2^44 * P := by
    refine m5.trans ?_
    rw [← add_mul, ← add_mul]
    gcongr
    norm_num
  have s0 : 0.98 ≤ real64 (dadd p.hi p.lo) := by
    have := (abs_le.mp m6).1
    norm_num at this P0 ⊢
    linarith
  have s2 : real64 (dadd p.hi p.lo) ≤ 4 := by
    have a := (abs_le.mp es).2
    have b := (abs_le.mp m4).2
    have c := (abs_le.mp s1).2
    have d := (abs_le.mp m6).2
    have : P ≤ 3 := by
      have := (abs_le.mp m4).1
      norm_num at this c ⊢
      linarith
    norm_num at a c this ⊢
    linarith
  generalize dadd p.hi p.lo = s at *
  have q0 : (0:ℝ) < 2^(n/128) := by positivity
  have e2 : -151 ≤ n/128 ∧ n/128 ≤ 151 := by omega
  have q1 : (2:ℝ)^(n/128) ≤ 2^151 := by
    calc (2:ℝ)^(n/128) ≤ 2^(151:ℤ) := zpow_le_zpow_right₀ (by norm_num) e2.2
      _ = _ := by norm_cast
  have q2 : (2:ℝ)^(-151:ℤ) ≤ 2^(n/128) := zpow_le_zpow_right₀ (by norm_num) e2.1
  have pos : 0 < real64 s * 2^(n/128) := by
    have : 0 < real64 s := by linarith
    positivity
  obtain ⟨fd, ed⟩ := dmul_pow fs fp vp
    (by
      rw [abs_of_pos pos]
      calc real64 s * 2^(n/128) ≤ 4 * 2^151 := by gcongr
        _ ≤ 2^160 := by norm_num
        _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num))
    (.inl (by
      rw [abs_of_pos pos]
      calc (2:ℝ)^(-1022:ℤ) ≤ 2^(-152:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1/2 * 2^(-151:ℤ) := by norm_num
        _ ≤ real64 s * 2^(n/128) := by gcongr; linarith))
  refine ⟨fd, by rw [ed]; exact pos, ?_⟩
  rw [ed, value, ← hP, ← sub_mul, abs_mul, abs_of_pos q0, ← mul_assoc]
  gcongr

/-! The logarithm and the product with `y`. -/

theorem f2d_code {a : W} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7f800000) :
    0 < real a ∧ 0 < (f2d a).toNat ∧ (f2d a).toNat < 0x7ff0000000000000 := by
  have ha : AsIf.EFT.Lane.finite a := by
    have : a.toNat % 2^31 < 0x7f800000 := by omega
    exact this
  obtain ⟨f, e⟩ := f2d_exact ha
  have w := AsIfReal.real_word (i := a.toNat) (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
  have p : 0 < real a := by
    rw [w]
    have := EFT.Lane.value_strict a0
    have : (0:ℝ) < value EFT.Lane.F.n a.toNat := by exact_mod_cast (Nat.zero_lt_of_lt this)
    positivity
  obtain ⟨-, -, neg⟩ := real64_code (f2d a)
  have s : (f2d a).toNat < 2^63 := by
    by_contra c
    have := neg (not_lt.mp c)
    linarith
  refine ⟨p, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun z => ?_
    have : f2d a = 0#64 := BitVec.eq_of_toNat_eq z
    rw [this, real64_zero] at e
    linarith
  · have := finite_code.mp f
    rw [Nat.mod_eq_of_lt s] at this
    exact this

/-- The first word of the logarithm. -/
theorem log_near {a : W} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7f800000) (ne : real a ≠ 1) :
    finite (asif_m64_ln (asif_m64_normalize (f2d a))).hi ∧
      |real64 (asif_m64_ln (asif_m64_normalize (f2d a))).hi - log (real a)| ≤
        |log (real a)|/2^52 := by
  obtain ⟨-, u0, u1⟩ := f2d_code a0 a1
  have e : real64 (f2d a) = real a := (f2d_exact (by
    have : a.toNat % 2^31 < 0x7f800000 := by omega
    exact this)).2
  obtain ⟨⟨f, -⟩, lo, -, err⟩ := LogCore.ln_correct u0 u1 (by rw [e]; exact ne)
  rw [e] at err
  refine ⟨f, ?_⟩
  generalize asif_m64_ln (asif_m64_normalize (f2d a)) = r at *
  generalize log (real a) = L at *
  have s : |realDD r| ≤ |L| + |L|/2^65 := ExpCore.size_near err le_rfl
  have n := abs_nonneg L
  calc |real64 r.hi - L| = |(realDD r - L) - real64 r.lo| := by unfold realDD; congr 1; ring
    _ ≤ |realDD r - L| + |real64 r.lo| := abs_sub _ _
    _ ≤ |L|/2^65 + (|L| + |L|/2^65)/2^53 := by
      gcongr
      exact lo.trans (by gcongr)
    _ = |L| * (1/2^65 + (1 + 1/2^65)/2^53) := by ring
    _ ≤ |L| * (1/2^52) := by gcongr; norm_num
    _ = _ := by ring

/-- The range of the logarithm of a positive finite number other than 1. -/
theorem log_range {a : W} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7f800000) (ne : real a ≠ 1) :
    |log (real a)| ≤ 104 ∧ 1/2^25 ≤ |log (real a)| := by
  have p := (f2d_code a0 a1).1
  have w := AsIfReal.real_word (i := a.toNat) (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
  have l1 := (abs_le.mp ExpTable.ln2_near).2
  unfold ExpTable.ln2 at l1
  have D : (0:ℝ) < 2^149 := by positivity
  have at_most {i : ℕ} (h : a.toNat ≤ i) : real a ≤ (value EFT.Lane.F.n i : ℝ)/2^149 := by
    rw [w]; have := EFT.Lane.value_le.mpr h; gcongr
  have at_least {i : ℕ} (h : i ≤ a.toNat) : (value EFT.Lane.F.n i : ℝ)/2^149 ≤ real a := by
    rw [w]; have := EFT.Lane.value_le.mpr h; gcongr
  constructor
  · rw [abs_le]
    constructor
    · have h := at_least (i := 1) a0
      rw [show value EFT.Lane.F.n 1 = 1 by decide +kernel, Nat.cast_one] at h
      have h := log_le_log (by positivity) h
      rw [one_div, log_inv, log_pow] at h
      norm_num at h l1 ⊢
      linarith
    · have h := at_most (i := 0x7f800000) a1.le
      rw [show value EFT.Lane.F.n 0x7f800000 = 2^277 by decide +kernel] at h
      have h := log_le_log p h
      rw [Nat.cast_pow, Nat.cast_ofNat, log_div (by positivity) (by positivity), log_pow,
        log_pow] at h
      norm_num at h l1 ⊢
      linarith
  · rcases Nat.lt_trichotomy a.toNat 0x3f800000 with c | c | c
    · have h := at_most (i := 0x3f7fffff) (by omega)
      rw [show value EFT.Lane.F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel] at h
      have q := log_le_sub_one_of_pos p
      have e : ((2^149 - 2^125 : ℕ) : ℝ)/2^149 = 1 - 1/2^24 := by norm_num
      rw [e] at h
      refine le_trans ?_ (neg_le_abs _)
      norm_num at h ⊢
      linarith
    · exact absurd (by
        rw [w, c, show value EFT.Lane.F.n 0x3f800000 = 2^149 by decide +kernel, Nat.cast_pow,
          Nat.cast_ofNat, div_self D.ne']) ne
    · have h := at_least (i := 0x3f800001) (by omega)
      rw [show value EFT.Lane.F.n 0x3f800001 = 2^149 + 2^126 by decide +kernel] at h
      have e : ((2^149 + 2^126 : ℕ) : ℝ)/2^149 = 1 + 1/2^23 := by norm_num
      rw [e] at h
      have q := one_sub_inv_le_log_of_pos p
      have i : (real a)⁻¹ ≤ (1 + 1/2^23)⁻¹ := inv_anti₀ (by positivity) h
      refine le_trans ?_ (le_abs_self _)
      norm_num at i ⊢
      linarith

/-- The size of a finite number. -/
theorem real_size {y : W} (fy : AsIf.EFT.Lane.finite y) :
    |real y| = point .binary32 (y.toNat % 2^31) ∧ |real y| ≤ 2^128 := by
  have s := PowfNear.real_sign y
  rw [AsIf.Math64.Fmodf.and_low] at s
  have p0 : 0 ≤ point .binary32 (y.toNat % 2^31) := point_nonneg _
  have e : |real y| = point .binary32 (y.toNat % 2^31) := by
    rw [s, abs_mul, abs_of_nonneg p0]
    unfold sgn
    split <;> simp
  have fy : y.toNat % 2^31 < 0x7f800000 := fy
  refine ⟨e, ?_⟩
  rw [e]
  have h := point_le (f := .binary32) fy.le
  have v : value Format.binary32.n 0x7f800000 = 2^277 := by decide +kernel
  refine h.trans (le_of_eq ?_)
  unfold point
  rw [v, show Format.binary32.q = 149 from rfl, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_iff (by positivity), ← pow_add]

/-- **The exponent** `t` that the program computes, near `y * log x`. -/
theorem exponent_near {a y : W} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7f800000) (ne : real a ≠ 1)
    (fy : AsIf.EFT.Lane.finite y) :
    let t := dmul (f2d y) (asif_m64_ln (asif_m64_normalize (f2d a))).hi
    finite t ∧ |real64 t - log (real a) * real y| ≤ |log (real a) * real y|/2^51 + 1/2^300 := by
  dsimp only
  obtain ⟨fl, el⟩ := log_near a0 a1 ne
  obtain ⟨fw, ew⟩ := f2d_exact fy
  obtain ⟨L1, -⟩ := log_range a0 a1 ne
  have Y1 := (real_size fy).2
  generalize (asif_m64_ln (asif_m64_normalize (f2d a))).hi = l at *
  generalize log (real a) = L at *
  have T := tiny_le (k := 300) (by norm_num)
  have m : |real y * real64 l - L * real y| ≤ |L * real y|/2^52 := by
    rw [show real y * real64 l - L * real y = (real64 l - L) * real y by ring, abs_mul, abs_mul,
      mul_div_right_comm]
    gcongr
  have s := ExpCore.size_near m le_rfl
  have b : |L * real y| ≤ 104 * 2^128 := by rw [abs_mul]; gcongr
  obtain ⟨ft, et⟩ := dmul_spec fw fl (by
    rw [ew]
    refine s.trans ?_
    calc |L * real y| + |L * real y|/2^52 ≤ 104 * 2^128 + 104 * 2^128/2^52 := by gcongr
      _ ≤ (2:ℝ)^140 := by norm_num
      _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [ew] at et
  refine ⟨ft, (ExpCore.near_trans et m).trans ?_⟩
  have n := abs_nonneg (L * real y)
  calc _ ≤ (|L * real y| + |L * real y|/2^52)/2^53 + 1/2^300 + |L * real y|/2^52 := by gcongr
    _ = |L * real y| * ((1 + 1/2^52)/2^53 + 1/2^52) + 1/2^300 := by ring
    _ ≤ |L * real y| * (1/2^51) + 1/2^300 := by gcongr; norm_num
    _ = _ := by ring

end AsIfReal.Math64.PowfFast
