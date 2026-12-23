import AsIfReal.Math64.Exact
import AsIfReal.Math64.PowerNear

/-!
**The end of `exp` and `exp2`.** From an approximation of `b^y / 2^k` between 0.98 and 2.02,
`asif_m64_power_round` returns the rounding of `b^y`: `round_spec`. The common case is a test in
binary64, and its result gets the exponent `k`. Subnormal results, overflow and results close to a
midpoint go through integers.
-/

namespace AsIfReal.Math64.PowerRound
open AsIf AsIf.Grid AsIf.Math64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! A change of the exponent -/

theorem point_normal {i : ℕ} (hi : i < 2^63) (h : 1 ≤ i/2^52) :
    point .binary64 i = ((2^52 + i % 2^52 : ℕ) : ℝ) * 2^(((i/2^52 : ℕ) : ℤ) - 1075) := by
  have t : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have := real64_normal (w := BitVec.ofNat 64 i) (by omega) (by omega)
  rwa [real64_pos (by omega), t] at this

theorem point_shift {i j : ℕ} {k : ℤ} (e : (j:ℤ) = i + k*2^52) (h1 : 1 ≤ i/2^52) (h2 : 1 ≤ j/2^52)
    (l1 : i < 2^63) (l2 : j < 2^63) : point .binary64 j = point .binary64 i * 2^k := by
  rw [point_normal l1 h1, point_normal l2 h2, show j % 2^52 = i % 2^52 by omega,
    show ((j/2^52 : ℕ) : ℤ) - 1075 = (((i/2^52 : ℕ) : ℤ) - 1075) + k by omega,
    zpow_add₀ (by norm_num), mul_assoc]

theorem cut_shift {i j : ℕ} {k : ℤ} (e : (j:ℤ) = i + k*2^52) (h1 : 1 ≤ i/2^52) (h2 : 1 ≤ j/2^52)
    (l1 : i + 1 < 2^63) (l2 : j + 1 < 2^63) : cut .binary64 j = cut .binary64 i * 2^k := by
  rw [cut_eq, cut_eq, point_shift e h1 h2 (by omega) (by omega),
    point_shift (i := i+1) (j := j+1) (k := k) (by omega) (by omega) (by omega) l1 l2]
  ring

/-- **Rounding commutes with a power of two** while the numbers stay normal. -/
theorem nearest_shift {v : ℝ} {m n : ℕ} {k : ℤ} (e : (n:ℤ) = m + k*2^52) (h1 : 2^52 < m)
    (h2 : 2^52 < n) (l1 : m < 2047*2^52) (l2 : n < 2047*2^52) (h : Nearest .binary64 v m) :
    Nearest .binary64 (v * 2^k) n := by
  have inf : Format.binary64.inf = 2047*2^52 := rfl
  have p : (0:ℝ) < 2^k := by positivity
  have c1 : cut .binary64 (n-1) = cut .binary64 (m-1) * 2^k :=
    cut_shift (by omega) (by omega) (by omega) (by omega) (by omega)
  have c2 : cut .binary64 n = cut .binary64 m * 2^k :=
    cut_shift e (by omega) (by omega) (by omega) (by omega)
  have low := (h.2 (m-1) (by omega)).mp (by omega)
  have high := mt (h.2 m (by omega)).mpr (Nat.lt_irrefl _)
  have low : cut .binary64 (n-1) < v * 2^k ∨ cut .binary64 (n-1) = v * 2^k ∧ (n-1) % 2 = 1 := by
    rw [c1]
    rcases low with a | ⟨a, o⟩
    · exact .inl (mul_lt_mul_of_pos_right a p)
    · exact .inr ⟨by rw [a], by omega⟩
  have high : ¬(cut .binary64 n < v * 2^k ∨ cut .binary64 n = v * 2^k ∧ n % 2 = 1) := by
    rw [c2]
    rintro (a | ⟨a, o⟩)
    · exact high (.inl (lt_of_mul_lt_mul_right a p.le))
    · exact high (.inr ⟨mul_right_cancel₀ p.ne' a, by omega⟩)
  refine ⟨by omega, fun i _ => ⟨fun lt => ?_, fun c => ?_⟩⟩
  · rcases Nat.lt_or_eq_of_le (show i ≤ n-1 by omega) with a | rfl
    · have := cut_lt (f := .binary64) a
      left
      rcases low with b | ⟨b, -⟩ <;> linarith
    · exact low
  · by_contra a
    apply high
    rcases Nat.lt_or_eq_of_le (not_lt.mp a) with a | rfl
    · have := cut_lt (f := .binary64) a
      left
      rcases c with b | ⟨b, -⟩ <;> linarith
    · exact c

/-- The word with a new exponent. -/
theorem shift_word {u : W64} {k : W} (l1 : 1022*2^52 ≤ u.toNat) (l2 : u.toNat < 1025*2^52)
    (k1 : -1021 ≤ k.toInt) (k2 : k.toInt ≤ 1022) :
    ((u + (BitVec.signExtend 64 k <<< 52)).toNat : ℤ) = u.toNat + k.toInt*2^52 := by
  have t : (BitVec.signExtend 64 k).toInt = k.toInt := BitVec.toInt_signExtend_of_le (by norm_num)
  have n := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 k)
  have lt := (BitVec.signExtend 64 k).isLt
  rw [t] at n
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  generalize (BitVec.signExtend 64 k).toNat = x at *
  generalize k.toInt = z at *
  generalize u.toNat = y at *
  split at n <;> omega

/-! The hypotheses -/

/-- `p.hi + p.lo` is `R/2^k` with an error of at most `17/2^73`. -/
structure Close (p : Sdd) (k : W) (R : ℝ) : Prop where
  hi : Float64.finite p.hi
  lo : Float64.finite p.lo
  least : 0.99 ≤ real64 p.hi
  most : real64 p.hi ≤ 2.01
  small : |real64 p.lo| ≤ 7.4/10^6
  near : |real64 p.hi + real64 p.lo - R/2^k.toInt| ≤ 17/2^73

variable {p : Sdd} {k : W} {R : ℝ}

/-- The test in binary64. -/
theorem fast_spec (h : Close p k R) (k1 : -1021 ≤ k.toInt) (k2 : k.toInt ≤ 1022)
    (eq : deq (dadd p.hi (dadd p.lo 0x3ba5000000000000#64))
      (dadd p.hi (dsub p.lo 0x3ba5000000000000#64)) = true) :
    Nearest64 R (dadd p.hi (dadd p.lo 0x3ba5000000000000#64) +
      (BitVec.signExtend 64 k <<< 52)) := by
  obtain ⟨fh, fl, h1, h2, h3, near⟩ := h
  have fE : Float64.finite 0x3ba5000000000000#64 := by unfold Float64.finite; decide
  have rE : real64 0x3ba5000000000000#64 = 21/2^73 := by
    have v : Float64.val 0x3ba5000000000000#64 = 21 * 2^1001 := by decide +kernel
    unfold real64
    rw [v, show 1074 = 73 + 1001 from rfl, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_ofNat, mul_div_mul_right _ _ (by positivity)]
  generalize 0x3ba5000000000000#64 = E at *
  have big {v : ℝ} (h : |v| ≤ 4) : |v| ≤ 2^1023 := by
    have : (2:ℝ)^2 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have h3 := abs_le.mp h3
  have low {y : W64} {v : ℝ} (r : Rounded64 v y) (hv : |v| ≤ 7.5/10^6) : Float64.finite y ∧
      |real64 y - v| ≤ 4/2^73 := by
    have f := r.finite (big (hv.trans (by norm_num)))
    refine ⟨f, (r.error_pow f (e := -17) (by norm_num) (hv.trans (by norm_num))).trans
      (by norm_num)⟩
  obtain ⟨fa, a⟩ := low (dadd_rounded fl fE)
    (by rw [rE, abs_le]; constructor <;> norm_num <;> linarith)
  obtain ⟨fb, b⟩ := low (dsub_rounded fl fE)
    (by rw [rE, abs_le]; constructor <;> norm_num <;> linarith)
  rw [rE] at a b
  generalize dadd p.lo E = x at *
  generalize dsub p.lo E = y at *
  have a := abs_le.mp a
  have b := abs_le.mp b
  have near := abs_le.mp near
  have x1 : |real64 x| ≤ 8/10^6 := by
    rw [abs_le]; constructor <;> linarith [show (25:ℝ)/2^73 ≤ 0.1/10^6 by norm_num]
  have y1 : |real64 y| ≤ 8/10^6 := by
    rw [abs_le]; constructor <;> linarith [show (25:ℝ)/2^73 ≤ 0.1/10^6 by norm_num]
  have x2 := abs_le.mp x1
  have y2 := abs_le.mp y1
  have ru := dadd_rounded fh fa
  have rd := dadd_rounded fh fb
  have pu : 0.98 ≤ real64 p.hi + real64 x := by norm_num at x2 h1 ⊢; linarith
  have pd : 0.98 ≤ real64 p.hi + real64 y := by norm_num at y2 h1 ⊢; linarith
  have tu : real64 p.hi + real64 x ≤ 2.02 := by norm_num at x2 h2 ⊢; linarith
  have td : real64 p.hi + real64 y ≤ 2.02 := by norm_num at y2 h2 ⊢; linarith
  have fu := ru.finite (big (by rw [abs_le]; constructor <;> norm_num at pu tu ⊢ <;> linarith))
  have fd := rd.finite (big (by rw [abs_le]; constructor <;> norm_num at pd td ⊢ <;> linarith))
  have eq := (deq_iff fu fd).mp eq
  generalize dadd p.hi x = u at *
  generalize dadd p.hi y = d at *
  have p1 : 0 < real64 p.hi + real64 x := lt_of_lt_of_le (by norm_num) pu
  have p2 : 0 < real64 p.hi + real64 y := lt_of_lt_of_le (by norm_num) pd
  have su := ru.pos p1
  have sd := rd.pos p2
  have nu := ru.near
  have nd := rd.near
  rw [abs_of_pos p1, Nat.mod_eq_of_lt su] at nu
  rw [abs_of_pos p2, Nat.mod_eq_of_lt sd] at nd
  -- Both ends give one code.
  have same : d.toNat = u.toNat := by
    rw [real64_pos su, real64_pos sd] at eq
    rcases Nat.lt_trichotomy d.toNat u.toNat with l | l | l
    · have := point_lt (f := .binary64) l; linarith
    · exact l
    · have := point_lt (f := .binary64) l; linarith
  rw [same] at nd
  have n := nd.between nu (v := R/2^k.toInt) (by
    linarith [near.1, near.2, b.2, show (21:ℝ)/2^73 = 17/2^73 + 4/2^73 by norm_num]) (by
    linarith [near.1, near.2, a.1, show (21:ℝ)/2^73 = 17/2^73 + 4/2^73 by norm_num])
  -- The code is that of a number between 1/2 and 4.
  have code {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2046) : Float64.finite (BitVec.ofNat 64 (j*2^52)) ∧
      real64 (BitVec.ofNat 64 (j*2^52)) = 2^((j:ℤ) - 1023) :=
    real64_power (by rw [BitVec.toNat_ofNat]; omega) h1 h2
  obtain ⟨f1, c1⟩ := code (j := 1022) (by norm_num) (by norm_num)
  obtain ⟨f2, c2⟩ := code (j := 1024) (by norm_num) (by norm_num)
  have err := ru.error fu
  rw [abs_of_pos p1] at err
  have err := abs_le.mp err
  have t := tiny_le (k := 60) (by norm_num)
  have ulo : 0.9 ≤ real64 u := by
    have : (real64 p.hi + real64 x)/2^53 ≤ 2.02/2^53 := by gcongr
    norm_num at this t pu ⊢; linarith [err.1]
  have uhi : real64 u ≤ 2.1 := by
    have : (real64 p.hi + real64 x)/2^53 ≤ 2.02/2^53 := by gcongr
    norm_num at this t tu ⊢; linarith [err.2]
  have l1 : 1022*2^52 < u.toNat := by
    by_contra n
    have := point_le (f := .binary64) (not_lt.mp n)
    rw [← real64_pos su] at this
    rw [real64_pos (by decide),
      show (BitVec.ofNat 64 (1022*2^52)).toNat = 1022*2^52 by decide] at c1
    rw [c1] at this
    norm_num at this ulo
    linarith
  have l2 : u.toNat < 1025*2^52 := by
    by_contra n
    obtain ⟨-, c⟩ := code (j := 1025) (by norm_num) (by norm_num)
    have := point_le (f := .binary64) (not_lt.mp n)
    rw [← real64_pos su] at this
    rw [real64_pos (by decide), show (BitVec.ofNat 64 (1025*2^52)).toNat = 1025*2^52 by decide] at c
    rw [c] at this
    norm_num at this uhi
    linarith
  have w := shift_word (k := k) l1.le l2 k1 k2
  have := nearest_shift w (by omega) (by omega) (by omega) (by omega) n
  rwa [div_mul_cancel₀ _ (by positivity)] at this

/-- The integers around the result, in units that depend on the pair. -/
theorem enclose {v : ℕ} {e : ℤ} {s V : ℝ} (v1 : 2^112 ≤ v) (v2 : v < 2^115)
    (fix : |fixed v e - s| < 2^e) (s1 : 0.98 ≤ s) (s2 : s ≤ 2.02) (near : |s - V| ≤ 17/2^73) :
    fixed (v - 0x480000000000) e < V ∧ V < fixed (v + 0x480000000000) e ∧
      fixed (v + 0x480000000000) e ≤ V * (1 + 1/2^60) := by
  have p : (0:ℝ) < 2^e := by positivity
  have v1 : (2:ℝ)^112 ≤ v := by exact_mod_cast v1
  have v2 : (v:ℝ) + 1 ≤ 2^115 := by exact_mod_cast v2
  have le : 0x480000000000 ≤ v := by
    have : ((0x480000000000 : ℕ) : ℝ) ≤ v := le_trans (by norm_num) v1
    exact_mod_cast this
  unfold fixed at *
  rw [Nat.cast_sub le, Nat.cast_add]
  have fix := abs_lt.mp fix
  have near := abs_le.mp near
  have lo : 0.98 ≤ 2^115 * (2:ℝ)^e := by
    have := mul_le_mul_of_nonneg_right v2 p.le
    linarith [fix.1, fix.2]
  have hi : (2^112 - 1) * (2:ℝ)^e ≤ 2.02 := by
    have := mul_le_mul_of_nonneg_right v1 p.le
    linarith [fix.1, fix.2]
  generalize (2:ℝ)^e = u at *
  have err : (17:ℝ)/2^73 + u ≤ ((0x480000000000 : ℕ) : ℝ) * u := by
    push_cast; norm_num at lo ⊢; linarith
  have wide : 2 * (((0x480000000000 : ℕ) : ℝ) * u) ≤ 0.97/2^60 := by
    push_cast; norm_num at hi ⊢; linarith
  rw [sub_mul, add_mul]
  generalize ((0x480000000000 : ℕ) : ℝ) * u = w at *
  generalize (v:ℝ) * u = x at *
  refine ⟨by linarith [near.1, near.2, fix.1, fix.2],
    by linarith [near.1, near.2, fix.1, fix.2], ?_⟩
  have : 0.97 ≤ V := by norm_num at s1 near ⊢; linarith [near.1, near.2]
  have : (0.97:ℝ)/2^60 ≤ V * (1/2^60) := by rw [mul_one_div]; gcongr
  linarith [near.1, near.2, fix.1, fix.2]

variable {y mb : W64} {eb : W}

/-- The path through integers, and through the exact step if they do not decide. -/
theorem hard_spec (h : Close p k (power y mb eb)) (k1 : -2000 ≤ k.toInt) (k2 : k.toInt ≤ 2000)
    (top : power y mb eb ≤ 2^1024 * (1 - 1/2^50)) (small : |real64 y| < 2^53)
    (hb : mb = 0#64 ∨ Mantissa mb) (ne : ∀ i, power y mb eb ≠ cut .binary64 i) :
    ∃ n r, Nearest64 (power y mb eb) r ∧ ∀ fuel ≥ n,
      asif_m64_power_hard fuel p k y mb eb = some r := by
  obtain ⟨fh, fl, h1, h2, h3, near⟩ := h
  have big {v : ℝ} (h : |v| ≤ 4) : |v| ≤ 2^1020 := by
    have : (2:ℝ)^2 ≤ 2^1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have h0 : |real64 p.hi| ≤ 2.01 := by rw [abs_of_nonneg (by linarith)]; exact h2
  obtain ⟨⟨fs, fs'⟩, -, s1, s2⟩ := fast_two_sum fh fl (big (by linarith)) (big (by linarith))
    (.inl (by rw [abs_of_nonneg (show 0 ≤ real64 p.hi by linarith)]; norm_num at h1 h3 ⊢; linarith))
  have form (fuel : ℕ) : asif_m64_power_hard fuel p k y mb eb =
      let f := asif_m64_to_fix (asif_m64_fast_two_sum p.hi p.lo).hi
        (asif_m64_fast_two_sum p.hi p.lo).lo
      cond (asif_m64_nearest (f.v - 0x480000000000#128) (f.e + k) ==
          asif_m64_nearest (f.v + 0x480000000000#128) (f.e + k))
        (some (asif_m64_nearest (f.v - 0x480000000000#128) (f.e + k)))
        (asif_m64_power_near fuel (asif_m64_nearest (f.v - 0x480000000000#128) (f.e + k)) y mb
          eb) := rfl
  simp only [form]
  unfold realDD at s1
  rw [← s1] at near s2
  have b3 := abs_le.mp h3
  have S1 : 0.98 ≤ real64 p.hi + real64 p.lo := by norm_num at h1 b3 ⊢; linarith
  have S2 : real64 p.hi + real64 p.lo ≤ 2.02 := by norm_num at h2 b3 ⊢; linarith
  rw [← s1] at S1 S2
  generalize (asif_m64_fast_two_sum p.hi p.lo).hi = sh at *
  generalize (asif_m64_fast_two_sum p.hi p.lo).lo = sl at *
  rw [abs_of_nonneg (le_trans (by norm_num) S1)] at s2
  have b4 := abs_le.mp s2
  obtain ⟨v1, v2, e1, e2, fix⟩ := to_fix_real fs fs' (by
      have : (2:ℝ)^(-900:ℤ) ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      norm_num at this b4 S1 ⊢; linarith) (by norm_num at b4 S1 ⊢; linarith)
  generalize asif_m64_to_fix sh sl = f at *
  obtain ⟨c1, c2, c3⟩ := enclose v1 v2 fix S1 S2 near
  -- The words of both ends.
  have w1 : (f.v - 0x480000000000#128).toNat = f.v.toNat - 0x480000000000 := by
    rw [BitVec.toNat_sub, show (0x480000000000#128).toNat = 0x480000000000 from rfl]
    omega
  have w2 : (f.v + 0x480000000000#128).toNat = f.v.toNat + 0x480000000000 := by
    rw [BitVec.toNat_add, show (0x480000000000#128).toNat = 0x480000000000 from rfl]
    omega
  have e3 : (f.e + k).toInt = f.e.toInt + k.toInt := by
    rw [BitVec.toInt_add]
    simp only [Int.bmod_def]
    omega
  have two : (0:ℝ) < 2^k.toInt := by positivity
  have move (n : ℕ) : fixed n (f.e + k).toInt = fixed n f.e.toInt * 2^k.toInt := by
    unfold fixed; rw [e3, zpow_add₀ (by norm_num), mul_assoc]
  have R0 : 0 < power y mb eb := exp_pos _
  have back : power y mb eb / 2^k.toInt * 2^k.toInt = power y mb eb := div_mul_cancel₀ _ two.ne'
  have lo : fixed (f.v - 0x480000000000#128).toNat (f.e + k).toInt < power y mb eb := by
    rw [w1, move, ← lt_div_iff₀ two]; exact c1
  have hi : power y mb eb < fixed (f.v + 0x480000000000#128).toNat (f.e + k).toInt := by
    rw [w2, move, ← div_lt_iff₀ two]; exact c2
  have lim : fixed (f.v + 0x480000000000#128).toNat (f.e + k).toInt < 2^(1024:ℤ) := by
    rw [w2, move]
    calc _ ≤ power y mb eb / 2^k.toInt * (1 + 1/2^60) * 2^k.toInt :=
        mul_le_mul_of_nonneg_right c3 two.le
      _ = power y mb eb * (1 + 1/2^60) := by rw [mul_right_comm, back]
      _ ≤ 2^1024 * (1 - 1/2^50) * (1 + 1/2^60) := by gcongr
      _ < 2^1024 * 1 := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ = 2^(1024:ℤ) := by rw [mul_one]; norm_cast
  have top : (f.e + k).toInt + (f.v + 0x480000000000#128).toNat.log2 < 1024 := by
    have nz : (f.v + 0x480000000000#128).toNat ≠ 0 := by rw [w2]; omega
    generalize (f.v + 0x480000000000#128).toNat = w at *
    have l : (2:ℝ)^w.log2 ≤ w := by
      rw [← Nat.cast_ofNat (R := ℝ), ← Nat.cast_pow]
      exact Nat.cast_le.mpr (Nat.log2_self_le nz)
    have q : (0:ℝ) < 2^(f.e + k).toInt := by positivity
    have := (mul_le_mul_of_nonneg_right l q.le).trans_lt lim
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)] at this
    have := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this
    omega
  obtain ⟨same, next⟩ := nearest_cases (by rw [w1]; omega) (by omega) top lo hi
  generalize asif_m64_nearest (f.v - 0x480000000000#128) (f.e + k) = c at *
  generalize asif_m64_nearest (f.v + 0x480000000000#128) (f.e + k) = d at *
  by_cases q : c = d
  · refine ⟨0, c, same (by rw [q]), fun fuel _ => ?_⟩
    rw [q, beq_self_eq_true, Bool.cond_true]
  · obtain ⟨fc, up, down⟩ := next (fun h => q (BitVec.eq_of_toNat_eq h)) (by rw [w1, w2]; omega)
    obtain ⟨n, r, hr, all⟩ := near_spec fc small hb (ne _) up down
    refine ⟨n, r, hr, fun fuel hf => ?_⟩
    rw [beq_eq_false_iff_ne.mpr q, Bool.cond_false]
    exact all fuel hf

/-- **The end of the exponentials.** If the pair times `2^k` is close to `b^y`, the function returns
the rounding of `b^y` for every large enough number of steps. `b^y` must be below the overflow
threshold and not a midpoint. -/
theorem round_spec (h : Close p k (power y mb eb)) (k1 : -2000 ≤ k.toInt) (k2 : k.toInt ≤ 2000)
    (top : power y mb eb ≤ 2^1024 * (1 - 1/2^50)) (small : |real64 y| < 2^53)
    (hb : mb = 0#64 ∨ Mantissa mb) (ne : ∀ i, power y mb eb ≠ cut .binary64 i) :
    ∃ n r, Nearest64 (power y mb eb) r ∧ ∀ fuel ≥ n,
      asif_m64_power_round fuel p k y mb eb = some r := by
  unfold asif_m64_power_round
  extract_lets u d
  cases c : (deq u d && BitVec.sle (-1021#32) k && BitVec.sle k 1022#32) with
  | false =>
    simp only [Bool.cond_false]
    exact hard_spec h k1 k2 top small hb ne
  | true =>
    rw [Bool.and_eq_true, Bool.and_eq_true, BitVec.sle_iff_toInt_le, BitVec.sle_iff_toInt_le] at c
    obtain ⟨⟨c1, c2⟩, c3⟩ := c
    exact ⟨0, _, fast_spec h c2 c3 c1, fun _ _ => rfl⟩

end AsIfReal.Math64.PowerRound
