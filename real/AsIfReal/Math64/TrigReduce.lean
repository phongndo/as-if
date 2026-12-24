import AsIf.Math64.TrigReduce
import AsIfReal.Math64.Exact
import AsIfReal.Math64.Convert
import AsIfReal.Math64.Near
import AsIfReal.Math64.Normal
import AsIfReal.Math64.TrigSeries

/-!
**The argument reduction of `sin` and `cos`** in `kernels/math64/trig_reduce.h` over the real
numbers: `quarter_turns_real`. The error is relative to the angle, however close it is to a multiple
of a quarter turn, since no binary64 number of the domain is closer than `2^-64` quarter turns to
one: `separation`.
-/

namespace AsIfReal.Math64.TrigReduce
open AsIf AsIf.Math64 AsIf.Float64 AsIf.Math64.TrigReduce AsIf.Math64.TrigSide TrigSeries Real

set_option exponentiation.threshold 3000
set_option maxRecDepth 10000

/-! Separation -/

/-- **Best approximation.** Two vectors `(q0, s r0)` and `(q1, -s r1)` span the pairs of a number
`m` and a residue of `m w` modulo `N`. For `0 < m < q1` no residue is less than `r0` in
magnitude. -/
theorem lattice {N w r0 q0 r1 q1 s c0 c1 m k : ℤ} (hN : 0 < N) (hs : s*s = 1) (hr0 : 0 ≤ r0)
    (hr1 : 0 ≤ r1) (hq0 : 0 ≤ q0) (h0 : q0*w = s*r0 + N*c0) (h1 : q1*w = -s*r1 + N*c1)
    (hd : q0*r1 + q1*r0 = N) (m0 : 0 < m) (m1 : m < q1) : r0 ≤ |m*w - k*N| := by
  obtain ⟨a, ha⟩ : ∃ a, a = s*(m*c1 - k*q1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = s*(k*q0 - m*c0) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = s*(m*w - k*N) := ⟨_, rfl⟩
  have ea : a*N = m*r1 + y*q1 := by
    rw [ha, hy]; linear_combination (-m*s)*h1 + m*r1*hs
  have eb : b*N = m*r0 - y*q0 := by
    rw [hb, hy]; linear_combination (m*s)*h0 + m*r0*hs
  have em : m = a*q0 + b*q1 := by
    refine mul_right_cancel₀ hN.ne' ?_
    linear_combination (-q0)*ea - q1*eb - m*hd
  have ey : y = a*r0 - b*r1 := by
    refine mul_right_cancel₀ hN.ne' ?_
    linear_combination (-r0)*ea + r1*eb - y*hd
  have abs : |m*w - k*N| = |y| := by
    have : |s| = 1 := by
      rcases mul_self_eq_one_iff.mp hs with h | h <;> rw [h] <;> norm_num
    rw [hy, abs_mul, this, one_mul]
  rw [abs]
  rcases lt_trichotomy b 0 with h | h | h
  · have a1 : 1 ≤ a := by
      by_contra c
      nlinarith
    exact (by nlinarith : r0 ≤ y).trans (le_abs_self y)
  · subst h
    have a1 : 1 ≤ a := by
      by_contra c
      nlinarith
    exact (by nlinarith : r0 ≤ y).trans (le_abs_self y)
  · have a1 : a ≤ -1 := by
      by_contra c
      nlinarith
    exact (by nlinarith : r0 ≤ -y).trans (neg_le_abs y)

theorem far_sound {N w : ℤ} (hN : 0 < N) : ∀ (n r0 q0 r1 q1 : ℕ) (s : ℤ), s*s = 1 →
    (∃ c, (q0:ℤ)*w = s*r0 + N*c) → (∃ c, (q1:ℤ)*w = -s*r1 + N*c) → (q0:ℤ)*r1 + q1*r0 = N →
    far n r0 q0 r1 q1 = true → ∀ m k : ℤ, 0 < m → m < 2^53 → (least:ℤ) ≤ |m*w - k*N| := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro r0 q0 r1 q1 s hs h0 h1 hd h m k m0 m1
    rw [far] at h
    cases e : Nat.ble (2^53) q1
    · rw [e, Bool.cond_false] at h
      cases z : Nat.beq r1 0
      · rw [z, Bool.cond_false] at h
        obtain ⟨c0, h0⟩ := h0
        obtain ⟨c1, h1⟩ := h1
        have d : ((r0 % r1 : ℕ) : ℤ) = r0 - r1 * ((r0 / r1 : ℕ) : ℤ) := by
          have : ((r1 * (r0 / r1) + r0 % r1 : ℕ) : ℤ) = r0 := congrArg _ (Nat.div_add_mod r0 r1)
          push_cast at this ⊢
          linarith
        refine ih r1 q1 (r0 % r1) (q0 + r0 / r1 * q1) (-s) (by linarith) ⟨c1, h1⟩
          ⟨c0 + ((r0 / r1 : ℕ) : ℤ)*c1, ?_⟩ ?_ h m k m0 m1
        · rw [Nat.cast_add, Nat.cast_mul, d]
          linear_combination h0 + ((r0 / r1 : ℕ) : ℤ)*h1
        · rw [Nat.cast_add, Nat.cast_mul, d]
          linear_combination hd
      · rw [z, Bool.cond_true] at h
        exact absurd h Bool.false_ne_true
    · rw [e, Bool.cond_true] at h
      have q : (2^53 : ℤ) ≤ q1 := by exact_mod_cast Nat.le_of_ble_eq_true e
      have r : (least:ℤ) ≤ r0 := Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)
      obtain ⟨c0, h0⟩ := h0
      obtain ⟨c1, h1⟩ := h1
      exact r.trans (lattice hN hs (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h0 h1
        hd m0 (m1.trans_le q))

/-- **Separation.** No significand gives a residue close to a multiple of a quarter turn. -/
theorem separation {p m : ℕ} (lo : 47 ≤ p) (hi : p < 1098) (m0 : 2^52 ≤ m) (m1 : m < 2^53) :
    least ≤ m * window p % quarter ∧ m * window p % quarter + least ≤ quarter := by
  have c := clear_of lo hi
  unfold clear at c
  dsimp only at c
  rw [Nat.mul_mod, Nat.mod_eq_of_lt (a := m) (m1.trans (by norm_num [quarter]))]
  generalize window p % quarter = w at c ⊢
  have N0 : 0 < quarter := by norm_num [quarter]
  rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
  rcases c with ⟨a, b⟩ | c
  · have l0 : 0 < least := by norm_num [least]
    generalize quarter = N at *
    generalize least = L at *
    have h1 : 2^52 * w ≤ m * w := Nat.mul_le_mul_right _ m0
    have h2 : m * w ≤ 2^53 * w := Nat.mul_le_mul_right _ m1.le
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have f := far_sound (N := quarter) (w := w) (Int.natCast_pos.mpr N0) 64 quarter 0 w 1 (-1)
      (by norm_num) ⟨1, by push_cast; ring⟩ ⟨0, by push_cast; ring⟩ (by push_cast; ring) c m
    have m0' : (0:ℤ) < m := Int.natCast_pos.mpr (by omega)
    have m1' : (m:ℤ) < 2^53 := by exact_mod_cast m1
    have f0 := f ((m*w/quarter : ℕ) : ℤ) m0' m1'
    have f1 := f ((m*w/quarter : ℕ) + 1 : ℤ) m0' m1'
    have d : (m:ℤ)*w = quarter * ((m*w/quarter : ℕ) : ℤ) + ((m*w%quarter : ℕ) : ℤ) := by
      have : ((quarter * (m*w/quarter) + m*w%quarter : ℕ) : ℤ) = (m*w : ℕ) :=
        congrArg _ (Nat.div_add_mod (m*w) quarter)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at this
      exact this.symm
    have lt : m*w%quarter < quarter := Nat.mod_lt _ N0
    generalize m*w/quarter = K at *
    generalize m*w%quarter = V at *
    rw [show (m:ℤ)*w - K*quarter = V by rw [d]; ring, abs_of_nonneg (Nat.cast_nonneg V)] at f0
    rw [show (m:ℤ)*w - (K+1)*quarter = -(quarter - V) by rw [d]; ring, abs_neg,
      abs_of_nonneg (by have : (V:ℤ) < quarter := Nat.cast_lt.mpr lt
                        linarith)] at f1
    generalize quarter = N at *
    generalize least = L at *
    omega

/-! The angle -/

/-- The table over the real numbers. -/
theorem table_real : (table:ℝ) * π ≤ 2^1217 ∧ (2:ℝ)^1217 ≤ (table + 1) * π := by
  obtain ⟨a, b⟩ := table_near
  have p := piNat_near (n := 21) (by norm_num)
  have o := one_real 21
  have six : 6 ≤ piNat 21 := by
    by_contra c
    rw [show piNat 21 - 6 = 0 by omega, Nat.mul_zero] at b
    have := Nat.mul_pos (Nat.two_pow_pos 1217) (one_pos 21)
    omega
  have a := (Nat.cast_le (α := ℝ)).mpr a
  have b := (Nat.cast_le (α := ℝ)).mpr b
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at a
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub six, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_ofNat] at b
  have t0 : (0:ℝ) ≤ table := Nat.cast_nonneg _
  generalize (table:ℝ) = t at *
  generalize (piNat 21 : ℝ) = P at *
  generalize (one 21 : ℝ) = u at *
  generalize (2:ℝ)^1217 = G at *
  rw [abs_le] at p
  constructor
  · refine le_of_mul_le_mul_right ?_ o
    have := mul_le_mul_of_nonneg_left (show u*π ≤ P + 6 by linarith [p.1]) t0
    linarith
  · refine le_of_mul_le_mul_right ?_ o
    have := mul_le_mul_of_nonneg_left (show P - 6 ≤ u*π by linarith [p.2])
      (show 0 ≤ t + 1 by linarith)
    linarith

/-- The window is a number of units below `2^(p+64) * 2/π`, up to multiples of `2^192`. -/
theorem window_real {p : ℕ} (hi : p < 1098) : ∃ h : ℕ,
    (window p + 2^192 * h : ℝ) * π ≤ 2^(p+65) ∧
      (2:ℝ)^(p+65) ≤ (window p + 2^192 * h + 1 + 1/2^54) * π := by
  obtain ⟨a, b⟩ := table_real
  refine ⟨table * 2^p / 2^1152 / 2^192, ?_⟩
  have e : ((table * 2^p / 2^1152 : ℕ) : ℝ) =
      window p + 2^192 * ((table * 2^p / 2^1152 / 2^192 : ℕ) : ℝ) := by
    have : ((2^192 * (table * 2^p / 2^1152 / 2^192) + table * 2^p / 2^1152 % 2^192 : ℕ) : ℝ) =
      ((table * 2^p / 2^1152 : ℕ) : ℝ) := congrArg _ (Nat.div_add_mod _ _)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    unfold window
    linarith
  rw [← e]
  obtain ⟨c, d⟩ := div_near (table * 2^p) (show 0 < 2^1152 from Nat.two_pow_pos _)
  generalize ((table * 2^p / 2^1152 : ℕ) : ℝ) = F at c d ⊢
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at c d
  have G : (0:ℝ) < 2^1152 := by positivity
  have s : (2:ℝ)^(p+65) * 2^1152 = 2^1217 * 2^p := by rw [← pow_add, ← pow_add]; congr 1; omega
  have small : (2:ℝ)^p ≤ 1/2^54 * 2^1152 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have q0 : (0:ℝ) < 2^p := by positivity
  generalize (table:ℝ) = t at *
  generalize (2:ℝ)^p = q at *
  generalize (2:ℝ)^(p+65) = R at *
  generalize (2:ℝ)^1217 = A at *
  generalize (2:ℝ)^1152 = D at *
  have p0 := pi_pos
  rw [le_div_iff₀ G] at c
  rw [sub_lt_iff_lt_add, div_lt_iff₀ G] at d
  constructor
  · refine le_of_mul_le_mul_right ?_ G
    rw [s]
    calc F*π*D = (F*D)*π := by ring
      _ ≤ (t*q)*π := by gcongr
      _ = (t*π)*q := by ring
      _ ≤ A*q := by gcongr
  · refine le_of_mul_le_mul_right ?_ G
    rw [s]
    calc A*q ≤ ((t+1)*π)*q := by gcongr
      _ = (t*q + q)*π := by ring
      _ ≤ ((F+1)*D + 1/2^54*D)*π := by gcongr
      _ = _ := by ring

theorem argument_real {u : W64} (lo : 0x3e40000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x7ff0000000000000) : real64 u * 2^126 = mant u * 2^start u := by
  have p := (real64_split u).1 (by omega)
  rw [Nat.mod_eq_of_lt (by omega), show u.toNat = (start u + 948) * 2^52 + mant u by
    unfold start mant; omega, value_normal (by unfold mant; omega) (by unfold mant; omega)] at p
  rw [p, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have e : (2:ℝ)^1074 = 2^948 * 2^126 := by rw [← pow_add]
  rw [e]
  have a : (0:ℝ) < 2^948 := by positivity
  have b : (0:ℝ) < 2^126 := by positivity
  generalize (2:ℝ)^948 = A at *
  generalize (2:ℝ)^126 = B at *
  field_simp

/-- **The angle.** The number `x` is a multiple of four quarter turns, `turns` units and a rest `η`
that is less than `2^-136` quarter turns. -/
theorem angle_real {u : W64} (lo : 0x3e40000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x7ff0000000000000) : ∃ (K : ℕ) (η : ℝ), 0 ≤ η ∧ η ≤ 2^53 + 1 ∧
      real64 u = (4*K + (turns u + η)/2^190) * (π/2) := by
  have lp : start u < 1098 := by unfold start; omega
  obtain ⟨h, a, b⟩ := window_real lp
  have x := argument_real lo hi
  have m1 : (mant u : ℝ) ≤ 2^53 := by
    have : mant u ≤ 2^53 := by unfold mant; omega
    exact_mod_cast this
  have m0 : (0:ℝ) ≤ mant u := Nat.cast_nonneg _
  have e : ((mant u * window (start u) : ℕ) : ℝ) =
      2^192 * ((mant u * window (start u) / 2^192 : ℕ) : ℝ) + turns u := by
    have : ((2^192 * (mant u * window (start u) / 2^192) + mant u * window (start u) % 2^192 : ℕ) :
      ℝ) = ((mant u * window (start u) : ℕ) : ℝ) := congrArg _ (Nat.div_add_mod _ _)
    rw [Nat.cast_add, Nat.cast_mul (2^192), Nat.cast_pow, Nat.cast_ofNat] at this
    exact this.symm
  rw [Nat.cast_mul] at e
  refine ⟨mant u * h + mant u * window (start u) / 2^192,
    real64 u * (2/π) * 2^190 - mant u * (window (start u) + 2^192 * h), ?_, ?_, ?_⟩
  all_goals
    have p0 := pi_pos
    have s : (2:ℝ)^(start u + 65) * mant u = real64 u * 2 * 2^190 := by
      rw [pow_add]
      linear_combination (-(2:ℝ)^65) * x
  · have := mul_le_mul_of_nonneg_right a m0
    rw [sub_nonneg, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ p0, ← s]
    linarith
  · have := mul_le_mul_of_nonneg_right b m0
    rw [sub_le_iff_le_add, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ p0, ← s]
    have t : (mant u : ℝ) * (1 + 1/2^54) * π ≤ (2^53 + 1) * π := by
      gcongr
      calc (mant u : ℝ) * (1 + 1/2^54) ≤ 2^53 * (1 + 1/2^54) := by gcongr
        _ ≤ _ := by norm_num
    linarith
  · rw [Nat.cast_add, Nat.cast_mul]
    have t : (turns u : ℝ) = mant u * window (start u) -
      2^192 * ((mant u * window (start u) / 2^192 : ℕ) : ℝ) := by rw [e]; ring
    rw [t]
    field_simp
    ring

/-! The words -/

/-- A rounded multiple of a power of two is a multiple of it. -/
theorem grid {n g : ℤ} {w : W64} (hw : Rounded64 (n * 2^g) w) (fw : finite w) (lo : -1000 ≤ g)
    (r : |(n:ℝ) * 2^g| ≤ 2^1023) : ∃ k : ℤ, real64 w = k * 2^g := by
  by_cases h : |n| ≤ 2^53
  · exact ⟨n, (hw.exact_of rfl h (by omega) r).2⟩
  have g0 : (0:ℝ) < 2^g := by positivity
  have big : (2:ℝ)^53 + 1 ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (by omega : (2:ℤ)^53 + 1 ≤ |n|)
  have size : |(n:ℝ) * 2^g| = |(n:ℝ)| * 2^g := by rw [abs_mul, abs_of_pos g0]
  have er := hw.error_normal fw (by
    rw [size]
    have : (1:ℝ)/2^1022 ≤ 1 * 2^g := by
      rw [one_mul, one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    exact this.trans (by gcongr; linarith [show (0:ℝ) < 2^53 by positivity]))
  obtain ⟨m, e, hm, m1, -, -, -⟩ := mantissa fw
  have m1 : |(m:ℝ)| ≤ 2^53 - 1 := by
    rw [← Int.cast_abs]; exact_mod_cast (by omega : |m| ≤ 2^53 - 1)
  have ge : g ≤ e := by
    by_contra c
    have e0 : (0:ℝ) < 2^e := by positivity
    have : (2:ℝ)^e ≤ 2^g := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have lw : |real64 w| ≤ (2^53 - 1) * 2^g := by
      rw [hm, abs_mul, abs_of_pos e0]
      gcongr
    have := abs_sub_abs_le_abs_sub ((n:ℝ) * 2^g) (real64 w)
    rw [abs_sub_comm] at this
    rw [size] at this er
    have := mul_le_mul_of_nonneg_right big g0.le
    nlinarith
  refine ⟨m * 2^(e-g).toNat, ?_⟩
  rw [hm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, ← zpow_natCast,
    ← zpow_add₀ (by norm_num)]
  congr 2
  omega

theorem grid_least {n g : ℤ} (h : (n:ℝ) * 2^g ≠ 0) : (2:ℝ)^g ≤ |(n:ℝ) * 2^g| := by
  have g0 : (0:ℝ) < 2^g := by positivity
  have n0 : n ≠ 0 := by rintro rfl; simp at h
  rw [abs_mul, abs_of_pos g0]
  have : (1:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
  nlinarith

theorem word_pow : (finite 0x3c10000000000000#64 ∧ real64 0x3c10000000000000#64 = 2^(-62:ℤ)) ∧
    (finite 0x3a10000000000000#64 ∧ real64 0x3a10000000000000#64 = 2^(-94:ℤ)) ∧
    (finite 0x3610000000000000#64 ∧ real64 0x3610000000000000#64 = 2^(-158:ℤ)) := by
  have a := Near.const (w := 0x3c10000000000000#64) (1/2^62) 0 (by decide +kernel) rfl rfl
  have b := Near.const (w := 0x3a10000000000000#64) (1/2^94) 0 (by decide +kernel) rfl rfl
  have c := Near.const (w := 0x3610000000000000#64) (1/2^158) 0 (by decide +kernel) rfl rfl
  refine ⟨⟨a.1, ?_⟩, ⟨b.1, ?_⟩, ⟨c.1, ?_⟩⟩
  · rw [sub_eq_zero.mp (abs_nonpos_iff.mp (a.2.trans (le_of_eq Rat.cast_zero)))]; norm_num
  · rw [sub_eq_zero.mp (abs_nonpos_iff.mp (b.2.trans (le_of_eq Rat.cast_zero)))]; norm_num
  · rw [sub_eq_zero.mp (abs_nonpos_iff.mp (c.2.trans (le_of_eq Rat.cast_zero)))]; norm_num

/-- `π/2` in two parts. -/
theorem half_pi : (finite 0x3ff921fb54442d18#64 ∧ finite 0x3c91a62633145c07#64) ∧
    1.57 ≤ real64 0x3ff921fb54442d18#64 ∧ real64 0x3ff921fb54442d18#64 ≤ 1.5708 ∧
    0 ≤ real64 0x3c91a62633145c07#64 ∧ real64 0x3c91a62633145c07#64 ≤ 0.6/2^53 ∧
    |real64 0x3ff921fb54442d18#64 + real64 0x3c91a62633145c07#64 - π/2| ≤ 1/2^108 := by
  have a := Near.const (w := 0x3ff921fb54442d18#64) (0x1921fb54442d18/2^52) 0
    (by decide +kernel) rfl rfl
  have b := Near.const (w := 0x3c91a62633145c07#64) (0x11a62633145c07/2^106) 0
    (by decide +kernel) rfl rfl
  have a' := sub_eq_zero.mp (abs_nonpos_iff.mp (a.2.trans (le_of_eq Rat.cast_zero)))
  have b' := sub_eq_zero.mp (abs_nonpos_iff.mp (b.2.trans (le_of_eq Rat.cast_zero)))
  rw [a', b']
  refine ⟨⟨a.1, b.1⟩, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have p := piNat_near (n := 3) (by norm_num)
  have q : (0x1921fb54442d18 * 2^54 + 0x11a62633145c07) * 2^23 ≤ piNat 3 + 2^20 ∧
      piNat 3 ≤ (0x1921fb54442d18 * 2^54 + 0x11a62633145c07) * 2^23 + 2^20 := by decide +kernel
  have q1 := (Nat.cast_le (α := ℝ)).mpr q.1
  have q2 := (Nat.cast_le (α := ℝ)).mpr q.2
  rw [show (one 3 : ℝ) = 2^128 by unfold one; norm_num, abs_le] at p
  push_cast at q1 q2 ⊢
  generalize (piNat 3 : ℝ) = P at *
  rw [abs_le]
  constructor <;> linarith [p.1, p.2]

/-- The third part, the only one that is rounded. -/
theorem third (l : W64) : let z := dmul (u64d l) 0x3610000000000000#64
    finite z ∧ (∃ n : ℤ, real64 z = n * 2^(-158:ℤ)) ∧ 0 ≤ real64 z ∧ real64 z ≤ 1/2^94 ∧
      |real64 z - l.toNat/2^158| ≤ 1/2^147 := by
  intro z
  obtain ⟨-, -, fc, hc⟩ := word_pow
  have R := u64d_rounded l
  have f := u64d_finite l
  have l1 : (l.toNat:ℝ) ≤ 2^64 := by exact_mod_cast l.isLt.le
  have l0 : (0:ℝ) ≤ l.toNat := Nat.cast_nonneg _
  have up := R.le_pow (e := 64) (by norm_num) (by norm_num) (by
    rw [abs_of_nonneg l0]; exact_mod_cast l1)
  have low : 0 ≤ real64 (u64d l) := by
    have := R.word_le finite_zero (by rw [real64_zero]; exact l0)
    rwa [real64_zero] at this
  have err := R.error_int f (n := l.toNat * 2^1074) (by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)])
  obtain ⟨n, hn⟩ := grid (n := l.toNat) (g := 0) (w := u64d l) (by simpa using R) f (by norm_num)
    (by
      rw [zpow_zero, mul_one, Int.cast_natCast, abs_of_nonneg l0]
      exact l1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [zpow_zero, mul_one] at hn
  have size : |real64 (u64d l) * 2^(-158:ℤ)| ≤ 2^1023 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^(-158:ℤ) by positivity)]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2:ℝ)^20 ≤ 2^1023)
    calc |real64 (u64d l)| * (2:ℝ)^(-158:ℤ) ≤ 2^(64:ℤ) * 2^(-158:ℤ) := by gcongr
      _ ≤ 2^20 := by norm_num
  have ex : finite z ∧ real64 z = real64 (u64d l) * 2^(-158:ℤ) := by
    by_cases n0 : (n:ℝ) = 0
    · have h := dmul_rounded f fc
      rw [hc] at h
      exact h.exact_of (m := 0) (e := 0) (by rw [hn, n0]; simp) (by norm_num) (by norm_num) size
    · refine dmul_pow f fc hc size (.inl ?_)
      rw [hn]
      refine le_trans ?_ (grid_least (mul_ne_zero n0 (by positivity)))
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p : (2:ℝ)^(-158:ℤ) = 1/2^158 := by norm_num
  have q : (2:ℝ)^(64:ℤ) = 2^64 := by norm_num
  rw [q] at up
  rw [abs_of_nonneg l0] at err
  refine ⟨ex.1, ⟨n, by rw [ex.2, hn]⟩, ?_, ?_, ?_⟩
  · rw [ex.2]; positivity
  · rw [ex.2, p]
    have := (le_abs_self _).trans up
    linarith
  · rw [ex.2, p]
    rw [abs_le] at err ⊢
    constructor <;> linarith [err.1, err.2]

/-- The sum of the three parts. -/
theorem parts {x y z : W64} {i k n : ℤ} (fx : finite x) (fy : finite y) (fz : finite z)
    (hx : real64 x = i * 2^(-62:ℤ)) (hy : real64 y = k * 2^(-94:ℤ))
    (hz : real64 z = n * 2^(-158:ℤ)) (hi : |i| ≤ 2^53) (k0 : 0 ≤ k) (k1 : k < 2^32)
    (z0 : 0 ≤ real64 z) (z1 : real64 z ≤ 1/2^94) :
    let v := asif_m64_fast_two_sum x y
    let d := asif_m64_fast_two_sum v.hi (dadd v.lo z)
    finiteDD d ∧ |real64 d.lo| ≤ |realDD d|/2^53 ∧
      (real64 d.hi = 0 ∨ 1/2^158 ≤ |real64 d.hi|) ∧ |realDD d| ≤ 1 ∧
      |realDD d - (real64 x + real64 y + real64 z)| ≤
        |real64 x + real64 y + real64 z|/2^105 + 1/2^146 := by
  intro v d
  have p62 : (2:ℝ)^(-62:ℤ) = 1/2^62 := by norm_num
  have p94 : (2:ℝ)^(-94:ℤ) = 1/2^94 := by norm_num
  have p158 : (2:ℝ)^(-158:ℤ) = 1/2^158 := by norm_num
  have big {v : ℝ} (h : |v| ≤ 2^20) : |v| ≤ 2^1020 :=
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hi' : |(i:ℝ)| ≤ 2^53 := by rw [← Int.cast_abs]; exact_mod_cast hi
  have k0' : (0:ℝ) ≤ k := by exact_mod_cast k0
  have k1' : (k:ℝ) ≤ 2^32 := by exact_mod_cast k1.le
  have X : |real64 x| ≤ 1/2^9 := by
    rw [hx, p62, abs_mul, abs_of_pos (show (0:ℝ) < 1/2^62 by positivity)]
    calc |(i:ℝ)| * (1/2^62) ≤ 2^53 * (1/2^62) := by gcongr
      _ = _ := by norm_num
  have Y0 : 0 ≤ real64 y := by rw [hy]; positivity
  have Y1 : real64 y ≤ 1/2^62 := by rw [hy, p94]; linarith
  have Y : |real64 y| ≤ 1/2^62 := by rwa [abs_of_nonneg Y0]
  -- The first sum, a multiple of `2^-94`.
  have sum : real64 x + real64 y = ((i * 2^32 + k : ℤ) : ℝ) * 2^(-94:ℤ) := by
    rw [hx, hy, p62, p94]; push_cast; ring
  have S : |real64 x + real64 y| ≤ 1/2^8 := (abs_sum X Y).trans (by norm_num)
  obtain ⟨⟨fa, fb⟩, ea, eb, b1⟩ := fast_two_sum fx fy (big (X.trans (by norm_num)))
    (big (Y.trans (by norm_num))) (by
      by_cases h : (i:ℝ) = 0
      · right; rw [hx, h, zero_mul]
      · left
        refine Y.trans ?_
        rw [← p62, hx]
        exact grid_least (mul_ne_zero h (by positivity)))
  have ra : Rounded64 (((i * 2^32 + k : ℤ) : ℝ) * 2^(-94:ℤ)) v.hi := by
    rw [← sum]; exact ea ▸ dadd_rounded fx fy
  have fa : finite v.hi := fa
  have fb : finite v.lo := fb
  have eb : real64 v.hi + real64 v.lo = real64 x + real64 y := eb
  have b1 : |real64 v.lo| ≤ |real64 x + real64 y|/2^53 := b1
  rw [← sum] at ra
  have ga : ∃ a : ℤ, real64 v.hi = a * 2^(-158:ℤ) := by
    refine grid (n := (i * 2^32 + k) * 2^64) ?_ fa (by norm_num) ?_
    · have : real64 x + real64 y = (((i * 2^32 + k) * 2^64 : ℤ) : ℝ) * 2^(-158:ℤ) := by
        rw [sum, p94, p158]; push_cast; ring
      rwa [← this]
    · have : real64 x + real64 y = (((i * 2^32 + k) * 2^64 : ℤ) : ℝ) * 2^(-158:ℤ) := by
        rw [sum, p94, p158]; push_cast; ring
      rw [← this]
      exact in_range (S.trans (by norm_num))
  have gb : ∃ b : ℤ, real64 v.lo = b * 2^(-158:ℤ) := by
    obtain ⟨a, ha⟩ := ga
    refine ⟨(i * 2^32 + k) * 2^64 - a, ?_⟩
    rw [show real64 v.lo = real64 x + real64 y - real64 v.hi by linarith, sum, ha, p94, p158]
    push_cast; ring
  -- The second one, with the third part.
  have B : |real64 v.lo| ≤ 1/2^61 := by linarith
  have Z : |real64 z| ≤ 1/2^94 := by rwa [abs_of_nonneg z0]
  have W0 : |real64 v.lo + real64 z| ≤ |real64 x + real64 y|/2^53 + 1/2^94 := abs_sum b1 Z
  obtain ⟨fw, ew⟩ := dadd_spec fb fz (in_range (W0.trans (by linarith)))
  have rw' := dadd_rounded fb fz
  have gw : ∃ c : ℤ, real64 (dadd v.lo z) = c * 2^(-158:ℤ) := by
    obtain ⟨b, hb⟩ := gb
    have e : real64 v.lo + real64 z = ((b + n : ℤ) : ℝ) * 2^(-158:ℤ) := by
      rw [hb, hz]; push_cast; ring
    refine grid (n := b + n) (by rwa [← e]) fw (by norm_num) ?_
    rw [← e]
    exact in_range (W0.trans (by linarith))
  have W1 : |real64 (dadd v.lo z)| ≤ (|real64 x + real64 y|/2^53 + 1/2^94)*(1 + 1/2^53) := by
    have h := abs_sum ew W0
    rw [sub_add_cancel] at h
    linarith
  have H1 : |real64 v.hi| ≤ 1/2^7 := by
    have h := abs_dif (x := real64 x + real64 y) S B
    rw [show real64 x + real64 y - real64 v.lo = real64 v.hi by linarith] at h
    exact h.trans (by norm_num)
  have order : |real64 (dadd v.lo z)| ≤ |real64 v.hi| ∨ real64 v.hi = 0 := by
    by_cases small : |i * 2^32 + k| ≤ 2^53
    · -- The first sum is exact.
      have ex := (ra.exact_of sum small (by norm_num) (in_range (S.trans (by norm_num)))).2
      have lz : real64 v.lo = 0 := by linarith
      by_cases n0 : ((i * 2^32 + k : ℤ) : ℝ) = 0
      · right; rw [ex, sum, n0, zero_mul]
      · left
        have h := rw'.le_pow (e := -94) (by norm_num) (by norm_num)
          (by rw [lz, zero_add, p94]; exact Z)
        refine h.trans ?_
        rw [ex, sum]
        exact grid_least (mul_ne_zero n0 (by positivity))
    · left
      have h1 : (2:ℝ)^53 * (1/2^94) ≤ |real64 x + real64 y| := by
        rw [sum, p94, abs_mul, abs_of_pos (show (0:ℝ) < 1/2^94 by positivity)]
        gcongr
        rw [← Int.cast_abs]
        exact_mod_cast (not_le.mp small).le
      have h2 := abs_sub_abs_le_abs_sub (real64 x + real64 y) (real64 v.lo)
      rw [show real64 x + real64 y - real64 v.lo = real64 v.hi by linarith] at h2
      linarith
  obtain ⟨⟨fh, fl⟩, eh, el, l1⟩ := fast_two_sum fa fw (big (H1.trans (by norm_num)))
    (big (W1.trans (by linarith))) order
  have el : realDD d = real64 v.hi + real64 (dadd v.lo z) := el
  have D : |realDD d - (real64 x + real64 y + real64 z)| ≤
      |real64 x + real64 y + real64 z|/2^105 + 1/2^146 := by
    rw [el, show real64 v.hi + real64 (dadd v.lo z) - (real64 x + real64 y + real64 z) =
      real64 (dadd v.lo z) - (real64 v.lo + real64 z) by linarith]
    have h := abs_dif (x := real64 x + real64 y + real64 z) le_rfl Z
    rw [add_sub_cancel_right] at h
    linarith [abs_nonneg (real64 x + real64 y + real64 z)]
  refine ⟨⟨fh, fl⟩, by rw [el]; exact l1, ?_, ?_, D⟩
  · by_cases h : real64 d.hi = 0
    · exact .inl h
    · right
      have rd : Rounded64 (real64 v.hi + real64 (dadd v.lo z)) d.hi := eh ▸ dadd_rounded fa fw
      obtain ⟨a, ha⟩ := ga
      obtain ⟨c, hc⟩ := gw
      have e : real64 v.hi + real64 (dadd v.lo z) = ((a + c : ℤ) : ℝ) * 2^(-158:ℤ) := by
        rw [ha, hc]; push_cast; ring
      obtain ⟨m, hm⟩ := grid (n := a + c) (by rwa [← e]) fh (by norm_num) (by
        rw [← e]; exact in_range ((abs_sum H1 W1).trans (by linarith)))
      rw [hm] at h ⊢
      rw [← p158]
      exact grid_least h
  · rw [el]
    exact (abs_sum H1 W1).trans (by linarith)

theorem Rounded64.zero {y : W64} (h : Rounded64 0 y) : finite y ∧ real64 y = 0 :=
  h.exact finite_zero real64_zero.symm

/-- The product with `π/2`. -/
theorem product {a b : W64} (fa : finite a) (fb : finite b)
    (hb : |real64 b| ≤ |real64 a + real64 b|/2^53) (ha : real64 a = 0 ∨ 1/2^158 ≤ |real64 a|)
    (le : |real64 a + real64 b| ≤ 1) :
    let h := asif_m64_two_prod a 0x3ff921fb54442d18#64
    let l := dfma a 0x3c91a62633145c07#64 (dfma b 0x3ff921fb54442d18#64 h.lo)
    finite h.hi ∧ finite l ∧ |real64 l| ≤ |real64 h.hi|/2^51 ∧
      |real64 h.hi + real64 l - (real64 a + real64 b)*(π/2)| ≤ |real64 a + real64 b|/2^101 := by
  intro h l
  obtain ⟨⟨fC, fE⟩, C0, C1, E0, E1, CE⟩ := half_pi
  have ht : h = asif_m64_two_prod a 0x3ff921fb54442d18#64 := rfl
  have hl : l = dfma a 0x3c91a62633145c07#64 (dfma b 0x3ff921fb54442d18#64 h.lo) := rfl
  clear_value l h
  generalize 0x3ff921fb54442d18#64 = c at *
  generalize 0x3c91a62633145c07#64 = e at *
  rcases ha with a0 | ha
  · -- Nothing is left.
    have b0 : real64 b = 0 := by
      rw [a0, zero_add] at hb
      have := abs_nonneg (real64 b)
      exact abs_nonpos_iff.mp (by linarith)
    obtain ⟨⟨fh, fl⟩, -, eh, l0⟩ := two_prod_exact fa fC (by rw [a0]; simp)
      (.inr (by rw [a0]; simp))
    rw [← ht] at fh fl eh l0
    rw [a0, zero_mul, abs_zero, zero_div] at l0
    have l0 := abs_nonpos_iff.mp l0
    have h0 : real64 h.hi = 0 := by
      unfold realDD at eh
      rw [a0, zero_mul, l0, add_zero] at eh
      exact eh
    have r1 := dfma_rounded fb fC fl
    rw [b0, l0, zero_mul, add_zero] at r1
    obtain ⟨f1, e1⟩ := Rounded64.zero r1
    have r2 := dfma_rounded fa fE f1
    rw [a0, e1, zero_mul, add_zero, ← hl] at r2
    obtain ⟨f2, e2⟩ := Rounded64.zero r2
    exact ⟨fh, f2, by rw [e2, h0]; simp, by rw [e2, h0, a0, b0]; simp⟩
  · have A1 : |real64 a| ≤ 1.001 := by
      have := abs_dif le hb
      rw [add_sub_cancel_right] at this
      linarith
    have D : |real64 a + real64 b| ≤ 1.001*|real64 a| := by
      have := abs_add_le (real64 a) (real64 b)
      linarith
    have A : |real64 a| ≤ 1.001*|real64 a + real64 b| := by
      have := abs_dif (le_refl |real64 a + real64 b|) hb
      rw [add_sub_cancel_right] at this
      linarith
    have cp : |real64 c| ≤ 1.5708 := by rw [abs_of_nonneg (by linarith)]; exact C1
    have ep : |real64 e| ≤ 0.6/2^53 := by rw [abs_of_nonneg E0]; exact E1
    have ac : |real64 a * real64 c| = |real64 a| * real64 c := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ real64 c by linarith)]
    have a0 := abs_nonneg (real64 a)
    obtain ⟨⟨fh, fl⟩, -, eh, l1⟩ := two_prod_exact fa fC (in_range (by rw [ac]; nlinarith))
      (.inl (by
      have : (2:ℝ)^(-969:ℤ) ≤ 1/2^158 := by
        rw [show (1:ℝ)/2^158 = 2^(-158:ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have up := mul_le_mul_of_nonneg_left (show 1 ≤ real64 c by linarith) a0
      rw [ac]
      exact this.trans (ha.trans (by linarith))))
    rw [← ht] at fh fl eh l1
    unfold realDD at eh
    rw [ac] at l1
    have t : tiny ≤ |real64 a|/2^200 := by
      have := tiny_le (k := 358) (by norm_num)
      linarith [show (1:ℝ)/2^358 = 1/2^158/2^200 by norm_num]
    have r1 := dfma_rounded fb fC fl
    have r2 {w : W64} (fw : finite w) := dfma_rounded fa fE fw
    generalize real64 a = α at *
    generalize real64 b = β at *
    generalize real64 c = γ at *
    generalize real64 e = ε at *
    generalize hδ : |α| = δ at *
    have l2 : |real64 h.lo| ≤ 1.5708*δ/2^53 := l1.trans (by
      rw [mul_comm]; gcongr)
    have b2 : |β| ≤ 1.001*δ/2^53 := hb.trans (by gcongr)
    -- The two rounded steps.
    have p1 : |β*γ| ≤ 1.573*δ/2^53 := by
      rw [abs_mul]
      calc |β| * |γ| ≤ (1.001*δ/2^53)*1.5708 := by gcongr
        _ ≤ _ := by linarith
    have p2 := abs_sum p1 l2
    have f1 := r1.finite (in_range (p2.trans (by linarith)))
    have e1 := r1.error f1
    have q1 : |real64 (dfma b c h.lo)| ≤ 3.15*δ/2^53 := by
      have := abs_sum e1 p2
      rw [sub_add_cancel] at this
      linarith
    have r2 := r2 f1
    rw [← hl] at r2
    have p3 : |α*ε| ≤ 0.6*δ/2^53 := by
      rw [abs_mul, hδ]
      calc δ * |ε| ≤ δ*(0.6/2^53) := by gcongr
        _ = _ := by ring
    have p4 := abs_sum p3 q1
    have f2 := r2.finite (in_range (p4.trans (by linarith)))
    have e2 := r2.error f2
    have q2 := abs_sum e2 p4
    rw [sub_add_cancel] at q2
    have hh : 1.569*δ ≤ |real64 h.hi| := by
      have := abs_sub_abs_le_abs_sub (α*γ) (real64 h.lo)
      rw [show α*γ - real64 h.lo = real64 h.hi by linarith, ac] at this
      nlinarith
    refine ⟨fh, f2, by linarith, ?_⟩
    have c1 : |α*(γ + ε - π/2)| ≤ δ*(1/2^108) := by rw [abs_mul, hδ]; gcongr
    have c2 : |β*(γ - π/2)| ≤ 1.001*δ/2^53*(1/2^52) := by
      rw [abs_mul]
      gcongr
      rw [abs_le] at CE ⊢
      constructor <;> linarith [CE.1, CE.2]
    have split : real64 h.hi + real64 l - (α + β)*(π/2) =
        (real64 l - (α*ε + real64 (dfma b c h.lo))) +
        (real64 (dfma b c h.lo) - (β*γ + real64 h.lo)) + α*(γ + ε - π/2) + β*(γ - π/2) := by
      linear_combination eh
    rw [split]
    refine (abs_sum (abs_sum (abs_sum e2 e1) c1) c2).trans ?_
    linarith

theorem half_pi_le : π/2 ≤ 1.5708 := by linarith [pi_lt_d4]

theorem chain {H D s ρ : ℝ} (h1 : |H - D*(π/2)| ≤ |D|/2^101)
    (h2 : |D - s| ≤ |s|/2^105 + 1/2^146) (h3 : |s - ρ| ≤ 1/2^147) :
    |H - ρ*(π/2)| ≤ |ρ|/2^100 + 1/2^144 := by
  have a1 := abs_sum h3 (le_refl |ρ|)
  have a2 := abs_sum h2 h3
  rw [sub_add_cancel] at a1
  rw [sub_add_sub_cancel] at a2
  have a3 := abs_sum a2 (le_refl |ρ|)
  rw [sub_add_cancel] at a3
  have a4 : |(D - ρ)*(π/2)| ≤ (|s|/2^105 + 1/2^146 + 1/2^147)*1.5708 := by
    rw [abs_mul, abs_of_pos (show 0 < π/2 by positivity)]
    exact mul_le_mul a2 half_pi_le (by positivity) (by positivity)
  rw [show H - ρ*(π/2) = (H - D*(π/2)) + (D - ρ)*(π/2) by ring]
  refine (abs_sum h1 a4).trans ?_
  linarith [abs_nonneg ρ]

/-- The three parts of the rest as an angle. -/
theorem radians_spec {i k l : W64} (hi : |i.toInt| ≤ 2^53) (hk : k.toNat < 2^32) {ρ : ℝ}
    (hρ : ρ = (i.toInt + k.toNat/2^32 + l.toNat/2^96)/2^62) :
    let r := radians i k l
    finite r.hi ∧ finite r.lo ∧ |real64 r.lo| ≤ |real64 r.hi|/2^51 ∧
      |real64 r.hi + real64 r.lo - ρ*(π/2)| ≤ |ρ|/2^100 + 1/2^144 := by
  obtain ⟨⟨fp, hp⟩, ⟨fq, hq⟩, -⟩ := word_pow
  have p62 : (2:ℝ)^(-62:ℤ) = 1/2^62 := by norm_num
  have p94 : (2:ℝ)^(-94:ℤ) = 1/2^94 := by norm_num
  have hi' : |(i.toInt:ℝ)| ≤ 2^53 := by rw [← Int.cast_abs]; exact_mod_cast hi
  have hk' : (k.toNat:ℝ) ≤ 2^32 := by exact_mod_cast hk.le
  obtain ⟨fi, ei⟩ := i64d_exact hi
  obtain ⟨fk, ek⟩ := u64d_exact (show k.toNat ≤ 2^53 by omega)
  have rx := dmul_rounded fi fp
  have ry := dmul_rounded fk fq
  rw [ei, hp] at rx
  rw [ek, hq] at ry
  obtain ⟨fx, ex⟩ := rx.exact_of rfl hi (by norm_num) (in_range (by
    rw [p62, abs_mul, abs_of_pos (show (0:ℝ) < 1/2^62 by positivity)]; linarith))
  obtain ⟨fy, ey⟩ := ry.exact_of (m := k.toNat) (e := -94) (by rw [Int.cast_natCast])
    (by rw [abs_of_nonneg (by omega)]; omega) (by norm_num) (in_range (by
      rw [p94, abs_of_nonneg (by positivity)]; linarith))
  obtain ⟨fz, ⟨n, hn⟩, z0, z1, ez⟩ := third l
  obtain ⟨⟨fh, fl⟩, d1, d2, d3, d4⟩ := parts fx fy fz ex (k := k.toNat)
    (by rw [ey, Int.cast_natCast]) hn hi (by omega) (by omega) z0 z1
  obtain ⟨g1, g2, g3, g4⟩ := product fh fl d1 d2 d3
  refine ⟨g1, g2, g3, ?_⟩
  have near : |real64 (dmul (i64d i) 0x3c10000000000000#64) +
      real64 (dmul (u64d k) 0x3a10000000000000#64) +
      real64 (dmul (u64d l) 0x3610000000000000#64) - ρ| ≤ 1/2^147 := by
    rw [ex, ey, p62, p94, hρ]
    convert ez using 2
    ring
  exact chain g4 d4 near

/-! The result -/

/-- The high word at an end of the quarter turn, for a distance `a` from it. -/
theorem high_ge {h ρ a : ℝ} (a0 : 1/2^64 ≤ a) (ρ0 : 0.99*a ≤ ρ)
    (hs : |h - ρ*(π/2)| ≤ |h|/2^51 + (|ρ|/2^100 + 1/2^144)) : 1/2^64 ≤ h := by
  have p2 : 1.57 ≤ π/2 := by linarith [pi_gt_d2]
  have : 1.57*ρ ≤ ρ*(π/2) := by nlinarith
  rw [abs_of_nonneg (show 0 ≤ ρ by linarith)] at hs
  rw [abs_le] at hs
  rcases abs_cases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hs <;> linarith [hs.1, hs.2]

/-- From the rest `v` and the angle `a` in quarter turns to the double-double. -/
theorem turn_spec {v : ℕ} {a : ℝ} {i k l : W64} (hv : v < 2^190)
    (near : |a - v/2^190| ≤ (2^53 + 1)/2^190) (a0 : 1/2^64 ≤ a) (a1 : a ≤ 1 - 1/2^64)
    (hi : i.toInt = (v / 2^128 : ℕ) - (step v * 2^54 : ℕ)) (hk : k.toNat = v / 2^96 % 2^32)
    (hl : l.toNat = v / 2^32 % 2^64) :
    let r := radians i k l
    step v ≤ 256 ∧ finite r.hi ∧ finite r.lo ∧ |real64 r.hi| ≤ 0.003068 ∧
      |real64 r.lo| ≤ |real64 r.hi|/2^51 ∧ (step v = 0 → 1/2^64 ≤ real64 r.hi) ∧
      (step v = 256 → real64 r.hi ≤ -(1/2^64)) ∧
      |π*step v/512 + real64 r.hi + real64 r.lo - a*(π/2)| ≤ a*(π/2)/2^72 ∧
      |π*step v/512 + real64 r.hi + real64 r.lo - a*(π/2)| ≤ (1 - a)*(π/2)/2^72 := by
  intro r
  have j256 : step v ≤ 256 := by unfold step; omega
  have i53 : -2^53 ≤ i.toInt ∧ i.toInt ≤ 2^53 - 1 := by rw [hi]; unfold step; omega
  have k32 : k.toNat ≤ 2^32 - 1 := by omega
  have l64 : l.toNat ≤ 2^64 - 1 := by omega
  obtain ⟨f, f1, digits⟩ : ∃ f : ℕ, f ≤ 2^32 ∧ (v:ℤ) =
      (i.toInt + step v * 2^54)*2^128 + k.toNat * 2^96 + l.toNat * 2^32 + f := by
    refine ⟨v % 2^32, (Nat.mod_lt _ (by norm_num)).le, ?_⟩
    rw [hi, hk, hl]; push_cast; omega
  have digits := congrArg (Int.cast : ℤ → ℝ) digits
  have low := (Nat.cast_le (α := ℝ)).mpr f1
  have low0 : (0:ℝ) ≤ f := Nat.cast_nonneg _
  have i1 := (Int.cast_le (R := ℝ)).mpr i53.1
  have i2 := (Int.cast_le (R := ℝ)).mpr i53.2
  have k2 := (Nat.cast_le (α := ℝ)).mpr k32
  have l2 := (Nat.cast_le (α := ℝ)).mpr l64
  rw [Nat.cast_sub (by norm_num)] at k2 l2
  push_cast at digits low i1 i2 k2 l2
  have k0 : (0:ℝ) ≤ k.toNat := Nat.cast_nonneg _
  have l0 : (0:ℝ) ≤ l.toNat := Nat.cast_nonneg _
  obtain ⟨g1, g2, g3, g4⟩ := radians_spec (i := i) (k := k) (l := l)
    (by rw [abs_le]; omega) (by omega) rfl
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (i.toInt + k.toNat/2^32 + l.toNat/2^96)/2^62 := ⟨_, rfl⟩
  rw [← hρ] at g4
  have value : (v:ℝ)/2^190 = step v/256 + ρ + f/2^190 := by
    rw [digits, hρ]; ring
  have ρ1 : |ρ| ≤ 1/2^9 := by
    rw [abs_le]
    constructor <;> linarith
  have close : |ρ - (a - step v/256)| ≤ 1.0001/2^137 := by
    rw [abs_le] at near ⊢
    constructor <;> linarith [near.1, near.2]
  have three : |ρ| ≤ 3*a := by
    rw [abs_le] at close
    rcases Nat.eq_zero_or_pos (step v) with z | p
    · rw [z, Nat.cast_zero, zero_div, sub_zero] at close
      rw [z, Nat.cast_zero, zero_div, zero_add] at value
      have : (0:ℝ) ≤ v/2^190 := by positivity
      rw [abs_le]
      constructor <;> linarith [close.1, close.2]
    · have : (1:ℝ) ≤ step v := by exact_mod_cast p
      rw [abs_le] at ρ1 ⊢
      constructor <;> linarith [close.1, close.2, ρ1.1, ρ1.2]
  have three' : |ρ| ≤ 3*(1 - a) := by
    rw [abs_le] at close ρ1 ⊢
    rcases j256.eq_or_lt with z | p
    · rw [z] at close value
      push_cast at close value
      have : (v:ℝ)/2^190 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hv.le
      constructor <;> linarith [close.1, close.2]
    · have : (step v : ℝ) ≤ 255 := by exact_mod_cast (show step v ≤ 255 by omega)
      constructor <;> linarith [close.1, close.2, ρ1.1, ρ1.2]
  have p1 := half_pi_le
  have p2 : 1.57 ≤ π/2 := by linarith [pi_gt_d2]
  have P0 : 0 < π/2 := by positivity
  -- The high word, from the sum.
  have hs : |real64 r.hi - ρ*(π/2)| ≤ |real64 r.hi|/2^51 + (|ρ|/2^100 + 1/2^144) := by
    have := abs_dif g4 g3
    rw [show real64 (radians i k l).hi + real64 (radians i k l).lo - ρ*(π/2) -
      real64 (radians i k l).lo = real64 r.hi - ρ*(π/2) by ring] at this
    linarith
  have ρP : |ρ*(π/2)| ≤ 1.5707964/2^9 := by
    rw [abs_mul, abs_of_pos P0]
    calc |ρ| * (π/2) ≤ 1/2^9 * 1.5707964 := by
          gcongr; linarith [pi_lt_d20]
      _ = _ := by ring
  have total : |π*step v/512 + real64 r.hi + real64 r.lo - a*(π/2)| ≤
      |ρ|/2^100 + 1/2^144 + 1.0001/2^137*(π/2) := by
    have e1 : |(ρ - (a - step v/256))*(π/2)| ≤ 1.0001/2^137*(π/2) := by
      rw [abs_mul, abs_of_pos P0]; gcongr
    rw [show π*step v/512 + real64 r.hi + real64 r.lo - a*(π/2) =
      (real64 r.hi + real64 r.lo - ρ*(π/2)) + (ρ - (a - step v/256))*(π/2) by ring]
    exact abs_sum g4 e1
  refine ⟨j256, g1, g2, ?_, g3, fun z => ?_, fun z => ?_, total.trans ?_, total.trans ?_⟩
  · have := abs_sum hs ρP
    rw [sub_add_cancel] at this
    linarith
  · rw [z, Nat.cast_zero, zero_div, sub_zero, abs_le] at close
    exact high_ge a0 (by linarith [close.1]) hs
  · rw [z, abs_le] at close
    push_cast at close
    have := high_ge (h := -real64 r.hi) (ρ := -ρ) (a := 1 - a) (by linarith)
      (by linarith [close.2]) (by
        rw [abs_neg, abs_neg, neg_mul, neg_sub_neg, abs_sub_comm]
        exact hs)
    linarith
  · have : 1/2^64*(π/2) ≤ a*(π/2) := by gcongr
    have : a*1.57 ≤ a*(π/2) := by gcongr
    linarith
  · have a2 : 1/2^64 ≤ 1 - a := by linarith
    have : 1/2^64*(π/2) ≤ (1 - a)*(π/2) := by gcongr
    have : (1 - a)*1.57 ≤ (1 - a)*(π/2) := by gcongr
    linarith

/-- **The reduction.** For every binary64 number `x` from `2^-27` on, `x`, or `x + π/2` for the
cosine, is `M` quarter turns and an angle `B` in the first one, and `q` is `M` modulo 4. The angle
`A` with `sin A = |sin x|`, or `|cos x|`, is `B` or `π/2 - B`. The result `π j/512 + hi + lo` has an
error below `2^-72 A`, and also below `2^-72 (π/2 - A)`. No `B` is closer than `2^-64` quarter turns to
an end. -/
theorem _root_.AsIfReal.Math64.quarter_turns_ends {cosine : W} {u : W64} (hc : cosine.toNat ≤ 1)
    (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000) :
    let t := asif_m64_quarter_turns cosine u
    ∃ (M : ℤ) (B : ℝ), real64 u + cosine.toNat*(π/2) = M*(π/2) + B ∧
      1/2^64*(π/2) ≤ B ∧ B ≤ (1 - 1/2^64)*(π/2) ∧ M % 4 = t.q.toNat ∧ t.j.toNat ≤ 256 ∧ finite t.r.hi ∧ finite t.r.lo ∧
      |real64 t.r.hi| ≤ 0.003068 ∧ |real64 t.r.lo| ≤ |real64 t.r.hi|/2^51 ∧
      (t.j.toNat = 0 → 1/2^64 ≤ real64 t.r.hi) ∧ (t.j.toNat = 256 → real64 t.r.hi ≤ -(1/2^64)) ∧
      let A := if t.q.toNat % 2 = 1 then π/2 - B else B
      |π*t.j.toNat/512 + real64 t.r.hi + real64 t.r.lo - A| ≤ A/2^72 ∧
      |π*t.j.toNat/512 + real64 t.r.hi + real64 t.r.lo - A| ≤ (π/2 - A)/2^72 := by
  intro t
  obtain ⟨i, k, l, e, h1, h2, h3⟩ := quarter_turns_spec hc lo hi
  obtain ⟨K, η, η0, η1, x⟩ := angle_real lo hi
  have sep : least ≤ turns u % 2^190 ∧ turns u % 2^190 + least ≤ 2^190 := by
    have := separation (p := start u) (m := mant u) (by unfold start; omega)
      (by unfold start; omega) (by unfold mant; omega) (by unfold mant; omega)
    unfold turns
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]
  have et : t = asif_m64_quarter_turns cosine u := rfl
  rw [← et] at e
  clear_value t
  have hv : AsIf.Math64.TrigReduce.rest cosine u < 2^190 := by
    have := sep.2
    unfold AsIf.Math64.TrigReduce.rest
    split <;> omega
  have split : (turns u : ℝ) =
      2^190 * ((turns u / 2^190 : ℕ) : ℝ) + ((turns u % 2^190 : ℕ) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod (turns u) (2^190))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this.symm
  have qmod : t.q.toNat = quarters cosine u % 4 := by
    rw [e]; change (BitVec.ofNat 32 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
  have ej : t.j.toNat = step (AsIf.Math64.TrigReduce.rest cosine u) := by
    have : step (AsIf.Math64.TrigReduce.rest cosine u) ≤ 256 := by unfold step; omega
    rw [e]; change (BitVec.ofNat 32 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
  have er : t.r = radians i k l := by rw [e]
  have P0 : 0 < π/2 := by positivity
  have L : (least:ℝ) = 2^126 + 2^56 := by push_cast [least]; norm_num
  have s1 := (Nat.cast_le (α := ℝ)).mpr sep.1
  have s2 := (Nat.cast_le (α := ℝ)).mpr sep.2
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at s2
  rw [L] at s1 s2
  have q0 : quarters cosine u = turns u / 2^190 + cosine.toNat := rfl
  have hw : AsIf.Math64.TrigReduce.rest cosine u =
    if quarters cosine u % 2 = 1 then 2^190 - 1 - turns u % 2^190 else turns u % 2^190 := rfl
  have V1 : turns u % 2^190 ≤ 2^190 - 1 := by omega
  rw [ej, er, qmod]
  generalize AsIf.Math64.TrigReduce.rest cosine u = v at *
  generalize turns u % 2^190 = V at *
  generalize turns u / 2^190 = Q at *
  rw [split] at x
  have B0 : 1/2^64 ≤ ((V:ℝ) + η)/2^190 := by linarith
  have B1 : ((V:ℝ) + η)/2^190 ≤ 1 - 1/2^64 := by linarith
  refine ⟨4*K + Q + cosine.toNat, (V + η)/2^190*(π/2), ?_, by gcongr, by gcongr, ?_, ?_⟩
  · rw [x]; push_cast; ring
  · rw [q0]; push_cast; omega
  · rw [show quarters cosine u % 4 % 2 = quarters cosine u % 2 by omega]
    by_cases odd : quarters cosine u % 2 = 1
    · rw [ite_eq_left odd] at hw ⊢
      dsimp only
      have ev : (v:ℝ) = 2^190 - 1 - V := by
        rw [hw, Nat.cast_sub V1, Nat.cast_sub (by norm_num), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
      rw [show π/2 - (V + η)/2^190*(π/2) = (1 - (V + η)/2^190)*(π/2) by ring,
        show π/2 - (1 - (V + η)/2^190)*(π/2) = (1 - (1 - (V + η)/2^190))*(π/2) by ring]
      refine turn_spec hv ?_ ?_ ?_ h1 h2 h3
      · rw [ev, abs_le]
        constructor <;> linarith
      · linarith
      · linarith
    · rw [ite_eq_right odd] at hw ⊢
      dsimp only
      rw [hw] at hv h1 h2 h3 ⊢
      rw [show π/2 - (V + η)/2^190*(π/2) = (1 - (V + η)/2^190)*(π/2) by ring]
      refine turn_spec hv ?_ ?_ ?_ h1 h2 h3
      · rw [abs_le]
        constructor <;> linarith
      · linarith
      · linarith

/-- The part of this that `sin` and `cos` need. -/
theorem _root_.AsIfReal.Math64.quarter_turns_real {cosine : W} {u : W64} (hc : cosine.toNat ≤ 1)
    (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000) :
    let t := asif_m64_quarter_turns cosine u
    ∃ (M : ℤ) (B : ℝ), real64 u + cosine.toNat*(π/2) = M*(π/2) + B ∧ 0 ≤ B ∧ B ≤ π/2 ∧
      M % 4 = t.q.toNat ∧ t.j.toNat ≤ 256 ∧ finite t.r.hi ∧ finite t.r.lo ∧
      |real64 t.r.hi| ≤ 0.003068 ∧ |real64 t.r.lo| ≤ |real64 t.r.hi|/2^51 ∧
      (t.j.toNat = 0 → 1/2^64 ≤ real64 t.r.hi) ∧
      let A := if t.q.toNat % 2 = 1 then π/2 - B else B
      |π*t.j.toNat/512 + real64 t.r.hi + real64 t.r.lo - A| ≤ A/2^72 := by
  obtain ⟨M, B, x, B0, B1, q, j, f1, f2, r1, r2, r0, -, e, -⟩ := quarter_turns_ends hc lo hi
  have := pi_pos
  exact ⟨M, B, x, by nlinarith, by nlinarith, q, j, f1, f2, r1, r2, r0, e⟩

end AsIfReal.Math64.TrigReduce
