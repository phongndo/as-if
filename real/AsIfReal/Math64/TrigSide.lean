import AsIfReal.Math64.Irrational
import AsIfReal.Math64.TrigSeries

/-!
**The exact slow path of `sin`, `cos`, `sinpi`, `cospi` and `atan2`** in
`kernels/math64/trig_side.h`. A result of one of the functions `..._above` is the true side of `y`,
for every number of steps that suffices, and for each argument of the domain some number of steps
suffices: the value is irrational and `y` is not. No bound on that number is proved.
-/

namespace AsIfReal.Math64.TrigSide
open AsIf.Math64 AsIf.Math64.TrigSide TrigSeries Real

set_option maxRecDepth 10000

/-! The answer of one comparison -/

/-- The answer `s` tells the sign of `v`, a difference in units of the last limb: 1 for a positive
one, 2 for a negative one. The answer 0 is only for a small `v`. -/
def Tells (s : W) (v : ℝ) : Prop :=
  (s = 1#32 ∧ 2^63 ≤ v) ∨ (s = 2#32 ∧ v ≤ -2^63) ∨ (s = 0#32 ∧ |v| ≤ 2^65)

theorem sideNat_tells {x y : ℕ} {v : ℝ} (h : |(x:ℝ) - y - v| ≤ 2^63) : Tells (sideNat x y) v := by
  rw [abs_le] at h
  unfold sideNat
  split_ifs with a b
  · have a : (y:ℝ) + 2^64 ≤ x := by exact_mod_cast a
    exact .inl ⟨rfl, by linarith [h.2]⟩
  · have b : (x:ℝ) + 2^64 ≤ y := by exact_mod_cast b
    exact .inr (.inl ⟨rfl, by linarith [h.1]⟩)
  · have a : (x:ℝ) < ((y + 2^64 : ℕ) : ℝ) := Nat.cast_lt.mpr (not_le.mp a)
    have b : (y:ℝ) < ((x + 2^64 : ℕ) : ℝ) := Nat.cast_lt.mpr (not_le.mp b)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at a b
    refine .inr (.inr ⟨rfl, ?_⟩)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

theorem one_ge (n : ℕ) : (n:ℝ) ≤ one n := by
  have : n ≤ one n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact Nat.zero_le _
    · have : n - 1 < 2^(n-1) := Nat.lt_two_pow_self
      have : 2^(n-1) ≤ one n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  exact_mod_cast this

/-- **The loop.** If every number of limbs from 2 on tells the sign of `δ`, then a result is right,
and there is one if `δ` is not zero. -/
theorem doubling_tells {f : ℕ → W} {start : ℕ} {δ : ℝ} (hs : 2 ≤ start)
    (t : ∀ n, 2 ≤ n → Tells (f n) (one n * δ)) :
    (∀ fuel r, doubling f fuel start = some r → r = if 0 < δ then 1#32 else 0#32) ∧
      (δ ≠ 0 → ∃ enough, ∀ fuel, enough ≤ fuel →
        doubling f fuel start = some (if 0 < δ then 1#32 else 0#32)) := by
  have sound : ∀ fuel r, doubling f fuel start = some r → r = if 0 < δ then 1#32 else 0#32 := by
    intro fuel r h
    obtain ⟨n, le, nz, rfl⟩ := doubling_sound h
    have o := one_real n
    rcases t n (by omega) with ⟨e, v⟩ | ⟨e, v⟩ | ⟨e, -⟩
    · have : 0 < δ := by
        by_contra c
        have := mul_nonpos_of_nonneg_of_nonpos o.le (not_lt.mp c)
        linarith
      rw [e, ite_eq_left this, BitVec.and_self]
    · have : ¬ 0 < δ := by
        intro c
        have := mul_pos o c
        linarith
      rw [e, ite_eq_right this, show 2#32 &&& 1#32 = 0#32 by decide]
    · exact absurd e nz
  refine ⟨sound, fun nz => ?_⟩
  have p : 0 < |δ| := abs_pos.mpr nz
  obtain ⟨m, hm⟩ := exists_nat_gt (2^65/|δ|)
  rw [div_lt_iff₀ p] at hm
  have large : ∀ n, m+2 ≤ n → f n ≠ 0#32 := by
    intro n le e
    rcases t n (by omega) with ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, c⟩
    · exact absurd (e.symm.trans c) (by decide)
    · exact absurd (e.symm.trans c) (by decide)
    · rw [abs_mul, abs_of_pos (one_real n)] at c
      have : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
      have := mul_le_mul_of_nonneg_right (this.trans (one_ge n)) p.le
      linarith
  obtain ⟨enough, h⟩ := doubling_ends (by omega : 0 < start) ⟨m+2, large⟩
  refine ⟨enough, fun fuel le => ?_⟩
  obtain ⟨r, e⟩ := h fuel le
  rw [e, ← sound fuel r e]

/-! The sine and the cosine of an angle that is known to a few units -/

/-- `cos` or `sin`. -/
noncomputable def wave (cosine : Bool) (x : ℝ) : ℝ := cond cosine (cos x) (sin x)

/-- The number `c / 2^s` in fixed point. -/
theorem scaled_near (n c s : ℕ) :
    |((c * one n / 2^s : ℕ) : ℝ) - one n * ((c:ℝ)/2^s)| ≤ 1 := by
  obtain ⟨a, b⟩ := div_near (c * one n) (show 0 < 2^s by positivity)
  have e : ((c * one n : ℕ) : ℝ)/((2^s : ℕ) : ℝ) = one n * ((c:ℝ)/2^s) := by push_cast; ring
  rw [e] at a b
  rw [abs_le]
  constructor <;> linarith

theorem small_of_le {n t : ℕ} (h : (t:ℝ) ≤ 3.15 * one n) : t*t ≤ 10*(one n * one n) := by
  have o := one_real n
  have t0 : (0:ℝ) ≤ t := by positivity
  have : (t:ℝ)*t ≤ 10*(one n * one n) := by
    calc (t:ℝ)*t ≤ (3.15 * one n)*(3.15 * one n) := by gcongr
      _ ≤ 10*(one n * one n) := by nlinarith [mul_pos o o]
  exact_mod_cast this

/-- The comparison, for an angle within 10 units and a value `v` within 20 units of its wave. -/
theorem angle_tells {n t y : ℕ} {c : Bool} {θ y' v : ℝ} (hn : 0 < n)
    (small : t*t ≤ 10*(one n * one n)) (ht : |(t:ℝ) - one n * θ| ≤ 10)
    (hy : |(y:ℝ) - one n * y'| ≤ 1) (hv : |v - one n * wave c θ| ≤ 20) :
    Tells (angleNat c n t y) (v - one n * y') := by
  have o := one_real n
  have near : one n * |(t:ℝ)/one n - θ| ≤ 10 := by
    rw [← abs_of_pos o, ← abs_mul, abs_of_pos o, mul_sub, mul_div_cancel₀ _ o.ne']
    exact ht
  have scaled {f : ℝ → ℝ} (h : ∀ a b, |f a - f b| ≤ |a - b|) :
      |one n * f (t/one n) - one n * f θ| ≤ 10 :=
    (scale_near o (h _ _)).trans near
  rw [abs_le] at hy hv
  cases c
  · have s := sinNat_near hn small
    have l := scaled abs_sin_sub_sin_le
    have e : (one n : ℝ) * (t/one n - sin (t/one n)) = t - one n * sin (t/one n) := by
      rw [mul_sub, mul_div_cancel₀ _ o.ne']
    rw [e, abs_le] at s
    rw [abs_le] at l
    rw [wave, Bool.cond_false] at hv
    rw [angleNat, Bool.cond_false]
    refine sideNat_tells ?_
    rw [Nat.cast_add, abs_le]
    constructor <;> linarith [s.1, s.2, l.1, l.2, hy.1, hy.2, hv.1, hv.2]
  · have s := cosNat_near hn small
    have l := scaled abs_cos_sub_cos_le
    rw [mul_sub, mul_one, abs_le] at s
    rw [abs_le] at l
    rw [wave, Bool.cond_true] at hv
    rw [angleNat, Bool.cond_true]
    refine sideNat_tells ?_
    rw [Nat.cast_add, abs_le]
    constructor <;> linarith [s.1, s.2, l.1, l.2, hy.1, hy.2, hv.1, hv.2]

/-! `sin (π r)` and `cos (π r)` -/

/-- The angle `π m/2^s` of the functions `..pi`. -/
theorem pi_part_near {n : ℕ} (hn : 2 ≤ n) {m s : ℕ} (hm : m ≤ 2^s) :
    (piNat n * m / 2^s) * (piNat n * m / 2^s) ≤ 10 * (one n * one n) ∧
      |((piNat n * m / 2^s : ℕ) : ℝ) - one n * (π * ((m:ℝ)/2^s))| ≤ 10 := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  have p := piNat_near (n := n) (by omega)
  obtain ⟨a, b⟩ := div_near (piNat n * m) (show 0 < 2^s by positivity)
  have r0 : (0:ℝ) ≤ m/2^s := by positivity
  have r1 : (m:ℝ)/2^s ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hm
  have e : ((piNat n * m : ℕ) : ℝ)/((2^s : ℕ) : ℝ) = piNat n * ((m:ℝ)/2^s) := by push_cast; ring
  rw [e] at a b
  generalize (m:ℝ)/2^s = r at a b r0 r1 ⊢
  have near : |(piNat n : ℝ) * r - one n * π * r| ≤ 6 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg r0]
    calc _ ≤ (6:ℝ) * 1 := by gcongr
      _ = 6 := by norm_num
  have top : (one n : ℝ) * π * r ≤ one n * 3.1416 := by
    have : (one n : ℝ) * π * r ≤ one n * π * 1 := by gcongr
    have : (one n : ℝ) * π ≤ one n * 3.1416 := by gcongr; exact pi_lt_d4.le
    linarith
  rw [abs_le] at near
  refine ⟨small_of_le (by linarith [near.2]), ?_⟩
  rw [abs_le, ← mul_assoc]
  constructor <;> linarith [near.1, near.2]

theorem sinpi_tells {n : ℕ} (hn : 2 ≤ n) (cosine : W) (m : W64) (s : W) (ym : W64) (yk : W)
    (hm : m.toNat ≤ 2^s.toNat) (m62 : m.toNat < 2^62) (y62 : ym.toNat < 2^62) :
    Tells (asif_m64_sinpi_side cosine m s ym yk n) (one n *
      (wave (cosine != 0#32) (π * (m.toNat/2^s.toNat)) - ym.toNat/2^yk.toNat)) := by
  obtain ⟨small, near⟩ := pi_part_near hn hm
  rw [sinpi_side_spec cosine m s ym yk (by omega) m62 y62 small, mul_sub]
  exact angle_tells (by omega) small near (scaled_near n _ _) (by simp)

theorem dyadic_nat (a k : ℕ) : (a:ℝ)/2^k = ((a:ℤ):ℝ) * 2^(-(k:ℤ)) := by
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv, Int.cast_natCast]

/-- **A result of `asif_m64_sinpi_above` is right**, for `r = m/2^s ≤ 1` and any `y = ym/2^yk`. -/
theorem _root_.AsIfReal.Math64.sinpi_above_correct {fuel : ℕ} {cosine : W} {m : W64} {s : W}
    {ym : W64} {yk r : W}
    (hm : m.toNat ≤ 2^s.toNat) (m62 : m.toNat < 2^62) (y62 : ym.toNat < 2^62)
    (h : asif_m64_sinpi_above fuel cosine m s ym yk = some r) :
    r = if (ym.toNat:ℝ)/2^yk.toNat < wave (cosine != 0#32) (π * (m.toNat/2^s.toNat))
      then 1#32 else 0#32 := by
  rw [sinpi_above_eq] at h
  have := (doubling_tells (by omega) fun n hn =>
    sinpi_tells hn cosine m s ym yk hm m62 y62).1 _ _ h
  simpa only [sub_pos] using this

/-- **`asif_m64_sinpi_above` ends** for `0 < r < 1` except `r = 1/2`, where the value is 0 or 1. -/
theorem _root_.AsIfReal.Math64.sinpi_above_ends (cosine : W) (m : W64) (s : W) (ym : W64) (yk : W)
    (m0 : 0 < m.toNat) (hm : m.toNat < 2^s.toNat) (half : 2 * m.toNat ≠ 2^s.toNat)
    (m62 : m.toNat < 2^62) (y62 : ym.toNat < 2^62) :
    ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_sinpi_above fuel cosine m s ym yk =
      some (if (ym.toNat:ℝ)/2^yk.toNat < wave (cosine != 0#32) (π * (m.toNat/2^s.toNat))
        then 1#32 else 0#32) := by
  simp only [sinpi_above_eq]
  have := (doubling_tells (start := yk.toNat/64 + 5) (by omega) fun n hn =>
    sinpi_tells hn cosine m s ym yk hm.le m62 y62).2 (sub_ne_zero.mpr ?_)
  · simpa only [sub_pos] using this
  · have frac : ∀ j : ℤ, (2:ℝ) * (((m.toNat:ℤ):ℝ) * 2^(-(s.toNat:ℤ))) ≠ j := by
      intro j c
      rw [← dyadic_nat, ← mul_div_assoc] at c
      have p : (0:ℝ) < 2^s.toNat := by positivity
      have lo : (0:ℝ) < j := by
        rw [← c]
        have : (0:ℝ) < m.toNat := by exact_mod_cast m0
        positivity
      have hi : (j:ℝ) < 2 := by
        rw [← c, div_lt_iff₀ p]
        have : (m.toNat:ℝ) < 2^s.toNat := by exact_mod_cast hm
        linarith
      have lo : 0 < j := by exact_mod_cast lo
      have hi : j < 2 := by exact_mod_cast hi
      obtain rfl : j = 1 := by omega
      rw [Int.cast_one, div_eq_one_iff_eq p.ne'] at c
      exact half (by exact_mod_cast c)
    rw [dyadic_nat, dyadic_nat]
    unfold wave
    cases cosine != 0#32
    · exact sin_pi_mul_ne_dyadic _ _ frac
    · exact cos_pi_mul_ne_dyadic _ _ frac

/-! `|sin x|` and `|cos x|` for every binary64 number -/

theorem wave_quarter (c : Bool) (θ : ℝ) (q : ℕ) :
    |wave c (θ + q * (π/2))| = |wave ((q % 2 == 1) != c) θ| := by
  induction q generalizing θ with
  | zero => cases c <;> simp
  | succ q ih =>
    have step : ∀ d : Bool, |wave d (θ + π/2)| = |wave (!d) θ| := by
      intro d
      cases d
      · simp [wave, sin_add_pi_div_two]
      · simp [wave, cos_add_pi_div_two]
    rw [show θ + ((q+1 : ℕ):ℝ) * (π/2) = θ + π/2 + q * (π/2) by push_cast; ring, ih, step]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · rw [h, show (q+1) % 2 = 1 by omega]; cases c <;> rfl
    · rw [h, show (q+1) % 2 = 0 by omega]; cases c <;> rfl

theorem sin_ge {z ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (lo : -ε ≤ z) (hi : z ≤ π/2 + ε) :
    -ε ≤ sin z := by
  rcases le_total 0 z with p | p
  · have := sin_nonneg_of_nonneg_of_le_pi p (by linarith [pi_gt_three])
    linarith
  · have := sin_le (show 0 ≤ -z by linarith)
    rw [sin_neg] at this
    linarith

/-- In the first quarter turn, up to `ε`, no function is much below zero. -/
theorem wave_ge {c : Bool} {z ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (lo : -ε ≤ z)
    (hi : z ≤ π/2 + ε) : -ε ≤ wave c z := by
  cases c
  · exact sin_ge e0 e1 lo hi
  · simp only [wave, Bool.cond_true]
    rw [← sin_pi_div_two_sub]
    exact sin_ge e0 e1 (by linarith) (by linarith)

theorem one_guard {n g : ℕ} (hn : 0 < n) : one (n+g) = one n * 2^(64*g) := by
  unfold one
  rw [← Nat.pow_add]
  congr 1
  omega

/-- The argument that the integers `m`, `up` and `down` stand for. -/
noncomputable def argument (m : W64) (up down : W) : ℝ :=
  m.toNat * 2^up.toNat / 2^(down.toNat + 53)

theorem small_word {m : W64} (m53 : m.toNat < 2^53) (down : ℕ) : m.toNat ≤ 2^(down + 53) :=
  m53.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **The reduction of `asif_m64_quarter`.** Its result `t` is an angle `θ` of the first quarter turn
within 10 units, and `θ` is `q` quarter turns less than the argument. -/
theorem quarter_near {n : ℕ} (hn : 2 ≤ n) (m : W64) (up down : W)
    (m1 : m.toNat ≤ 2^(down.toNat + 53)) (d31 : down.toNat < 2^31) :
    m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat < piNat (n + guardLimbs up) / 2 ∧
    (piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up)) *
      (piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up)) ≤ 10 * (one n * one n) ∧
    ∀ q r, m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat * 2^up.toNat =
        q * (piNat (n + guardLimbs up) / 2) + r → r < piNat (n + guardLimbs up) / 2 →
      ∃ θ, argument m up down = θ + q * (π/2) ∧
        |((r / 2^(64 * guardLimbs up) : ℕ) : ℝ) - one n * θ| ≤ 10 ∧
        (r / 2^(64 * guardLimbs up)) * (r / 2^(64 * guardLimbs up)) ≤ 10 * (one n * one n) ∧
        -(7/(one n : ℝ)) ≤ θ ∧ θ ≤ π/2 + 7/one n := by
  replace m1 : (m.toNat:ℝ) ≤ 2^(down.toNat + 53) := by
    have := (Nat.cast_le (α := ℝ)).mpr m1
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have hn0 : 0 < n := by omega
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  have hs : (down + 53#32).toNat = down.toNat + 53 := by
    rw [BitVec.toNat_add, show (53#32).toNat = 53 from rfl]; omega
  have hl : (one (n + guardLimbs up) : ℝ) = one n * 2^(64 * guardLimbs up) := by
    exact_mod_cast one_guard hn0
  have o' := one_real (n + guardLimbs up)
  -- The added limbs hold the doublings of the error.
  have room : (2:ℝ) * 2^up.toNat ≤ 2^(64 * guardLimbs up) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by unfold guardLimbs; omega)
  have up1 : (1:ℝ) ≤ 2^up.toNat := one_le_pow₀ (by norm_num)
  have big' : (one n : ℝ) ≤ one (n + guardLimbs up) := by
    rw [hl]
    nlinarith
  have p := piNat_near (n := n + guardLimbs up) (by omega)
  obtain ⟨h1, h2⟩ := div_near (piNat (n + guardLimbs up)) (show 0 < 2 by norm_num)
  rw [abs_le] at p
  have pl := pi_gt_d4
  have pu := pi_lt_d4
  have pl' := mul_le_mul_of_nonneg_left pl.le o'.le
  have pu' := mul_le_mul_of_nonneg_left pu.le o'.le
  push_cast at h1 h2
  obtain ⟨r1, r2⟩ := div_near (m.toNat * one (n + guardLimbs up))
    (show 0 < 2^(down + 53#32).toNat by positivity)
  have e : ((m.toNat * one (n + guardLimbs up) : ℕ) : ℝ)/((2^(down + 53#32).toNat : ℕ) : ℝ) =
      one (n + guardLimbs up) * ((m.toNat:ℝ)/2^(down.toNat + 53)) := by rw [hs]; push_cast; ring
  rw [e] at r1 r2
  have m1 : (m.toNat:ℝ)/2^(down.toNat + 53) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr m1
  have m1' := mul_le_mul_of_nonneg_left m1 o'.le
  have start : m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat <
      piNat (n + guardLimbs up) / 2 := by
    have : ((m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat : ℕ) : ℝ) <
        ((piNat (n + guardLimbs up) / 2 : ℕ) : ℝ) := by linarith [p.1]
    exact_mod_cast this
  have G0 : (0:ℝ) < 2^(64 * guardLimbs up) := by positivity
  have G1 : (1:ℝ) ≤ 2^(64 * guardLimbs up) := by linarith
  have cut : ∀ a : ℕ, ((a / 2^(64 * guardLimbs up) : ℕ) : ℝ) ≤ a/2^(64 * guardLimbs up) ∧
      (a:ℝ)/2^(64 * guardLimbs up) - 1 < ((a / 2^(64 * guardLimbs up) : ℕ) : ℝ) := fun a => by
    have := div_near a (show 0 < 2^(64 * guardLimbs up) by positivity)
    push_cast at this
    exact this
  -- A quarter turn in units of the last limb.
  have H : ((piNat (n + guardLimbs up) / 2 : ℕ) : ℝ)/2^(64 * guardLimbs up) ≤
      one n * (π/2) + 3 := by
    rw [div_le_iff₀ G0, add_mul]
    have : (one n : ℝ) * (π/2) * 2^(64 * guardLimbs up) = one (n + guardLimbs up) * π / 2 := by
      rw [hl]; ring
    rw [this]
    linarith [p.2]
  have small := small_of_le (n := n)
      (t := piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up)) (by
    have := (cut (piNat (n + guardLimbs up) / 2)).1
    have := mul_le_mul_of_nonneg_left pu.le o.le
    linarith)
  refine ⟨start, small, fun q r e lt => ?_⟩
  have e := congrArg (Nat.cast : ℕ → ℝ) e
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
  have lt : (r:ℝ) ≤ ((piNat (n + guardLimbs up) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr lt.le
  obtain ⟨c1, c2⟩ := cut r
  have small' := small_of_le (n := n) (t := r / 2^(64 * guardLimbs up)) (by
    have : (r:ℝ)/2^(64 * guardLimbs up) ≤ one n * (π/2) + 3 :=
      (div_le_div_of_nonneg_right lt G0.le).trans H
    have := mul_le_mul_of_nonneg_left pu.le o.le
    linarith)
  have lt' : (r:ℝ)/2^(64 * guardLimbs up) ≤ one n * (π/2) + 3 :=
    (div_le_div_of_nonneg_right lt G0.le).trans H
  have r0 : (0:ℝ) ≤ ((r / 2^(64 * guardLimbs up) : ℕ) : ℝ) := by positivity
  -- The number of quarter turns, and with it the error of `r`.
  have h3 : (one (n + guardLimbs up) : ℝ) ≤ ((piNat (n + guardLimbs up) / 2 : ℕ) : ℝ) := by
    linarith [p.1]
  have q1 : (q:ℝ) ≤ 2^up.toNat := by
    have a : (q:ℝ) * one (n + guardLimbs up) ≤ 2^up.toNat * one (n + guardLimbs up) := by
      calc (q:ℝ) * one (n + guardLimbs up) ≤ q * ((piNat (n + guardLimbs up) / 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg q)
        _ ≤ ((m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat : ℕ) : ℝ) *
              2^up.toNat := by
            rw [e]; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
        _ ≤ one (n + guardLimbs up) * 2^up.toNat :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right a o'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = argument m up down - q * (π/2) := ⟨_, rfl⟩
  have near : |(r:ℝ) - one (n + guardLimbs up) * θ| ≤ 5 * 2^up.toNat := by
    have s1 : |(((m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat : ℕ) : ℝ) -
        one (n + guardLimbs up) * ((m.toNat:ℝ)/2^(down.toNat + 53))) * 2^up.toNat| ≤
          1 * 2^up.toNat := by
      rw [abs_mul, abs_of_pos (a := (2:ℝ)^up.toNat) (by positivity)]
      gcongr
      rw [abs_le]
      constructor <;> linarith
    have s2 : |(q:ℝ) * (((piNat (n + guardLimbs up) / 2 : ℕ) : ℝ) -
        one (n + guardLimbs up) * π / 2)| ≤ 2^up.toNat * 4 := by
      rw [abs_mul, abs_of_nonneg (a := (q:ℝ)) (by positivity)]
      gcongr
      rw [abs_le]
      constructor <;> linarith [p.1, p.2]
    have split : (r:ℝ) - one (n + guardLimbs up) * θ =
        (((m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat : ℕ) : ℝ) -
          one (n + guardLimbs up) * ((m.toNat:ℝ)/2^(down.toNat + 53))) * 2^up.toNat -
        q * (((piNat (n + guardLimbs up) / 2 : ℕ) : ℝ) - one (n + guardLimbs up) * π / 2) := by
      rw [sub_mul, e, hθ, argument]
      ring
    rw [split]
    exact (abs_sub _ _).trans (by linarith)
  have near : |(r:ℝ)/2^(64 * guardLimbs up) - one n * θ| ≤ 5/2 := by
    have : (r:ℝ)/2^(64 * guardLimbs up) - one n * θ =
        (r - one (n + guardLimbs up) * θ)/2^(64 * guardLimbs up) := by
      rw [hl]; field_simp
    rw [this, abs_div, abs_of_pos G0, div_le_iff₀ G0]
    linarith
  rw [abs_le] at near
  have ht : |((r / 2^(64 * guardLimbs up) : ℕ) : ℝ) - one n * θ| ≤ 10 := by
    rw [abs_le]
    constructor <;> linarith [near.1, near.2]
  refine ⟨θ, by rw [hθ]; ring, ht, small', ?_, ?_⟩
  · rw [← neg_div, div_le_iff₀ o]
    linarith [near.2]
  · rw [← sub_le_iff_le_add', le_div_iff₀ o]
    linarith [near.1]

/-- A function of such an angle is not below zero by more than a few units, so its absolute value
is as close. -/
theorem wave_abs_near {n : ℕ} (hn : 2 ≤ n) (c : Bool) {θ : ℝ} (lo : -(7/(one n : ℝ)) ≤ θ)
    (hi : θ ≤ π/2 + 7/one n) : |one n * |wave c θ| - one n * wave c θ| ≤ 14 := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  have ge : -(7/(one n : ℝ)) ≤ wave c θ :=
    wave_ge (by positivity) (by rw [div_le_one o]; linarith) lo hi
  generalize wave c θ = g at ge ⊢
  rw [← mul_sub, abs_mul, abs_of_pos o]
  have : |g| - g ≤ 14/one n := by
    have : 14/(one n : ℝ) = 2 * (7/one n) := by ring
    have := div_pos (by norm_num : (0:ℝ) < 7) o
    rcases abs_cases g with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> linarith
  rw [abs_of_nonneg (by linarith [le_abs_self g])]
  calc (one n : ℝ) * (|g| - g) ≤ one n * (14/one n) := by gcongr
    _ = 14 := by field_simp

theorem trig_tells {n : ℕ} (hn : 2 ≤ n) (cosine : W) (m : W64) (up down : W) (ym : W64) (yk : W)
    (m1 : m.toNat ≤ 2^(down.toNat + 53)) (d31 : down.toNat < 2^31) (y62 : ym.toNat < 2^62) :
    Tells (asif_m64_trig_side cosine m up down ym yk n) (one n *
      (|wave (cosine != 0#32) (argument m up down)| - ym.toNat/2^yk.toNat)) := by
  obtain ⟨start, small, near⟩ := quarter_near hn m up down m1 d31
  obtain ⟨q, r, e, lt, h⟩ := trig_side_spec cosine m up down ym yk (by omega) y62 start small
  obtain ⟨θ, x, ht, small', lo, hi⟩ := near q r e lt
  rw [h, x, wave_quarter, mul_sub]
  exact angle_tells (by omega) small' ht (scaled_near n _ _)
    ((wave_abs_near hn _ lo hi).trans (by norm_num))

/-- **A result of `asif_m64_trig_above` is right**, for `m/2^(down+53) ≤ 1` and any
`y = ym/2^yk`. -/
theorem _root_.AsIfReal.Math64.trig_above_correct_wide {fuel : ℕ} {cosine : W} {m : W64}
    {up down : W} {ym : W64} {yk r : W}
    (m1 : m.toNat ≤ 2^(down.toNat + 53)) (d31 : down.toNat < 2^31) (y62 : ym.toNat < 2^62)
    (h : asif_m64_trig_above fuel cosine m up down ym yk = some r) :
    r = if (ym.toNat:ℝ)/2^yk.toNat < |wave (cosine != 0#32) (argument m up down)|
      then 1#32 else 0#32 := by
  rw [trig_above_eq] at h
  have := (doubling_tells (by omega) fun n hn =>
    trig_tells hn cosine m up down ym yk m1 d31 y62).1 _ _ h
  simpa only [sub_pos] using this

/-- **A result of `asif_m64_trig_above` is right**, for any argument and any `y = ym/2^yk`. -/
theorem _root_.AsIfReal.Math64.trig_above_correct {fuel : ℕ} {cosine : W} {m : W64}
    {up down : W} {ym : W64} {yk r : W}
    (m53 : m.toNat < 2^53) (d31 : down.toNat < 2^31) (y62 : ym.toNat < 2^62)
    (h : asif_m64_trig_above fuel cosine m up down ym yk = some r) :
    r = if (ym.toNat:ℝ)/2^yk.toNat < |wave (cosine != 0#32) (argument m up down)|
      then 1#32 else 0#32 :=
  trig_above_correct_wide (small_word m53 _) d31 y62 h

theorem argument_dyadic (m : W64) (up down : W) : argument m up down =
    ((m.toNat:ℤ):ℝ) * 2^((up.toNat:ℤ) - ((down.toNat + 53 : ℕ) : ℤ)) := by
  rw [argument, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, Int.cast_natCast,
    mul_div_assoc]

/-- **`asif_m64_trig_above` ends** for `m/2^(down+53) ≤ 1` and `m > 0`. -/
theorem _root_.AsIfReal.Math64.trig_above_ends_wide (cosine : W) (m : W64) (up down : W) (ym : W64)
    (yk : W) (m0 : 0 < m.toNat) (m1 : m.toNat ≤ 2^(down.toNat + 53)) (d31 : down.toNat < 2^31)
    (y62 : ym.toNat < 2^62) :
    ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_trig_above fuel cosine m up down ym yk =
      some (if (ym.toNat:ℝ)/2^yk.toNat < |wave (cosine != 0#32) (argument m up down)|
        then 1#32 else 0#32) := by
  simp only [trig_above_eq]
  have := (doubling_tells (start := yk.toNat/64 + 5) (by omega) fun n hn =>
    trig_tells hn cosine m up down ym yk m1 d31 y62).2 (sub_ne_zero.mpr ?_)
  · simpa only [sub_pos] using this
  · have m0 : (m.toNat:ℤ) ≠ 0 := by omega
    have ne : ∀ a b : ℤ, wave (cosine != 0#32) (argument m up down) ≠ a * 2^b := by
      intro a b
      rw [argument_dyadic]
      unfold wave
      cases cosine != 0#32
      · exact sin_ne_dyadic _ _ m0
      · exact cos_ne_dyadic _ _ m0
    rw [dyadic_nat]
    intro c
    rcases abs_choice (wave (cosine != 0#32) (argument m up down)) with h | h <;> rw [h] at c
    · exact ne _ _ c
    · refine ne (-(ym.toNat:ℤ)) (-(yk.toNat:ℤ)) ?_
      rw [Int.cast_neg, neg_mul, ← c, neg_neg]

/-- **`asif_m64_trig_above` ends** for every argument but zero. -/
theorem _root_.AsIfReal.Math64.trig_above_ends (cosine : W) (m : W64) (up down : W) (ym : W64)
    (yk : W) (m0 : 0 < m.toNat) (m53 : m.toNat < 2^53) (d31 : down.toNat < 2^31)
    (y62 : ym.toNat < 2^62) :
    ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_trig_above fuel cosine m up down ym yk =
      some (if (ym.toNat:ℝ)/2^yk.toNat < |wave (cosine != 0#32) (argument m up down)|
        then 1#32 else 0#32) :=
  trig_above_ends_wide cosine m up down ym yk m0 (small_word m53 _) d31 y62

/-- The argument for the biased exponent `e` of a binary64 number, where 0 counts as 1. The unit of
`m` is then `2^(e-1075)`. -/
theorem argument_exponent (m : W64) {up down : W} {e : ℕ} (hu : up.toNat = e - 1022)
    (hd : down.toNat = 1022 - e) : argument m up down = m.toNat * 2^e / 2^1075 := by
  rw [argument, hu, hd, div_eq_div_iff (by positivity) (by positivity), mul_assoc, mul_assoc,
    ← pow_add, ← pow_add]
  congr 2
  omega

/-! `atan2` -/

/-- The angle of the point `(a, b)`, or of `(-a, b)`, for positive `a` and `b`. -/
noncomputable def angleOf (left : Bool) (b a : ℝ) : ℝ :=
  cond left (π - arctan (b/a)) (arctan (b/a))

/-- The polar form of the comparison. -/
theorem turn {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (left : Bool) (y : ℝ) :
    ∃ ρ > 0, b * cos y - cond left (-a) a * sin y = ρ * sin (angleOf left b a - y) := by
  have p : 0 < √(1 + (b/a)^2) := by positivity
  refine ⟨a * √(1 + (b/a)^2), by positivity, ?_⟩
  have c : a * √(1 + (b/a)^2) * cos (arctan (b/a)) = a := by
    rw [cos_arctan]; field_simp
  have s : a * √(1 + (b/a)^2) * sin (arctan (b/a)) = b := by
    rw [sin_arctan]; field_simp
  cases left
  · rw [angleOf, Bool.cond_false, Bool.cond_false, sin_sub]
    linear_combination -cos y * s + sin y * c
  · rw [angleOf, Bool.cond_true, Bool.cond_true, sin_sub, sin_pi_sub, cos_pi_sub]
    linear_combination -cos y * s - sin y * c

theorem angleOf_mem {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (left : Bool) :
    0 < angleOf left b a ∧ angleOf left b a < π := by
  have lo := arctan_pos.mpr (div_pos hb ha)
  have hi := arctan_lt_pi_div_two (b/a)
  unfold angleOf
  cases left
  · rw [Bool.cond_false]; constructor <;> linarith
  · rw [Bool.cond_true]; constructor <;> linarith

/-- The sign of `b cos y - a sin y` is that of the angle less `y`. -/
theorem turn_sign {b a y : ℝ} (hb : 0 < b) (ha : 0 < a) (left : Bool) (y0 : 0 ≤ y) (y1 : y < π) :
    (0 < b * cos y - cond left (-a) a * sin y ↔ y < angleOf left b a) ∧
      (b * cos y - cond left (-a) a * sin y = 0 ↔ angleOf left b a = y) := by
  obtain ⟨ρ, p, e⟩ := turn hb ha left y
  obtain ⟨lo, hi⟩ := angleOf_mem hb ha left
  rw [e]
  rcases lt_trichotomy (angleOf left b a) y with h | h | h
  · have s : sin (angleOf left b a - y) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have := mul_neg_of_pos_of_neg p s
    exact ⟨⟨fun c => by linarith, fun c => by linarith⟩,
      ⟨fun c => by linarith, fun c => by linarith⟩⟩
  · rw [h, sub_self, sin_zero, mul_zero]
    simp
  · have s : 0 < sin (angleOf left b a - y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have := mul_pos p s
    exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun c => by linarith, fun c => by linarith⟩⟩

/-- A product with a number `c/2^s` of a value within 66 units. -/
theorem times_near {c s u x : ℕ} {v : ℝ} (hc : c < 2^53) (h : |(x:ℝ) - u * v| ≤ 66) :
    |((x * c / 2^s : ℕ) : ℝ) - u * (v * ((c:ℝ)/2^s))| ≤ 2^60 := by
  obtain ⟨a, b⟩ := div_near (x * c) (show 0 < 2^s by positivity)
  have e : ((x * c : ℕ) : ℝ)/((2^s : ℕ) : ℝ) = x * ((c:ℝ)/2^s) := by push_cast; ring
  rw [e] at a b
  have c0 : (0:ℝ) ≤ (c:ℝ)/2^s := by positivity
  have c1 : (c:ℝ)/2^s ≤ 2^53 := by
    rw [div_le_iff₀ (by positivity)]
    have : (c:ℝ) ≤ 2^53 := by exact_mod_cast hc.le
    have : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
    nlinarith
  have : |((x:ℝ) - u * v) * ((c:ℝ)/2^s)| ≤ 66 * 2^53 := by
    rw [abs_mul, abs_of_nonneg c0]
    gcongr
  rw [abs_le] at this ⊢
  constructor <;> nlinarith [this.1, this.2]

theorem atan2_tells {n : ℕ} (hn : 0 < n) (b : W64) (kb : W) (a : W64) (ka left : W) (ym : W64)
    (yk : W) (hb : b.toNat < 2^53) (ha : a.toNat < 2^53) (hy : (ym.toNat:ℝ)/2^yk.toNat < π) :
    Tells (asif_m64_atan2_side b kb a ka left ym yk n) (one n *
      ((b.toNat:ℝ)/2^kb.toNat * cos (ym.toNat/2^yk.toNat) - cond (left != 0#32)
        (-((a.toNat:ℝ)/2^ka.toNat)) (a.toNat/2^ka.toNat) * sin (ym.toNat/2^yk.toNat))) := by
  have o := one_real n
  have t := scaled_near n ym.toNat yk.toNat
  have y0 : (0:ℝ) ≤ (ym.toNat:ℝ)/2^yk.toNat := by positivity
  have small : (ym.toNat * one n / 2^yk.toNat) * (ym.toNat * one n / 2^yk.toNat) ≤
      10 * (one n * one n) := by
    refine small_of_le ?_
    obtain ⟨h, -⟩ := div_near (ym.toNat * one n) (show 0 < 2^yk.toNat by positivity)
    have e : ((ym.toNat * one n : ℕ) : ℝ)/((2^yk.toNat : ℕ) : ℝ) =
        (ym.toNat:ℝ)/2^yk.toNat * one n := by push_cast; ring
    rw [e] at h
    have := mul_le_mul_of_nonneg_right (hy.le.trans pi_lt_d4.le) o.le
    linarith
  rw [atan2_side_spec b kb a ka left ym yk hn hb ha small]
  have C := cosNat_near hn small
  have S := sinNat_near hn small
  generalize ym.toNat * one n / 2^yk.toNat = x at t small C S ⊢
  generalize (ym.toNat:ℝ)/2^yk.toNat = y at t y0 hy ⊢
  -- The angle in the arrays is `y` within a unit.
  have near : one n * |(x:ℝ)/one n - y| ≤ 1 := by
    rw [← abs_of_pos o, ← abs_mul, abs_of_pos o, mul_sub, mul_div_cancel₀ _ o.ne']
    exact t
  have dc := (scale_near o (abs_cos_sub_cos_le ((x:ℝ)/one n) y)).trans near
  have ds := (scale_near o (abs_sin_sub_sin_le ((x:ℝ)/one n) y)).trans near
  have e : (one n : ℝ) * (x/one n) = x := mul_div_cancel₀ _ o.ne'
  have C : |(cosNat n x : ℝ) - one n * (1 - cos y)| ≤ 66 := by
    rw [mul_sub, abs_le] at C
    rw [abs_le] at dc
    rw [mul_sub, abs_le]
    constructor <;> linarith [C.1, C.2, dc.1, dc.2]
  have S : |(sinNat n x : ℝ) - one n * (y - sin y)| ≤ 66 := by
    rw [mul_sub, e, abs_le] at S
    rw [abs_le] at ds t
    rw [mul_sub, abs_le]
    constructor <;> linarith [S.1, S.2, ds.1, ds.2, t.1, t.2]
  have Cb := times_near (s := kb.toNat) hb C
  have Sa := times_near (s := ka.toNat) ha S
  have Ya := times_near (s := ka.toNat) ha (t.trans (by norm_num))
  have Bb := scaled_near n b.toNat kb.toNat
  rw [abs_le] at Cb Sa Ya Bb
  generalize (b.toNat:ℝ)/2^kb.toNat = B at Cb Bb ⊢
  generalize (a.toNat:ℝ)/2^ka.toNat = A at Sa Ya ⊢
  cases left != 0#32
  · rw [atan2Nat, Bool.cond_false, Bool.cond_false]
    refine sideNat_tells ?_
    rw [Nat.cast_add, Nat.cast_add, abs_le]
    constructor <;> linarith [Cb.1, Cb.2, Sa.1, Sa.2, Ya.1, Ya.2, Bb.1, Bb.2]
  · rw [atan2Nat, Bool.cond_true, Bool.cond_true]
    refine sideNat_tells ?_
    rw [Nat.cast_add, Nat.cast_add, abs_le]
    constructor <;> linarith [Cb.1, Cb.2, Sa.1, Sa.2, Ya.1, Ya.2, Bb.1, Bb.2]

/-- **A result of `asif_m64_atan2_above` is right**, for positive `b` and `a` below `2^53` and any
`y = ym/2^yk` below `π`. -/
theorem _root_.AsIfReal.Math64.atan2_above_correct {fuel : ℕ} {b : W64} {kb : W} {a : W64}
    {ka left : W} {ym : W64} {yk r : W} (b0 : 0 < b.toNat) (a0 : 0 < a.toNat)
    (hb : b.toNat < 2^53) (ha : a.toNat < 2^53) (hy : (ym.toNat:ℝ)/2^yk.toNat < π)
    (h : asif_m64_atan2_above fuel b kb a ka left ym yk = some r) :
    r = if (ym.toNat:ℝ)/2^yk.toNat <
        angleOf (left != 0#32) (b.toNat/2^kb.toNat) (a.toNat/2^ka.toNat)
      then 1#32 else 0#32 := by
  rw [atan2_above_eq] at h
  have := (doubling_tells (by omega) fun n hn =>
    atan2_tells (by omega) b kb a ka left ym yk hb ha hy).1 _ _ h
  have b0 : (0:ℝ) < b.toNat := Nat.cast_pos.mpr b0
  have a0 : (0:ℝ) < a.toNat := Nat.cast_pos.mpr a0
  simpa only [(turn_sign (by positivity : 0 < (b.toNat:ℝ)/2^kb.toNat)
    (by positivity : 0 < (a.toNat:ℝ)/2^ka.toNat) (left != 0#32) (by positivity) hy).1] using this

/-- **`asif_m64_atan2_above` ends** for all positive `b` and `a` below `2^53`. -/
theorem _root_.AsIfReal.Math64.atan2_above_ends (b : W64) (kb : W) (a : W64) (ka left : W)
    (ym : W64) (yk : W)
    (b0 : 0 < b.toNat) (a0 : 0 < a.toNat) (hb : b.toNat < 2^53) (ha : a.toNat < 2^53)
    (hy : (ym.toNat:ℝ)/2^yk.toNat < π) :
    ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_atan2_above fuel b kb a ka left ym yk =
      some (if (ym.toNat:ℝ)/2^yk.toNat <
          angleOf (left != 0#32) (b.toNat/2^kb.toNat) (a.toNat/2^ka.toNat)
        then 1#32 else 0#32) := by
  simp only [atan2_above_eq]
  have b1 : (0:ℝ) < b.toNat := Nat.cast_pos.mpr b0
  have a1 : (0:ℝ) < a.toNat := Nat.cast_pos.mpr a0
  have sign := turn_sign (by positivity : 0 < (b.toNat:ℝ)/2^kb.toNat)
    (by positivity : 0 < (a.toNat:ℝ)/2^ka.toNat) (left != 0#32)
    (by positivity : 0 ≤ (ym.toNat:ℝ)/2^yk.toNat) hy
  have := (doubling_tells (start := yk.toNat/64 + 5) (by omega) fun n hn =>
    atan2_tells (by omega) b kb a ka left ym yk hb ha hy).2 (mt sign.2.mp ?_)
  · simpa only [sign.1] using this
  · have b2 : (b.toNat:ℚ)/2^kb.toNat ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr b0.ne') (by positivity)
    have a2 : (a.toNat:ℚ)/2^ka.toNat ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr a0.ne') (by positivity)
    rw [dyadic_nat ym.toNat]
    unfold angleOf
    cases left != 0#32
    · have := arctan_div_ne_dyadic (ym.toNat:ℤ) (-(yk.toNat:ℤ)) b2 a2
      push_cast at this ⊢
      exact this
    · have := pi_sub_arctan_div_ne_dyadic (b := (b.toNat:ℚ)/2^kb.toNat)
        (a := (a.toNat:ℚ)/2^ka.toNat) (ym.toNat:ℤ) (-(yk.toNat:ℤ))
      push_cast at this ⊢
      exact this

end AsIfReal.Math64.TrigSide
