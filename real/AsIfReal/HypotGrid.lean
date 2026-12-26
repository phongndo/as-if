import AsIf.Optimizations.HypotExact
import AsIfReal.Nearest

/-!
Binary32 magnitudes in units of half a spacing at a candidate cut.
The forward bounds use finite input codes, including zero and subnormals.
The converse constructs finite codes even at the largest allowed scale.
All distances here are between exact squares, before the two wide roundings.
-/

namespace AsIfReal.HypotGrid

set_option maxRecDepth 10000

open AsIf.Grid (value)
open AsIf.Format (binary32)

def exponent (c : ℕ) := c / 2^23 - 1

def coefficient (c : ℕ) := 2 * ((if c / 2^23 = 0 then 0 else 2^23) + c % 2^23) + 1

noncomputable def units (j i : ℕ) : ℝ :=
  (value binary32.n i : ℝ) / 2^149 / (2^j / 2^150)

variable {c j k i l n d X : ℕ}

theorem mid_eq (c : ℕ) : AsIf.MathCore.mid c = coefficient c * 2^(exponent c) := by
  rw [AsIf.MathCore.mid, AsIf.Grid.step (by decide), AsIf.EFT.Lane.F_n,
    value, AsIf.Grid.spacing, coefficient, exponent]
  ring

theorem cut_eq (c : ℕ) :
    cut c = (coefficient c : ℝ) * (2^(exponent c) / 2^150) := by
  rw [cut, mid_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]

theorem cut_bounds (hc : c < 0x7f800000) :
    exponent c ≤ 253 ∧ coefficient c % 2 = 1 ∧ coefficient c < 2^25 ∧
    (2^24 < coefficient c ↔ 2^23 ≤ c) := by
  unfold exponent coefficient
  split <;> omega

/-- Each normalized midpoint and exponent give one normal lower neighbor.
Exponent zero also serves the subnormal cuts, with smaller coefficients. -/
theorem normal_cut (hj : j ≤ 253) (lo : 2^24 < k) (hi : k < 2^25) (odd : k % 2 = 1) :
    ∃! c, c < 0x7f800000 ∧ exponent c = j ∧ coefficient c = k := by
  refine ⟨j * 2^23 + k/2, ?_, ?_⟩
  · dsimp only [exponent, coefficient]
    split <;> omega
  · intro c h
    unfold exponent coefficient at h
    split at h <;> omega

private theorem units_eq (j i : ℕ) :
    units j i = ((value binary32.n i * 2 : ℕ) : ℝ) / 2^j := by
  rw [units, div_div_eq_mul_div, show (2:ℝ)^150 = 2^149 * 2 from pow_succ _ 149,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity), Nat.cast_mul, Nat.cast_ofNat]

theorem units_zero (i : ℕ) : units 0 i = ((value binary32.n i * 2 : ℕ) : ℝ) := by
  rw [units_eq, pow_zero, div_one]

theorem units_strict (j : ℕ) : StrictMono (units j) := by
  intro a b h
  rw [units_eq, units_eq, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]
  exact Nat.mul_lt_mul_of_pos_right (AsIf.Grid.increasing binary32.nt h) (by decide)

theorem dyadic_iff :
    units j i = (n:ℝ) / 2^d ↔ value binary32.n i * 2^(d+1) = n * 2^j := by
  rw [units_eq, div_eq_div_iff (by positivity) (by positivity), Nat.pow_succ', ← Nat.mul_assoc]
  norm_cast

private theorem shift_le {m e : ℕ} (odd : n % 2 = 1)
    (h : m * 2^e = n * 2^j) : e ≤ j := by
  by_contra! gt
  have even : 2 ∣ n := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos j)
    rw [← h, ← Nat.pow_succ']
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 gt) _
  omega

theorem odd_unique {m e : ℕ} (hn : n % 2 = 1) (hm : m % 2 = 1)
    (eq : (n:ℝ) / 2^d = (m:ℝ) / 2^e) : n = m ∧ d = e := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at eq
  have h : n * 2^e = m * 2^d := by exact_mod_cast eq
  have de : d = e := Nat.le_antisymm (shift_le hn h.symm) (shift_le hm h)
  subst e
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h, rfl⟩

/-- The exponent left after division by the scale bounds the reduced
denominator. An odd integral leg has the same restriction at `d = 0`. -/
theorem odd_bounds (hi : i < 0x7f800000) (odd : n % 2 = 1)
    (eq : units j i = (n:ℝ) / 2^d) : n < 2^24 ∧ d+1 ≤ j := by
  have h := dyadic_iff.mp eq
  obtain ⟨m, e, hm, _, val⟩ := AsIf.HypotExact.f32_value_decomp hi
  rw [val, Nat.mul_assoc, ← Nat.pow_add] at h
  have le := shift_le odd h
  have big : n * 2^j ≤ m * 2^j :=
    h.symm.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
  exact ⟨(Nat.le_of_mul_le_mul_right big (Nat.two_pow_pos j)).trans_lt hm, by omega⟩

theorem even (hi : i < 0x7f800000) (eq : units j i = (X:ℝ))
    (large : j = 0 ∨ 2^24 ≤ X) : X % 2 = 0 := by
  by_contra ne
  have := odd_bounds (j := j) (d := 0) hi (show X % 2 = 1 by omega)
    (by simpa only [pow_zero, div_one] using eq)
  omega

private theorem reduce (a j : ℕ) :
    ∃ n d : ℕ, (a:ℝ) / 2^j = (n:ℝ) / 2^d ∧ (d = 0 ∨ n % 2 = 1) := by
  induction j generalizing a with
  | zero => exact ⟨a, 0, rfl, .inl rfl⟩
  | succ j ih =>
    by_cases h : a % 2 = 1
    · exact ⟨a, j+1, rfl, .inr h⟩
    have eq : (a:ℝ) = ((a/2 : ℕ) : ℝ) * 2 := by
      exact_mod_cast (show a = a/2 * 2 by omega)
    rw [eq, pow_succ, mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact ih (a/2)

theorem fractional (hi : i < 0x7f800000) (frac : ¬ ∃ X : ℕ, units j i = (X:ℝ)) :
    units j i < 2^23 ∧
    ∃ n d : ℕ, units j i = (n:ℝ) / 2^d ∧ n % 2 = 1 ∧ 0 < d ∧ n < 2^24 ∧ d+1 ≤ j := by
  obtain ⟨n, d, eq, red⟩ := reduce (value binary32.n i * 2) j
  rw [← units_eq] at eq
  have pos : 0 < d := by
    by_contra bad
    exact frac ⟨n, by simpa only [show d = 0 by omega, pow_zero, div_one] using eq⟩
  have odd := red.resolve_left pos.ne'
  obtain ⟨bound, hd⟩ := odd_bounds hi odd eq
  refine ⟨?_, n, d, eq, odd, pos, bound, hd⟩
  rw [eq, div_lt_iff₀ (by positivity), ← pow_add]
  exact_mod_cast bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 24 ≤ 23 + d by omega))

theorem integral (hi : i < 0x7f800000) (large : 2^23 ≤ units j i) :
    ∃ X : ℕ, units j i = (X:ℝ) := by
  by_contra h
  exact large.not_gt (fractional hi h).1

/-! ### Reconstructing the input codes -/

private theorem represent {m e : ℕ} (hm : m < 2^24) (he : e ≤ 253) :
    ∃ i < 0x7f800000, value binary32.n i = m * 2^e :=
  AsIf.EFT.exists_code_of_mant binary32 hm
    ((Nat.mul_le_mul (show m ≤ 2^24-1 by omega)
      (Nat.pow_le_pow_right (by decide) he)).trans (by decide))

theorem odd_iff (hj : j ≤ 253) (odd : n % 2 = 1) :
    (∃ i < 0x7f800000, units j i = (n:ℝ) / 2^d) ↔ n < 2^24 ∧ d+1 ≤ j := by
  constructor
  · rintro ⟨i, hi, eq⟩
    exact odd_bounds hi odd eq
  · rintro ⟨hn, hd⟩
    obtain ⟨i, hi, eq⟩ := represent hn (show j - (d+1) ≤ 253 by omega)
    refine ⟨i, hi, dyadic_iff.mpr ?_⟩
    rw [eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hd]

theorem integer_iff (hj : j ≤ 253) (bound : X < 2^25) :
    (∃ i < 0x7f800000, units j i = (X:ℝ)) ↔ ((j = 0 ∨ 2^24 ≤ X) → X % 2 = 0) := by
  constructor
  · rintro ⟨i, hi, eq⟩
    exact even hi eq
  · intro fit
    by_cases odd : X % 2 = 1
    · have := mt fit (show X % 2 ≠ 0 by omega)
      simpa only [pow_zero, div_one] using
        (odd_iff (d := 0) hj odd).mpr ⟨by omega, by omega⟩
    obtain ⟨i, hi, h⟩ := represent (show X/2 < 2^24 by omega) hj
    refine ⟨i, hi, ?_⟩
    rw [units_eq, h, Nat.mul_right_comm, show X/2 * 2 = X by omega]
    push_cast
    exact mul_div_cancel_right₀ _ (by positivity)

/-! ### Locating the integral leg -/

private theorem parity {Y : ℕ} (odd : k % 2 = 1)
    (hit : |(X:ℝ)^2 + (Y:ℝ)^2 - (k:ℝ)^2| < 1) : X % 2 ≠ Y % 2 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hit
  have a : X^2 + Y^2 < k^2 + 1 := by
    exact_mod_cast (show (X:ℝ)^2 + (Y:ℝ)^2 < (k:ℝ)^2 + 1 by linarith only [hi])
  have b : k^2 < X^2 + Y^2 + 1 := by
    exact_mod_cast (show (k:ℝ)^2 < (X:ℝ)^2 + (Y:ℝ)^2 + 1 by linarith only [lo])
  have sq_mod (m : ℕ) : m^2 % 2 = m % 2 := by
    rw [sq, Nat.mul_mod]
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h|h <;> rw [h]
  have eq := congrArg (fun m : ℕ => m % 2) (show X^2 + Y^2 = k^2 by omega)
  change (X^2 + Y^2) % 2 = k^2 % 2 at eq
  rw [Nat.add_mod, sq_mod, sq_mod, sq_mod, odd] at eq
  omega

/-- At the smallest scale both inputs are even integer multiples of the
unit. The open window excludes subnormal cuts and the first normal binade. -/
theorem zero_far (odd : k % 2 = 1) (i l : ℕ) :
    1 ≤ |units 0 i ^ 2 + units 0 l ^ 2 - (k:ℝ)^2| := by
  apply le_of_not_gt
  intro hit
  rw [units_zero, units_zero] at hit
  exact parity odd hit (by omega)

/-- The second leg is fractional or an odd integer paired with an even one.
The first leg need not be the larger one. -/
def Row (j : ℕ) (x y : ℝ) : Prop :=
  ∃ X n d : ℕ, x = (X:ℝ) ∧ y = (n:ℝ) / 2^d ∧ n % 2 = 1 ∧ n < 2^24 ∧
    d+1 ≤ j ∧ (2^24 ≤ X → X % 2 = 0) ∧ (d = 0 → X % 2 = 0)

/-- The two orientations cannot describe the same pair. -/
theorem Row.asymm {x y : ℝ} (h : Row j x y) : ¬ Row j y x := by
  have whole {a b t : ℕ} (odd : b % 2 = 1) (eq : (a:ℝ) = (b:ℝ) / 2^t) :
      t = 0 ∧ a = b := by
    rw [eq_div_iff (by positivity)] at eq
    have e : a * 2^t = b * 2^0 := by rw [pow_zero, mul_one]; exact_mod_cast eq
    have z := Nat.eq_zero_of_le_zero (shift_le odd e)
    exact ⟨z, by simpa only [z, pow_zero, mul_one] using e⟩
  obtain ⟨X, n, d, hx, hy, hn, _, _, _, tie⟩ := h
  rintro ⟨Y, m, e, hy', hx', hm, _⟩
  have evenX := tie (whole hn (hy'.symm.trans hy)).1
  have eq := (whole hm (hx.symm.trans hx')).2
  omega

private theorem row (hi : i < 0x7f800000) (hl : l < 0x7f800000)
    (hx : units j i = (X:ℝ)) (hy : units j l = (n:ℝ) / 2^d) (odd : n % 2 = 1)
    (tie : d = 0 → X % 2 = 0) : Row j (units j i) (units j l) :=
  let ⟨hn, hd⟩ := odd_bounds hl odd hy
  ⟨X, n, d, hx, hy, odd, hn, hd, fun large => even hi hx (.inr large), tie⟩

private theorem choose (hi : i < 0x7f800000) (hl : l < 0x7f800000) (odd : k % 2 = 1)
    (hit : |units j i ^ 2 + units j l ^ 2 - (k:ℝ)^2| < 1) (hx : units j i = (X:ℝ)) :
    Row j (units j i) (units j l) ∨ Row j (units j l) (units j i) := by
  by_cases whole : ∃ Y : ℕ, units j l = (Y:ℝ)
  · obtain ⟨Y, hy⟩ := whole
    rw [hx, hy] at hit
    have ne := parity odd hit
    by_cases y : Y % 2 = 1
    · exact .inl (row (d := 0) (n := Y) hi hl hx (by simpa only [pow_zero, div_one] using hy)
        y (by omega))
    · exact .inr (row (d := 0) (n := X) hl hi hy
        (by simpa only [pow_zero, div_one] using hx) (by omega) (by omega))
  · obtain ⟨_, n, d, hy, o, pos, _⟩ := fractional hl whole
    exact .inl (row hi hl hx hy o (by omega))

/-- Two fractional inputs have squared sum below 2^47. A normal cut has
squared coefficient above 2^48, so at least one input is integral. -/
theorem orient (hi : i < 0x7f800000) (hl : l < 0x7f800000)
    (large : 2^24 < k) (odd : k % 2 = 1)
    (hit : |units j i ^ 2 + units j l ^ 2 - (k:ℝ)^2| < 1) :
    Row j (units j i) (units j l) ∨ Row j (units j l) (units j i) := by
  by_cases left : 2^23 ≤ units j i
  · obtain ⟨X, hx⟩ := integral hi left
    exact choose hi hl odd hit hx
  by_cases right : 2^23 ≤ units j l
  · obtain ⟨X, hx⟩ := integral hl right
    rw [add_comm] at hit
    exact (choose hl hi odd hit hx).symm
  have small (a : ℕ) (h : ¬ 2^23 ≤ units j a) : units j a ^ 2 ≤ ((2:ℝ)^23)^2 :=
    pow_le_pow_left₀ (by unfold units; positivity) (le_of_not_ge h) 2
  have big : ((2:ℝ)^24)^2 ≤ (k:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast large.le) 2
  exfalso
  linarith only [(abs_lt.mp hit).1, small i left, small l right, big]

/-- Convert the exact sum used by the widened grid computation to the
same units as the input and midpoint coefficients. -/
theorem error (c i l : ℕ) :
    |((value binary32.n i ^ 2 + value binary32.n l ^ 2 : ℕ) : ℝ) / (2^149)^2 - cut c ^ 2| =
    |units (exponent c) i ^ 2 + units (exponent c) l ^ 2 - (coefficient c : ℝ)^2| *
      (2^(exponent c) / 2^150)^2 := by
  let s : ℝ := 2^(exponent c) / 2^150
  have leg (a : ℕ) : units (exponent c) a * s = (value binary32.n a : ℝ) / 2^149 := by
    unfold units s
    rw [div_mul_cancel₀ _ (by positivity)]
  calc
    _ = |(units (exponent c) i * s)^2 + (units (exponent c) l * s)^2 -
        ((coefficient c : ℝ) * s)^2| := by
      rw [leg, leg, cut_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, add_div,
        div_pow, div_pow]
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, ← add_mul, ← sub_mul, abs_mul,
        abs_of_nonneg (sq_nonneg s)]

/-- Both bands of the binary64 preimage fit this open outer window.
The premise is an exact-sum inequality, with no floating-point operations. -/
theorem raw_hit (hc : c < 0x7f800000) (hi : i < 0x7f800000) (hl : l < 0x7f800000)
    (hit : |((value binary32.n i ^ 2 + value binary32.n l ^ 2 : ℕ) : ℝ) /
      (2^149)^2 - cut c ^ 2| < 3/32 * ((2:ℝ)^(exponent c) / 2^150)^2) :
    let j := exponent c
    1 ≤ j ∧ (Row j (units j i) (units j l) ∨ Row j (units j l) (units j i)) := by
  rw [error, mul_lt_mul_iff_left₀ (by positivity)] at hit
  obtain ⟨_, odd, _, normal⟩ := cut_bounds hc
  have near := hit.trans (show (3:ℝ)/32 < 1 by norm_num)
  have pos : 1 ≤ exponent c := by
    by_contra small
    rw [show exponent c = 0 by omega] at near
    exact (zero_far odd i l).not_gt near
  exact ⟨pos, orient hi hl (normal.mpr (by unfold exponent at pos; omega)) odd near⟩

end AsIfReal.HypotGrid
