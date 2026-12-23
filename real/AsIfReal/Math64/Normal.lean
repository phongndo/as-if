import AsIfReal.Math64.Nearest

/-!
Rounding to a normal binary64 number that is given by its integer significand and its exponent.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid

set_option maxRecDepth 10000
set_option exponentiation.threshold 2200

/-- The number with the code `k * 2^52 + y` is `y * 2^k` units, also for `y = 2^53`. -/
theorem value_normal {k y : ℕ} (lo : 2^52 ≤ y) (hi : y ≤ 2^53) :
    value (2^52) (k * 2^52 + y) = y * 2^k := by
  unfold value spacing
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · rw [show (k * 2^52 + y) / 2^52 = k + 1 by omega, show (k * 2^52 + y) % 2^52 = y - 2^52 by omega,
      ite_eq_right (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel' lo]
  · rw [show (k * 2^52 + 2^53) / 2^52 = k + 2 by omega, show (k * 2^52 + 2^53) % 2^52 = 0 by omega,
      ite_eq_right (by omega), show k + 2 - 1 = k + 1 by omega, pow_succ 2 k]
    ring

/-- A number strictly between the midpoints around a code rounds to it. -/
theorem nearest_strict {f : Format} {v : ℝ} {m : ℕ} (m0 : 0 < m) (hm : m ≤ f.inf)
    (lo : cut f (m-1) < v) (hi : v < cut f m) : Nearest f v m := by
  refine ⟨hm, fun i _ => ⟨fun lt => .inl ((cut_le (by omega)).trans_lt lo), fun o => ?_⟩⟩
  by_contra n
  have := cut_le (f := f) (show m ≤ i by omega)
  rcases o with o | ⟨o, -⟩ <;> linarith

/-- **A significand next to the exact one gives the nearest number.** The first condition matters
for `y = 2^52` only, where the lower neighbor is at half the distance. -/
theorem nearest_normal {s : ℝ} {k y : ℕ} (s0 : 2^52 ≤ s) (lo : 2^52 ≤ y) (hi : y ≤ 2^53)
    (below : 2*(y:ℝ) - 1 < 2*s) (above : 2*s < 2*(y:ℝ) + 1) (hk : k ≤ 2044) :
    Nearest .binary64 (s * 2^k / 2^1074) (k * 2^52 + y) := by
  have pk : (0:ℝ) < 2^k := by positivity
  -- The unit is a variable here, so that nothing evaluates it.
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2^1074 := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  rw [← hD]
  have here := value_normal (k := k) lo hi
  have units : ∀ i, cut .binary64 i =
      ((value (2^52) i : ℝ) + value (2^52) (i+1)) / 2 / D := by
    intro i
    unfold cut
    rw [show Format.binary64.n = 2^52 from rfl, show Format.binary64.q + 1 = 1074 + 1 from rfl,
      pow_succ (2:ℝ) 1074, Nat.cast_add, ← hD]
    field_simp
  clear hD
  have here' : (value (2^52) (k * 2^52 + y) : ℝ) = y * 2^k := by
    rw [here, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply nearest_strict (by omega) (by rw [show Format.binary64.inf = 2047 * 2^52 from rfl]; omega)
  · rw [units, show k * 2^52 + y - 1 + 1 = k * 2^52 + y by omega, here',
      div_lt_div_iff_of_pos_right D0]
    rcases Nat.lt_or_eq_of_le lo with lt | e
    · rw [show k * 2^52 + y - 1 = k * 2^52 + (y-1) by omega, value_normal (by omega) (by omega),
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
    · have low : value (2^52) (k * 2^52 + y - 1) < value (2^52) (k * 2^52 + y) :=
        Grid.increasing (by norm_num) (by omega)
      have low := Nat.cast_lt (α := ℝ).mpr low
      have y0 : (y:ℝ) = 2^52 := by rw [← e, Nat.cast_pow, Nat.cast_ofNat]
      have := mul_le_mul_of_nonneg_right s0 pk.le
      rw [here'] at low
      rw [← y0] at this
      generalize (value (2^52) (k * 2^52 + y - 1) : ℝ) = V at low ⊢
      linarith
  · rw [units, here', div_lt_div_iff_of_pos_right D0]
    have next : (y + 1) * 2^k ≤ value (2^52) (k * 2^52 + y + 1) := by
      rcases Nat.lt_or_eq_of_le hi with lt | e
      · rw [Nat.add_assoc, value_normal (by omega) lt]
      · have m := value_normal (k := k+1) (y := 2^52+1) (by norm_num) (by norm_num)
        rw [show (k+1) * 2^52 + (2^52+1) = k * 2^52 + y + 1 by omega] at m
        rw [m, e, pow_succ 2 k]
        generalize 2^k = P
        omega
    have next := Nat.cast_le (α := ℝ).mpr next
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at next
    have := mul_lt_mul_of_pos_right above pk
    generalize (value (2^52) (k * 2^52 + y + 1) : ℝ) = V at next ⊢
    linarith

/-- The value of a word is that of its magnitude, with its sign. -/
theorem real64_split (x : BitVec 64) :
    (x.toNat < 2^63 → real64 x = (value (2^52) (x.toNat % 2^63) : ℝ) / 2^1074) ∧
    (2^63 ≤ x.toNat → real64 x = -((value (2^52) (x.toNat % 2^63) : ℝ) / 2^1074)) := by
  unfold real64 Float64.val EFT.signedVal
  rw [show Float64.F.sign = 2^63 from rfl, show Float64.F.n = 2^52 from rfl]
  constructor <;> intro h
  · rw [ite_eq_right (by omega), Int.cast_natCast]
  · rw [ite_eq_left h, Int.cast_neg, Int.cast_natCast, neg_div]

/-- From units of `2^-1074` to the integers of `asif_m64_normalize`. -/
theorem scaled_value {u m e : ℕ} (h : u * 2^52 = m * 2^e) :
    (u : ℝ) / 2^1074 = (m:ℝ) * 2^e / 2^1126 := by
  have h : (u:ℝ) * 2^52 = m * 2^e := by exact_mod_cast h
  rw [← h, show 1126 = 1074 + 52 from rfl, pow_add, mul_div_mul_right _ _ (by positivity)]

/-- A finite word that is not zero has a magnitude between the codes of zero and infinity. -/
theorem magnitude_range {x : BitVec 64} (fx : Float64.finite x) (nz : real64 x ≠ 0) :
    0 < x.toNat % 2^63 ∧ x.toNat % 2^63 < 0x7ff0000000000000 := by
  refine ⟨Nat.pos_of_ne_zero fun z => nz ?_, fx⟩
  have c := real64_split x
  rw [z, show value (2^52) 0 = 0 by simp [value]] at c
  rcases Nat.lt_or_ge x.toNat (2^63) with s | s
  · rw [c.1 s]; simp
  · rw [c.2 s]; simp

/-- The sign of a finite word with a magnitude above zero is that of its value. -/
theorem real64_sign {x : BitVec 64} (p : 0 < x.toNat % 2^63) :
    (x.toNat < 2^63 → 0 < real64 x) ∧ (2^63 ≤ x.toNat → real64 x < 0) := by
  have v0 : 0 < value (2^52) (x.toNat % 2^63) := by
    have := Grid.increasing (n := 2^52) (by norm_num) p
    omega
  have v1 : (0:ℝ) < (value (2^52) (x.toNat % 2^63) : ℝ) / 2^1074 :=
    div_pos (Nat.cast_pos.mpr v0) (by positivity)
  have c := real64_split x
  exact ⟨fun s => by rw [c.1 s]; exact v1, fun s => by rw [c.2 s]; exact neg_lt_zero.mpr v1⟩

end AsIfReal.Math64
