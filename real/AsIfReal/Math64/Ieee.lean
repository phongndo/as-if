import AsIfReal.Math64.Rounded

/-!
`Nearest64` and `Rounds64` are the rule roundTiesToEven of IEEE 754-2019, 4.3.1. `Ieee.Rule`
states that rule for binary64 from the exponent and fraction fields and from distances. It uses
none of `value`, `point`, `cut` and `Nearest`, so a mistake in those does not pass unseen.

The rule speaks of the result as a real number and, for a tie, of its last bit. The sign of an exact
zero and NaN are not part of it. Nor are other formats: this file is about binary64 only.
-/

namespace AsIfReal.Math64
open AsIf

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

namespace Ieee

/-- The number of a binary64 code without a sign, from the fields: 3.4 of the standard. -/
noncomputable def field (m : ℕ) : ℝ :=
  if m / 2^52 = 0 then ((m % 2^52 : ℕ) : ℝ) * (2:ℝ)^(-1074:ℤ)
  else ((2^52 + m % 2^52 : ℕ) : ℝ) * (2:ℝ)^(((m / 2^52 : ℕ) : ℤ) - 1075)

/-- roundTiesToEven of `v ≥ 0`: from `2^1023 (2 - 2^-53)` on infinity, and else the closest finite
number, the even one of two. -/
def Rule (v : ℝ) (m : ℕ) : Prop :=
  if (2:ℝ)^1024 - 2^970 ≤ v then m = 0x7ff0000000000000 else
    m < 0x7ff0000000000000 ∧ ∀ i < 0x7ff0000000000000, i ≠ m →
      |v - field m| < |v - field i| ∨ (|v - field m| = |v - field i| ∧ m % 2 = 0)

private theorem field_eq (m : ℕ) : point .binary64 m = field m := by
  have p : (2:ℝ) ≠ 0 := two_ne_zero
  unfold point field
  rw [show Format.binary64.n = 2^52 from rfl, show Format.binary64.q = 1074 from rfl]
  unfold Grid.value Grid.spacing
  generalize m / 2^52 = e
  generalize m % 2^52 = f
  by_cases h : e = 0
  · subst h
    simp only [ite_true, Nat.zero_add, Nat.zero_sub, pow_zero, Nat.mul_one]
    rw [zpow_neg, div_eq_mul_inv]
    norm_cast
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [ite_eq_right h, ite_eq_right h, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, show (((k+1 : ℕ) : ℤ) - 1075) = (k:ℤ) - (1074:ℕ) by push_cast; ring,
      zpow_sub₀ p, zpow_natCast, zpow_natCast, mul_div_assoc]

private theorem forward {v : ℝ} {m : ℕ} (h : Nearest .binary64 v m) : Rule v m := by
  have I : Format.binary64.inf = 0x7ff0000000000000 := rfl
  have fin := h.finite_iff (by decide)
  rw [last_cut] at fin
  unfold Rule
  split_ifs with c
  · have := h.1
    have n : ¬ m < Format.binary64.inf := fun l => absurd (fin.mp l) (not_lt.mpr c)
    omega
  · have fm : m < Format.binary64.inf := fin.mpr (not_le.mp c)
    refine ⟨fm, fun i hi ne => ?_⟩
    have le := h.closest fm (i := i) hi
    rw [← field_eq, ← field_eq]
    rcases le.lt_or_eq with l | e
    · exact .inl l
    refine .inr ⟨e, ?_⟩
    have mid : v = (point .binary64 m + point .binary64 i)/2 := by
      have d : point .binary64 m ≠ point .binary64 i := by
        rcases Nat.lt_or_gt_of_ne ne with l | l
        · exact (point_lt l).ne'
        · exact (point_lt l).ne
      rcases abs_eq_abs.mp e with e | e
      · exact absurd (by linarith) d
      · linarith
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have a := (h.2 (m-1) (by omega)).mp (by omega)
      have b := point_le (f := .binary64) (show i ≤ m-1 by omega)
      rw [cut_eq, show m-1+1 = m by omega] at a
      rcases a with a | ⟨-, a⟩
      · linarith
      · omega
    · have a := mt (h.2 m fm).mpr (Nat.lt_irrefl _)
      have b := point_le (f := .binary64) (show m+1 ≤ i by omega)
      rw [cut_eq] at a
      by_contra odd
      refine a ?_
      rcases lt_or_ge ((point .binary64 m + point .binary64 (m+1))/2) v with g | g
      · exact .inl g
      · exact .inr ⟨by linarith, by omega⟩

/-- The rule of the standard selects one code. -/
theorem one {v : ℝ} {m k : ℕ} (hm : Rule v m) (hk : Rule v k) : m = k := by
  unfold Rule at hm hk
  split_ifs at hm hk with c
  · rw [hm, hk]
  · by_contra ne
    rcases hm.2 k hk.1 (Ne.symm ne) with a | ⟨a, em⟩ <;>
      rcases hk.2 m hm.1 ne with b | ⟨b, ek⟩
    · linarith
    · linarith
    · linarith
    -- Two even codes at the same distance have a code between them, which is closer.
    have key : ∀ {a b : ℕ}, a < b → a % 2 = 0 → b % 2 = 0 → b < 0x7ff0000000000000 →
        |v - field a| = |v - field b| → ¬ (∀ i < 0x7ff0000000000000, i ≠ a →
          |v - field a| < |v - field i| ∨ (|v - field a| = |v - field i| ∧ a % 2 = 0)) := by
      intro a b lt ea eb hb e all
      have l1 := point_lt (f := .binary64) (show a < a+1 by omega)
      have l2 := point_lt (f := .binary64) (show a+1 < b by omega)
      have := all (a+1) (by omega) (by omega)
      rw [← field_eq, ← field_eq] at this e
      rcases abs_eq_abs.mp e with e | e
      · linarith
      · have n : |v - point .binary64 (a+1)| < |v - point .binary64 a| := by
          rw [abs_lt, abs_of_nonneg (by linarith)]
          constructor <;> linarith
        rcases this with g | ⟨g, -⟩ <;> linarith
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · exact key l em ek hk.1 a hm.2
    · exact key l ek em hm.1 b hk.2

/-- **`Nearest64` is the rule of the standard.** Below 0 both give the code 0, so a statement with
`Nearest64` alone should be about a number from 0 on. -/
theorem _root_.AsIfReal.Math64.nearest64_iff_ieee (v : ℝ) (m : ℕ) :
    Nearest .binary64 v m ↔ Rule v m := by
  refine ⟨forward, fun h => ?_⟩
  obtain ⟨k, hk⟩ := exists_nearest .binary64 v
  rwa [one h (forward hk)]

/-- **`Rounds64`**: the sign bit is that of `v`, and the other bits are the rounded magnitude. It
holds for no word if `v` is 0. -/
theorem _root_.AsIfReal.Math64.rounds64_iff_ieee (v : ℝ) (y : BitVec 64) : Rounds64 v y ↔
    v ≠ 0 ∧ (2^63 ≤ y.toNat ↔ v < 0) ∧ Rule |v| (y.toNat % 2^63) := by
  have yl := y.isLt
  have S : Format.binary64.sign = 2^63 := rfl
  have I : Format.binary64.inf = 0x7ff0000000000000 := rfl
  unfold Rounds64 Rounds
  rw [← nearest64_iff_ieee, S]
  constructor
  · rintro (⟨p, n⟩ | ⟨p, s, n⟩)
    · have := n.1
      refine ⟨p.ne', ⟨fun _ => by omega, fun _ => by linarith⟩, ?_⟩
      rwa [abs_of_pos p, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨p.ne, ⟨fun _ => p, fun _ => s⟩, ?_⟩
      rwa [abs_of_neg p, show y.toNat % 2^63 = y.toNat - 2^63 by omega]
  · rintro ⟨ne, s, n⟩
    rcases lt_or_gt_of_ne ne with p | p
    · have := s.mpr p
      refine .inr ⟨p, this, ?_⟩
      rwa [abs_of_neg p, show y.toNat % 2^63 = y.toNat - 2^63 by omega] at n
    · have : ¬ 2^63 ≤ y.toNat := fun h => absurd (s.mp h) (not_lt.mpr p.le)
      refine .inl ⟨p, ?_⟩
      rwa [abs_of_pos p, Nat.mod_eq_of_lt (by omega)] at n

/-- Half of the least subnormal number is a tie and goes to the even code 0, not to 1. -/
example : Rule (1/2^1075) 0 ∧ ¬ Rule (1/2^1075) 1 := by
  have h := (nearest_of_side (f := .binary64) (i := 0) (by decide) (point_lt_cut 0).le
    (cut_lt_point (Nat.lt_succ_self 0)).le).2.2 rfl
  have e : Math64.cut .binary64 0 = 1/2^1075 := by
    unfold Math64.cut
    rw [show Grid.value Format.binary64.n 0 + Grid.value Format.binary64.n (0+1) = 1 by
      decide +kernel, Nat.cast_one, show Format.binary64.q + 1 = 1075 from rfl]
  rw [e] at h
  exact ⟨forward h, fun g => absurd (one (forward h) g) (by decide)⟩

/-- At the overflow threshold the rule asks for infinity and refuses the largest number. -/
example : Rule (2^1024 - 2^970) 0x7ff0000000000000 ∧
    ¬ Rule (2^1024 - 2^970) 0x7fefffffffffffff := by
  unfold Rule
  rw [ite_eq_left le_rfl, ite_eq_left le_rfl]
  decide

end Ieee

end AsIfReal.Math64
