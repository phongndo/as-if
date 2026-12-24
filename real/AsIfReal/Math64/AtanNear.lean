import AsIf.Math64.Source.AtanNear
import AsIfReal.Math64.Atan2Slow
import AsIfReal.Math64.DdRound
import AsIfReal.Math64.ExpCore

/-!
**The last step of `atan` and `atan2`** next to a midpoint, `kernels/math64/atan_near.h`:
`atan2_near_spec`. The guess `c` is the code before the angle, and the exact comparison with the
midpoint after `c` tells whether `c` or `c + 1` is the rounding.
-/

namespace AsIfReal.Math64.AtanNear
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Atan2 DdRound Real
open TrigSide (angleOf)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The midpoint after a code, as the arguments `z.m >> 10` and `(-10 - z.e) & 2047` of the exact
comparisons. The mask changes nothing. -/
theorem mid_short {c : W64} (hc : c.toNat < 0x4350000000000000) :
    2^53 ≤ ((asif_m64_mid c).m >>> 10).toNat ∧ ((asif_m64_mid c).m >>> 10).toNat < 2^54 ∧
      (((asif_m64_mid c).m >>> 10).toNat : ℝ) /
        2^(((-10#32) - (asif_m64_mid c).e) &&& 2047#32).toNat = cut .binary64 c.toNat := by
  obtain ⟨m0, m1, small, val⟩ := cut_small hc
  refine ⟨m0, m1, ?_⟩
  rw [BitVec.toNat_and, show (2047#32).toNat = 2^11-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega)]
  exact val

/-- The rounding from the side of the midpoint. -/
theorem side_nearest {c : W64} {side : W} {V : ℝ} (hc : c.toNat < 0x7ff0000000000000)
    (lo : point .binary64 c.toNat < V) (hi : V < point .binary64 (c.toNat + 1))
    (ne : V ≠ cut .binary64 c.toNat)
    (hs : side = if cut .binary64 c.toNat < V then 1#32 else 0#32) :
    Nearest64 V (c + BitVec.setWidth 64 side) :=
  Right.side (r := ⟨c, 0#32⟩) ⟨fun h => absurd rfl h, fun _ => ⟨hc, lo, hi⟩⟩ rfl ne hs

/-- A code before a number below 4 is small. -/
theorem code_small {c : W64} {V : ℝ} (lo : point .binary64 c.toNat < V) (v4 : V ≤ 4) :
    c.toNat < 0x4010000000000000 := by
  by_contra h
  have four : point .binary64 0x4010000000000000 = 4 := by
    have := real64_pos (w := 0x4010000000000000#64) (by decide)
    rw [ExpCore.const (m := 4) (k := 1074) (n := 0) (by decide +kernel) rfl] at this
    rw [show (0x4010000000000000 : ℕ) = (0x4010000000000000#64).toNat from rfl, ← this]
    norm_num
  linarith [point_le (f := .binary64) (not_lt.mp h)]

/-- **The code nearest to the angle** of `(d, m 2^k)`, or of `(-d, m 2^k)`. The hypothesis `cp` is
not empty for `(-d, m 2^k)`: the midpoint after the code before `π` is above `π`. -/
theorem _root_.AsIfReal.Math64.atan2_near_spec {m d c : W64} {k : W} (m0 : 2^52 ≤ m.toNat)
    (m1 : m.toNat < 2^53) (d0 : 2^52 ≤ d.toNat) (d1 : d.toNat < 2^53) (k0 : -64 ≤ k.toInt)
    (k1 : k.toInt ≤ 64) (l : Bool)
    (c0 : point .binary64 c.toNat < angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat)
    (c1 : angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat < point .binary64 (c.toNat + 1))
    (cp : cut .binary64 c.toNat < π) :
    ∃ r, Nearest64 (angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat) r ∧
      (∀ fuel s, asif_m64_atan2_near fuel m d k (bit l) c = some s → s = r) ∧
      ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_atan2_near fuel m d k (bit l) c = some r := by
  obtain ⟨kb, hb⟩ : ∃ kb, kb = cond (BitVec.slt k 0#32) (-k) 0#32 := ⟨_, rfl⟩
  obtain ⟨ka, ha⟩ : ∃ ka, ka = cond (BitVec.slt k 0#32) 0#32 k := ⟨_, rfl⟩
  have shift : k.toInt = (ka.toNat:ℤ) - (kb.toNat:ℤ) := by
    have cases := BitVec.toInt_eq_toNat_cond k
    have lt := k.isLt
    have z : (0#32 : W).toNat = 0 := rfl
    by_cases h : k.toInt < 0
    · have s : BitVec.slt k 0#32 = true := decide_eq_true h
      rw [hb, ha, s, Bool.cond_true, Bool.cond_true, BitVec.toNat_neg, z]
      split at cases <;> omega
    · have s : BitVec.slt k 0#32 = false := decide_eq_false h
      rw [hb, ha, s, Bool.cond_false, Bool.cond_false, z]
      split at cases <;> omega
  have mp : (0:ℝ) < m.toNat := Nat.cast_pos.mpr (by omega)
  have dp : (0:ℝ) < d.toNat := Nat.cast_pos.mpr (by omega)
  have same : angleOf l ((m.toNat:ℝ)/2^kb.toNat) (d.toNat/2^ka.toNat) =
      angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat := by
    have e : (m.toNat:ℝ)/2^kb.toNat/(d.toNat/2^ka.toNat) = (m.toNat:ℝ)*2^k.toInt/d.toNat := by
      rw [shift, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
      field_simp
    unfold angleOf
    rw [e]
  have ne : angleOf l ((m.toNat:ℝ)/2^kb.toNat) (d.toNat/2^ka.toNat) ≠ cut .binary64 c.toNat := by
    have small := code_small c0 (by
      rw [← same]
      exact (TrigSide.angleOf_mem (by positivity) (by positivity) l).2.le.trans pi_lt_four.le)
    obtain ⟨-, -, val⟩ := mid_short (c := c) (by omega)
    have := angleOf_ne l (b := (m.toNat:ℚ)/2^kb.toNat) (a := (d.toNat:ℚ)/2^ka.toNat)
      (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by positivity))
      (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by positivity))
      (((asif_m64_mid c).m >>> 10).toNat:ℤ)
      (-((((-10#32) - (asif_m64_mid c).e) &&& 2047#32).toNat:ℤ))
    rw [← TrigSide.dyadic_nat, val] at this
    push_cast at this
    exact this
  rw [← same] at c0 c1 ⊢
  have p4 := (TrigSide.angleOf_mem (b := (m.toNat:ℝ)/2^kb.toNat) (a := (d.toNat:ℝ)/2^ka.toNat)
    (by positivity) (by positivity) l).2
  have small := code_small c0 (p4.le.trans pi_lt_four.le)
  obtain ⟨-, -, val⟩ := mid_short (c := c) (by omega)
  have form (fuel : ℕ) : asif_m64_atan2_near fuel m d k (bit l) c =
      (asif_m64_atan2_above fuel m kb d ka (bit l) ((asif_m64_mid c).m >>> 10)
        (((-10#32) - (asif_m64_mid c).e) &&& 2047#32)).map
          fun side => c + BitVec.setWidth 64 side := by
    rw [hb, ha]
    unfold asif_m64_atan2_near
    dsimp only
    split <;> rename_i h <;> rw [h] <;> rfl
  have correct {fuel s} := atan2_above_correct (fuel := fuel) (b := m) (kb := kb) (a := d)
    (ka := ka) (left := bit l) (ym := (asif_m64_mid c).m >>> 10)
    (yk := ((-10#32) - (asif_m64_mid c).e) &&& 2047#32) (r := s) (by omega) (by omega) m1 d1
    (by rw [val]; exact cp)
  obtain ⟨enough, ends⟩ := atan2_above_ends m kb d ka (bit l) ((asif_m64_mid c).m >>> 10)
    (((-10#32) - (asif_m64_mid c).e) &&& 2047#32) (by omega) (by omega) m1 d1
    (by rw [val]; exact cp)
  simp only [bit_word, val] at correct ends
  refine ⟨_, side_nearest (by omega) c0 c1 ne rfl, fun fuel s h => ?_, enough, fun fuel h => ?_⟩
  · rw [form, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    rw [correct ht]
  · rw [form, ends fuel h, Option.map_some]

end AsIfReal.Math64.AtanNear
