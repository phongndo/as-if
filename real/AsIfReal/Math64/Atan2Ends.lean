import AsIfReal.Math64.Atan2Slow
import AsIfReal.Math64.NearCut
import AsIfReal.Math64.Normal

/-!
**Angles next to `π/2` and `π` in `atan2`**, and the binary64 roundings of the multiples of `π/4`.
Every number within `4 * 10^-17` of `π/2` rounds to the same double as `π/2`, and every number
within `9 * 10^-17` of `π` to the same as `π`. The second bound also shows that a midpoint in the
exact step is below `π`: `cut_below_pi`.
-/

namespace AsIfReal.Math64.Atan2Ends
open AsIf AsIf.Grid AsIf.Math64 AsIfReal.Math64.Atan2 Real TrigSide

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The code of a normal number, by a comparison with both midpoints as integers. -/
theorem by_integers {v : ℝ} {j k y : ℕ} (jk : j + k = 1074) (hk : k ≤ 1024) (lo : 2^52 < y)
    (hi : y ≤ 2^53) (below : 2*(y:ℝ) - 1 < 2*(v*2^j)) (above : 2*(v*2^j) < 2*(y:ℝ) + 1) :
    Nearest .binary64 v (k * 2^52 + y) := by
  have y0 : (2:ℝ)^52 + 1 ≤ y := by exact_mod_cast lo
  have h := nearest_normal (s := v*2^j) (k := k) (y := y) (by linarith) lo.le hi below above
    (by omega)
  rwa [mul_assoc, ← pow_add, jk, mul_div_cancel_right₀ _ (by positivity)] at h

theorem pi_near {v : ℝ} (h : |v - π| ≤ 9/10^17) : Nearest64 v 0x400921fb54442d18#64 := by
  have := pi_gt_d20
  have := pi_lt_d20
  obtain ⟨h1, h2⟩ := abs_le.mp h
  clear h
  refine by_integers (j := 51) (k := 1023) (y := 0x1921fb54442d18) rfl (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

theorem half_pi_near {v : ℝ} (h : |v - π/2| ≤ 4/10^17) : Nearest64 v 0x3ff921fb54442d18#64 := by
  have := pi_gt_d20
  have := pi_lt_d20
  obtain ⟨h1, h2⟩ := abs_le.mp h
  clear h
  refine by_integers (j := 52) (k := 1022) (y := 0x1921fb54442d18) rfl (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

theorem _root_.AsIfReal.Math64.rounded_pi_64 : Nearest64 π 0x400921fb54442d18#64 :=
  pi_near (by rw [sub_self, abs_zero]; positivity)

theorem _root_.AsIfReal.Math64.rounded_half_pi_64 : Nearest64 (π/2) 0x3ff921fb54442d18#64 :=
  half_pi_near (by rw [sub_self, abs_zero]; positivity)

theorem _root_.AsIfReal.Math64.rounded_quarter_pi_64 : Nearest64 (π/4) 0x3fe921fb54442d18#64 := by
  have := pi_gt_d20
  have := pi_lt_d20
  refine by_integers (j := 53) (k := 1021) (y := 0x1921fb54442d18) rfl (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

theorem _root_.AsIfReal.Math64.rounded_three_quarters_pi_64 :
    Nearest64 (3*π/4) 0x4002d97c7f3321d2#64 := by
  have := pi_gt_d20
  have := pi_lt_d20
  refine by_integers (j := 51) (k := 1023) (y := 0x12d97c7f3321d2) rfl (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

/-- **A midpoint close to a number below `π` is below `π`.** -/
theorem cut_below_pi {c : ℕ} {V : ℝ} (hV : V < π) (close : cut .binary64 c ≤ V * (1 + 1/2^55)) :
    cut .binary64 c < π := by
  have p := pi_lt_d2
  have p0 := pi_pos
  have code : (0x400921fb54442d18#64).toNat = 0x400921fb54442d18 := rfl
  have inf : Format.binary64.inf = 0x7ff0000000000000 := rfl
  rcases Nat.lt_or_ge c 0x400921fb54442d18 with lt | ge
  · have n := (pi_near (v := π - 1/2^60) (by
      rw [show π - 1/2^60 - π = -(1/2^60) by ring, abs_neg, abs_of_pos (by positivity)]
      norm_num)).2 c (by omega)
    have z : (0:ℝ) < 1/2^60 := by positivity
    rcases n.mp (by omega) with h | h
    · linarith
    · linarith [h.1]
  · exfalso
    have n := (pi_near (v := π * (1 + 1/2^55)) (by
      rw [show π * (1 + 1/2^55) - π = π/2^55 by ring, abs_of_pos (by positivity),
        div_le_iff₀ (by positivity)]
      norm_num at p ⊢
      linarith)).2 0x400921fb54442d18 (by omega)
    refine absurd (n.mpr (.inl ?_)) (by omega)
    refine (cut_le ge).trans_lt (close.trans_lt ?_)
    gcongr

/-- Both ends of the range of quotients: here `q = m*2^k/d` is above `2^60`. -/
theorem steep_spec {m d : W64} {k : ℤ} (m0 : 2^52 ≤ m.toNat) (d0 : 2^52 ≤ d.toNat)
    (d1 : d.toNat < 2^53) (hk : 60 < k) (l : Bool) :
    Nearest64 (angleOf l ((m.toNat:ℝ)*2^k) d.toNat) 0x3ff921fb54442d18#64 := by
  have M0 : (2:ℝ)^52 ≤ m.toNat := by exact_mod_cast m0
  have D0 : (0:ℝ) < d.toNat := by exact_mod_cast (show 0 < d.toNat by omega)
  have D1 : (d.toNat:ℝ) ≤ 2^53 := by exact_mod_cast d1.le
  have K : (2:ℝ)^(61:ℤ) ≤ 2^k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have B0 : (0:ℝ) < (m.toNat:ℝ)*2^k := mul_pos (lt_of_lt_of_le (by positivity) M0) (by positivity)
  have small : (d.toNat:ℝ)/((m.toNat:ℝ)*2^k) ≤ 1/2^60 := by
    rw [div_le_iff₀ B0]
    calc (d.toNat:ℝ) ≤ 2^53 := D1
      _ = 1/2^60*(2^52*2^(61:ℤ)) := by norm_num
      _ ≤ _ := by gcongr
  have pos : 0 < (d.toNat:ℝ)/((m.toNat:ℝ)*2^k) := by positivity
  have inv : arctan ((m.toNat:ℝ)*2^k/d.toNat) = π/2 - arctan (d.toNat/((m.toNat:ℝ)*2^k)) := by
    rw [← arctan_inv_of_pos pos, inv_div]
  have a := (arctan_abs ((d.toNat:ℝ)/((m.toNat:ℝ)*2^k))).trans_eq (abs_of_pos pos)
  have near : |arctan ((d.toNat:ℝ)/((m.toNat:ℝ)*2^k))| ≤ 4/10^17 :=
    (a.trans small).trans (by norm_num)
  refine half_pi_near ?_
  unfold angleOf
  rw [inv]
  cases l
  · rwa [Bool.cond_false, show ∀ a b : ℝ, a - b - a = -b by intros; ring, abs_neg]
  · rwa [Bool.cond_true, show ∀ b : ℝ, π - (π/2 - b) - π/2 = b by intro; ring]

/-- For a quotient below `2^-61` the angle on the left is next to `π`. -/
theorem flat_spec {m d : W64} {k : ℤ} (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53)
    (d0 : 2^52 ≤ d.toNat) (hk : k < -61) :
    Nearest64 (angleOf true ((m.toNat:ℝ)*2^k) d.toNat) 0x400921fb54442d18#64 := by
  have M0 : (0:ℝ) < m.toNat := by exact_mod_cast (show 0 < m.toNat by omega)
  have M1 : (m.toNat:ℝ) ≤ 2^53 := by exact_mod_cast m1.le
  have D0 : (2:ℝ)^52 ≤ d.toNat := by exact_mod_cast d0
  have D : (0:ℝ) < d.toNat := lt_of_lt_of_le (by positivity) D0
  have K : (2:ℝ)^k ≤ 2^(-62:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have small : (m.toNat:ℝ)*2^k/d.toNat ≤ 1/2^61 := by
    rw [div_le_iff₀ D]
    calc (m.toNat:ℝ)*2^k ≤ 2^53*2^(-62:ℤ) := by gcongr
      _ = 1/2^61*2^52 := by norm_num
      _ ≤ _ := by gcongr
  have pos : 0 < (m.toNat:ℝ)*2^k/d.toNat := by positivity
  have a := (arctan_abs ((m.toNat:ℝ)*2^k/d.toNat)).trans_eq (abs_of_pos pos)
  refine pi_near ?_
  unfold angleOf
  rw [Bool.cond_true, show ∀ a b : ℝ, a - b - a = -b by intros; ring, abs_neg]
  exact (a.trans small).trans (by norm_num)

end AsIfReal.Math64.Atan2Ends
