import AsIf.Math64.AtanSide
import AsIfReal.Math64.TanSide

/-!
**The exact slow path of `atanpi`** in `kernels/math64/atan_side.h`: `asif_m64_atanpi_above` ends
with the side of `π y` on which the angle of a point lies, unless the angle is an eighth of a turn.
No bound on the number of steps is proved.
-/

namespace AsIfReal.Math64.AtanSide
open AsIf.Math64 AsIf.Math64.TrigSide AsIf.Math64.AtanSide TrigSeries TrigSide Real

set_option maxRecDepth 10000

/-- The comparison `b cos θ - a sin θ` for the angle `θ = π ym/2^yk`. -/
theorem atanpi_tells {n : ℕ} (hn : 2 ≤ n) (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W)
    (hb : b.toNat < 2^53) (ha : a.toNat < 2^53) (hy : ym.toNat ≤ 2^yk.toNat)
    (y62 : ym.toNat < 2^62) :
    Tells (asif_m64_atanpi_side b kb a ka ym yk n) (one n *
      ((b.toNat:ℝ)/2^kb.toNat * cos (π * (ym.toNat/2^yk.toNat)) -
        (a.toNat:ℝ)/2^ka.toNat * sin (π * (ym.toNat/2^yk.toNat)))) := by
  obtain ⟨small, near⟩ := pi_part_near hn hy
  rw [atanpi_side_spec b kb a ka ym yk (by omega) hb ha y62 small]
  obtain ⟨C, S⟩ := TanSide.rests_near (by omega) small near
  generalize piNat n * ym.toNat / 2^yk.toNat = t at *
  generalize π * ((ym.toNat:ℝ)/2^yk.toNat) = θ at *
  have Cb := TanSide.times_near (s := kb.toNat) (hb.trans (by norm_num)) C
  have Sa := TanSide.times_near (s := ka.toNat) (ha.trans (by norm_num)) S
  have Ta := TanSide.times_near (s := ka.toNat) (ha.trans (by norm_num))
    (near.trans (by norm_num : (10:ℝ) ≤ 84))
  have Bb := scaled_near n b.toNat kb.toNat
  rw [abs_le] at Cb Sa Ta Bb
  generalize (b.toNat:ℝ)/2^kb.toNat = B at *
  generalize (a.toNat:ℝ)/2^ka.toNat = A at *
  rw [atan2Nat, Bool.cond_false]
  refine sideNat_tells ?_
  rw [Nat.cast_add, Nat.cast_add, abs_le]
  constructor <;> linarith [Cb.1, Cb.2, Sa.1, Sa.2, Ta.1, Ta.2, Bb.1, Bb.2]

/-- **An angle of a rational slope is a dyadic part of a turn only for the slope 1.** -/
theorem arctan_ne_pi_mul {q : ℚ} (q0 : 0 < q) (q1 : q ≠ 1) (m e : ℤ) :
    arctan q ≠ π * (m * 2^e) := by
  intro h
  have p := pi_pos
  have t : tan (π * (m * 2^e)) = q := by rw [← h, tan_arctan]
  have q0 : (0:ℝ) < q := by exact_mod_cast q0
  have a0 := arctan_pos.mpr q0
  have a1 := arctan_lt_pi_div_two (q:ℝ)
  rw [h] at a0 a1
  by_cases c : ∀ k : ℤ, (4:ℝ) * (m * 2^e) ≠ k
  · exact irrational_tan_pi_mul c ⟨q, t.symm⟩
  · push Not at c
    obtain ⟨k, hk⟩ := c
    have k0 : (0:ℝ) < k := by rw [← hk]; have := pos_of_mul_pos_right a0 p.le; positivity
    have k1 : (k:ℝ) < 2 := by rw [← hk]; nlinarith
    have k0 : 0 < k := by exact_mod_cast k0
    have k1 : k < 2 := by exact_mod_cast k1
    obtain rfl : k = 1 := by omega
    rw [show π * ((m:ℝ) * 2^e) = π/4 by push_cast at hk; linear_combination (π/4) * hk,
      tan_pi_div_four] at t
    exact q1 (by exact_mod_cast t.symm)

/-- **`asif_m64_atanpi_above` ends** for all positive `b` and `a` that are not equal, with the side
of `y = ym/2^yk < 1`. -/
theorem _root_.AsIfReal.Math64.atanpi_above_ends (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64)
    (yk : W) (b0 : 0 < b.toNat) (a0 : 0 < a.toNat) (hb : b.toNat < 2^53) (ha : a.toNat < 2^53)
    (hy : ym.toNat < 2^yk.toNat) (y62 : ym.toNat < 2^62)
    (ne : (b.toNat:ℝ)/2^kb.toNat ≠ (a.toNat:ℝ)/2^ka.toNat) :
    ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_atanpi_above fuel b kb a ka ym yk =
      some (if π * ((ym.toNat:ℝ)/2^yk.toNat) <
          arctan (((b.toNat:ℝ)/2^kb.toNat) / ((a.toNat:ℝ)/2^ka.toNat))
        then 1#32 else 0#32) := by
  simp only [atanpi_above_eq]
  have b1 : (0:ℝ) < b.toNat := Nat.cast_pos.mpr b0
  have a1 : (0:ℝ) < a.toNat := Nat.cast_pos.mpr a0
  have p := pi_pos
  have r1 : (ym.toNat:ℝ)/2^yk.toNat < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hy
  have sign := turn_sign (by positivity : 0 < (b.toNat:ℝ)/2^kb.toNat)
    (by positivity : 0 < (a.toNat:ℝ)/2^ka.toNat) false
    (by positivity : 0 ≤ π * ((ym.toNat:ℝ)/2^yk.toNat)) (by nlinarith)
  rw [Bool.cond_false, angleOf, Bool.cond_false] at sign
  have := (doubling_tells (start := yk.toNat/64 + 5) (by omega) fun n hn =>
    atanpi_tells hn b kb a ka ym yk hb ha hy.le y62).2 (mt sign.2.mp ?_)
  · simpa only [sign.1] using this
  · have h := arctan_ne_pi_mul (q := ((b.toNat:ℚ)/2^kb.toNat) / ((a.toNat:ℚ)/2^ka.toNat))
      (by have : 0 < (b.toNat:ℚ) := Nat.cast_pos.mpr b0
          have : 0 < (a.toNat:ℚ) := Nat.cast_pos.mpr a0
          positivity)
      (fun c => ne (by
        have c := congrArg (Rat.cast (K := ℝ)) c
        push_cast at c
        exact (div_eq_one_iff_eq (by positivity)).mp c))
      (ym.toNat:ℤ) (-(yk.toNat:ℤ))
    push_cast at h
    rw [dyadic_nat ym.toNat]
    push_cast
    exact h

end AsIfReal.Math64.AtanSide
