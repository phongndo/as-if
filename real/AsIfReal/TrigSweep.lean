import AsIfReal.TrigLane
import AsIfReal.TrigFar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
What a piece of a sweep proves: lane `i` of row `k` holds the angle `a + i*φ + k*θ`. Its sine and its
cosine are each listed (as unstable or as an exception) or farther than the error bound from every
midpoint.
-/

namespace AsIfReal.Trig
open AsIf AsIf.Trig AsIf.MathCore

set_option maxRecDepth 10000

/-- `|y|` is farther than `D j` from every midpoint, for a `j` with `|y| ≤ 2^-j`. Units of `2^-80`. -/
def Far (D : ℕ → ℕ) (y : ℝ) : Prop :=
  ∃ j, 2^80 * |y| ≤ (2:ℝ)^(80 - j) ∧ ∀ i, (D j : ℝ) < |mu i - 2^80 * abs y|

theorem inRange_of_close {z : ℤ × ℤ} {a e : ℝ} (h : Close z a e) (he : e ≤ 2^20) : InRange z := by
  have r1 := re_near h
  have r2 := im_near h
  have c1 := Real.abs_cos_le_one a
  have s1 := Real.abs_sin_le_one a
  rw [abs_le] at r1 r2 c1 s1
  unfold InRange O
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (0:ℝ) < (z.1 : ℝ) + 2^81 := by linarith
    exact_mod_cast this
  · have : (z.1 : ℝ) + 2^81 < 2^82 := by linarith
    exact_mod_cast this
  · have : (0:ℝ) < (z.2 : ℝ) + 2^81 := by linarith
    exact_mod_cast this
  · have : (z.2 : ℝ) + 2^81 < 2^82 := by linarith
    exact_mod_cast this

theorem buildSafe_of {z : ℤ × ℤ} {a φ : ℝ} (hz : Close z a (3/2)) :
    ∀ (ws : List (ℤ × ℤ)), Steps φ ws → 3/2 + 3 * (ws.length : ℝ) ≤ 2^20 → BuildSafe z ws
  | [], _, _ => inRange_of_close hz (by norm_num)
  | w :: ws, hs, len => by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at len
    have len' : 3/2 + 3 * (ws.length : ℝ) ≤ 2^20 := by linarith
    refine ⟨buildSafe_of hz ws hs.2 len', fun i hi => ?_⟩
    have l20 : ws.length ≤ 2^20 := by
      have : (ws.length : ℝ) ≤ 2^20 := by linarith
      exact_mod_cast this
    exact safe_of_close (lane_close hz ws hs.2 l20 i hi) hs.1 len'

theorem near0_of {v0 : ℤ} {y0 y E δ : ℝ} (h0 : |(v0 : ℝ) - 2^80 * y0| ≤ E) (d : |y0 - y| ≤ δ) :
    |(v0.natAbs : ℝ) - 2^80 * abs y| ≤ E + 2^80 * δ := by
  have e : (v0.natAbs : ℝ) = |(v0 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  have t1 := abs_abs_sub_abs_le_abs_sub (v0 : ℝ) (2^80 * y)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2^80)] at t1
  have t2 : |(v0 : ℝ) - 2^80 * y| ≤ |(v0 : ℝ) - 2^80 * y0| + 2^80 * |y0 - y| := by
    have := abs_sub_le (v0 : ℝ) (2^80 * y0) (2^80 * y)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2^80)] at this
    exact this
  have : (2:ℝ)^80 * |y0 - y| ≤ 2^80 * δ := by gcongr
  linarith

/-- A classed value is at least `2^-37`. -/
theorem class_big {Δ e : ℕ} {D : ℕ → ℕ} {lo hi : ℕ} {p : Param} (g : goodClass Δ e D lo hi p = true)
    {y : ℝ} {v0 : ℤ} (l0 : lo ≤ v0.natAbs) (near0 : |(v0.natAbs : ℝ) - 2^80 * abs y| ≤ (Δ : ℝ)) :
    1/2^37 ≤ |y| := by
  have lo' : (lo : ℝ) - Δ ≤ 2^80 * |y| := by
    have : (lo : ℝ) ≤ v0.natAbs := by exact_mod_cast l0
    rw [abs_le] at near0; linarith
  simp only [goodClass, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at g
  have key : 2^43 + Δ ≤ lo := by
    rcases g with ⟨⟨⟨⟨⟨⟨q2, -⟩, -⟩, -⟩, -⟩, hlo⟩, -⟩ | ⟨⟨⟨⟨⟨⟨q2, -⟩, -⟩, -⟩, -⟩, hlo⟩, -⟩
    · exact le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (by omega)) _) hlo
    · exact le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (by omega)) _) hlo
  have k' : ((2^43 + Δ : ℕ) : ℝ) ≤ lo := by exact_mod_cast key
  push_cast at k'
  have b : (2:ℝ)^43 * 1 ≤ 2^43 * (2^37 * |y|) := by
    rw [show (2:ℝ)^43 * (2^37 * |y|) = 2^80 * |y| by ring]; linarith
  have := le_of_mul_le_mul_left b (by norm_num)
  rw [div_le_iff₀ (by norm_num)]; linarith

/-- What the sweep knows of one value: listed as unstable, or at least `2^-37` and either an
exception or far from every midpoint. -/
def Info (D : ℕ → ℕ) (unstable exc : Prop) (y : ℝ) : Prop :=
  unstable ∨ (1/2^37 ≤ |y| ∧ (exc ∨ Far D y))

theorem side_far {Δ E : ℕ} {D : ℕ → ℕ} {sd : Side} {i k : ℕ} {v0 v : ℤ} {y0 y : ℝ}
    (s : SideOk (goodClass Δ E D) sd v0 v i k) (y1 : |y| ≤ 1)
    (h0 : |(v0 : ℝ) - 2^80 * y0| ≤ (E : ℝ)) (h : |(v : ℝ) - 2^80 * y| ≤ (E : ℝ)) {δ : ℝ}
    (d : |y0 - y| ≤ δ)
    (drift : (E : ℝ) + 2^80 * δ ≤ Δ) (hv : 0 < v + O) :
    Info D (i ∈ sd.unstable) (i ∈ sd.excAt k) y := by
  rcases s with u | ⟨lo, hi, l0, h0', g, ex | pass⟩
  · exact .inl u
  · exact .inr ⟨class_big g l0 ((near0_of h0 d).trans drift), .inl ex⟩
  · exact .inr ⟨class_big g l0 ((near0_of h0 d).trans drift),
      .inr (far_of_pass g y1 l0 h0' ((near0_of h0 d).trans drift) h hv pass)⟩

/-- **One piece of a sweep.** Lane `i` of row `k` holds `2^80 e^{i(a + iφ + kθ)}` within `E`; each of
its cosine and sine is unstable, an exception, or far from every midpoint. -/
theorem piece_far {Δ E : ℕ} {D : ℕ → ℕ} {p : Piece} (ok : pieceOk (goodClass Δ E D) p = true)
    {a φ θ : ℝ} (hz : Close p.z a (3/2)) (hs : Steps φ p.ws) (hw : Close p.w θ (3/2))
    (size : 3/2 + 3 * ((p.ws.length : ℝ) + p.n) ≤ E) (small : E ≤ 2^20)
    (drift : (E : ℝ) + 2^80 * (p.n * |θ|) ≤ Δ) {i k : ℕ} (hi : i < 2^p.ws.length) (hk : k < p.n) :
    Info D (i ∈ p.cos.unstable) (i ∈ p.cos.excAt k) (Real.cos (a + i*φ + k*θ)) ∧
    Info D (i ∈ p.sin.unstable) (i ∈ p.sin.excAt k) (Real.sin (a + i*φ + k*θ)) := by
  have Er : (E : ℝ) ≤ 2^20 := by exact_mod_cast small
  have n0 : (0:ℝ) ≤ p.n := by positivity
  have lenR : 3/2 + 3 * (p.ws.length : ℝ) ≤ 2^20 := by linarith
  have len : p.ws.length ≤ 2^20 := by
    have : (p.ws.length : ℝ) ≤ 2^20 := by linarith
    exact_mod_cast this
  have lanes (i : ℕ) (hi : i < 2^p.ws.length) := lane_close hz p.ws hs len i hi
  have rows (k : ℕ) (hk : k < p.n) (i : ℕ) (hi : i < 2^p.ws.length) :
      Close (turns p.w k (lane p.z p.ws i)) (a + i*φ + k*θ) E := by
    have kn : (k : ℝ) ≤ p.n := by exact_mod_cast hk.le
    have c := turns_close hw k (lanes i hi) (by linarith)
    exact c.trans (by linarith)
  have safe : ∀ k < p.n, ∀ i < 2^p.ws.length, Safe (turns p.w k (lane p.z p.ws i)) p.w :=
    fun k hk i hi => safe_of_close (rows k hk i hi) hw Er
  have ps := piece_sound ok (buildSafe_of hz p.ws hs lenR) safe k hk i hi
  have c0 := rows 0 (by omega) i hi
  have ck := rows k hk i hi
  simp only [turns, Nat.cast_zero, zero_mul, add_zero] at c0
  have kn : (k : ℝ) ≤ p.n := by exact_mod_cast hk.le
  have dθ : |a + i*φ - (a + i*φ + k*θ)| ≤ p.n * |θ| := by
    rw [show a + i*φ - (a + i*φ + k*θ) = -(k*θ) by ring, abs_neg, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right kn (abs_nonneg θ)
  have rk := (safe k hk i hi).1
  unfold InRange at rk
  exact ⟨side_far ps.1 (Real.abs_cos_le_one _) (re_near c0) (re_near ck)
      ((Real.abs_cos_sub_cos_le _ _).trans dθ) drift rk.1,
    side_far ps.2 (Real.abs_sin_le_one _) (im_near c0) (im_near ck)
      ((Real.abs_sin_sub_sin_le _ _).trans dθ) drift rk.2.2.1⟩

end AsIfReal.Trig
