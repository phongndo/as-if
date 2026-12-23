import AsIf.MathCore.TrigRun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
How close the lanes of a sweep are to `2^80 e^{ia}`: each turn adds at most 3 units of `2^-80`.
-/

namespace AsIfReal.Trig
open AsIf.Trig Complex

set_option maxRecDepth 10000

/-- A lane as a complex number. -/
noncomputable def cx (z : ℤ × ℤ) : ℂ := ⟨z.1, z.2⟩

/-- `2^80 e^{ia}`. -/
noncomputable def U (a : ℝ) : ℂ := (2:ℂ)^80 * exp (a * I)

/-- The lane `z` is within `e` of `2^80 e^{ia}`. -/
def Close (z : ℤ × ℤ) (a e : ℝ) : Prop := ‖cx z - U a‖ ≤ e

theorem norm_U (a : ℝ) : ‖U a‖ = 2^80 := by
  unfold U
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow]
  norm_num

theorem U_add (a b : ℝ) : U a * U b / 2^80 = U (a + b) := by
  unfold U
  push_cast
  rw [add_mul, Complex.exp_add]
  field_simp

theorem U_eq (a : ℝ) : U a = ((2^80 : ℝ) : ℂ) * exp (a * I) := by
  unfold U; push_cast; ring

theorem U_re (a : ℝ) : (U a).re = 2^80 * Real.cos a := by
  rw [U_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem U_im (a : ℝ) : (U a).im = 2^80 * Real.sin a := by
  rw [U_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem rnd_near (t : ℤ) : |(rnd t : ℝ) - t/2^80| ≤ 1/2 := by
  unfold rnd
  have h1 := Int.ediv_mul_le (t + 2^79) (show (2:ℤ)^80 ≠ 0 by norm_num)
  have h2 := Int.lt_ediv_add_one_mul_self (t + 2^79) (show (0:ℤ) < 2^80 by norm_num)
  generalize (t + 2^79) / 2^80 = q at h1 h2 ⊢
  have r1 : ((q * 2^80 : ℤ) : ℝ) ≤ ((t + 2^79 : ℤ) : ℝ) := by exact_mod_cast h1
  have r2 : ((t + 2^79 : ℤ) : ℝ) < (((q + 1) * 2^80 : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at r1 r2
  rw [abs_le]
  constructor
  · have : (t:ℝ)/2^80 < q + 1/2 := by
      rw [div_lt_iff₀ (by norm_num)]; linarith
    linarith
  · have : (q:ℝ) - 1/2 ≤ t/2^80 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    linarith

theorem cx_mul (z w : ℤ × ℤ) : cx z * cx w =
    ⟨((z.1*w.1 + z.2*(-w.2) : ℤ) : ℝ), ((z.1*w.2 + z.2*w.1 : ℤ) : ℝ)⟩ := by
  simp only [Complex.ext_iff, cx, Complex.mul_re, Complex.mul_im]
  push_cast
  constructor <;> ring

theorem rot_near (z w : ℤ × ℤ) : ‖cx (rot z w) - cx z * cx w / 2^80‖ ≤ 1 := by
  have e : cx (rot z w) - cx z * cx w / 2^80 =
      ⟨(rnd (z.1*w.1 + z.2*(-w.2)) : ℝ) - ((z.1*w.1 + z.2*(-w.2) : ℤ) : ℝ)/2^80,
       (rnd (z.1*w.2 + z.2*w.1) : ℝ) - ((z.1*w.2 + z.2*w.1 : ℤ) : ℝ)/2^80⟩ := by
    rw [cx_mul]
    apply Complex.ext <;> simp [cx, rot, Complex.div_re, Complex.div_im] <;> norm_num <;> ring
  rw [e]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have a := rnd_near (z.1*w.1 + z.2*(-w.2))
  have b := rnd_near (z.1*w.2 + z.2*w.1)
  simp only
  linarith

theorem close_rot {z w : ℤ × ℤ} {a b δ : ℝ} (hz : Close z a δ) (hw : Close w b (3/2))
    (hδ : δ ≤ 2^78) : Close (rot z w) (a + b) (δ + 3) := by
  unfold Close at *
  have d0 : 0 ≤ δ := (norm_nonneg _).trans hz
  have split : cx (rot z w) - U (a + b) = (cx (rot z w) - cx z * cx w / 2^80) +
      ((cx z - U a) * cx w + U a * (cx w - U b)) / 2^80 := by
    rw [← U_add]; ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have r := rot_near z w
  have nw : ‖cx w‖ ≤ 2^80 + 3/2 := by
    have := norm_sub_norm_le (cx w) (U b)
    rw [norm_U] at this
    linarith
  have n2 : ‖((cx z - U a) * cx w + U a * (cx w - U b)) / 2^80‖ ≤ (δ * (2^80 + 3/2) + 2^80 * (3/2)) / 2^80 := by
    rw [norm_div, show ‖(2:ℂ)^80‖ = 2^80 by rw [norm_pow]; norm_num]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_U]
    gcongr
  have : (δ * (2^80 + 3/2) + 2^80 * (3/2)) / 2^80 ≤ δ + 2 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  linarith

/-! Row 0 and the rows. -/

/-- The doubling constants: the head turns by `2^(length of the tail)` steps of `φ`. -/
def Steps (φ : ℝ) : List (ℤ × ℤ) → Prop
  | [] => True
  | w :: ws => Close w (2^ws.length * φ) (3/2) ∧ Steps φ ws

theorem lane_close {z : ℤ × ℤ} {a φ : ℝ} (hz : Close z a (3/2)) :
    ∀ (ws : List (ℤ × ℤ)), Steps φ ws → ws.length ≤ 2^20 →
    ∀ i < 2^ws.length, Close (lane z ws i) (a + i * φ) (3/2 + 3 * ws.length)
  | [], _, _, i, hi => by
    have : i = 0 := by simp at hi; omega
    subst this
    simpa [lane] using hz
  | w :: ws, hs, len, i, hi => by
    have ih := lane_close hz ws hs.2 (by simp at len; omega)
    simp only [List.length_cons] at hi ⊢
    unfold lane
    split
    · rename_i h
      exact (ih i h).trans (by push_cast; linarith)
    · rename_i h
      have hi' : i - 2^ws.length < 2^ws.length := by rw [pow_succ] at hi; omega
      have c := close_rot (ih _ hi') hs.1 (by
        have : (ws.length : ℝ) ≤ 2^20 := by exact_mod_cast (show ws.length ≤ 2^20 by simp at len; omega)
        linarith)
      have e : a + ((i - 2^ws.length : ℕ) : ℝ) * φ + 2^ws.length * φ = a + i * φ := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at c
      exact c.trans (by push_cast; linarith)

theorem turns_close {w : ℤ × ℤ} {θ : ℝ} (hw : Close w θ (3/2)) :
    ∀ (k : ℕ) {z : ℤ × ℤ} {a δ : ℝ}, Close z a δ → δ + 3 * k ≤ 2^78 →
    Close (turns w k z) (a + k * θ) (δ + 3 * k)
  | 0, z, a, δ, hz, _ => by simpa [turns] using hz
  | k+1, z, a, δ, hz, hk => by
    have ih := turns_close hw k hz (by push_cast at hk; linarith)
    have c := close_rot ih hw (by push_cast at hk; linarith)
    have e1 : a + ((k+1 : ℕ) : ℝ) * θ = a + k * θ + θ := by push_cast; ring
    have e2 : δ + 3 * ((k+1 : ℕ) : ℝ) = δ + 3 * k + 3 := by push_cast; ring
    simp only [turns]
    rw [e1, e2]
    exact c

/-! The parts of a lane, and the bounds of `Safe`. -/

theorem re_near {z : ℤ × ℤ} {a e : ℝ} (h : Close z a e) : |(z.1 : ℝ) - 2^80 * Real.cos a| ≤ e := by
  have := (Complex.abs_re_le_norm (cx z - U a)).trans h
  rwa [Complex.sub_re, U_re] at this

theorem im_near {z : ℤ × ℤ} {a e : ℝ} (h : Close z a e) : |(z.2 : ℝ) - 2^80 * Real.sin a| ≤ e := by
  have := (Complex.abs_im_le_norm (cx z - U a)).trans h
  rwa [Complex.sub_im, U_im] at this

theorem safe_of_close {z w : ℤ × ℤ} {a b e : ℝ} (hz : Close z a e) (hw : Close w b (3/2))
    (he : e ≤ 2^20) : Safe z w := by
  unfold Close at hz hw
  have nz : ‖cx z‖ ≤ 2^80 + 2^20 := by
    have := norm_sub_norm_le (cx z) (U a); rw [norm_U] at this; linarith
  have nw : ‖cx w‖ ≤ 2^80 + 3/2 := by
    have := norm_sub_norm_le (cx w) (U b); rw [norm_U] at this; linarith
  have p : ‖cx z * cx w‖ ≤ (2^80 + 2^20) * (2^80 + 3/2) := by
    rw [norm_mul]; gcongr
  have pre := (Complex.abs_re_le_norm (cx z * cx w)).trans p
  have pim := (Complex.abs_im_le_norm (cx z * cx w)).trans p
  rw [cx_mul] at pre pim
  simp only at pre pim
  have r1 := (Complex.abs_re_le_norm (cx z)).trans nz
  have r2 := (Complex.abs_im_le_norm (cx z)).trans nz
  simp only [cx] at r1 r2
  rw [abs_le] at pre pim r1 r2
  have bound : ((2:ℝ)^80 + 2^20) * (2^80 + 3/2) < 2^161 - 2^79 := by norm_num
  unfold Safe InRange O
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (have : ((z.1 : ℤ) : ℝ) + 2^81 > 0 := by linarith
       exact_mod_cast this)
    | (have : ((z.1 : ℤ) : ℝ) + 2^81 < 2^82 := by linarith
       exact_mod_cast this)
    | (have : ((z.2 : ℤ) : ℝ) + 2^81 > 0 := by linarith
       exact_mod_cast this)
    | (have : ((z.2 : ℤ) : ℝ) + 2^81 < 2^82 := by linarith
       exact_mod_cast this)
    | (have : (-2^161 : ℝ) ≤ ((z.1*w.1 + z.2*(-w.2) : ℤ) : ℝ) := by linarith
       exact_mod_cast this)
    | (have : ((z.1*w.1 + z.2*(-w.2) : ℤ) : ℝ) < 2^161 - 2^79 := by linarith
       exact_mod_cast this)
    | (have : (-2^161 : ℝ) ≤ ((z.1*w.2 + z.2*w.1 : ℤ) : ℝ) := by linarith
       exact_mod_cast this)
    | (have : ((z.1*w.2 + z.2*w.1 : ℤ) : ℝ) < 2^161 - 2^79 := by linarith
       exact_mod_cast this)

end AsIfReal.Trig
