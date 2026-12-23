import AsIfReal.TrigSweep
import AsIfReal.TrigCis
import AsIf.MathCore.TrigBin

/-!
A checked piece at its place: lane `i` of row `k` is the input `x = (m0 + i*step + k*d)*2^(e-330)`, and
each of `cos x` and `sin x` is listed or far from every midpoint.
-/

namespace AsIfReal.Trig
open AsIf AsIf.Trig AsIfReal Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

theorem close_turn {z : ℤ × ℤ} {a e : ℝ} (h : Close z a e) (N : ℕ) : Close z (a - N * (2*π)) e := by
  have u : U (a - N * (2*π)) = U a := by
    unfold U
    rw [show (((a - N * (2*π) : ℝ) : ℂ) * Complex.I) = (a : ℂ) * Complex.I - N * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]
  unfold Close at *; rw [u]; exact h

theorem steps_of {e step : ℕ} : ∀ (ws : List (ℤ × ℤ)) (ns : List ℕ), stepsOk e step ws ns = true →
    Steps ((step * 2^e : ℕ) / 2^330 : ℝ) ws
  | [], [], _ => trivial
  | w :: ws, n :: ns, h => by
    simp only [stepsOk, Bool.and_eq_true] at h
    refine ⟨?_, steps_of ws ns h.2⟩
    have c := cis_close h.1
    have e : (((step * 2^ws.length * 2^e : ℕ) : ℝ) / 2^330) = 2^ws.length * ((step * 2^e : ℕ) / 2^330 : ℝ) := by
      push_cast; ring
    rw [e] at c
    exact c
  | [], _ :: _, h => by simp [stepsOk] at h
  | _ :: _, [], h => by simp [stepsOk] at h

/-- The angle left after `N` turns is within `turnSize` of zero, plus the error of `π`. -/
theorem turn_small {A N : ℕ} {ci si : ℤ} (h : cisOk A N ci si = true) :
    2^80 * |(A : ℝ)/2^330 - N * (2*π)| ≤ ((turnSize A N / 2^250 : ℕ) : ℝ) + 2 := by
  unfold cisOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  have hN := h.1.1.1
  have t := turn_eq (A := A) (N := N) (P := pi330) rfl rfl
  set aT := cond (Nat.blt A (2*N*pi330)) (2*N*pi330 - A) (A - 2*N*pi330) with haT
  have ab : |(if Nat.blt A (2*N*pi330) then -(aT:ℝ) else aT)| = aT := by
    cases Nat.blt A (2*N*pi330) <;> simp
  have e : (A : ℝ)/2^330 - N * (2*π) = (if Nat.blt A (2*N*pi330) then -(aT:ℝ) else aT)/2^330 + 2*N*((piT:ℝ) - π) := by
    rw [t]; ring
  have p := pi_near
  have n2 : (N:ℝ) ≤ 2^200 := by exact_mod_cast hN.le
  have b1 : |(A : ℝ)/2^330 - N * (2*π)| ≤ (aT:ℝ)/2^330 + 2*2^200*(1/2^320) := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, ab, abs_of_pos (by positivity : (0:ℝ) < 2^330), abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*N),
      abs_sub_comm]
    gcongr
  have q := Nat.div_add_mod aT (2^250)
  have r := Nat.mod_lt aT (show 0 < 2^250 by positivity)
  have hT : turnSize A N = aT := rfl
  rw [hT]
  have qr : (aT : ℝ) = 2^250 * (aT / 2^250 : ℕ) + (aT % 2^250 : ℕ) := by exact_mod_cast q.symm
  have rr : ((aT % 2^250 : ℕ) : ℝ) < 2^250 := by exact_mod_cast r
  have : (2:ℝ)^80 * ((aT:ℝ)/2^330 + 2*2^200*(1/2^320)) ≤ ((aT / 2^250 : ℕ) : ℝ) + 2 := by
    rw [qr]
    have e2 : (2:ℝ)^80 * ((2^250 * ((aT / 2^250 : ℕ) : ℝ) + ((aT % 2^250 : ℕ) : ℝ))/2^330 + 2*2^200*(1/2^320)) =
        ((aT / 2^250 : ℕ) : ℝ) + ((aT % 2^250 : ℕ) : ℝ)/2^250 + 1/2^39 := by
      field_simp
    rw [e2]
    have : ((aT % 2^250 : ℕ) : ℝ)/2^250 < 1 := by rw [div_lt_one (by positivity)]; exact rr
    have : (1:ℝ)/2^39 ≤ 1 := by norm_num
    linarith
  calc _ ≤ (2:ℝ)^80 * ((aT:ℝ)/2^330 + 2*2^200*(1/2^320)) := by gcongr
    _ ≤ _ := this

/-- **A checked piece.** Lane `i` of row `k` is the input `x`; its cosine and its sine are each
unstable, an exception, or at least `2^-37` and far from every midpoint. -/
theorem layout_info {L : Layout} {p : Piece} {Δ E : ℕ} {D : ℕ → ℕ} (hl : layoutOk L p Δ E = true)
    (ok : pieceOk (goodClass Δ E D) p = true) {i k : ℕ} (hi : i < 2^p.ws.length) (hk : k < p.n)
    {x : ℝ} (hx : x = ((L.m0 + i*L.step + k*L.d : ℕ) : ℝ) * 2^L.e / 2^330) :
    Info D (i ∈ p.cos.unstable) (i ∈ p.cos.excAt k) (Real.cos x) ∧
    Info D (i ∈ p.sin.unstable) (i ∈ p.sin.excAt k) (Real.sin x) := by
  unfold layoutOk at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  obtain ⟨⟨⟨⟨⟨hz, hs⟩, hw⟩, hd⟩, hsz⟩, hE⟩ := hl
  have cz := cis_close hz
  have cw := close_turn (cis_close hw) L.nw
  have st := steps_of p.ws L.nws hs
  have size : 3/2 + 3 * ((p.ws.length : ℝ) + p.n) ≤ E := by
    have : ((3 + 6 * (p.ws.length + p.n) : ℕ) : ℝ) ≤ ((2 * E : ℕ) : ℝ) := by exact_mod_cast hsz
    push_cast at this; linarith
  have drift : (E : ℝ) + 2^80 * (p.n * |((L.d * 2^L.e : ℕ) : ℝ)/2^330 - L.nw * (2*π)|) ≤ Δ := by
    have t := turn_small hw
    have d' : ((E + p.n * (turnSize (L.d * 2^L.e) L.nw / 2^250 + 2) : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at d'
    have n0 : (0:ℝ) ≤ p.n := by positivity
    have : (2:ℝ)^80 * (p.n * |((L.d * 2^L.e : ℕ) : ℝ)/2^330 - L.nw * (2*π)|) =
        p.n * (2^80 * |((L.d * 2^L.e : ℕ) : ℝ)/2^330 - L.nw * (2*π)|) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left t n0
    linarith
  have f := piece_far ok cz st cw size hE drift hi hk
  have ex : ((L.m0 * 2^L.e : ℕ) : ℝ)/2^330 + i * (((L.step * 2^L.e : ℕ) : ℝ)/2^330) +
      k*(((L.d * 2^L.e : ℕ) : ℝ)/2^330 - L.nw * (2*π)) =
      x - ((k * L.nw : ℕ) : ℝ) * (2*π) := by
    rw [hx]; push_cast; ring
  rw [ex, Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi] at f
  exact f

end AsIfReal.Trig
