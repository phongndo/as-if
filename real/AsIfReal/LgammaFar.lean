import AsIfReal.LgammaModel
import AsIf.MathCore.LgammaFar

/-! The model for large arguments, the margins, and the reference polynomial next to 1. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Lgamma AsIf.Sweep AsIf.EFT.Lane AsIfReal.Stirling AsIfReal.Digamma
open Real (log)
open scoped Real

set_option maxRecDepth 10000

variable {P K : ℕ} {v : ℝ} {L : Model} {N A : ℕ} {H : ℤ}

/-- The sum of the Stirling series. -/
theorem ser_small {x : ℝ} (h : 2 ≤ x) : |lgam x - ((x - 1/2)*log x - x + log (2*π)/2)| ≤ 1/(11*x) := by
  have p : 0 < x := by linarith
  have s := stirling_near p
  have x1 : 1/x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
  have t := ser_tail (s := 0) (by decide) (x := 1/x) (y := lgam x - ((x - 1/2)*log x - x + log (2*π)/2)) (by positivity) x1 (by
    unfold approx at s
    convert s using 2; ring)
  simp only [Nat.sub_zero, serR, List.drop_succ_cons, List.drop_nil, AsIfReal.Trigamma.hr, mul_zero, zero_add, pow_one] at t
  rw [_root_.sub_zero] at t
  refine t.trans (le_of_eq ?_)
  field_simp

theorem farG_models (hL : Two P L) (hP : P ≤ 139) : Models P (farG P K L) lgam := by
  intro N H A f hN hA h
  unfold farG at h
  simp only [forceNat_eq, forceInt_eq, tiltF_eq, addF_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h4, h2⟩, h⟩ := h
  generalize Nat.log2 (A/N) = s at h
  obtain ⟨hH, l, h, hl⟩ := ln_sound hL (Nat.mul_pos hN (Nat.pow_pos (by decide))) hA h
  refine ⟨_, h, fun v hv => ?_⟩
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have A0 : (0:ℝ) < A := by exact_mod_cast hA
  have p0 : (0:ℝ) < 2^P := by positivity
  have hl' : Near P (l.axpy s L) v (log (((A:ℝ) + ((H:ℕ):ℤ)*v)/N)) := by
    have t := (hl v hv).axpy s (hL v hv)
    have x0 := spot_pos hN hA hH hv
    have two : (0:ℝ) < 2^s := by positivity
    convert t using 1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_div, Real.log_div x0.ne' two.ne', Real.log_pow]; simp only [Int.cast_natCast]; ring
  have a := line_near (a := (2*A : ℕ) - (N:ℤ)) (b := 2*(H:ℤ)) (d := 2*N) (by omega) hv hl'
  have c := base_near (N := N) (H := (H:ℤ)) (A := A) hP hN hv
  -- The rest is below `N/(5*A)`.
  have half : (A:ℝ)/2 ≤ (A:ℝ) + ((H:ℕ):ℤ)*v := by
    have h2 : 2*(H:ℝ) ≤ A := by exact_mod_cast h2
    have := (abs_le.mp hv).1
    have : -(H:ℝ) ≤ H*v := by nlinarith [show (0:ℝ) ≤ H by positivity]
    push_cast; linarith
  have h4 : 4*(N:ℝ) ≤ A := by exact_mod_cast h4
  have x2 : 2 ≤ ((A:ℝ) + ((H:ℕ):ℤ)*v)/N := by rw [le_div_iff₀ N0]; linarith
  have r : Near P ⟨[], 2^P*N/(5*A) + 1⟩ v (lgam (((A:ℝ) + ((H:ℕ):ℤ)*v)/N) - (((((A:ℝ) + ((H:ℕ):ℤ)*v)/N - 1/2)*log (((A:ℝ) + ((H:ℕ):ℤ)*v)/N) -
      ((A:ℝ) + ((H:ℕ):ℤ)*v)/N + log (2*π)/2))) := by
    refine const_near0 ?_
    have f := floor_le' (2^P*N) (5*A) (by omega)
    push_cast at f ⊢
    refine le_trans ?_ f
    calc _ ≤ 1/(11*(((A:ℝ) + (H:ℝ)*v)/N))*2^P := by gcongr; exact_mod_cast ser_small x2
      _ ≤ 1/(11*(((A:ℝ)/2)/N))*2^P := by
        have : (A:ℝ)/2 ≤ (A:ℝ) + (H:ℝ)*v := by exact_mod_cast half
        gcongr
      _ = 2^P*N/(5*A)*(10/11) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)
  have := (a.add c).add r
  convert this using 1
  push_cast
  field_simp
  ring

theorem weighs_pair {z : Plane} {c s k : ℕ} (h : z.margin = byPair c s k) : Weighs z fun C ψ => (c * |C| + s * |ψ| + k)/2^48 := by
  intro C ψ Q S V hq hs _
  rw [h]; unfold byPair; push_cast
  rw [div_mul_eq_mul_div]
  have a := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) c)
  have b := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) s)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem nearOne_near {x : ℝ} (h : |x| ≤ 1/128) : |lgam (1+x) - polyR 110 x nearOne 0| ≤ 1/2^80 := by
  have H := nearOne_ok
  rw [ratioF_eq] at H
  obtain ⟨m, H, hm⟩ := lgamF_sound (fun t ht => log_two t ht) (by decide) (by decide) (by decide) (by decide) H
  have hv : |128*x| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 128)]; linarith
  obtain ⟨p, H, hp⟩ := poly_sound (P := 135) (Q := 110) (d := 128) (a := 0) (b := 1) (q := fun _ => 0) (by decide)
    (fun v _ => const_near0 (by simp)) H
  rw [modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at H
  obtain ⟨h1, h2⟩ := H
  have d := (hm _ hv).axpy (-1) (hp _ hv)
  have u := d.upper hv
  have l := d.lower hv
  have h1 : (((m.axpy (-1) p).hi : ℕ) : ℝ) ≤ 2^55 := by exact_mod_cast h1
  have h2 : (-(2^55) : ℝ) ≤ ((m.axpy (-1) p).lo : ℤ) := by exact_mod_cast h2
  have e1 : (((128:ℕ):ℝ) + ((1:ℤ):ℝ)*(128*x))/((128:ℕ):ℝ) = 1+x := by push_cast; field_simp
  have e2 : (((0:ℤ):ℝ) + ((1:ℤ):ℝ)*(128*x))/((128:ℕ):ℝ) = x := by push_cast; field_simp; ring
  rw [e1, e2] at u l
  have T : (0:ℝ) < 2^135 := by positivity
  have q : (1:ℝ)/2^80 = 2^55/2^135 := by norm_num
  rw [q, abs_le, ← neg_div, div_le_iff₀ T, le_div_iff₀ T]
  push_cast at u l
  constructor <;> linarith

end AsIfReal.Lgamma
