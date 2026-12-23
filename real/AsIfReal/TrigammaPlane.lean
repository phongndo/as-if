import AsIfReal.LgammaLanes
import AsIfReal.TrigammaModel
import AsIf.MathCore.TrigammaPlane

/-! The models of `AsIf/MathCore/TrigammaPlane.lean` hold. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.Stirling AsIf.Trigamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling
open AsIfReal.Lgamma (Models)
open AsIf.Digamma (Plane)
open AsIfReal.Digamma (Weighs)

set_option maxRecDepth 10000

variable {P K n : ℕ} {z : Plane}

theorem abs_half (H : ℕ) : |(H:ℤ)| = H ∧ |(-(H:ℤ))| = H :=
  ⟨abs_of_nonneg (Int.natCast_nonneg _), by rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg _)⟩

theorem zero_near {v : ℝ} : Near P ⟨[], 0⟩ v 0 := by unfold Near; simp [ev]

theorem poles_models : Models P (poles P K) (fun r => 1/r^2 + 1/(1-r)^2) := by
  intro N H A f N0 A0 h
  unfold poles at h
  simp only [forceNat_eq, forceInt_eq, recipF_eq, addF_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  refine ⟨_, h, fun v hv => ?_⟩
  have N1 : (0:ℝ) < N := by exact_mod_cast N0
  have a := (recip_near (P := P) (K := K) (N := N) (H := (H:ℤ)) A0 (by rw [(abs_half H).1]; omega) hv).2
  have T0 : 0 < N-A := by omega
  have b := (recip_near (P := P) (K := K) (N := N) (H := -(H:ℤ)) T0 (by rw [(abs_half H).2]; omega) hv).2
  convert a.add b using 1
  rw [Nat.cast_sub h3.le]
  have e : 1 - (A + (H:ℤ)*v)/N = ((N:ℝ) - A + ((-(H:ℤ) : ℤ):ℝ)*v)/N := by push_cast; field_simp; ring
  dsimp only
  rw [e, ← one_div_pow, ← one_div_pow, one_div_div, one_div_div]

theorem bulk_models : Models P (bulk P K n) (fun r => trigamma (1+r) + trigamma (2-r)) := by
  intro N H A f N0 A0 h
  unfold bulk at h
  simp only [forceNat_eq, forceInt_eq, from1F_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  refine ⟨_, h, fun v hv => ?_⟩
  have N1 : (0:ℝ) < N := by exact_mod_cast N0
  have a := from1_near (K := K) hv N0 n (A := N+A) (H := (H:ℤ)) (by omega) (by rw [(abs_half H).1]; omega) (zero_near (P := P))
  have e : ((N+A : ℕ) + (H:ℤ)*v)/(N:ℝ) = 1 + (A + (H:ℤ)*v)/N := by push_cast; field_simp; ring
  have e2 : ((2*N-A : ℕ) + ((-(H:ℤ) : ℤ):ℝ)*v)/(N:ℝ) = 2 - (A + (H:ℤ)*v)/N := by
    rw [Nat.cast_sub h3.le]; push_cast; field_simp; ring
  rw [zero_add, e] at a
  have b := from1_near (K := K) hv N0 n (A := 2*N-A) (H := -(H:ℤ)) (by omega) (by rw [(abs_half H).2]; omega) a
  rwa [e2] at b

theorem slow_models : Models P (slow P K n) (fun a => -trigamma (1+a)) := by
  intro N H A f N0 A0 h
  unfold slow at h
  simp only [forceNat_eq, from1F_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h⟩ := h
  refine ⟨_, h, fun v hv => ?_⟩
  have N1 : (0:ℝ) < N := by exact_mod_cast N0
  have a := from1_near (K := K) hv N0 n (A := N+A) (H := (H:ℤ)) (by omega) (by rw [(abs_half H).1]; omega) (zero_near (P := P))
  have e : ((N+A : ℕ) + (H:ℤ)*v)/(N:ℝ) = 1 + (A + (H:ℤ)*v)/N := by push_cast; field_simp; ring
  rw [zero_add, e] at a
  have b := (zero_near (P := P) (v := v)).axpy (-1) a
  rwa [zero_add, Int.cast_neg, Int.cast_one, neg_one_mul] at b

theorem below_models : Models P (below P K n) (fun a => trigamma (-a)) := by
  intro N H A f N0 A0 h
  unfold below at h
  simp only [modelF_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  refine ⟨_, h, fun v hv => ?_⟩
  have := model_near (P := P) (K := K) (n := n) (neg := true) hv N0 A0 h1 fun _ => h2
  rwa [ite_eq_left rfl, neg_one_mul] at this

theorem above_models : Models P (above P K n) (fun a => trigamma a) := by
  intro N H A f N0 A0 h
  unfold above at h
  simp only [modelF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h⟩ := h
  refine ⟨_, h, fun v hv => ?_⟩
  have := model_near (P := P) (K := K) (n := n) (neg := false) hv N0 A0 h1 (by simp)
  rwa [ite_eq_right (by simp), one_mul] at this

/-- The error of the code below 0 for a result `v`. -/
noncomputable def lossOf (q v : ℝ) : ℝ := if v ≤ 62 then q else if v ≤ 1000 then max q 160 else 362

theorem weighs_loss {q : ℕ} (hq : q ≤ 160) (h : z.margin = byLoss q) : Weighs z fun C ψ => lossOf q |C+ψ| * |C+ψ| / 2^48 := by
  intro C ψ Q R V _ _ hv
  have p : (0:ℝ) < 2^(z.P+z.J) := by positivity
  have q1 : (q:ℝ) ≤ 160 := by exact_mod_cast hq
  have v0 := abs_nonneg (C+ψ)
  have key : lossOf q |C+ψ| * (|C+ψ| * 2^(z.P+z.J)) ≤ (byLoss q (z.P+z.J) Q R V : ℕ) := by
    have low : ∀ {c : ℝ} {k : ℕ}, 0 ≤ c → c ≤ k → c*(|C+ψ| * 2^(z.P+z.J)) ≤ ((k*V : ℕ):ℝ) := fun c0 hc => by
      push_cast; exact mul_le_mul hc hv (by positivity) (Nat.cast_nonneg _)
    unfold byLoss
    have l0 : 0 ≤ lossOf q |C+ψ| := by unfold lossOf; split_ifs <;> positivity
    cases c1 : Nat.ble V (62*2^(z.P+z.J)) with
    | true =>
      have c1 : (V:ℝ) ≤ 62*2^(z.P+z.J) := by exact_mod_cast Nat.ble_eq.mp c1
      have : |C+ψ| ≤ 62 := le_of_mul_le_mul_right (hv.trans c1) p
      refine low l0 ?_
      unfold lossOf; rw [ite_eq_left this]
    | false =>
      cases c2 : Nat.ble V (1000*2^(z.P+z.J)) with
      | true =>
        have c2 : (V:ℝ) ≤ 1000*2^(z.P+z.J) := by exact_mod_cast Nat.ble_eq.mp c2
        have : |C+ψ| ≤ 1000 := le_of_mul_le_mul_right (hv.trans c2) p
        refine low l0 ?_
        unfold lossOf; split_ifs
        · exact q1
        · exact max_le q1 le_rfl
      | false =>
        refine low l0 ?_
        unfold lossOf; split_ifs
        · push_cast; linarith
        · push_cast; exact max_le (by linarith) (by norm_num)
        · norm_num
  rw [h]
  rw [div_mul_eq_mul_div, mul_assoc]
  exact div_le_div_of_nonneg_right key (by positivity)

end AsIfReal.Trigamma
