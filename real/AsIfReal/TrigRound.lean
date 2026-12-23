import AsIfReal.TrigCis
import AsIf.MathCore.TrigRound

/-!
What `roundOk` proves: `|cos α|` or `|sin α|`, `α = A/2^330`, rounds to the word `y`.
-/

namespace AsIfReal.Trig
open AsIf AsIf.Trig AsIf.MathCore AsIfReal Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

theorem cut_le {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
  have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
  unfold cut; gcongr

/-- A value strictly between the midpoints around `y` rounds to `y`. -/
theorem nearest_between {v : ℝ} {y : BitVec 32} (top : y.toNat ≤ 0x7f800000) (pos : 0 < y.toNat)
    (lo : cut (y.toNat-1) < v) (hi : v < cut y.toNat) : Nearest v y := by
  refine ⟨top, fun i _ => ⟨fun lt => .inl ((cut_le (by omega)).trans_lt lo), fun n => ?_⟩⟩
  by_contra ge
  have := cut_le (show y.toNat ≤ i by omega)
  rcases n with n | n
  · linarith
  · linarith [n.1]

/-- 60 terms of the series, after `N` turns, are within `2^-140`. -/
theorem series60 {A N aT : ℕ} {neg : Bool} (cos : Bool) (hN : N < 2^130) (hT : aT ≤ 4*2^330)
    (ht : (if neg then -(aT:ℝ) else aT)/2^330 = A/2^330 - N*(2*(piT:ℝ))) :
    |trig cos ((A:ℝ)/2^330) - (taylor aT neg 60 cos 60 : ℝ)/tscale 60| ≤ 1/2^140 := by
  set t : ℝ := (if neg then -(aT:ℝ) else aT)/2^330
  have K0 : (0:ℝ) < tscale 60 := Nat.cast_pos.mpr (tscale_pos 60)
  have e : (taylor aT neg 60 cos 60 : ℝ) = tscale 60 * series cos 60 t := taylor_eq aT neg 60 cos 60 le_rfl
  have es : (taylor aT neg 60 cos 60 : ℝ)/tscale 60 = series cos 60 t := by
    rw [e]; field_simp
  rw [es]
  have ta : |t| ≤ 4 := by
    have h4 : (aT:ℝ) ≤ 4*2^330 := by exact_mod_cast hT
    have ab : |(if neg then -(aT:ℝ) else aT)| = aT := by cases neg <;> simp
    show |(if neg then -(aT:ℝ) else aT)/2^330| ≤ 4
    rw [abs_div, ab, abs_of_pos (by positivity : (0:ℝ) < 2^330), div_le_iff₀ (by positivity)]
    linarith
  have c2 : |trig cos t - series cos 60 t| ≤ 1/2^150 := by
    have b := trig_near cos (x := t) (n := 60) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
    refine b.trans ?_
    calc |t|^60/((Nat.factorial 60 : ℕ) : ℝ)*2 ≤ 4^60/((Nat.factorial 60 : ℕ) : ℝ)*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have c3 : |trig cos ((A:ℝ)/2^330) - trig cos t| ≤ 1/2^150 := by
    have pe := pi_near
    have m : trig cos ((A:ℝ)/2^330) = trig cos ((A:ℝ)/2^330 - N*(2*π)) := by
      unfold trig; cases cos <;> simp [Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]
    rw [m]
    have d : |((A:ℝ)/2^330 - N*(2*π)) - t| ≤ 1/2^150 := by
      rw [show t = A/2^330 - N*(2*(piT:ℝ)) from ht,
        show (A:ℝ)/2^330 - N*(2*π) - (A/2^330 - N*(2*(piT:ℝ))) = 2*N*((piT:ℝ) - π) by ring,
        abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
      have n2 : (N:ℝ) ≤ 2^130 := by exact_mod_cast hN.le
      calc 2*(N:ℝ)*|π - piT| ≤ 2*2^130*(1/2^320) := by gcongr
        _ ≤ _ := by norm_num
    unfold trig
    cases cos
    · exact (Real.abs_sin_sub_sin_le _ _).trans d
    · exact (Real.abs_cos_sub_cos_le _ _).trans d
  have := abs_sub_le (trig cos ((A:ℝ)/2^330)) (trig cos t) (series cos 60 t)
  have : (1:ℝ)/2^150 + 1/2^150 ≤ 1/2^140 := by norm_num
  linarith

/-- **A rounding certificate.** -/
theorem round_sound {A N : ℕ} {cos : Bool} {y : BitVec 32} (h : roundOk A N cos y.toNat = true) :
    Nearest |trig cos ((A:ℝ)/2^330)| y := by
  unfold roundOk at h
  dsimp only at h
  generalize hneg : Nat.blt A (2*N*pi330) = neg at h
  generalize haT : cond neg (2*N*pi330 - A) (A - 2*N*pi330) = aT at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hN, hT⟩, y0⟩, y1⟩, lo⟩, hi⟩ := h
  have ht := turn_eq (A := A) (N := N) (P := pi330) rfl hneg
  rw [haT] at ht
  have s := series60 cos hN hT ht
  have K0n := tscale_pos 60
  generalize tscale 60 = K at lo hi K0n s
  set S := (taylor aT neg 60 cos 60 : ℝ)
  have K0 : (0:ℝ) < K := Nat.cast_pos.mpr K0n
  have sa : ((taylor aT neg 60 cos 60).natAbs : ℝ) = |S| := cast_natAbs _
  have near : |(|trig cos ((A:ℝ)/2^330)| - |S|/K)| ≤ 1/2^140 := by
    rw [show |S|/K = |S/K| by rw [abs_div, abs_of_pos K0]]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans s
  have lo' : ((mid (y.toNat-1) * K + 2^10 * K : ℕ) : ℝ) < ((2^150 * (taylor aT neg 60 cos 60).natAbs : ℕ) : ℝ) := by
    exact_mod_cast lo
  have hi' : ((2^150 * (taylor aT neg 60 cos 60).natAbs + 2^10 * K : ℕ) : ℝ) < ((mid y.toNat * K : ℕ) : ℝ) := by
    exact_mod_cast hi
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sa] at lo' hi'
  have l2 : cut (y.toNat-1) + 1/2^140 < |S|/K := by
    unfold cut
    rw [lt_div_iff₀ K0]
    have : ((mid (y.toNat-1) : ℝ)/2^150 + 1/2^140) * K * 2^150 = (mid (y.toNat-1)) * K + 2^10 * K := by
      field_simp
    nlinarith
  have h2 : |S|/K + 1/2^140 < cut y.toNat := by
    unfold cut
    rw [div_add' _ _ _ K0.ne', div_lt_div_iff₀ K0 (by positivity)]
    have : (|S| + 1/2^140 * K) * 2^150 = 2^150 * |S| + 2^10 * K := by ring
    nlinarith
  rw [abs_le] at near
  exact nearest_between (by omega) y0 (by linarith) (by linarith)

/-- **A signed rounding certificate.** -/
theorem round_signed {A N : ℕ} {cos : Bool} {y : BitVec 32} (h : roundSigned A N cos y.toNat = true) :
    Rounds (trig cos ((A:ℝ)/2^330)) y := by
  unfold roundSigned at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨r, big⟩, sg⟩ := h
  have Nz := round_sound (y := y &&& 0x7fffffff#32) (by rw [mag_eq]; exact r)
  have r' := r
  unfold roundOk at r'
  dsimp only at r'
  generalize hneg : Nat.blt A (2*N*pi330) = neg at r' big sg
  generalize haT : cond neg (2*N*pi330 - A) (A - 2*N*pi330) = aT at r' big sg
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at r'
  obtain ⟨⟨⟨⟨⟨hN, hT⟩, -⟩, -⟩, -⟩, -⟩ := r'
  have ht := turn_eq (A := A) (N := N) (P := pi330) rfl hneg
  rw [haT] at ht
  have s := series60 cos hN hT ht
  rw [Nat.blt_eq] at big
  have K0n := tscale_pos 60
  generalize tscale 60 = K at big K0n s
  have K0 : (0:ℝ) < K := Nat.cast_pos.mpr K0n
  have sa : (((taylor aT neg 60 cos 60).natAbs : ℕ) : ℝ) = |((taylor aT neg 60 cos 60 : ℤ) : ℝ)| := cast_natAbs _
  have big' : ((2^11 * K : ℕ) : ℝ) < ((2^150 * (taylor aT neg 60 cos 60).natAbs : ℕ) : ℝ) := by exact_mod_cast big
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sa] at big'
  set S : ℝ := ((taylor aT neg 60 cos 60 : ℤ) : ℝ)
  have b2 : 1/2^139 < |S|/K := by
    rw [lt_div_iff₀ K0]; nlinarith
  rw [abs_le] at s
  have sg' : taylor aT neg 60 cos 60 < 0 ↔ 2147483648 ≤ y.toNat := by simpa using sg
  by_cases yn : 2^31 ≤ y.toNat
  · have Sn : taylor aT neg 60 cos 60 < 0 := sg'.mpr (by omega)
    have Sn' : S < 0 := by unfold S; exact_mod_cast Sn
    rw [abs_of_neg Sn', neg_div] at b2
    have tn : trig cos ((A:ℝ)/2^330) < 0 := by linarith [s.2]
    rw [abs_of_neg tn] at Nz
    exact .inr ⟨tn, yn, Nz⟩
  · have Sp : ¬ taylor aT neg 60 cos 60 < 0 := fun h => yn (by have := sg'.mp h; omega)
    have Sp' : 0 ≤ S := by unfold S; exact_mod_cast not_lt.mp Sp
    rw [abs_of_nonneg Sp'] at b2
    have tp : 0 < trig cos ((A:ℝ)/2^330) := by linarith [s.1]
    rw [abs_of_pos tp] at Nz
    have e : y &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq; rw [mag_eq]; omega
    rw [e] at Nz
    exact .inl ⟨tp, Nz⟩

end AsIfReal.Trig
