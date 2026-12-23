import AsIfReal.TgammaBump

/-! Overflow at both ends. -/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Overflow -/

theorem top_cut : cut 0x7f7fffff = (2^25-1)*2^103 := by
  unfold cut; rw [show mid 0x7f7fffff = (2^25-1)*2^253 by decide +kernel]; push_cast; norm_num

theorem nearest_inf {v : ℝ} (h : (2^25-1)*2^103 < v) {y : W} (e : y.toNat = 0x7f800000) : Nearest v y := by
  refine ⟨e.le, fun i hi => ⟨fun _ => .inl ?_, fun _ => by omega⟩⟩
  have : cut i ≤ cut 0x7f7fffff := cut_mono (by omega)
  rw [top_cut] at this
  exact lt_of_le_of_lt this h

theorem top_spot : Spot.fits ⟨1, false, 33, 18, 10512⟩ = true ∧ (2^25-1)*2^103*2^59*Spot.bottom ⟨1, false, 33, 18, 10512⟩ < (2^59-1)*Spot.top ⟨1, false, 33, 18, 10512⟩ := by
  decide +kernel

theorem gamma_top {x : ℝ} (h : 35 + 10512/2^18 ≤ x) : (2^25-1)*2^103 < Gamma x := by
  obtain ⟨fits, big⟩ := top_spot
  obtain ⟨b0, m, pos⟩ := spot_value fits
  have e : (((Spot.num ⟨1, false, 33, 18, 10512⟩ : ℤ) : ℝ)/2^(Spot.g ⟨1, false, 33, 18, 10512⟩)) = 35 + 10512/2^18 := by
    rw [show Spot.num ⟨1, false, 33, 18, 10512⟩ = 35*2^18+10512 by decide +kernel]; push_cast; norm_num
  rw [e] at m pos
  have g0 : 0 < Gamma (35 + 10512/2^18) := Gamma_pos_of_pos (by norm_num)
  rw [abs_of_pos g0] at m
  obtain ⟨V0, m⟩ := m
  have m := (abs_le.mp m).1
  obtain ⟨T, hT⟩ : ∃ T, T = Spot.top ⟨1, false, 33, 18, 10512⟩ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Spot.bottom ⟨1, false, 33, 18, 10512⟩ := ⟨_, rfl⟩
  rw [← hT, ← hB] at big V0 m
  rw [← hB] at b0
  have B0 : (0:ℝ) < B := by exact_mod_cast b0
  have big : ((2:ℝ)^25-1)*2^103*2^59*B < (2^59-1)*T := by
    have : (((2^25-1)*2^103*2^59*B : ℕ) : ℝ) < (((2^59-1)*T : ℕ) : ℝ) := by exact_mod_cast big
    push_cast at this; norm_num at this ⊢; linarith
  have v : (2^25-1)*2^103 < (T:ℝ)/B - T/B/2^59 := by
    rw [show (T:ℝ)/B - T/B/2^59 = (2^59-1)*T/(2^59*B) by field_simp, lt_div_iff₀ (by positivity)]
    linarith
  have mono : Gamma (35 + 10512/2^18) ≤ Gamma x := Gamma_strictMonoOn_Ici.monotoneOn (by simp only [Set.mem_Ici]; norm_num) (by
    simp only [Set.mem_Ici]; refine le_trans ?_ h; norm_num) h
  linarith

/-! ### The list and the ends -/

theorem hard_sizes : (hardInputs.all fun h => Nat.blt 0x200000 (h.toNat % 2^31) && Nat.blt (h.toNat % 2^31) 0x420c2910 && !Nat.beq ((val h).natAbs % 2^149) 0) = true := by
  decide +kernel

theorem hard_inside (h : W) (m : h ∈ hardInputs) : 0x200000 < h.toNat % 2^31 ∧ h.toNat % 2^31 < 0x420c2910 ∧ ¬ (2:ℤ)^149 ∣ val h := by
  have t := List.all_eq_true.mp hard_sizes h m
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at t
  refine ⟨t.1.1, t.1.2, fun d => Nat.ne_of_beq_eq_false t.2 (Nat.mod_eq_zero_of_dvd ?_)⟩
  have e : ((2:ℤ)^149).natAbs = 2^149 := Int.natAbs_pow 2 149
  rw [← e]; exact Int.natAbs_dvd_natAbs.mpr d

theorem high_code {x : W} (lo : 0x420c2910 ≤ x.toNat) (hi : x.toNat ≤ 0x7f800000) : as_if_tgammaf_cr x = 0x7f800000#32 := by
  have h : x ∉ hardInputs := fun m => by have := (hard_inside x m).2.1; omega
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat := by rw [mag_eq]; exact Nat.mod_eq_of_lt (by omega)
  have t3 := plus_sign (x := x) (by omega)
  have t4 : BitVec.ule 0x420c2910#32 x = true := ule_yes (m := 0x420c2910) rfl rfl lo
  have pick {A B C D E : W} {a b c d e f g : Bool} (hc : c = false) (hd : d = true) (hb : b = false) (hf : f = false) :
      cond a (cond (f || c) A B) (cond b C (cond (!c) (cond (d || e) B D) E)) = B := by
    rw [hc, hd, hb, hf]; cases a <;> rfl
  exact (code h).trans (pick t3 t4 (mag_zero (by omega)) (ult_no (m := 0x7f800000) rfl m hi) (g := true))

theorem low_code {x : W} (h : x.toNat % 2^31 ≤ 0x200000) (z : x.toNat % 2^31 ≠ 0) :
    (as_if_tgammaf_cr x).toNat = 0x7f800000 + cond (decide (2^31 ≤ x.toNat)) (2^31) 0 := by
  have hh : x ∉ hardInputs := fun m => by have := (hard_inside x m).1; omega
  have b := x.isLt
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  have t1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ule_no (m := 0x7f800000) rfl m (by omega)
  have t2 := mag_zero z
  have t5 : BitVec.ule (x &&& 0x7fffffff#32) 0x200000#32 = true := ule_yes (n := 0x200000) m rfl h
  by_cases s : 2^31 ≤ x.toNat
  · have pick {A B C D E : W} {a b c d : Bool} (ha : a = false) (hb : b = false) (hc : c = true) (hd : d = true) :
        cond a A (cond b B (cond (!c) C (cond d D E))) = D := by rw [ha, hb, hc, hd]; rfl
    rw [(code hh).trans (pick t1 t2 (minus_sign s) t5), decide_eq_true s]; decide +kernel
  · have t6 : BitVec.ule x 0x200000#32 = true := ule_yes (n := 0x200000) rfl rfl (by omega)
    have pick {A B C D E : W} {a b c d e : Bool} (ha : a = false) (hb : b = false) (hc : c = false) (he : e = true) :
        cond a A (cond b B (cond (!c) (cond (d || e) C D) E)) = C := by rw [ha, hb, hc, he]; cases d <;> rfl
    rw [(code hh).trans (pick t1 t2 (plus_sign (by omega)) t6), decide_eq_false s]; decide +kernel

theorem high_rounds_inf {x : W} (fx : finite x) (h : 35 + 10512/2^18 ≤ real x) : Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have p : 0 < real x := lt_of_lt_of_le (by norm_num) h
  have s := (Softsign.real_sign x).1 p
  have c := (pos_le p _ value_top).mp (by rw [top_real]; exact h)
  have f : x.toNat ≤ 0x7f800000 := by unfold finite at fx; rw [F_sign, F_inf] at fx; omega
  rw [high_code c f]
  exact .inl ⟨Gamma_pos_of_pos p, nearest_inf (gamma_top h) rfl⟩

theorem low_rounds_inf {x : W} (x0 : real x ≠ 0) (h : |real x| ≤ 1/2^128) : Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have d0 : 0 < |real x| := abs_pos.mpr x0
  have e := val_mag x
  rw [F_sign] at e
  have r := real_mag x
  rw [e] at r
  have small : x.toNat % 2^31 ≤ 0x200000 := by
    rw [← value_le, show value F.n 0x200000 = 2^21 by decide +kernel]
    rw [r, div_le_div_iff₀ T (by positivity)] at h
    have : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^21 := by linarith
    exact_mod_cast this
  have z : x.toNat % 2^31 ≠ 0 := by
    intro z
    rw [r, z, show value F.n 0 = 0 by decide +kernel] at d0
    simp at d0
  have g := gamma_recip x0 (h.trans (by norm_num))
  have sq : (real x)^2 ≤ 1/2^60 := by
    rw [← sq_abs]
    calc |real x|^2 ≤ (1/2^128)^2 := by gcongr
      _ ≤ 1/2^60 := by norm_num
  have a := abs_le.mp g
  have b := abs_le.mp h
  have G : 1 - 1/2^50 ≤ |Gamma (real x)| *|real x| := by norm_num at *; linarith [a.1, b.1, b.2]
  have big : (2^25-1)*2^103 < |Gamma (real x)| := by
    have : 1 - 1/2^50 ≤ |Gamma (real x)| *(1/2^128) := G.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    norm_num at *; linarith
  exact rounds_sign (z := 0x7f800000#32) x0 (lt_of_le_of_lt h (by norm_num)) (nearest_inf big rfl) (low_code small z)

end AsIfReal.Tgamma
