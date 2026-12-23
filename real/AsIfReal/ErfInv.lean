import AsIfReal.ErfcInv
import AsIfReal.ErfInvLinear
import AsIf.MathCore.ErfInvAll

/-! `erfinvf` rounds the inverse of `erf` correctly for every input. -/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv AsIf.ErfcInv
open AsIf.Sincos (splitOf)
open Softsign (real_neg dv Ok mulf_real)
open Erf (Fit mulf_fit)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

variable {a : W}

theorem low_eq : real 0x33000000#32 = 1/2^25 := by unfold real; rw [show val 0x33000000#32 = 2^124 by decide +kernel]; norm_num
theorem mid_eq : real 0x39800000#32 = 1/2^12 := by unfold real; rw [show val 0x39800000#32 = 2^137 by decide +kernel]; norm_num
theorem high_eq : real 0x3f400000#32 = 3/4 := by unfold real; rw [show val 0x3f400000#32 = 3*2^147 by decide +kernel]; push_cast; norm_num

/-- **The branch for `2^-25 ≤ a < 2^-12`.** -/
theorem small_code (h0 : 0x33000000 ≤ a.toNat) (h1 : a.toNat < 0x39800000) {G : ℝ} (hG : erf G = real a) :
    ∃ V, Nearest V (smallOut a) ∧ |V - G| ≤ 18/2^48*(√π/2*exp (G^2)*real a) := by
  obtain ⟨n, n1, en, fm, m1, m2, ha⟩ := split_any (q := a) (by omega) (by omega)
  have fa := word_finite (show a.toNat < 0x7f800000 by omega)
  have lo : 1/2^25 ≤ real a := by rw [← low_eq]; exact (word_order (by decide) (by omega)).mpr h0
  have hi : real a ≤ 1/2^12 := by rw [← mid_eq]; exact (word_order (by omega) (by decide)).mpr h1.le
  have a0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have x1 : real a ≤ 1.001/2^12 := hi.trans (by norm_num)
  obtain ⟨-, -, near⟩ := cubic_real a0 x1 hG
  obtain ⟨ok, c1, c2, -⟩ := spi_ok
  obtain ⟨-, -, hf, he, s1, s2⟩ := half_near
  unfold smallOut
  rw [en]
  generalize (splitOf a).1 = m at *
  have m0 : 0 < real m := by linarith
  have am : |real m| = real m := abs_of_pos m0
  have hm : |real halfSpi.hi*real m| = real halfSpi.hi*real m := abs_of_pos (by positivity)
  have b1 : 0.8862*1 ≤ real halfSpi.hi*real m := by gcongr
  have b2 : real halfSpi.hi*real m ≤ 0.8863*2 := by gcongr
  obtain ⟨P1, -, -⟩ := mulf_real ok fm (by rw [hm]; linarith) (by rw [hm]; linarith)
  obtain ⟨F1, E1⟩ := mulf_fit hf fm am.le (by linarith) (by linarith)
  have E2 : |dv (asif_df_mul_f halfSpi m) - √π/2*real m| ≤ 9.1/2^48*(√π/2*real m) := by
    have t := abs_add_le (dv (asif_df_mul_f halfSpi m) - dv halfSpi*real m) ((dv halfSpi - √π/2)*real m)
    rw [show dv (asif_df_mul_f halfSpi m) - dv halfSpi*real m + (dv halfSpi - √π/2)*real m =
      dv (asif_df_mul_f halfSpi m) - √π/2*real m by ring] at t
    have u : |(dv halfSpi - √π/2)*real m| ≤ 1/2^50*real m := by rw [abs_mul, am]; gcongr
    have v : 0.886*real m ≤ √π/2*real m := by gcongr
    generalize √π/2*real m = S at *
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  obtain ⟨F3, E3, P3⟩ := cubic_code (F1.mono (by linarith)) fa (M := real m) (x := real a)
    (by linarith) m2.le a0 x1 (by rw [_root_.sub_self, abs_zero]; positivity) E2
  obtain ⟨x, pair⟩ := P3 P1
  generalize cubic (asif_df_mul_f halfSpi m) a = r at *
  -- The size of the pair.
  have sq1 : real a^2 ≤ (1/2^12)^2 := by gcongr
  have p1 := pi_lt_d6
  obtain ⟨T, hT⟩ : ∃ T, T = π/12*real a^2 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; have := pi_pos; positivity
  have T1 : T ≤ 0.27*(1/2^12)^2 := by rw [hT]; gcongr; linarith
  rw [← hT] at E3 near
  obtain ⟨S, hS⟩ : ∃ S, S = √π/2*real m := ⟨_, rfl⟩
  have S1 : 0.886*1 ≤ S := by rw [hS]; gcongr
  have S2 : S ≤ 0.8863*2 := by rw [hS]; gcongr
  rw [← hS] at E3
  have ST0 : 0 ≤ S*T := by positivity
  have ST1 : S*T ≤ 2*(0.27*(1/2^12)^2) := by gcongr; linarith
  have E3' := abs_le.mp E3
  have r1 : 0.88 ≤ dv r := by norm_num [-abs_mul, -abs_nonneg] at *; linarith
  have r2 : dv r ≤ 1.8 := by norm_num [-abs_mul, -abs_nonneg] at *; linarith
  have rI : dv r*2^149 = ((val r.hi + val r.lo : ℤ) : ℝ) := by unfold dv real; push_cast; field_simp
  have H0 : 0 < val r.hi := by
    have l := (abs_le.mp F3.small).2
    have d : dv r = real r.hi + real r.lo := rfl
    have : 0 < real r.hi := by norm_num [-abs_mul, -abs_nonneg] at *; linarith
    unfold real at this
    rw [div_pos_iff_of_pos_right (by positivity)] at this
    exact_mod_cast this
  have i1 : 2^147 ≤ val r.hi + val r.lo := by
    have : ((2^147 : ℤ) : ℝ) ≤ ((val r.hi + val r.lo : ℤ) : ℝ) := by rw [← rI]; push_cast; linarith
    exact_mod_cast this
  have i2 : val r.hi + val r.lo ≤ 2^151 := by
    have : ((val r.hi + val r.lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by rw [← rI]; push_cast; linarith
    exact_mod_cast this
  have k := neg_int n1
  have N := nearest_scaled (h := r.hi) (l := r.lo) (k := BitVec.ofInt 32 (-(n:ℤ)))
    ⟨pair.hi, pair.lo, Atanpi.normal_of_pair pair (by have := pair.sum; omega) H0⟩ i1 i2 (by rw [k]; omega) (by rw [k]; omega)
  rw [k] at N
  change Nearest (dv r*(2:ℝ)^(-(n:ℤ))) (asif_mc_scale_df_pow2 r _) at N
  refine ⟨_, N, ?_⟩
  have P : (0:ℝ) < 2^n := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have e1 : √π/2*real a = S/2^n := by rw [hS, ha]; ring
  have near1 : |dv r/2^n - S/2^n*(1+T)| ≤ 13.8/2^48*(S/2^n) := by
    rw [show dv r/2^n - S/2^n*(1+T) = (dv r - S*(1+T))/2^n by ring, abs_div, abs_of_pos P, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right E3 P.le
  rw [← e1] at near1
  have t := abs_add_le (dv r/2^n - √π/2*real a*(1+T)) (√π/2*real a*(1+T) - G)
  rw [sub_add_sub_cancel] at t
  have b : 0.886*real a ≤ √π/2*real a := by gcongr
  have e := one_le_exp (sq_nonneg G)
  have b3 : √π/2*real a ≤ √π/2*exp (G^2)*real a := by
    calc √π/2*real a = √π/2*1*real a := by ring
      _ ≤ _ := by gcongr
  generalize √π/2*exp (G^2)*real a = Z at *
  generalize √π/2*real a*(1+T) = Q at *
  generalize √π/2*real a = R at *
  norm_num [-abs_mul, -abs_nonneg] at *; linarith

/-- **Every input from `2^-25` to `3/4`.** -/
theorem i_center (h0 : 0x33000000 ≤ a.toNat) (h1 : a.toNat ≤ 0x3f400000) (tab : ∀ w ∈ iHard, w ≠ a) {G : ℝ}
    (hG : erf G = real a) : Nearest G (iMain a) := by
  have fa := word_finite (show a.toNat < 0x7f800000 by omega)
  have lo : 1/2^25 ≤ real a := by rw [← low_eq]; exact (word_order (by decide) (by omega)).mpr h0
  have hi : real a ≤ 3/4 := by rw [← high_eq]; exact (word_order (by omega) (by decide)).mpr h1
  obtain ⟨V, N, near⟩ : ∃ V, Nearest V (iMain a) ∧ |V - G| ≤ 18/2^48*(√π/2*exp (G^2)*real a) := by
    unfold iMain
    rcases Nat.lt_or_ge a.toNat 0x39800000 with c | c
    · rw [AsIf.Atan.ult_t (by exact c)]
      exact small_code h0 c hG
    · rw [AsIf.Atan.ult_f (by exact c), Bool.cond_false, AsIf.Atan.ule_t (by exact h1)]
      have z : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; norm_num
      have d : dv ⟨a, 0#32⟩ = real a := by unfold dv; rw [z, add_zero]
      have o : Ok ⟨a, 0#32⟩ := ⟨fa, show finite 0#32 from word_finite (by decide), by rw [z, abs_zero]; positivity⟩
      have l : 1/2^12 ≤ real a := by rw [← mid_eq]; exact (word_order (by decide) (by omega)).mpr c
      obtain ⟨p, -, -, -, q⟩ := center_code o (le_trans (by norm_num) l) hi (hG.trans d.symm)
      rw [d] at q
      exact ⟨_, p, q⟩
  refine mid_walk lo hi hG N near i_runs fun H H1 _ b => ?_
  obtain ⟨z, e1, e2⟩ := float_grid (a := a) (by omega) H1 b
  have P : (0:ℝ) < 2^H := by positivity
  have zl : z ≤ 2^H := by
    have : (z:ℝ) ≤ ((2^H : ℕ) : ℝ) := by
      rw [e1, div_le_iff₀ P] at hi
      push_cast; linarith
    exact_mod_cast this
  refine ⟨2^H-z, ?_, fun k h => iCode_sound h h1 (by rw [e2, Nat.sub_sub_self zl]) tab⟩
  rw [Nat.cast_sub zl, e1, eq_div_iff P.ne']
  push_cast; field_simp

/-- `1 - a` for `3/4 < a < 1` -/
theorem one_sub (h0 : 0x3f400000 < a.toNat) (h1 : a.toNat < 0x3f800000) : real (fsub 0x3f800000#32 a) = 1 - real a ∧
    0x33800000 ≤ (fsub 0x3f800000#32 a).toNat ∧ (fsub 0x3f800000#32 a).toNat ≤ 0x3e800000 ∧
      ∃ z : ℕ, val (fsub 0x3f800000#32 a) = ((z*2^125 : ℕ) : ℤ) := by
  have fa := word_finite (show a.toNat < 0x7f800000 by omega)
  have lo : 3/4 ≤ real a := by rw [← high_eq]; exact (word_order (by decide) (by omega)).mpr h0.le
  have hi : real a < 1 := by
    rw [← one_eq, ← not_le, word_order (by decide) (by omega)]; change ¬ 0x3f800000 ≤ _; omega
  obtain ⟨z, e1, e2⟩ := float_grid (a := a) (H := 24) (by omega) (by norm_num) (.inr (by linarith))
  have z1 : z < 2^24 := by
    have : (z:ℝ) < ((2^24 : ℕ) : ℝ) := by
      rw [e1, div_lt_iff₀ (by positivity)] at hi
      push_cast; linarith
    exact_mod_cast this
  have ex : val 0x3f800000#32 - val a = ((2^24-z : ℕ) : ℤ)*2^125 := by
    rw [e2, show val 0x3f800000#32 = 2^149 by decide +kernel, Nat.cast_sub z1.le]; push_cast; ring
  obtain ⟨f, v⟩ := Alg.fsub_exact one_finite fa (fits_of (2^24-z) 125 (by rw [ex, Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by omega) (by norm_num))
  have r : real (fsub 0x3f800000#32 a) = 1 - real a := by
    have r1 := one_eq
    unfold real at r1 ⊢
    rw [v, ← r1]; push_cast; ring
  obtain ⟨p1, p2, -⟩ := pos_word f (by rw [r]; linarith)
  refine ⟨r, ?_, ?_, 2^24-z, by rw [v, ex]; push_cast; rfl⟩
  · have q : real 0x33800000#32 = 1/2^24 := by unfold real; rw [show val 0x33800000#32 = 2^125 by decide +kernel]; norm_num
    refine (word_order (a := 0x33800000#32) (b := fsub 0x3f800000#32 a) (by decide) (by omega)).mp ?_
    rw [r, q, e1]
    have : ((z+1 : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast z1
    push_cast at this
    rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; linarith
  · have q : real 0x3e800000#32 = 1/4 := by unfold real; rw [show val 0x3e800000#32 = 2^147 by decide +kernel]; norm_num
    exact (word_order (a := fsub 0x3f800000#32 a) (b := 0x3e800000#32) (by omega) (by decide)).mp (by rw [r, q]; linarith)

/-- The code splits `1 - a` like every other word. -/
theorem far_split (h : 0x800000 ≤ (fsub 0x3f800000#32 a).toNat) : farArg a = splitOf (fsub 0x3f800000#32 a) := by
  unfold farArg splitOf
  rw [AsIf.Atan.ult_f (by exact h), Bool.cond_false, BitVec.or_comm]
  rfl

/-- **Every input between `3/4` and 1.** -/
theorem i_tail (h0 : 0x3f400000 < a.toNat) (h1 : a.toNat < 0x3f800000) {G : ℝ} (hG : erf G = real a) : Nearest G (iMain a) := by
  obtain ⟨q, p1, p2, z, hz⟩ := one_sub h0 h1
  unfold iMain
  rw [AsIf.Atan.ult_f (by change 0x39800000 ≤ _; omega), Bool.cond_false, AsIf.Atan.ule_f (by exact h0), far_split (by omega)]
  refine tail_nearest (by omega) p2 (fun w hw e => ?_) (by unfold erfc; rw [hG, q])
  have all : (hard.all fun w => decide (val w % 2^125 ≠ 0)) = true := by decide +kernel
  have := of_decide_eq_true (List.all_eq_true.mp all w hw)
  rw [e, hz] at this
  exact this (by push_cast; exact Int.mul_emod_left _ _)

/-- **The linear range.** -/
theorem i_tiny (h0 : 0 < a.toNat) (h1 : a.toNat < 0x33000000) {G : ℝ} (hG : erf G = real a) : Nearest G (iMain a) := by
  have hi : real a ≤ 1/2^25 := by rw [← low_eq]; exact (word_order (by omega) (by decide)).mpr h1.le
  have a0 : 0 < real a := by
    have z : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; norm_num
    rw [← z, ← not_le, word_order (by omega) (by decide)]; change ¬ _ ≤ 0; omega
  obtain ⟨G0, G1, -⟩ := cubic_real a0 (hi.trans (by norm_num)) hG
  have e : iMain a = iTinyOf a := by
    unfold iMain smallOut iTinyOf cubic
    rw [AsIf.Atan.ult_t (by change _ < 0x39800000; omega), Bool.cond_true, AsIf.Atan.ule_f (by exact h1)]
    rfl
  rw [e]
  refine iTiny_nearest_of h0 h1 ?_
  have l := Erf.erf_linear G0.le
  rw [hG] at l
  have half : √π/2*(2/√π) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  have l' := mul_le_mul_of_nonneg_left l (show 0 ≤ √π/2 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ √π/2 by positivity), ← abs_mul, abs_of_nonneg (show 0 ≤ √π/2 by positivity),
    show √π/2*(real a - 2/√π*G) = √π/2*real a - (√π/2*(2/√π))*G by ring,
    show √π/2*(2/√π*(G^3/3)) = (√π/2*(2/√π))*(G^3/3) by ring, half, one_mul, one_mul] at l'
  rw [abs_sub_comm]
  refine l'.trans ?_
  have c : G^3 ≤ (1/2^25)^2*real a := by
    calc G^3 = G^2*G := by ring
      _ ≤ (1/2^25)^2*real a := by gcongr; linarith
  linarith

/-- Every input between 0 and 1 that is not in the table. -/
theorem i_main (h0 : 0 < a.toNat) (h1 : a.toNat < 0x3f800000) (tab : ∀ w ∈ iHard, w ≠ a) {G : ℝ} (hG : erf G = real a) :
    Nearest G (iMain a) := by
  rcases Nat.lt_or_ge a.toNat 0x33000000 with c | c
  · exact i_tiny h0 c hG
  · rcases Nat.lt_or_ge 0x3f400000 a.toNat with d | d
    · exact i_tail d h1 hG
    · exact i_center c d tab hG

/-- An input of the table. -/
theorem i_row {t : W} {r : ℕ × Strip} (hr : r ∈ iRows) (ok : iRowOk a t r = true) {G : ℝ} (hG : erf G = real a) : Nearest G t := by
  simp only [iRowOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨-, z⟩, b⟩, c⟩ := ok
  have ex : r.2.exact side r.1 = true := List.all_eq_true.mp iRows_exact r hr
  obtain ⟨-, -, -, -, -, -, -, -, -, H1, -⟩ := place_spec (Strip.exact_spec ex).1
  have P : (0:ℝ) < 2^r.2.H := by positivity
  have v : erfc G = r.1/2^r.2.H := by
    unfold erfc
    rw [hG]
    unfold real
    rw [b, show (2:ℝ)^149 = 2^r.2.H*2^(149-r.2.H) by rw [← pow_add]; congr 1; omega]
    push_cast
    rw [Nat.cast_sub z]
    push_cast
    field_simp
    ring
  exact exact_nearest side_factor ex (fun a b h => by rw [side_eq, side_eq]; exact erfc_strictAnti h) (by rw [side_eq, v]) c

end ErfInv

open ErfInv AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv
open AsIf.Sincos (neg? signWord)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- **Every input between -1 and 1.** The zeros are kept. -/
theorem erfinvf_correct {x : BitVec 32} (fx : finite x) (dom : |real x| < 1) :
    (real x = 0 ∧ as_if_erfinvf_cr x = x) ∨ Rounds (erfInv (real x)) (as_if_erfinvf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  have nn : 0 ≤ real (AsIf.Atan.mag x) := by rw [rm]; positivity
  have ab : |real x| = real (AsIf.Atan.mag x) := by
    rw [sg]; split
    · rw [abs_neg, abs_of_nonneg nn]
    · rw [abs_of_nonneg nn]
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, i_zero z⟩
    rw [m, z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at rm
    rw [sg, rm]; simp
  · right
    rw [ab] at dom
    have one : x.toNat % 2^31 < 0x3f800000 := by
      rw [← one_eq, ← not_le, word_order (by decide) (by omega), m] at dom
      change ¬ 0x3f800000 ≤ _ at dom; omega
    have inv := erf_erfInv (x := real (AsIf.Atan.mag x)) (by linarith) dom
    have mpos : 0 < real (AsIf.Atan.mag x) := by
      have z0 : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; norm_num
      rw [← z0, ← not_le, word_order (by omega) (by decide), m]; change ¬ _ ≤ 0; omega
    have pos : 0 < erfInv (real (AsIf.Atan.mag x)) :=
      Erf.erf_strictMono.lt_iff_lt.mp (by rw [inv, Erf.erf_zero]; exact mpos)
    obtain ⟨y, n, e⟩ : ∃ y, Nearest (erfInv (real (AsIf.Atan.mag x))) y ∧ as_if_erfinvf_cr x = AsIf.Atan.sign x ||| y := by
      by_cases tab : AsIf.Atan.mag x ∈ iHard
      · obtain ⟨r, hr, t, ok, e⟩ := i_hit tab
        exact ⟨t, i_row hr ok inv, e⟩
      · exact ⟨_, i_main (a := AsIf.Atan.mag x) (by omega) (by omega) (fun w hw e => tab (e ▸ hw)) inv, i_miss tab z one⟩
    have r := rounds_flip pos n (neg? x)
    rw [e, show AsIf.Atan.sign x = signWord (neg? x) from AsIf.Sincos.sign_word x, AsIf.Sincos.or_sign (by have := n.1; omega), sg]
    split at r <;> rename_i c
    · rwa [ite_eq_left c, erfInv_neg (by linarith) dom]
    · rwa [ite_eq_right c]

/-- **The remaining inputs.** 1 and -1 give the infinities. Everything beyond, that is larger magnitudes, infinities and
NaNs, gives the default NaN. The zeros are kept. -/
theorem erfinvf_special : as_if_erfinvf_cr 0x00000000#32 = 0x00000000#32 ∧ as_if_erfinvf_cr 0x80000000#32 = 0x80000000#32 ∧
    as_if_erfinvf_cr 0x3f800000#32 = 0x7f800000#32 ∧ as_if_erfinvf_cr 0xbf800000#32 = 0xff800000#32 ∧
    ∀ x : BitVec 32, 0x3f800000 < x.toNat % 2^31 → as_if_erfinvf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ h => i_outside h⟩

/-- The condition of the last case says that `x` is not a number from -1 to 1. -/
theorem erfinvf_domain {x : BitVec 32} (h : ¬ (finite x ∧ |real x| ≤ 1)) : 0x3f800000 < x.toNat % 2^31 := by
  by_contra c
  have c := not_lt.mp c
  have m := AsIf.Atan.mag_toNat x
  have fm : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  refine h ⟨fm, ?_⟩
  have nn : 0 ≤ real (AsIf.Atan.mag x) := by rw [Atan.real_of_code (by omega)]; positivity
  have sg : real x = if neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  have ab : |real x| = real (AsIf.Atan.mag x) := by
    rw [sg]; split
    · rw [abs_neg, abs_of_nonneg nn]
    · rw [abs_of_nonneg nn]
  rw [ab, ← one_eq, word_order (by omega) (by decide), m]; exact c

end AsIfReal
