import AsIfReal.TgammaValue
import AsIfReal.TgammaLeft
import AsIfReal.TgammaRight
import AsIfReal.LogTools
import AsIf.MathCore.TgammaAt

/-!
Single inputs: `pointOk` proves that the result is correctly rounded.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Sweep AsIf.Grid Softsign AsIfReal.Erf
open AsIf.BesselJ.Run (Is IsD addV_sound)

set_option maxRecDepth 10000

/-! ### Two values in one cell -/

/-- Two values between the same midpoints of one binade round alike. -/
theorem nearest_cell {Q : ℤ} {u v : ℝ} {y : BitVec 32} {H t : ℕ} {c : ℤ} (h24 : 24 ≤ H) (ht : t = max (H-24) (Q-150).toNat) (even : c % 2 = 0)
    (uL : 2^H ≤ u*2^Q) (uR : u*2^Q < 2^(H+1)) (vL : 2^H ≤ v*2^Q) (vR : v*2^Q < 2^(H+1))
    (u1 : ((c:ℝ)-1)*2^t < u*2^Q) (u2 : u*2^Q < (c+1)*2^t) (v1 : ((c:ℝ)-1)*2^t < v*2^Q) (v2 : v*2^Q < (c+1)*2^t) (h : Nearest u y) : Nearest v y := by
  have two (a b : ℤ) : (2:ℝ)^a*2^b = 2^(a+b) := (zpow_add₀ two_ne_zero a b).symm
  have PQ : (0:ℝ) < 2^Q := by positivity
  have PK : (0:ℝ) < 2^((H:ℤ)-Q) := by positivity
  have PH : (0:ℝ) < 2^H := by positivity
  have Pt : (0:ℝ) < 2^t := by positivity
  have eK : (2:ℝ)^((H:ℤ)-Q)*2^Q = 2^H := by rw [two, sub_add_cancel, zpow_natCast]
  obtain ⟨U, hU⟩ : ∃ U, u = 2^((H:ℤ)-Q)*U := ⟨u/2^((H:ℤ)-Q), by field_simp⟩
  obtain ⟨W, hW⟩ : ∃ W, v = 2^((H:ℤ)-Q)*W := ⟨v/2^((H:ℤ)-Q), by field_simp⟩
  have uw : u*2^Q = 2^H*U := by rw [hU, ← eK]; ring
  have vw : v*2^Q = 2^H*W := by rw [hW, ← eK]; ring
  rw [uw] at uL uR u1 u2
  rw [vw] at vL vR v1 v2
  have low {a : ℝ} (h : 2^H ≤ 2^H*a) : 1 ≤ a := by by_contra n; nlinarith
  have high {a : ℝ} (h : 2^H*a < 2^(H+1)) : a < 2 := by rw [pow_succ] at h; by_contra n; nlinarith
  have n1 : (0:ℝ) ≤ 1/2^26 := by positivity
  rw [hW]
  rw [hU] at h
  have grid : 2^H*half ((H:ℤ)-Q) = 2^t := by
    rw [Erf.half_eq]
    have e : H + (-126-((H:ℤ)-Q)).toNat = t + 24 := by omega
    rw [mul_div_assoc', ← pow_add, e, pow_add]
    field_simp
  refine nearest_of_sides h (by linarith [low uL]) (by linarith [high uR]) (by linarith [low vL]) (by linarith [high vR]) fun z hz => ?_
  have m : 2^H*((z:ℝ)*half ((H:ℤ)-Q)) = z*2^t := by rw [← grid]; ring
  generalize (z:ℝ)*half ((H:ℤ)-Q) = a at *
  rcases (by omega : z ≤ c-1 ∨ c+1 ≤ z) with q | q
  · have q : (z:ℝ) ≤ c - 1 := by exact_mod_cast q
    have q := mul_le_mul_of_nonneg_right q Pt.le
    exact .inl ⟨lt_of_mul_lt_mul_left (by linarith) PH.le, lt_of_mul_lt_mul_left (by linarith) PH.le⟩
  · have q : (c:ℝ) + 1 ≤ z := by exact_mod_cast q
    have q := mul_le_mul_of_nonneg_right q Pt.le
    exact .inr (.inl ⟨lt_of_mul_lt_mul_left (by linarith) PH.le, lt_of_mul_lt_mul_left (by linarith) PH.le⟩)

theorem cell_nearest {S X Z : ℕ} {e : ℤ} (h : cellF S e X Z = true) (Z0 : 0 < Z) {y : BitVec 32} {v : ℝ} (m : |v - (X:ℝ)/Z| ≤ (X:ℝ)/Z/2^59)
    (n : Nearest ((S:ℝ)/2^(149+e)) y) : Nearest v y := by
  unfold cellF at h
  simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  generalize Nat.log2 S = H at h
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.max (H-24) (e-1).toNat := ⟨_, rfl⟩
  rw [← ht] at h
  obtain ⟨c, hc⟩ : ∃ c, c = (S/2^t + 1)/2*2 := ⟨_, rfl⟩
  rw [← hc] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h24, s1⟩, s2⟩, s3⟩, s4⟩, D0⟩, v1⟩, v2⟩, v3⟩, v4⟩ := h
  have Q0 : (0:ℝ) < 2^(149+e) := by positivity
  have split : (2:ℝ)^(149+e)*2^(-(149+e)).toNat = 2^(149+e).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have q0 : (0:ℝ) < 2^(-(149+e)).toNat := by positivity
  have Z0' : (0:ℝ) < Z := by exact_mod_cast Z0
  -- the reference value in the units of the check
  have scale : (X:ℝ)/Z*2^(149+e)*((Z*2^(-(149+e)).toNat*2^59 : ℕ) : ℝ) = ((X*2^(149+e).toNat : ℕ) : ℝ)*2^59 := by
    push_cast; rw [← split]; field_simp; norm_num
  obtain ⟨D, hD⟩ : ∃ D, D = Z*2^(-(149+e)).toNat*2^59 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X*2^(149+e).toNat := ⟨_, rfl⟩
  rw [← hD] at scale D0 v1 v2 v3 v4
  rw [← hY] at scale v1 v2 v3 v4
  have D0' : (0:ℝ) < D := by exact_mod_cast D0
  have m := abs_le.mp m
  have lo : (Y:ℝ)*(2^59-1) ≤ v*2^(149+e)*D := by
    have : (X:ℝ)/Z*(1 - 1/2^59)*(2^(149+e)*D) ≤ v*(2^(149+e)*D) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (X:ℝ)/Z*(1 - 1/2^59)*(2^(149+e)*D) = (X:ℝ)/Z*2^(149+e)*D*(1 - 1/2^59) by ring, show (Y:ℝ)*2^59*(1-1/2^59) = Y*(2^59-1) by ring]
  have hi : v*2^(149+e)*D ≤ (Y:ℝ)*(2^59+1) := by
    have : v*(2^(149+e)*D) ≤ (X:ℝ)/Z*(1 + 1/2^59)*(2^(149+e)*D) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (X:ℝ)/Z*(1 + 1/2^59)*(2^(149+e)*D) = (X:ℝ)/Z*2^(149+e)*D*(1 + 1/2^59) by ring, show (Y:ℝ)*2^59*(1+1/2^59) = Y*(2^59+1) by ring]
  have less : ((2^59-1 : ℕ) : ℝ) = 2^59-1 := by norm_num
  have v1 : (c:ℝ)*2^t*D < Y*(2^59-1) + 2^t*D := by rw [← less]; exact_mod_cast v1
  have v2 : (Y:ℝ)*(2^59+1) < (c+1)*2^t*D := by exact_mod_cast v2
  have v3 : (2:ℝ)^H*D ≤ Y*(2^59-1) := by rw [← less]; exact_mod_cast v3
  have v4 : (Y:ℝ)*(2^59+1) < 2^(H+1)*D := by exact_mod_cast v4
  have s1 : (c:ℝ)*2^t < S + 2^t := by exact_mod_cast s1
  have s2 : (S:ℝ) < (c+1)*2^t := by exact_mod_cast s2
  have s3 : (2:ℝ)^H ≤ S := by exact_mod_cast s3
  have s4 : (S:ℝ) < 2^(H+1) := by exact_mod_cast s4
  have us : (S:ℝ)/2^(149+e)*2^(149+e) = S := div_mul_cancel₀ _ Q0.ne'
  refine nearest_cell (Q := 149+e) (u := (S:ℝ)/2^(149+e)) (c := c) (H := H) (t := t) h24 (by rw [ht, show 149+e-150 = e-1 by ring]) (by rw [hc]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n
  · rw [us]; exact s3
  · rw [us]; exact s4
  · exact le_of_mul_le_mul_right (v3.trans lo) D0'
  · exact lt_of_mul_lt_mul_right (hi.trans_lt v4) D0'.le
  · rw [us]; push_cast; linarith
  · rw [us]; push_cast; exact s2
  · refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ lo) D0'.le
    push_cast; linarith
  · refine lt_of_mul_lt_mul_right (lt_of_le_of_lt hi ?_) D0'.le
    push_cast; exact v2

/-! ### The checks -/

theorem pair_rounds {s : Spot} (fits : s.fits = true) {v e : ℤ} (h : pairOk s v e = true) {y : BitVec 32} (r : Rounds ((v:ℝ)/2^(149+e)) y) :
    Rounds (Gamma ((s.num:ℝ)/2^s.g)) y := by
  unfold pairOk at h
  simp only [forceNat_eq, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨sg, S0, cell⟩ := h
  obtain ⟨Z0, ⟨-, model⟩, sign⟩ := spot_value fits
  have Q0 : (0:ℝ) < 2^(149+e) := by positivity
  rw [← sg] at sign
  generalize Gamma ((s.num:ℝ)/2^s.g) = G at *
  by_cases neg : v < 0
  · have neg' : (v:ℝ) < 0 := by exact_mod_cast neg
    rw [decide_eq_true neg, Bool.cond_true] at sign
    have a : ((v.natAbs : ℕ) : ℝ) = -v := by rw [Nat.cast_natAbs, abs_of_neg neg]; push_cast; rfl
    rcases r with ⟨p, -⟩ | ⟨-, b, n⟩
    · exact absurd p (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg neg'.le Q0.le))
    · refine .inr ⟨sign, b, cell_nearest cell Z0 (by rw [← abs_of_neg sign]; exact model) ?_⟩
      rwa [a, neg_div]
  · have pos : (0:ℝ) ≤ v := by exact_mod_cast not_lt.mp neg
    rw [decide_eq_false neg, Bool.cond_false] at sign
    have a : ((v.natAbs : ℕ) : ℝ) = v := by rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.mp neg)]
    rcases r with ⟨p, n⟩ | ⟨q, -⟩
    · refine .inl ⟨sign, cell_nearest cell Z0 ?_ ?_⟩
      · have := model
        rwa [abs_of_pos sign] at this
      · rwa [a]
    · exact absurd q (not_lt.mpr (div_nonneg pos Q0.le))

theorem sum_rounds {s : Spot} (fits : s.fits = true) {r : DF} {h l : ℤ} (d : IsD r h l) (ok : pairOk s (h+l) 0 = true) :
    Rounds (Gamma ((s.num:ℝ)/2^s.g)) (fadd r.hi r.lo) := by
  have e : real r.hi + real r.lo = ((h+l : ℤ) : ℝ)/2^(149+(0:ℤ)) := by unfold real; rw [d.hi.eq, d.lo.eq]; push_cast; norm_num; ring
  have ne : h + l ≠ 0 := by
    intro z
    unfold pairOk at ok
    simp only [forceNat_eq, Bool.and_eq_true, Nat.blt_eq, z] at ok
    exact absurd ok.2.1 (by decide)
  have := Softsign.nearest_sum d.hi.fin d.lo.fin (by
    rw [e]; exact div_ne_zero (by exact_mod_cast ne) (by positivity))
  rw [e] at this
  exact pair_rounds fits ok this

theorem scaled_point {s : Spot} (fits : s.fits = true) {r : DF} {h l e : ℤ} (d : IsD r h l) (ok : scaledOk s h l e = true) {k : W} {p q : ℕ}
    (hk : k.toInt = (p:ℤ) - q) (p1 : p ≤ 2^30) (q1 : q ≤ 2^30) (he : e = (q:ℤ) - p) :
    Rounds (Gamma ((s.num:ℝ)/2^s.g)) (asif_mc_scale_df_pow2 r k) := by
  have T : (0:ℝ) < 2^149 := by positivity
  simp only [scaledOk, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨own, lo, hi⟩, ok⟩ := ok
  obtain ⟨h', _, i, own⟩ := addV_sound d.hi d.lo own
  obtain ⟨e1, h0⟩ := of_decide_eq_true own
  rw [e1] at i
  have own : Exp.Pair r.hi r.lo := ⟨d.hi.fin, d.lo.fin, word_eq i.fin d.hi.fin (i.eq.trans d.hi.eq.symm) (by rw [i.eq]; exact h0)⟩
  have v : dv r = ((h + l : ℤ) : ℝ)/2^149 := by unfold dv real; rw [d.hi.eq, d.lo.eq]; push_cast; ring
  have a : |dv r| = ((h + l : ℤ).natAbs : ℝ)/2^149 := by rw [v, abs_div, abs_int, abs_of_pos T]
  have R := scaled_rounds own (by
      rw [a, le_div_iff₀ T]
      refine le_trans (le_of_eq ?_) (Nat.cast_le (α := ℝ).mpr lo); norm_num) (by
      rw [a, div_le_iff₀ T]
      refine (Nat.cast_le (α := ℝ).mpr hi).trans (le_of_eq ?_); norm_num) hk p1 q1
  refine pair_rounds fits ok ?_
  convert R using 1
  rw [v, he, show 149 + ((q:ℤ) - p) = (149:ℕ) + (q:ℤ) - p by push_cast; ring, zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_natCast]
  field_simp

theorem floors : Floors := by
  intro w h i h0 h44
  have T : (0:ℝ) < 2^149 := by positivity
  have e := Nat.div_add_mod h.toNat (2^149)
  have b := Nat.mod_lt h.toNat (show 0 < 2^149 by positivity)
  have c : (h.toNat : ℤ) = h := Int.toNat_of_nonneg h0
  obtain ⟨n, hn⟩ : ∃ n, n = h.toNat/2^149 := ⟨_, rfl⟩
  rw [← hn] at e h44 ⊢
  have lo : (n:ℤ)*2^149 ≤ h := by omega
  have hi : h < ((n:ℤ) + 1)*2^149 := by omega
  refine floor_small i.fin (by omega) ?_ ?_
  · unfold real; rw [i.eq, le_div_iff₀ T]; exact_mod_cast lo
  · unfold real; rw [i.eq, div_lt_iff₀ T]; exact_mod_cast hi

theorem minus_low {x : W} (hi : x.toNat < 0xc2280000) (s : 2^31 ≤ x.toNat) : -42*2^149 < val x := by
  have e : value F.n 0x42280000 = 42*2^149 := by decide +kernel
  have l := value_strict (show x.toNat % 2^31 < 0x42280000 by omega)
  rw [val_signed, ite_eq_left s]
  rw [e] at l
  omega

/-- Below -1 the code first excludes the integers and everything from -42 down. -/
theorem regular {x : W} (fx : finite x) (lo : -42*2^149 < val x) (hi : val x < 0) (ni : ¬ (2:ℤ)^149 ∣ val x) :
    feq (floorf x) x = false ∧ fle x (fneg 0x42280000#32) = false := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = -(val x / 2^149) := ⟨(-(val x/2^149)).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨a, b, -⟩ := floor_neg fx (j := j) (by omega) (by omega) (by omega)
  have w : finite (fneg 0x42280000#32) ∧ val (fneg 0x42280000#32) = -42*2^149 := ⟨by unfold finite; decide, by decide +kernel⟩
  constructor
  · rw [feq_eq a fx, decide_eq_false_iff_not, b]
    exact fun e => ni ⟨-(j:ℤ), by rw [← e]; ring⟩
  · rw [Bool.eq_false_iff, ne_eq, fle_iff fx w.1, w.2]; omega

/-- **One input.** -/
theorem point_rounds {s : Spot} (h : AsIf.Tgamma.pointOk s = true) {x : W} (fx : finite x) (hx : real x = (s.num:ℝ)/2^s.g) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  unfold AsIf.Tgamma.pointOk at h
  rw [Bool.and_eq_true, forceWord_eq] at h
  obtain ⟨fits, h⟩ := h
  obtain ⟨ve, i, h⟩ := AsIf.BesselJ.Run.wordK_sound h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ev, v0⟩, h⟩ := h
  have g149 : s.g ≤ 149 := by simp only [Spot.fits, Bool.and_eq_true, Nat.ble_eq] at fits; exact fits.1.2
  have same : s.word = x := by
    refine word_eq i.fin fx ?_ v0
    have T : (0:ℝ) < 2^149 := by positivity
    have G : (2:ℝ)^149 = 2^(149-s.g)*2^s.g := by rw [← pow_add, Nat.sub_add_cancel g149]
    unfold real at hx
    rw [div_eq_div_iff T.ne' (by positivity), G, ← mul_assoc] at hx
    have hx := mul_right_cancel₀ (by positivity) hx
    rw [ev]
    exact_mod_cast hx.symm
  rw [hx]
  rw [same] at i h v0
  generalize val x = v at *
  have own {y : W} (e : as_if_tgammaf_cr x = y) (h : (BesselJ.Run.wordK y fun w _ => pairOk s w 0) = true) : Rounds (Gamma ((s.num:ℝ)/2^s.g)) (as_if_tgammaf_cr x) := by
    obtain ⟨_, j, h⟩ := AsIf.BesselJ.Run.wordK_sound h
    have ne : val y ≠ 0 := by
      intro z
      unfold pairOk at h
      simp only [forceNat_eq, Bool.and_eq_true, Nat.blt_eq, z] at h
      exact absurd h.2.1 (by decide)
    refine pair_rounds fits h ?_
    have : ((val y : ℤ) : ℝ)/2^(149+(0:ℤ)) = real y := by unfold real; norm_num
    rw [this, e]
    exact AsIfReal.Log.rounds_exact j.fin ne
  by_cases hard : x ∈ hardInputs
  · rw [List.contains_iff_mem.mpr hard, Bool.cond_true, direct, forceWord_eq] at h
    exact own rfl h
  rw [show hardInputs.contains x = false by rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]; exact hard, Bool.cond_false, Bool.or_eq_true, direct, forceWord_eq] at h
  rcases h with h | h
  swap
  · exact own rfl h
  by_cases tiny : x.toNat % 2^31 < 0x32800000
  · rw [Nat.blt_eq.mpr tiny, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, smallF_eq] at h
    refine own ?_ h.2
    rw [at_small hard (by have := h.1; omega) tiny, decide_eq_false (by have := h.1; omega), Bool.cond_false]
  rw [show Nat.blt (x.toNat % 2^31) 0x32800000 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact tiny, Bool.cond_false] at h
  have z : IsD ⟨x, 0#32⟩ v 0 := ⟨i, zero_word⟩
  by_cases sg : x.toNat < 2^31
  · rw [Nat.blt_eq.mpr sg, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨lo, hi⟩, h⟩ := h
    by_cases half : x.toNat < 0x3f000000
    · rw [Nat.blt_eq.mpr half, Bool.cond_true] at h
      obtain ⟨_, _, _, _, d, e, h⟩ := nearPlusK_sound i h
      rw [at_nearPlus hard lo half, e]
      exact sum_rounds fits d h
    · rw [show Nat.blt x.toNat 0x3f000000 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact half, Bool.cond_false] at h
      obtain ⟨_, _, _, m, d, e, h⟩ := posK_sound floors z h
      rw [Bool.and_eq_true, Nat.blt_eq] at h
      rw [at_plus hard (not_lt.mp half) hi]
      unfold plus
      rw [e]
      exact scaled_point fits d h.2 (p := 64*m) (q := 0) (by rw [(shift_words m h.1).1]; push_cast; ring) (by omega) (by norm_num) (by push_cast; ring)
  · rw [show Nat.blt x.toNat (2^31) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact sg, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨lo, hi⟩, h⟩ := h
    by_cases half : x.toNat < 0xbf000000
    · rw [Nat.blt_eq.mpr half, Bool.cond_true] at h
      obtain ⟨_, _, _, _, d, e, h⟩ := nearMinusK_sound i h
      rw [at_nearMinus hard lo half, e]
      exact sum_rounds fits d h
    · rw [show Nat.blt x.toNat 0xbf000000 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact half, Bool.cond_false, forceInt_eq,
        Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
      obtain ⟨⟨k42, m0, m1, mz, top⟩, h⟩ := h
      obtain ⟨m, hm⟩ : ∃ m, m = v + (s.k:ℤ)*2^149 := ⟨_, rfl⟩
      rw [← hm] at h m0 m1 mz
      have ex : val x = -(s.k:ℤ)*2^149 + m := by rw [i.eq, hm]; ring
      obtain ⟨r1, r2, r3⟩ := reduced fx k42 ex ⟨m0, m1⟩ (by rw [i.eq]; exact top)
      have low : -42*2^149 < v := by
        have := minus_low hi (not_lt.mp sg)
        rwa [i.eq] at this
      have reg := regular fx (by rw [i.eq]; exact low) (by rw [i.eq]; omega) (by rw [i.eq]; omega)
      obtain ⟨_, _, _, _, m, d, e, h⟩ := minusK_sound floors i ⟨r1, r2, by omega⟩ r3 h
      rw [Bool.and_eq_true, Nat.blt_eq] at h
      rw [at_minus hard (not_lt.mp half) hi (fun _ => reg), e]
      exact scaled_point fits d h.2 (p := 0) (q := 64*m) (by rw [(shift_words m h.1).2]; push_cast; ring) (by norm_num) (by omega) (by push_cast; ring)

end AsIfReal.Tgamma
