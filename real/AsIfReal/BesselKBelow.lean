import AsIfReal.BesselKDeep

/-!
`K_0` and `e^x*K_0` from `2^-26` to 2: the errors on the ranges of `AsIf/MathCore/BesselKSeries.lean`, and the step from
an error to a rounded result that the inputs below 2 share.
-/

namespace AsIfReal.BesselK
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.Sweep (forceNat_eq)
open AsIfReal.BesselI (fit_ok fit_mono fit_dv)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The ranges -/

abbrev noZone : Zone := ⟨0, 0, 0, 0, 0, 0⟩

theorem zone_facts : ∀ j < 19, 104858 ≤ (zones.getD j noZone).k ∧ zoneEnds.getD j 0 ≤ 408 ∧
    (zones.getD j noZone).x1*2^73 ≤ ((2^cellS false (zoneEnds.getD j 0)*cellLo false (zoneEnds.getD j 0) : ℕ) : ℚ) ∧
    (((zones.getD j noZone).r = 0 ∧ (zones.getD j noZone).x1 ≤ 1) ∨
      ((zones.getD j noZone).r = 1 ∧ 1 ≤ (zones.getD j noZone).x0 ∧ (zones.getD j noZone).x1 ≤ 5/4) ∨
      ((zones.getD j noZone).r = 2 ∧ 5/4 ≤ (zones.getD j noZone).x0)) := by decide +kernel

theorem low_same : ∀ i < 408, cellS true i = cellS false i ∧ cellG true i = cellG false i ∧ cellLo true i = cellLo false i ∧
    cellHi true i = cellHi false i ∧ cellS false i = i/8 ∧ cellG false i = 20 := by decide +kernel

theorem low_g : ∀ i < 409, cellG false i = 20 := by decide +kernel

theorem low_at {i : ℕ} (hi : i < 409) (m : ℕ) : at' false i m = ((2^cellS false i*m : ℕ) : ℝ)/2^73 := by
  unfold at' wid; rw [low_g i hi]; push_cast; rw [show (2:ℝ)^73 = 2^53*2^20 by norm_num]; field_simp

theorem low_bounds : ∀ i < 408, 192 ≤ i → 2^47 ≤ 2^cellS false i*cellLo false i := by decide +kernel

/-- The range of a cell, with its bound of the values from below. -/
theorem zone_of {i m : ℕ} (i1 : 192 ≤ i) (i2 : i < 408) (m1 : cellLo false i ≤ m) (m2 : m < cellHi false i) :
    zoneOk (zoneOf i) = true ∧ ((zoneOf i).x0:ℝ) ≤ at' false i m ∧ at' false i m ≤ (zoneOf i).x1 ∧ Range (zoneOf i).r (at' false i m) ∧
      ((zoneOf i).k:ℝ)/2^20 ≤ besselK 0 (at' false i m) ∧ 0.1 ≤ besselK 0 (at' false i m) := by
  have z := in_zones i i2 i1
  simp only [inZone, Bool.and_eq_true, decide_eq_true_eq] at z
  obtain ⟨⟨z1, z2⟩, z3⟩ := z
  have ok := List.all_eq_true.mp zones_ok (zoneNo i) (List.mem_range.mpr z1)
  have en := List.all_eq_true.mp ends_ok (zoneNo i) (List.mem_range.mpr z1)
  obtain ⟨f1, f2, f3, f4⟩ := zone_facts (zoneNo i) z1
  change zoneOk (zoneOf i) = true at ok
  change endOk _ (zoneOf i).k = true at en
  change 104858 ≤ (zoneOf i).k at f1
  change (zoneOf i).x1*2^73 ≤ _ at f3
  change ((zoneOf i).r = 0 ∧ (zoneOf i).x1 ≤ 1) ∨ ((zoneOf i).r = 1 ∧ 1 ≤ (zoneOf i).x0 ∧ (zoneOf i).x1 ≤ 5/4) ∨
    ((zoneOf i).r = 2 ∧ 5/4 ≤ (zoneOf i).x0) at f4
  generalize zoneEnds.getD (zoneNo i) 0 = e at *
  generalize zoneOf i = z at *
  have P : (0:ℝ) < 2^73 := by positivity
  have x1 : (z.x0:ℝ) ≤ at' false i m := by
    rw [low_at (by omega), le_div_iff₀ P]
    have z2 : (z.x0:ℝ)*2^73 ≤ ((2^cellS false i*cellLo false i : ℕ) : ℝ) := by exact_mod_cast z2
    exact z2.trans (by exact_mod_cast Nat.mul_le_mul_left _ m1)
  have x2 : at' false i m ≤ z.x1 := by
    rw [low_at (by omega), div_le_iff₀ P]
    have z3 : ((2^cellS false i*cellHi false i : ℕ) : ℝ) ≤ (z.x1:ℝ)*2^73 := by exact_mod_cast z3
    exact le_trans (by exact_mod_cast Nat.mul_le_mul_left _ m2.le) z3
  have x3 : (z.x1:ℝ) ≤ at' false e (cellLo false e) := by
    rw [low_at (by omega), le_div_iff₀ P]
    exact_mod_cast f3
  have x0 : 0 < at' false i m := at_pos (by rw [Bool.cond_false]; omega) m1
  have K : (z.k:ℝ)/2^20 ≤ besselK 0 (at' false i m) := by
    have he : e < cond false 816 520 := by rw [Bool.cond_false]; omega
    have c := cell_line (v := false) (n := 0) (by norm_num) he le_rfl (by
      have : ∀ e < 520, cellLo false e ≤ cellHi false e := by decide +kernel
      exact this e he)
    have a := Y_anti (v := false) (n := 0) (by norm_num) x0 (x2.trans x3)
    have p := Y_pos false (n := 0) (by norm_num) (x0.trans_le (x2.trans x3))
    rw [Y_plain, Y_plain] at a
    rw [Y_plain, Erf.ev_int] at c
    rw [Y_plain] at p
    simp only [endOk, cellLineI_eq, forceNat_eq, Arc.evalI_eq, decide_eq_true_eq] at en
    generalize Poly.eval (cellLine false 0 e) ((cellLo false e:ℤ)-(cellO false e:ℤ)) = S at *
    have PU : (0:ℝ) < 2^(lineU false 0 e) := by positivity
    have en : (z.k:ℝ)*2^(lineU false 0 e)*(2^30+1) ≤ 2^50*S := by exact_mod_cast en
    have en : (z.k:ℝ)*(2^30+1)/2^50 ≤ S/2^(lineU false 0 e) := by
      rw [le_div_iff₀ PU, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    refine le_trans ?_ a
    generalize (S:ℝ)/2^(lineU false 0 e) = s at *
    generalize besselK 0 (at' false e (cellLo false e)) = y at *
    have k0 : (0:ℝ) ≤ z.k := Nat.cast_nonneg _
    have := (abs_le.mp c).2
    norm_num at *; linarith
  refine ⟨ok, x1, x2, ?_, K, le_trans ?_ K⟩
  · rcases f4 with ⟨r, h⟩ | ⟨r, h, h'⟩ | ⟨r, h⟩
    · have h : (z.x1:ℝ) ≤ 1 := by exact_mod_cast h
      exact .inl ⟨r, x2.trans h⟩
    · have h : (1:ℝ) ≤ z.x0 := by exact_mod_cast h
      have h' : (z.x1:ℝ) ≤ ((5/4 : ℚ) : ℝ) := Rat.cast_le.mpr h'
      exact .inr (.inl ⟨r, h.trans x1, x2.trans (h'.trans (by norm_num))⟩)
    · have h : ((5/4 : ℚ) : ℝ) ≤ (z.x0:ℝ) := Rat.cast_le.mpr h
      exact .inr (.inr ⟨r, le_trans (by norm_num) (h.trans x1)⟩)
  · have f1 : (104858:ℝ) ≤ z.k := by exact_mod_cast f1
    rw [le_div_iff₀ (by positivity)]; linarith

theorem lnA_bounds {r : ℕ} {x Λ : ℝ} (h : Range r x) (h0 : 0 ≤ Λ) (h1 : Λ ≤ 100) :
    1/2^40 ≤ (lnA r).1*Λ + (lnA r).2 ∧ (lnA r).1*Λ + (lnA r).2 ≤ 2^10 := by
  obtain ⟨v1, -, v3, -, v5, -⟩ := ln_values
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [v1]; push_cast; constructor <;> norm_num <;> linarith
  · rw [v3]; push_cast; constructor <;> norm_num <;> linarith
  · rw [v5]; push_cast; constructor <;> norm_num <;> linarith

/-- The error `δ` of the pair and the sizes `T` in the last sum. -/
theorem near0_value {z : Zone} (ok : zoneOk z = true) {a : BitVec 32} (a0 : 0x32800000 ≤ a.toNat) (a1 : a.toNat < 0x40000000)
    (lo : (z.x0:ℝ) ≤ real a) (hi : real a ≤ z.x1) (h : Range z.r (real a)) (k : (z.k:ℝ)/2^20 ≤ besselK 0 (real a))
    (k1 : 0.1 ≤ besselK 0 (real a)) : ∃ δ T : ℝ, 0 ≤ T ∧ T ≤ 300*besselK 0 (real a) ∧ δ ≤ 1000*besselK 0 (real a) ∧
      |dv (near0 a) - besselK 0 (real a)| ≤ δ/2^48 ∧ Fit (besselK 0 (real a)*(1+1/2^19) + T/2^10) (near0 a) ∧
      δ ≤ (z.kp-1/2)*besselK 0 (real a) ∧
      1.001*δ + 6.1*(T/2^10) ≤ (z.ks-1/2-6.11-cond (Nat.beq z.r 0) 22 27)*besselK 0 (real a) := by
  simp only [zoneOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := ok
  have h1 : (0:ℝ) ≤ z.x0 := by exact_mod_cast h1
  have h4 : ((1/2 : ℚ) : ℝ) ≤ (trailI z).lo := Rat.cast_le.mpr h4
  have h5 : ((1/2 : ℚ) : ℝ) ≤ (trailI z).fit := Rat.cast_le.mpr h5
  have h6 : ((trailI z).fit : ℝ) ≤ 3 := by exact_mod_cast h6
  have h7 : ((trailR z).fit : ℝ) ≤ 1 := by exact_mod_cast h7
  have h10 : (z.kp:ℝ) ≤ 1000 := by exact_mod_cast h10
  rw [show ((1/2 : ℚ) : ℝ) = 1/2 by norm_num] at h4 h5
  have fa := code_fin (a := a) (by omega)
  have x0 : 1/2^26 ≤ real a := by
    have := value_le.mpr a0
    rw [marks_low.1] at this
    have : ((2^123 : ℕ) : ℝ) ≤ value AsIf.EFT.Lane.F.n a.toNat := by exact_mod_cast this
    rw [Atan.real_of_code (by omega), le_div_iff₀ (by positivity)]
    push_cast at this; norm_num at *; linarith
  have x2 : real a < 2 := by
    have := (BesselI.real_ge (a := a) (by omega) (c := 0x40000000) (v := 2) (by decide +kernel)).not.mp (by omega)
    push_cast at this; exact not_le.mp this
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = -log (real a/2) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by
    have := log_nonpos (by positivity : 0 ≤ real a/2) (by linarith)
    linarith
  have Λ1 : Λ ≤ 100 := by
    have g := log_le_log (by positivity) (show 1/2^27 ≤ real a/2 by norm_num at *; linarith)
    rw [one_div, log_inv, log_pow] at g
    have := Real.log_two_lt_d9
    push_cast at g; linarith
  obtain ⟨L, l⟩ := ln_near (by omega) a1 h hΛ
  obtain ⟨⟨I1, I2, I3⟩, R1, R2, R3⟩ := zone_polys fa (le_trans (by norm_num) x0) x2.le h1 lo hi h2 h3
  obtain ⟨A0, A1⟩ := lnA_bounds h Λ0 Λ1
  have G0 : (0:ℝ) ≤ (trailR z).fit := (abs_nonneg _).trans R1.big
  obtain ⟨j, J⟩ := join_near L I1 R1 Λ0 l I2 R2 A0 A1 h5 h6 G0 h7
  have K : besselK 0 (real a) = ser cr0 (real a^2/4) + Λ*besselI 0 (real a) := by rw [K0_series xp, hΛ]; ring
  rw [← K] at j J
  have u1 := under_sound h9 Λ0 I3 R3 h4 K k
  have u2 := under_sound h11 Λ0 I3 R3 h4 K k
  have u3 := under_sound h12 Λ0 I3 R3 h4 K k
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (trailR z).fit + ((lnA z.r).1*Λ + (lnA z.r).2)*(trailI z).fit*(1+1/2^19) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (errR (trailR z) : ℝ) + (trailI z).fit*(1+1/2^19)*((lnE z.r).1*Λ + (lnE z.r).2) + Λ*(errI (trailI z) : ℝ) +
    97/16*(((lnA z.r).1*Λ + (lnA z.r).2)*(trailI z).fit) + 193/64*T := ⟨_, rfl⟩
  have eT : ((sumT z.r (trailI z) (trailR z)).1:ℝ)*Λ + (sumT z.r (trailI z) (trailR z)).2 = T := by
    rw [hT]; unfold sumT; push_cast; ring
  have eδ : ((sumE z.r (trailI z) (trailR z)).1:ℝ)*Λ + (sumE z.r (trailI z) (trailR z)).2 = δ := by
    rw [hδ, hT]; unfold sumE sumT; push_cast; ring
  rw [← hT] at j J
  rw [← hδ] at j
  rw [eT] at u1
  rw [eδ] at u2
  have T0 : 0 ≤ T := by
    have : 0 ≤ ((lnA z.r).1*Λ + (lnA z.r).2)*(trailI z).fit*(1+1/2^19) := by
      have : (0:ℝ) ≤ (lnA z.r).1*Λ + (lnA z.r).2 := le_trans (by positivity) A0
      positivity
    linarith
  have k0 : 0 < besselK 0 (real a) := by linarith
  have u2 : δ ≤ (z.kp-1/2)*besselK 0 (real a) := by refine u2.trans (le_of_eq ?_); push_cast; ring
  have δ1 : δ ≤ 1000*besselK 0 (real a) := u2.trans (mul_le_mul_of_nonneg_right (by linarith) k0.le)
  refine ⟨δ, T, T0, u1.trans (le_of_eq (by push_cast; ring)), δ1, j, fit_mono J ?_, u2, ?_⟩
  · rw [abs_of_pos k0]
    have p : (errR (trailR z) : ℝ) + (trailI z).fit*(1+1/2^19)*((lnE z.r).1*Λ + (lnE z.r).2) + Λ*(errI (trailI z) : ℝ) +
      97/16*(((lnA z.r).1*Λ + (lnA z.r).2)*(trailI z).fit) ≤ δ := by rw [hδ]; linarith
    generalize (errR (trailR z) : ℝ) + (trailI z).fit*(1+1/2^19)*((lnE z.r).1*Λ + (lnE z.r).2) + Λ*(errI (trailI z) : ℝ) +
      97/16*(((lnA z.r).1*Λ + (lnA z.r).2)*(trailI z).fit) = q at *
    generalize besselK 0 (real a) = y at *
    clear hT hδ eT eδ u1 u3 K j J l L I1 I2 I3 R1 R2 R3
    norm_num at *; linarith
  · refine le_trans (le_of_eq ?_) (u3.trans (le_of_eq ?_))
    · rw [← eδ, ← eT]; push_cast; ring
    · cases Nat.beq z.r 0
      · simp only [Bool.cond_false]; push_cast; ring
      · simp only [Bool.cond_true]; push_cast; ring

/-- The number that the code rounds, for `K_0` and for `e^x*K_0`. -/
theorem zone_value {i m : ℕ} (i1 : 192 ≤ i) (i2 : i < 408) (m1 : cellLo false i ≤ m) (m2 : m < cellHi false i) {a : BitVec 32}
    (w : cellWord false i m = a) :
    (∃ V, Nearest V (fadd (near0 a).hi (near0 a).lo) ∧ |V - Y false 0 (real a)| ≤ ((kapNear false i : ℕ)-1/2)/2^48*Y false 0 (real a)) ∧
    ∃ V, Nearest V (nearOut (near0 a) a) ∧ |V - Y true 0 (real a)| ≤ ((kapNear true i : ℕ)-1/2)/2^48*Y true 0 (real a) := by
  obtain ⟨w1, w2, w3⟩ := word_real (v := false) (by rw [Bool.cond_false]; omega) m1 m2
  rw [w] at w1 w2 w3
  obtain ⟨ok, x1, x2, r, k, k1⟩ := zone_of i1 i2 m1 m2
  rw [← w3] at x1 x2 r k k1
  obtain ⟨-, -, -, -, s, g⟩ := low_same i i2
  obtain ⟨f1, f2, -⟩ := cell_facts false i (by rw [Bool.cond_false]; omega)
  rw [s, g] at w1
  have a0 : 0x32800000 ≤ a.toNat := by omega
  have a1 : a.toNat < 0x40000000 := by omega
  obtain ⟨δ, T, T0, T1, δ1, e, F, g1, g2⟩ := near0_value ok a0 a1 x1 x2 r k k1
  have κ (v : Bool) : kapNear v i = cond v (zoneOf i).ks (zoneOf i).kp := by
    unfold kapNear; rw [show Nat.blt i 192 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false]
  rw [κ, κ, Bool.cond_true, Bool.cond_false, Y_plain, Y_scaled]
  have k3 : besselK 0 (real a) ≤ 105 := by
    obtain ⟨b1, -, b2, -⟩ := tiny0_value (a := 0x327fffff#32) (by decide) (by decide)
    have x0 : 1/2^26 ≤ real a := by
      have := value_le.mpr a0
      rw [marks_low.1] at this
      have : ((2^123 : ℕ) : ℝ) ≤ value AsIf.EFT.Lane.F.n a.toNat := by exact_mod_cast this
      rw [Atan.real_of_code (by omega), le_div_iff₀ (by positivity)]
      push_cast at this; norm_num at *; linarith
    have p : 0 < real 0x327fffff#32 := lt_of_lt_of_le (by positivity) (word_low (by decide) (by decide))
    have := Y_anti (v := false) (n := 0) (by norm_num) p (b1.trans x0)
    rw [Y_plain, Y_plain] at this
    exact this.trans b2
  have x2' : real a ≤ 2 := by
    have := (BesselI.real_ge (a := a) (by omega) (c := 0x40000000) (v := 2) (by decide +kernel)).not.mp (by omega)
    push_cast at this; exact (not_le.mp this).le
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) (word_low (by omega) (by omega))
  generalize zoneOf i = z at *
  generalize near0 a = v at *
  generalize besselK 0 (real a) = y at *
  have y0 : 0 < y := by linarith
  obtain ⟨e1, e2⟩ := abs_le.mp e
  constructor
  · refine ⟨dv v, BesselI.sum_nearest F.hi F.lo (by norm_num at *; linarith), e.trans ?_⟩
    rw [div_mul_eq_mul_div]; gcongr
  · have lowpart := (abs_le.mp F.small).2
    have d : dv v = real v.hi + real v.lo := rfl
    have go {q : ℕ} (q7 : q ≤ 7) (xq : real a ≤ 2^q) (c : (17+5*(2:ℝ)^q) ≤ cond (Nat.beq z.r 0) 22 27) :
        ∃ V, Nearest V (nearOut v a) ∧ |V - exp (real a)*y| ≤ ((z.ks:ℝ)-1/2)/2^48*(exp (real a)*y) := by
      have fb : finite (fneg a) := finite_neg w2
      have rb : real (fneg a) = -real a := real_neg a
      obtain ⟨V, N, h⟩ := BesselI.near_core (v := v) (a := fneg a) (A := y*(1+1/2^19) + T/2^10) (δ := δ) (Y := y) (e := q) fb
        (by rw [rb, abs_neg, abs_of_pos xp]; exact xq) q7 F (by norm_num at *; linarith) (by norm_num at *; linarith)
        (by norm_num at *; linarith) y0 e
      rw [rb, neg_neg] at h
      have nn : fneg (fneg a) = a := by
        change (a ^^^ 0x80000000#32) ^^^ 0x80000000#32 = a
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      refine ⟨V, ?_, h.trans ?_⟩
      · unfold BesselI.nearOut at N; rw [nn] at N; exact N
      · have c := mul_le_mul_of_nonneg_right c y0.le
        rw [show ((z.ks:ℝ)-1/2)/2^48*(exp (real a)*y) = exp (real a)*(((z.ks:ℝ)-1/2)*y)/2^48 by ring]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (by positivity)
        rw [show ((z.ks:ℝ)-1/2-6.11-cond (Nat.beq z.r 0) 22 27)*y = ((z.ks:ℝ)-1/2)*y - 6.11*y - cond (Nat.beq z.r 0) 22 27*y by ring] at g2
        generalize cond (Nat.beq z.r 0) (22:ℝ) 27*y = p at *
        generalize ((z.ks:ℝ)-1/2)*y = p' at *
        generalize (17+5*(2:ℝ)^q)*y = p'' at *
        norm_num at *; linarith
    rcases r with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩
    · exact go (q := 0) (by norm_num) (by simpa using h) (by rw [r]; norm_num [Nat.beq])
    · exact go (q := 1) (by norm_num) (by simpa using x2') (by rw [r]; norm_num [Nat.beq])
    · exact go (q := 1) (by norm_num) (by simpa using x2') (by rw [r]; norm_num [Nat.beq])

/-! ### From the error to the result -/

theorem kap_near (v : Bool) : ∀ i < 408, 1 ≤ kapNear v i ∧ kapNear v i ≤ 2^20 := by cases v <;> decide +kernel

/-- An input from `2^-50` to 2, for the code of its range. -/
theorem below_nearest {v : Bool} {i m : ℕ} {hard : List (BitVec 32)} {run : BitVec 32 → (BitVec 32 → Bool) → Bool}
    {code : BitVec 32 → BitVec 32} {l : List Piece} (sound : ∀ a k, run a k = true → k (code a) = true) (i2 : i < 408)
    (C : clear v (kapNear v i) 0 i l = true) (R : runs v 0 i hard.contains run l = true) (m1 : cellLo v i ≤ m) (m2 : m < cellHi v i)
    {a : BitVec 32} (w : cellWord v i m = a) (nt : a ∉ hard) {V : ℝ} (N : Nearest V (code a))
    (near : |V - Y v 0 (real a)| ≤ ((kapNear v i : ℕ)-1/2)/2^48*Y v 0 (real a)) : Nearest (Y v 0 (real a)) (code a) := by
  have hi : i < cond v 816 520 := by cases v <;> [rw [Bool.cond_false]; rw [Bool.cond_true]] <;> omega
  obtain ⟨-, -, w3⟩ := word_real hi m1 m2
  rw [w] at w3
  rw [w3] at near ⊢
  obtain ⟨k1, k2⟩ := kap_near v i i2
  obtain ⟨u, hu, ul, uh, h⟩ := sweep (t := 0) (by norm_num) hi k1 k2 C (f := fun j => Y v 0 (at' v i j))
    (fun h1 h2 => Y_anti (by norm_num) (at_pos hi h1) (at_mono v i h2))
    (fun j hj => by
      rw [_root_.sub_self, abs_zero]
      have := Y_pos v (n := 0) (by norm_num) (at_pos hi hj)
      positivity) (.inl rfl) m1 m2
  rcases h with skip | h
  · have r := runs_nearest sound (by norm_num) hi R hu skip uh m1 m2.le
      (by rw [w, ← Bool.not_eq_true, List.contains_iff_mem]; exact nt)
    rwa [w] at r
  · simpa using h (V := V) near (by simpa using N)

/-! ### All functions -/

theorem positive_word {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : 0 < x.toNat ∧ x.toNat < 0x7f800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have c := val_code x
  have p : 0 < val x := by
    unfold real at pos
    have := (div_pos_iff_of_pos_right (show (0:ℝ) < 2^149 by positivity)).mp pos
    exact_mod_cast this
  have s : x.toNat < 2^31 := by
    by_contra h
    have := c.2.2 (by omega)
    omega
  have n : x.toNat ≠ 0 := fun h => by
    have : x = 0#32 := BitVec.eq_of_toNat_eq h
    rw [this, show val 0#32 = 0 by decide +kernel] at p
    exact absurd p (lt_irrefl _)
  omega

theorem nan_sum {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : fadd x x = 0x7fc00000#32 := by
  have nan : Fused.read AsIf.EFT.Lane.F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

end AsIfReal.BesselK
