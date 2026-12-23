import AsIfReal.BesselYTop
import AsIfReal.BesselJBlocks
import AsIf.MathCore.Y0Slab

/-! `Y_0` and `Y_1` from 8 on, from their values at 8 and Bessel's equation. -/

namespace AsIfReal.BesselY
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Poly AsIf.BesselI AsIf.BesselJ AsIf.BesselY AsIfReal.Erf AsIfReal.BesselJ

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem value8 {C : Cell} {v : ℤ} (h : at8 C v = true) : |besselY C.n 8 - v/2^110| ≤ 1/2^109 := by
  simp only [at8, Bool.and_eq_true, Nat.beq_eq, Cell.wholeF_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ok, s0⟩, t7⟩, E0⟩, d⟩ := h
  have N := (cell_near ok).near 8
  have el : C.loc = ⟨C.whole.take C.m, 130, 0, C.t, C.s, C.E⟩ := by unfold Cell.loc; rw [Cell.wholeF_eq]
  rw [el, s0, t7, E0] at N
  have N := N (by norm_num)
  change |ev (C.whole.take C.m) ((2^0*8 - ((7:ℕ):ℝ))/2^0)/2^130 - besselY C.n 8/2^0| ≤ 1/2^121 at N
  rw [show ((2:ℝ)^0*8 - ((7:ℕ):ℝ))/2^0 = ((1:ℤ):ℝ) by norm_num, ev_int, pow_zero, div_one] at N
  have d := cast_natAbs_le d
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at d
  generalize ((eval (C.whole.take C.m) 1 : ℤ) : ℝ) = S at *
  generalize besselY C.n 8 = y at *
  generalize (v : ℝ) = r at *
  rw [abs_le] at N d ⊢
  constructor <;> linarith [N.1, N.2, d.1, d.2]

theorem Y0_at8 : |besselY 0 8 - y0at8/2^110| ≤ 1/2^109 := by have h := value8 at8_0; exact h
theorem Y1_at8 : |besselY 1 8 - y1at8/2^110| ≤ 1/2^109 := by have h := value8 at8_1; exact h

/-- `Y_0` from 8 on. -/
theorem Y0_far {x : ℝ} (hx : 8 ≤ x) :
    |√(π*x)*besselY 0 x - lin false (amps p0A p0B x) (amps q0A q0B x) (cos x) (sin x)| ≤ 1/2^76 := by
  refine far_lin (n := 0) (by omega) (y' := fun x => -besselY 1 x) (fun x hx => ?_) waveA0 waveB0 join0 startY0
    (Y0_at8.trans (by norm_num)) ?_ hx
  · refine ⟨hasDerivAt_Y0 hx, ?_⟩
    refine ((hasDerivAt_Y1 hx).neg).congr_deriv ?_
    push_cast; ring
  · have := Y1_at8
    push_cast
    rw [show -besselY 1 8 - -(y1at8:ℝ)/2^110 = -(besselY 1 8 - y1at8/2^110) by ring, abs_neg]
    exact this.trans (by norm_num)

/-- `-Y_1` from 8 on. -/
theorem Y1_far {x : ℝ} (hx : 8 ≤ x) :
    |√(π*x)*(-besselY 1 x) - lin true (amps p1A p1B x) (amps q1A q1B x) (cos x) (sin x)| ≤ 1/2^76 := by
  refine far_lin (n := 1) le_rfl (y := fun x => -besselY 1 x) (y' := fun x => -(besselY 0 x - besselY 1 x/x)) (fun x hx => ?_)
    waveA1 waveB1 join1 startY1 ?_ ?_ hx
  · refine ⟨(hasDerivAt_Y1 hx).neg, ?_⟩
    have d := ((hasDerivAt_Y0 hx).sub ((hasDerivAt_Y1 hx).div (hasDerivAt_id x) hx.ne')).neg
    refine d.congr_deriv ?_
    simp only [id]; push_cast; field_simp; ring
  · have := Y1_at8
    push_cast
    rw [show -besselY 1 8 - -(y1at8:ℝ)/2^110 = -(besselY 1 8 - y1at8/2^110) by ring, abs_neg]
    exact this.trans (by norm_num)
  · have h0 := Y0_at8
    have h1 := Y1_at8
    have f : |((-(y0at8 - y1at8/8) : ℤ) : ℝ)/2^110 - -(y0at8/2^110 - y1at8/2^110/8)| ≤ 1/2^110 := by
      have : -(y0at8 - y1at8/8)*8 + (y0at8*8 - y1at8) ≤ 0 ∧ -8 ≤ -(y0at8 - y1at8/8)*8 + (y0at8*8 - y1at8) := by omega
      have a : ((-(y0at8 - y1at8/8) : ℤ) : ℝ)*8 + (y0at8*8 - y1at8) ≤ 0 := by exact_mod_cast this.1
      have b : -8 ≤ ((-(y0at8 - y1at8/8) : ℤ) : ℝ)*8 + (y0at8*8 - y1at8) := by exact_mod_cast this.2
      generalize ((-(y0at8 - y1at8/8) : ℤ) : ℝ) = z at *
      rw [abs_le]
      constructor <;> linarith
    generalize ((-(y0at8 - y1at8/8) : ℤ) : ℝ)/2^110 = z at *
    generalize besselY 0 8 = a at *
    generalize besselY 1 8 = b at *
    rw [abs_le] at h0 h1 f ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, f.1, f.2]

/-! ### Positive inputs -/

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
    exact absurd p (lt_irrefl 0)
  omega

end AsIfReal.BesselY

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed Complex
open scoped Real
open AsIf.EFT.Lane (forceInt forceInt_eq)
set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- A slab that passes: 8 blocks from the input `2^23 + 2^18*j` on. -/
theorem slab_ok (first : Bool) {ds : List ℤ} (hd : Sums ds) {deep : ℕ → ℕ → Bool} {e j : ℕ} {js : List ℕ} (he : e ≤ 124) (hj : j < 32)
    (h : slab first ds deep e js = true) (jm : j ∈ js) : ∀ i < 2^18, Seen first ds (deep e) e (2^23+2^18*j+i) := by
  have d1 : 2^23+2^14 ≤ 2^23+2^14+2^18*j := by omega
  have d2 : 2^23+2^14+2^18*j + 2^15*8 ≤ 2^24+2^14 := by omega
  have d3 : 6 + 8 ≤ 60 := by omega
  have sq (k : ℕ) (hk : e+k ≤ 170) : ‖cx 400 (sqIter k (sqIter e base)) - rotor (2^k*(2^e/2^20))‖ ≤ 1/2^200 := by
    rw [sqIter_add]
    have := sqIter_near (by omega : e+k ≤ 190) base_near
    rw [show 2^(e+k)*(1/2^20 : ℝ) = 2^k*(2^e/2^20) by rw [pow_add]; ring] at this
    refine this.trans ?_
    have p : (2:ℝ)^(e+k) ≤ 2^170 := pow_le_pow_right₀ (by norm_num) hk
    calc _ ≤ (2:ℝ)^170*(8/2^400) := by
          have : (0:ℝ) ≤ 3/2^400 := by positivity
          have : (2:ℝ)^(e+k)*(8/2^400) ≤ 2^170*(8/2^400) := by gcongr
          linarith
      _ ≤ _ := by norm_num
  have hi (k : ℕ) (hk : k < 10) : ‖cx 80 ((sqList 80 10 (sqIter 14 (sqIter e base)))[k]'(by simp [sqList, hk])) - rotor (2^(14+k)*(2^e/2^20))‖ ≤ 9/4/2^80 := by
    have := sqList_near (g := 80) (n := 10) (by norm_num) hk (by norm_num) (z := sqIter 14 (sqIter e base)) (θ := 2^14*(2^e/2^20)) (e := 1/2^200)
      (fun k _ hk => by
        rw [sqIter_add, show 2^k*(2^14*(2^e/2^20) : ℝ) = 2^(14+k)*(2^e/2^20) by rw [pow_add]; ring]
        exact sq _ (by omega))
    rw [show 2^k*(2^14*(2^e/2^20) : ℝ) = 2^(14+k)*(2^e/2^20) by rw [pow_add]; ring] at this
    exact this.trans (by norm_num)
  have lo (k : ℕ) (hk : k < 14) : ‖cx 56 ((sqList 56 14 (sqIter e base))[k]'(by simp [sqList, hk])) - rotor (2^k*(2^e/2^20))‖ ≤ 9/4/2^56 := by
    have := sqList_near (g := 56) (n := 14) (by norm_num) hk (by norm_num) (z := sqIter e base) (θ := 2^e/2^20) (e := 1/2^200)
      (fun k _ hk => sq _ (by omega))
    exact this.trans (by norm_num)
  unfold slab at h
  rw [squaresF_eq, listF_eq, listF_eq] at h
  generalize sqIter e base = z at *
  have h14 := hi 0 (by norm_num)
  have h15 := hi 1 (by norm_num)
  have h18 := hi 4 (by norm_num)
  have h19 := hi 5 (by norm_num)
  have h20 := hi 6 (by norm_num)
  have h21 := hi 7 (by norm_num)
  have h22 := hi 8 (by norm_num)
  have h23 := hi 9 (by norm_num)
  clear hi
  obtain ⟨z14, z15, y0, y1, z18, z19, z20, z21, z22, z23, hH⟩ : ∃ a b c d e f g h i j,
      sqList 80 10 (sqIter 14 z) = [a, b, c, d, e, f, g, h, i, j] := by
    have lH : (sqList 80 10 (sqIter 14 z)).length = 10 := by simp [sqList]
    generalize sqList 80 10 (sqIter 14 z) = H at lH
    match H, lH with
    | [a, b, c, d, e, f, g, h, i, j], _ => exact ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩
  simp only [hH, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd] at h14 h15 h18 h19 h20 h21 h22 h23
  rw [hH] at h
  simp only [forceInt_eq] at h
  obtain ⟨sv, hsv, es⟩ := seed_ok (h := 2^e/2^20) (h14.trans (by norm_num))
  rw [es] at h
  have zs : ∀ j (hj : j < (sqList 56 14 z ++ [(z14.1 >>> 24, z14.2 >>> 24)]).length),
      ‖cx 56 (sqList 56 14 z ++ [(z14.1 >>> 24, z14.2 >>> 24)])[j] - rotor (2^(0+j)*(2^e/2^20))‖ ≤ 9/4/2^56 := by
    intro j hj
    have ls : (sqList 56 14 z).length = 14 := by simp [sqList]
    rw [Nat.zero_add]
    by_cases c : j < 14
    · rw [List.getElem_append_left (by omega)]; exact lo j c
    · have : j = 14 := by simp [ls] at hj; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [ls, Nat.sub_self, List.getElem_cons_zero]
      have := cut_near 56 24 z14.1 z14.2
      exact (norm_sub_le_norm_sub_add_norm_sub _ (cx 80 z14) _).trans ((add_le_add this h14).trans (by norm_num))
  obtain ⟨vs, hvs, ev⟩ := buildF_spec _ 0 sv (by simp [sqList]) zs hsv
  rw [show (2:ℕ)^0 = 1 by rfl, ones_one] at ev
  rw [ev, rowsF_eq, testsF_eq, List.all_eq_true] at h
  replace h := h j jm
  have turnC (b : Bool) (z x : ℤ × ℤ) (f : ℤ × ℤ → Bool) : cond b (mulF 80 z x f) (f z) = f (cond b (mulP 80 z x) z) := by
    cases b <;> simp only [Bool.cond_true, Bool.cond_false, mulF_eq]
  simp only [turnC] at h
  simp only [mulF_eq, forceNat_eq] at h
  -- the turn to the first center
  have start := turn_near (k := 0) (by norm_num) (z := z23) (w := z14) (h23.trans (by norm_num)) h14
  have step (b : Bool) (z x : ℤ × ℤ) (a c : ℝ) (k : ℕ) (hk : k ≤ 60) (hz : ‖cx 80 z - rotor a‖ ≤ (3+5*k)/2^80)
      (hx : ‖cx 80 x - rotor c‖ ≤ 9/4/2^80) : ‖cx 80 (cond b (mulP 80 z x) z) - rotor (a + cond b c 0)‖ ≤ (3+5*(k+1:ℕ))/2^80 := by
    cases b
    · simp only [Bool.cond_false, add_zero]
      refine hz.trans ?_
      gcongr; linarith
    · exact turn_near hk hz hx
  have r1 := step (Nat.testBit j 0) _ z18 _ _ _ (by norm_num) start h18
  have r2 := step (Nat.testBit j 1) _ z19 _ _ _ (by norm_num) r1 h19
  have r3 := step (Nat.testBit j 2) _ z20 _ _ _ (by norm_num) r2 h20
  have r4 := step (Nat.testBit j 3) _ z21 _ _ _ (by norm_num) r3 h21
  have r5 := step (Nat.testBit j 4) _ z22 _ _ _ (by norm_num) r4 h22
  have ang : 2^23*(2^e/2^20) + 2^14*(2^e/2^20) + cond (Nat.testBit j 0) (2^18*(2^e/2^20)) 0 + cond (Nat.testBit j 1) (2^19*(2^e/2^20)) 0 +
      cond (Nat.testBit j 2) (2^20*(2^e/2^20)) 0 + cond (Nat.testBit j 3) (2^21*(2^e/2^20)) 0 + cond (Nat.testBit j 4) (2^22*(2^e/2^20)) 0 = arg e (2^23+2^14+2^18*j) := by
    unfold arg
    push_cast
    interval_cases j <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;> ring
  rw [ang] at r5
  obtain ⟨s, hs⟩ := rootF_some (α := Bool) (Nat.shiftRight (Nat.mul (Nat.mul pi80 (2^23+2^14+2^18*j)) (Nat.add 1 (Nat.mod (Nat.add e 1) 2))) 23) 9 (2^80*3/10)
  rw [hs] at h
  have := blocks_ok first hd h15 hvs 8 (2^23+2^14+2^18*j) _ s 6 d1 d2 d3 r5 h
  intro i hi
  have := this i (by omega)
  rwa [show 2^23+2^14+2^18*j-2^14+i = 2^23+2^18*j+i by omega] at this

end AsIfReal.BesselJ
