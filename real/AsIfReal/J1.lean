import AsIfReal.BesselJTop
import AsIfReal.BesselYFar
import AsIfReal.Sqrt1pm1
import AsIf.MathCore.BesselYTab
import AsIf.MathCore.J1All

/-!
**The C function `as_if_j1f_cr` rounds the Bessel function `J_1` correctly for every binary32 input.**
`besselJ` is defined in `BesselJ.lean` by its power series, and `besselJ_equation` is its differential equation.
-/

namespace AsIfReal.J1
open Real
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.J1 Softsign AsIfReal.Erf AsIfReal.BesselJ
open AsIfReal.BesselI (code_parts rat_le)
open AsIf.Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The code below 8 -/

theorem words : real 0x40000000#32 = 2 ∧ real 0x40b00000#32 = 11/2 ∧ real 0x41000000#32 = 8 ∧ real 0x39000000#32 = 1/2^13 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x40b00000#32 = 11*2^148 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x41000000#32 = 2^152 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x39000000#32 = 2^136 by decide +kernel]; norm_num

theorem fit_square : (203/100*(199/250) + 5531/1000 + ((36275447042044225020723200001+2^30 : ℕ):ℚ)/2^101 : ℚ) ≤ (8:ℕ) := by norm_num

/-- The code of the segment `s` against the exact function. -/
theorem part_near : ∀ (s : ℕ) {x : W}, [956301312, 1073741825, 1085276161, 1090519040].getD s (2^32) ≤ x.toNat →
    x.toNat < [956301312, 1073741825, 1085276161, 1090519040].getD (s+1) 0 → finite x →
    main x = fadd (part s x).hi (part s x).lo ∧ 1 ≤ (seg s).a ∧ finite (part s x).hi ∧ finite (part s x).lo ∧
      |dv (part s x) - besselJ 1 (real x)| ≤ (((seg s).a:ℝ) - 1)/2^60 + (seg s).b*|real x - ((seg s).z:ℝ)/2^149|/2^48
  | 0, x, lo, hi, fx => by
    change 956301312 ≤ x.toNat at lo
    change x.toNat < 1073741825 at hi
    have x0 : 1/2^13 ≤ real x := words.2.2.2 ▸ word_le (a := 0x39000000#32) (by change 956301312 ≤ _; omega) (by omega)
    have x2 : real x ≤ 2 := words.1 ▸ word_le (b := 0x40000000#32) (by change _ ≤ 1073741824; omega) (by decide)
    obtain ⟨f1, f2, e⟩ := oddOf_near square_ok (b := 8) (by exact_mod_cast fit_square) (by decide) (by decide) fx (le_trans (by norm_num) x0) x2
    refine ⟨by unfold main; rw [ule_t (by change _ ≤ 1073741824; omega), cond_t], by decide, f1, f2, e.trans (le_of_eq ?_)⟩
    change ((8:ℕ):ℝ)*real x/2^48 = (((1:ℕ):ℝ) - 1)/2^60 + ((8:ℕ):ℝ)*|real x - ((0:ℕ):ℝ)/2^149|/2^48
    rw [Nat.cast_one, _root_.sub_self, zero_div, zero_add, Nat.cast_zero, zero_div, _root_.sub_zero, abs_of_nonneg (le_trans (by positivity) x0)]
  | 1, x, lo, hi, fx => by
    change 1073741825 ≤ x.toNat at lo
    change x.toNat < 1085276161 at hi
    have x2 : 2 ≤ real x := words.1 ▸ word_le (a := 0x40000000#32) (by change 1073741824 ≤ _; omega) (by omega)
    have x4 : real x ≤ 11/2 := words.2.1 ▸ word_le (b := 0x40b00000#32) (by change _ ≤ 1085276160; omega) (by decide)
    obtain ⟨g, m, g1, g2, -, -, -, eg, -, r, -⟩ := code_parts (a := x) (by omega) (by omega)
    have g22 : g ≤ 22 := by omega
    refine ⟨by unfold main; rw [ule_f (by change 1073741824 < _; omega), cond_f, ule_t (by change _ ≤ 1085276160; omega), cond_t], by decide, ?_⟩
    have x0' : 0 ≤ real x := by linarith
    have x8' : real x ≤ 8 := by norm_num [-abs_nonneg] at *; linarith
    refine around (jLocal_near (n := 1) (by omega)) zero1 fit1 tab1 (by decide) (by decide) (by decide) fx x0' x8' (jLocal_range 1 _ x0' x8') (k := (m*2^(22-g) : ℕ)) ?_ (by decide) ?_ ?_ ?_
    · rw [r]; push_cast
      rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, show 22-g+g = 22 by omega]
    · rw [show (seg 1).z = 2734396752553161702250123972581732699290468352 from rfl]; norm_num [-abs_nonneg] at *; linarith
    · rw [show (seg 1).z = 2734396752553161702250123972581732699290468352 from rfl]; norm_num [-abs_nonneg] at *; linarith
    · have : |real x - ((2734396752553161702250123972581732699290468352:ℕ):ℝ)/2^149| ≤ 1.832 := by
        rw [abs_le]; constructor <;> norm_num at * <;> linarith
      rw [show (seg 1).z = 2734396752553161702250123972581732699290468352 from rfl]; norm_num [-abs_nonneg] at *; linarith
  | 2, x, lo, hi, fx => by
    change 1085276161 ≤ x.toNat at lo
    change x.toNat < 1090519040 at hi
    have x4 : 11/2 ≤ real x := words.2.1 ▸ word_le (a := 0x40b00000#32) (by change 1085276160 ≤ _; omega) (by omega)
    have x8 : real x ≤ 8 := words.2.2.1 ▸ word_le (b := 0x41000000#32) (by change _ ≤ 1090519040; omega) (by decide)
    obtain ⟨g, m, g1, g2, -, -, -, eg, -, r, -⟩ := code_parts (a := x) (by omega) (by omega)
    have g21 : g ≤ 21 := by omega
    refine ⟨by unfold main; rw [ule_f (by change 1073741824 < _; omega), cond_f, ule_f (by change 1085276160 < _; omega), cond_f,
      ult_t (by change _ < 1090519040; omega), cond_t], by decide, ?_⟩
    have x0' : 0 ≤ real x := by norm_num [-abs_nonneg] at *; linarith
    have x8' : real x ≤ 8 := x8
    refine around (jLocal_near (n := 1) (by omega)) zero2 fit2 tab2 (by decide) (by decide) (by decide) fx x0' x8' (jLocal_range 1 _ x0' x8') (k := (m*2^(21-g) : ℕ)) ?_ (by decide) ?_ ?_ ?_
    · rw [r]; push_cast
      rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, show 21-g+g = 21 by omega]
    · rw [show (seg 2).z = 5006489943736515331257400678180452163932651520 from rfl]; norm_num [-abs_nonneg] at *; linarith
    · rw [show (seg 2).z = 5006489943736515331257400678180452163932651520 from rfl]; norm_num [-abs_nonneg] at *; linarith
    · have : |real x - ((5006489943736515331257400678180452163932651520:ℕ):ℝ)/2^149| ≤ 1.516 := by
        rw [abs_le]; constructor <;> norm_num at * <;> linarith
      rw [show (seg 2).z = 5006489943736515331257400678180452163932651520 from rfl]; norm_num [-abs_nonneg] at *; linarith
  | s+3, x, _, hi, _ => by
    have : x.toNat < 0 := hi
    omega

/-- The exact value at `2^-11` is `2^-12*(1 - 2^-25 + 2^-48/12 - ...)`, just above the midpoint below `2^-12`. -/
theorem tie_power : Rounds (besselJ 1 (real 0x3a000000#32)) 0x39800000#32 := by
  have r : real 0x3a000000#32 = 1/2^11 := by unfold real; rw [show val 0x3a000000#32 = 2^138 by decide +kernel]; norm_num
  have h := BesselI.F_near 1 3 (z := -(1/2^24)) (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num)
  have e : besselJ 1 (real 0x3a000000#32) = 1/2^12*BesselI.F 1 (-(1/2^24)) := by
    rw [besselJ_eq, pow_one, r, show -((1/2^11:ℝ)^2/4) = -(1/2^24) by norm_num]; ring
  rw [e]
  generalize BesselI.F 1 (-(1/2^24)) = V at h ⊢
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial] at h
  rw [abs_neg, abs_of_pos (show (0:ℝ) < 1/2^24 by norm_num)] at h
  norm_num at h
  have h := abs_le.mp h
  have c1 : cut 0x397fffff = 1/2^12 - 1/2^37 := by
    unfold cut
    rw [show mid 0x397fffff = 2^138-2^113 by decide +kernel, Nat.cast_sub (by norm_num)]
    norm_num
  have c2 : cut 0x39800000 = 1/2^12 + 1/2^36 := by
    unfold cut
    rw [show mid 0x39800000 = 2^138+2^114 by decide +kernel]
    norm_num
  refine .inl ⟨by linarith [h.1], nearest_between (by decide) (by decide) (show cut 0x397fffff < _ from ?_) (show _ < cut 0x39800000 from ?_)⟩
  · rw [c1]; norm_num; linarith [h.1]
  · rw [c2]; norm_num; linarith [h.2]

/-- **A tie.** The pair of the code lies exactly between two binary32 numbers, and its rounded sum is the result of the list. -/
theorem tie_rounds {l : List W} (hl : l ∈ tiesJ1) : Rounds (besselJ 1 (real (l.getD 0 0))) (main (l.getD 0 0)) := by
  have b : 956301312 ≤ (l.getD 0 0).toNat ∧ (l.getD 0 0).toNat < 1090519040 ∧ finite (l.getD 0 0) ∧
      [956301312, 1073741825, 1085276161, 1090519040].getD (segOf (l.getD 0 0)) (2^32) ≤ (l.getD 0 0).toNat ∧
      (l.getD 0 0).toNat < [956301312, 1073741825, 1085276161, 1090519040].getD (segOf (l.getD 0 0)+1) 0 := by
    revert l; decide
  obtain ⟨-, b2, fx, c1, c2⟩ := b
  obtain ⟨e, -⟩ := part_near _ c1 c2 fx
  obtain ⟨_, _, d, k⟩ := run_sound _ (ties_ok l hl)
  rw [e, AsIf.BesselY.tie_word d k]
  rcases List.mem_cons.mp hl with rfl | hl
  · exact tie_power
  · exact lowOk_rounds (jLocal_near (by omega)) (show 4 ≤ 21 by norm_num) (jLocal_range 1) ties_low hl b2

theorem below {x : W} (lo : 0x39000000 ≤ x.toNat) (hi : x.toNat < 0x41000000) (tab : ∀ l ∈ ASIF_HARD_J1, l.getD 0 0 ≠ x) :
    Rounds (besselJ 1 (real x)) (main x) := by
  by_cases tie : ∃ l ∈ tiesJ1, l.getD 0 0 = x
  · obtain ⟨l, hl, rfl⟩ := tie
    exact tie_rounds hl
  obtain ⟨i, z, hz, m, m1, m2, r, fx, w, c1, c2⟩ := zone_place zones_ok lo hi (by norm_num) (by norm_num)
  obtain ⟨l, G⟩ := all_good i z hz
  obtain ⟨e, a1, f1, f2, near⟩ := part_near z.seg c1 c2 fx
  rw [e]
  rw [r] at near ⊢
  exact zone_rounds G (jLocal_near (by omega)) f1 f2 m1 m2 a1 (by rw [show (jLocal 1).E = 0 from rfl, pow_zero, mul_one]; exact near)
    (fun k h => run_sound _ (w ▸ h)) fun l hl q =>
      (List.mem_append.mp hl).elim (fun h => tab l h (q.trans w.symm)) (fun h => tie ⟨l, h, q.trans w.symm⟩)

/-! ### From 8 on -/

theorem far1 : ∀ x, 8 ≤ x → |√(π*x)*besselJ 1 x - sgn false true*lin (false == true) (amps p1A p1B x) (amps q1A q1B x) (cos x) (sin x)| ≤ 1/2^76 :=
  fun x hx => by
    change |√(π*x)*besselJ 1 x - 1*lin false _ _ _ _| ≤ _
    rw [one_mul]
    exact J1_far hx

theorem main_far {x : W} (h : 0x41000000 ≤ x.toNat) : main x = farN false 1 x := by
  unfold main
  rw [ule_f (by change 1073741824 < _; omega), cond_f, ule_f (by change 1085276160 < _; omega), cond_f,
    ult_f (by change 1090519040 ≤ _; omega), cond_f]

/-- What the slabs say about each input. -/
theorem seen {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) : Seen (false == true) (AsIf.BesselJ.cut e ds1) (Run.deepN false 1 hardsFar e) e M := by
  obtain ⟨p, hp, i, hi, rfl⟩ : ∃ p < 32, ∃ i < 2^18, M = 2^23+2^18*p+i := ⟨(M-2^23)/2^18, by omega, (M-2^23)%2^18, by omega, by omega⟩
  obtain ⟨K, K0, c⟩ := AsIf.J1.swept e he p hp
  obtain ⟨V, hV, h⟩ := slab_ok false (sums1 e he) he hp (c _ (Nat.mod_lt (2^23+2^18*p+i) K0)) (List.mem_singleton_self p) i hi
  exact ⟨V, hV, h.imp id share_one⟩

/-- The code from 8 on. -/
theorem from8 {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (tab : ∀ l ∈ ASIF_HARD_J1, l.getD 0 0 ≠ x) :
    Rounds (besselJ 1 (real x)) (main x) := by
  rw [main_far lo]
  by_cases t : ∃ l ∈ farTies, l.getD 0 0 = x
  · obtain ⟨l, hl, rfl⟩ := t
    rw [farTies_code l hl]
    exact hardOk_rounds exact_ok1 far1 farTies_exact hl lo
  · exact far_one far1 (fun e he M h0 h1 => seen he h0 h1) lo hi fun l hl q => (List.mem_append.mp hl).elim (fun h => t ⟨l, h, q⟩) (fun h => tab l h q)

/-! ### Below `2^-13` -/

/-- `J_1 t` lies between `t/2*(1-t^2/4)` and `t/2`. -/
theorem half_near {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1/2^13) : t/2*(1-t^2/4) ≤ besselJ 1 t ∧ besselJ 1 t < t/2 := by
  have sq : t^2/4 ≤ 1/2^28 := by
    calc t^2/4 ≤ (1/2^13)^2/4 := by gcongr
      _ = _ := by norm_num
  have p : 0 < t^2/4 := by positivity
  have h := BesselI.F_near 1 2 (z := -(t^2/4)) (by rw [abs_neg, abs_of_pos p]; norm_num [-abs_nonneg] at *; linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial] at h
  rw [abs_neg, abs_of_pos p] at h
  norm_num at h
  have h := abs_le.mp h
  have q : (t^2/4)^2 ≤ 1/2^28*(t^2/4) := by rw [pow_two]; gcongr
  rw [besselJ_eq, pow_one]
  constructor
  · gcongr; norm_num [-abs_nonneg] at *; linarith [h.1]
  · refine mul_lt_of_lt_one_right (by positivity) ?_
    norm_num [-abs_nonneg] at *; linarith [h.2]

/-- The exponent minus one is half of the number. -/
theorem half_word {a y : W} (lo : 0x1000000 ≤ a.toNat) (hi : a.toNat < 0x39000000) (e : y.toNat = a.toNat - 0x800000) : real y = real a/2 := by
  obtain ⟨g, m, g1, g2, -, -, -, eg, em, r, -⟩ := code_parts (a := a) (by omega) (by omega)
  obtain ⟨g', m', g1', g2', -, -, -, eg', em', r', -⟩ := code_parts (a := y) (by omega) (by omega)
  have hm : m' = m := by omega
  have hg : g' = g+1 := by omega
  rw [r, r', hm, hg, pow_succ]; field_simp

theorem small {a : W} (lo : a.toNat ≠ 0) (hi : a.toNat < 0x39000000) :
    0 < besselJ 1 (real a) ∧ Nearest (besselJ 1 (real a)) (cond (BitVec.ult a 0x1000000#32) (a >>> 1) (a - 0x800000#32)) := by
  have r := Atan.real_of_code (a := a) (by omega)
  have t0 : 0 < real a := by
    have : 0 < Grid.value F.n a.toNat := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fun c => by
      have := (value_le (i := a.toNat) (j := 0)).mp c; omega)
    rw [r]; positivity
  have t1 : real a ≤ 1/2^13 := words.2.2.2 ▸ word_le (b := 0x39000000#32) (by change _ ≤ 956301312; omega) (by decide)
  obtain ⟨b1, b2⟩ := half_near t0 t1
  have pos : 0 < besselJ 1 (real a) := by
    have : real a^2/4 ≤ 1/2^28 := by
      calc real a^2/4 ≤ (1/2^13)^2/4 := by gcongr
        _ = _ := by norm_num
    refine lt_of_lt_of_le (mul_pos (by linarith) ?_) b1
    norm_num [-abs_nonneg] at *; linarith
  refine ⟨pos, ?_⟩
  rcases Nat.lt_or_ge a.toNat 0x1000000 with c | c
  · rw [ult_t (by change _ < 0x1000000; omega), cond_t]
    rw [value_low (by omega)] at r
    have sh : (a >>> 1).toNat = a.toNat/2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
    generalize a.toNat = k at *
    have k2 : (k:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : k ≤ 2^24)
    generalize real a = t at *
    have t2 : t ≤ 1/2^125 := by rw [r, div_le_iff₀ (by positivity)]; exact k2.trans (le_of_eq (by norm_num))
    have half : t/2*2^150 = k := by rw [r, show (2:ℝ)^150 = 2^149*2 by norm_num]; field_simp
    have g1 := mul_le_mul_of_nonneg_right b1 (show (0:ℝ) ≤ 2^150 by positivity)
    have g2 := mul_lt_mul_of_pos_right b2 (show (0:ℝ) < 2^150 by positivity)
    rw [half] at g2
    rw [show t/2*(1-t^2/4)*2^150 = t/2*2^150*(1-t^2/4) by ring, half] at g1
    have small : (k:ℝ)*(t^2/4) ≤ 1/2 := by
      calc (k:ℝ)*(t^2/4) ≤ 2^24*((1/2^125)^2/4) := by gcongr
        _ ≤ _ := by norm_num
    obtain ⟨c, hc⟩ : ∃ c, c = k/2 := ⟨_, rfl⟩
    have c1 : 2*(c:ℝ) ≤ k := by exact_mod_cast (by omega : 2*c ≤ k)
    have c2 : (k:ℝ) ≤ 2*c+1 := by exact_mod_cast (by omega : k ≤ 2*c+1)
    exact Sqrt1pm1.nearest_unit (c := c) (by omega) (by omega) (by linarith) (by linarith)
  · rw [ult_f (by change 0x1000000 ≤ _; omega), cond_f]
    obtain ⟨y, hy⟩ : ∃ y, y = a - 0x800000#32 := ⟨_, rfl⟩
    have e : y.toNat = a.toNat - 0x800000 := by rw [hy, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8388608 ≤ a.toNat; omega))]; rfl
    rw [← hy]
    have h := half_word c hi e
    have near : |besselJ 1 (real a) - real y| < |real y|/2^25 := by
      rw [h, abs_of_pos (show 0 < real a/2 by linarith), abs_sub_comm, abs_of_pos (by linarith)]
      have sq : real a^2/4 < 1/2^25 := by
        calc real a^2/4 ≤ (1/2^13)^2/4 := by gcongr
          _ < _ := by norm_num
      have := mul_lt_mul_of_pos_left sq (show 0 < real a/2 by linarith)
      linarith
    rcases Expm1.rounds_self (by omega) (by omega) near with r | r
    · exact r.2
    · exact absurd r.1 (not_lt.mpr pos.le)

theorem low_eq {x : W} (h : x.toNat % 2^31 ≠ 0) :
    low x = sign x ||| cond (BitVec.ult (mag x) 0x1000000#32) (mag x >>> 1) (mag x - 0x800000#32) := by
  unfold low
  rw [show (mag x == 0#32) = false from beq_eq_false_iff_ne.mpr fun e => h (by rw [← mag_toNat, e]; rfl), Bool.cond_false]
  cases BitVec.ult (mag x) 0x1000000#32 <;> rfl

/-! ### Every input -/

theorem flip {v : ℝ} {y : W} (r : Rounds v y) (b : Bool) : Rounds (if b then -v else v) (y ^^^ Sincos.signWord b) := by
  rcases r with ⟨p, n⟩ | ⟨p, s, n⟩
  · exact rounds_flip p n b
  · have m := mag_toNat y
    change Nearest (-v) (mag y) at n
    have yl := y.isLt
    have t : (mag y ^^^ Sincos.signWord (!b)) = y ^^^ Sincos.signWord b := by
      apply BitVec.eq_of_toNat_eq
      rw [Sincos.flip_toNat, Sincos.flip_toNat, m, decide_eq_false (by omega : ¬ 2^31 ≤ y.toNat % 2^31), decide_eq_true s, Nat.mod_mod]
      cases b <;> rfl
    have h := rounds_flip (by linarith : 0 < -v) n (!b)
    rw [t] at h
    cases b <;> simpa using h

theorem magnitude {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (fin : x.toNat % 2^31 < 0x7f800000) :
    ∃ y, Rounds (besselJ 1 (real (mag x))) y ∧ as_if_j1f_cr x = y ^^^ sign x := by
  have m := mag_toNat x
  rcases eq_main lo fin with ⟨l, hl, e, r⟩ | ⟨n, r⟩
  · refine ⟨_, ?_, r⟩
    rw [e]
    change Rounds (besselJ 1 (real (l.getD 0 0))) (l.getD 1 0)
    rcases Nat.lt_or_ge (l.getD 0 0).toNat 0x41000000 with c | c
    · exact lowOk_rounds (jLocal_near (by omega)) (show 4 ≤ 21 by norm_num) (jLocal_range 1) hard_low hl c
    · exact hardOk_rounds exact_ok1 far1 hard_far hl c
  · refine ⟨_, ?_, r⟩
    have tab : ∀ l ∈ ASIF_HARD_J1, l.getD 0 0 ≠ mag x := fun l hl e => n (List.mem_map.mpr ⟨l, hl, e⟩)
    rcases Nat.lt_or_ge (mag x).toNat 0x41000000 with c | c
    · exact below (by omega) c tab
    · exact from8 c (by omega) tab

end AsIfReal.J1

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane

/-- **`j1f` is correctly rounded for every finite input.** A zero is returned as it is. `J_1` has no other zero at a binary32 number,
so every other result is a rounding in the sense of `Rounds`: with the sign of the exact value, subnormal results included. -/
theorem j1f_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_j1f_cr x = x) ∨ Rounds (besselJ 1 (real x)) (as_if_j1f_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.J1.eq_zero z⟩
    rw [m, z, show Grid.value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at rm
    rw [sg, rm]; simp
  right
  obtain ⟨y, n, e⟩ : ∃ y, Rounds (besselJ 1 (real (AsIf.Atan.mag x))) y ∧ as_if_j1f_cr x = y ^^^ AsIf.Atan.sign x := by
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with t | t
    · obtain ⟨p, h⟩ := J1.small (a := AsIf.Atan.mag x) (by omega) (by omega)
      refine ⟨_, .inl ⟨p, h⟩, ?_⟩
      have h1 := h.1
      rw [AsIf.J1.eq_low t, J1.low_eq z, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x,
        AsIf.Sincos.or_sign (by omega)]
    · exact J1.magnitude t f
  have r := J1.flip n (AsIf.Sincos.neg? x)
  rw [e, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x, sg]
  split at r <;> rename_i c
  · rwa [ite_eq_left c, BesselJ.besselJ_neg, pow_one, neg_one_mul]
  · rwa [ite_eq_right c]

/-- An infinity gives a zero with its sign, a zero is returned with its sign, and a NaN gives the default NaN. -/
theorem j1f_special : as_if_j1f_cr 0x7f800000#32 = 0#32 ∧ as_if_j1f_cr 0xff800000#32 = 0x80000000#32 ∧
    as_if_j1f_cr 0#32 = 0#32 ∧ as_if_j1f_cr 0x80000000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_j1f_cr x = 0x7fc00000#32 :=
  ⟨AsIf.J1.eq_inf (by decide), AsIf.J1.eq_inf (by decide), AsIf.J1.eq_zero (by decide), AsIf.J1.eq_zero (by decide), fun _ h => AsIf.J1.eq_nan h⟩

end AsIfReal
