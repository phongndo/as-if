import AsIfReal.BesselYLow
import AsIfReal.BesselJNearCode
import AsIfReal.BesselINear

/-! The parts of the range below 8 for `y0f` and `y1f`: from the checks of each part to the bound of its error, and single inputs. -/

namespace AsIfReal.BesselY
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.Poly AsIf.BesselI AsIf.BesselJ AsIf.BesselY Softsign AsIfReal.Erf
open AsIfReal.BesselI (code_parts rat_le)
open AsIfReal.BesselJ
open AsIf.Sweep (forceNat_eq)
open AsIf.Arc (evalI_eq)
open AsIf.BesselJ.Run (IsD sameR)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The place of an input -/

/-- The zone of an input, also below `2^-126`. -/
theorem zone_place {cuts : List ℕ} {l : List Zone} {a e : ℕ} (h : zonesOk cuts l a e = true) {x : W} (lo : a ≤ x.toNat) (hi : x.toNat < e)
    (e1 : e ≤ 0x41000000) : ∃ i : ℕ, ∃ z : Zone, l[i]? = some z ∧ ∃ m : ℕ, z.lo ≤ m ∧ m < z.hi ∧ real x = m/2^z.g ∧ finite x ∧ x = AsIf.BesselI.wordOf z.g m ∧
      x.toNat = z.at m := by
  obtain ⟨i, z, hz, m, m1, m2, w, m3, m4, g, -, -⟩ := zones_spec h lo hi
  have w0 := w
  unfold Zone.at at w
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  refine ⟨i, z, hz, m, m1, m2, ?_, fx, (AsIfReal.BesselI.wordOf_eq w).symm, w0⟩
  rcases Nat.lt_or_ge x.toNat (2^23) with c | c
  · have g9 : z.g = 149 := by omega
    have e : m = x.toNat := by omega
    rw [g9, e, Atan.real_of_code (by omega), value_low (by omega)]
  · obtain ⟨g', m', g1, g2, m5, m6, e, -, -, r, -⟩ := code_parts (a := x) c (by omega)
    have hg : g' = z.g := by omega
    subst hg
    have hm : m' = m := by omega
    rw [r, hm]

/-- What a part has to show for the pair `V` that the code rounds. -/
def Fine (p : Part) (V : DF) (x y : ℝ) : Prop := 1 ≤ p.S.a ∧ finite V.hi ∧ finite V.lo ∧
  |dv V - y| ≤ (((p.S.a:ℝ)-1)/2^60 + p.S.b*|x - (p.S.z:ℝ)/2^149|/2^48)*2^p.C.E

theorem fits_err {p : Part} {err : ℚ} (ok : p.fits err = true) {V : DF} {x y : ℝ} (f1 : finite V.hi) (f2 : finite V.lo)
    (h : |dv V - y| ≤ (err:ℝ)/2^48) : Fine p V x y := by
  simp only [Part.fits, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at ok
  obtain ⟨⟨b0, a1⟩, le⟩ := ok
  have le := rat_le le
  push_cast at le
  refine ⟨a1, f1, f2, h.trans ?_⟩
  rw [b0, Nat.cast_zero, zero_mul, zero_div, _root_.add_zero]
  have P : (0:ℝ) < 2^p.C.E := by positivity
  have : (err:ℝ)*4096 ≤ ((p.S.a:ℝ)-1)*2^p.C.E := by
    rw [← div_le_iff₀ P]; linarith
  calc (err:ℝ)/2^48 = err*4096/2^60 := by ring
    _ ≤ ((p.S.a:ℝ)-1)*2^p.C.E/2^60 := by gcongr
    _ = _ := by ring

theorem place_facts {p : Part} {n r a b : ℕ} (ok : p.place n r a b = true) : p.r = r ∧ a ≤ p.lo ∧ p.hi ≤ b ∧ p.C.n = n ∧ (p.C.t = 5 ∨ p.C.t = 7) ∧
    Near p.C.loc (besselY n) := by
  simp only [Part.place, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  have N := cell_near h5
  rw [h4] at N
  refine ⟨h1, h2, h3, h4, ?_, N⟩
  simp only [Cell.ok, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h5
  exact h5.1.1.1.1.1.1.1.1.1.2

/-- The range of the inputs of a cell. -/
theorem cell_range {s t : ℕ} (ht : t = 5 ∨ t = 7) {x : ℝ} (range : |2^s*x - t| ≤ 1) :
    4/2^s ≤ x ∧ x ≤ 8/2^s ∧ ((t-1 : ℕ):ℝ)/2^s ≤ x ∧ (4:ℝ) ≤ (t-1 : ℕ) := by
  have P : (0:ℝ) < 2^s := by positivity
  have h := abs_le.mp range
  rw [div_le_iff₀ P, le_div_iff₀ P, div_le_iff₀ P, mul_comm x]
  rcases ht with rfl | rfl <;> norm_num at * <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [h.1, h.2]

theorem marks : real 0x32800000#32 = 1/2^26 ∧ real 0x3f400000#32 = 3/4 ∧ real 0x3fc00000#32 = 3/2 ∧ real 0x41000000#32 = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold real; rw [show val 0x32800000#32 = 2^123 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x3f400000#32 = 3*2^147 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x3fc00000#32 = 3*2^148 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x41000000#32 = 2^152 by decide +kernel]; norm_num

theorem real_pos {x : W} (h : 0 < x.toNat) (h' : x.toNat < 2^31) : 0 < real x := by
  rw [Atan.real_of_code h']
  have : 0 < value F.n x.toNat := by
    rcases Nat.lt_or_ge x.toNat (2^24) with c | c
    · rw [value_low c]; exact h
    · rw [value_fields (by omega)]; positivity
  have : (0:ℝ) < value F.n x.toNat := by exact_mod_cast this
  positivity

/-- The square of an input of a group. -/
theorem square_top {x B : ℝ} {X Q : ℚ} {u : ℝ} (x0 : 0 ≤ x) (h1 : x ≤ B) (h2 : x ≤ u) (hX : 0 ≤ X ∧ X^2 ≤ Q) (h : B ≤ (X:ℝ) ∨ u ≤ (X:ℝ)) : x^2 ≤ (Q:ℝ) := by
  have q := rat_le hX.2
  push_cast at q
  have : x ≤ X := h.elim h1.trans h2.trans
  exact le_trans (by gcongr) q

/-! ### The parts with the logarithm -/

theorem tiny_part {p : Part} {r : DF} (ok : p.tiny = true) (h : |((val r.hi : ℚ) + val r.lo)/2^149 - (ratioN:ℚ)/2^140*(((eulerN:ℚ) - ln2N)/2^140)| ≤ 1/2^50)
    (Fr : Fit (1/8) r) {x : W} (lo : p.lo ≤ x.toNat) (hi : x.toNat < p.hi) (range : |2^p.C.s*real x - p.C.t| ≤ 1) :
    Fine p (y0Tiny r x) (real x) (besselY 0 (real x)) := by
  simp only [Part.tiny, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨pl, s4⟩, s1⟩, fit⟩ := ok
  obtain ⟨-, l, u, -, t, -⟩ := place_facts pl
  obtain ⟨c1, c2, -, -⟩ := cell_range t range
  have x0 := real_pos (x := x) (by omega) (by omega)
  have xu : real x ≤ 1/2^26 := marks.1 ▸ word_le (b := 0x32800000#32) (by change _ ≤ 0x32800000; omega) (by decide)
  obtain ⟨m1, m2, m3⟩ := logM_near (by omega) c1 c2 (by norm_num [-abs_nonneg] at *; linarith) s1
  obtain ⟨f1, f2, e⟩ := y0Tiny_near h Fr (by omega) x0 xu (by omega) m1 m2 m3
  exact fits_err fit f1 f2 e

theorem low0_part {p : Part} {z : Low} {X : ℚ} {T R' : List DF} (ok : p.low0 z X = true) (hz : z.ok 0 T R' = true) (neT : T ≠ []) (neR : R' ≠ [])
    (lT : T.length ≤ 2^10) (lR : R'.length ≤ 2^10) {x : W} (fx : finite x) (lo : p.lo ≤ x.toNat) (hi : x.toNat < p.hi)
    (range : |2^p.C.s*real x - p.C.t| ≤ 1) : Fine p (y0Low T R' x) (real x) (besselY 0 (real x)) := by
  simp only [Part.low0, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨pl, s3⟩, s1⟩, fit⟩, top⟩, tX⟩ := ok
  obtain ⟨-, l, u, -, t, -⟩ := place_facts pl
  obtain ⟨c1, c2, -, -⟩ := cell_range t range
  have xl : 1/2^26 ≤ real x := marks.1 ▸ word_le (a := 0x32800000#32) (by change 0x32800000 ≤ _; omega) (by omega)
  have xu : real x ≤ 3/4 := marks.2.1 ▸ word_le (b := 0x3f400000#32) (by change _ ≤ 0x3f400000; omega) (by decide)
  have x0 : 0 ≤ real x := le_trans (by positivity) xl
  have sq : real x^2 ≤ (z.top:ℝ) := square_top x0 c2 xu top (tX.imp
    (fun h => by have := rat_le h; push_cast at this; exact this) (fun h => by have := rat_le h; push_cast at this; exact this))
  obtain ⟨hQ, tJ, tR⟩ := Low.tables hz (by omega) lT lR (sq_nonneg (real x)) sq
  obtain ⟨m1, m2, m3⟩ := logM_near (by omega) c1 c2 (by linarith) s1
  have J : BesselI.F 0 (-(real x^2/4))/2^0 = besselJ 0 (real x) := by rw [besselJ_eq, pow_zero, pow_zero, one_mul, div_one]
  rw [J] at tJ
  obtain ⟨f1, f2, e⟩ := y0Low_near hz neT neR fx (le_trans (by norm_num) xl) (by linarith) (by omega) (by omega) hQ tJ tR m1 m2 m3
  exact fits_err fit f1 f2 e

theorem low1_part {p : Part} {z : Low} {X : ℚ} {T R' : List DF} (ok : p.low1 z X = true) (hz : z.ok 1 T R' = true) (neT : T ≠ []) (neR : R' ≠ [])
    (lT : T.length ≤ 2^10) (lR : R'.length ≤ 2^10) {x : W} (fx : finite x) (lo : p.lo ≤ x.toNat) (hi : x.toNat < p.hi)
    (range : |2^p.C.s*real x - p.C.t| ≤ 1) : Fine p (y1Low T R' x) (real x) (besselY 1 (real x)) := by
  simp only [Part.low1, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨pl, s2⟩, s1⟩, fit⟩, top⟩, tX⟩ := ok
  obtain ⟨-, l, u, -, t, -⟩ := place_facts pl
  obtain ⟨c1, c2, c3, c4⟩ := cell_range t range
  have xl : 1/2^26 ≤ real x := marks.1 ▸ word_le (a := 0x32800000#32) (by change 0x32800000 ≤ _; omega) (by omega)
  have xu : real x ≤ 3/2 := marks.2.2.1 ▸ word_le (b := 0x3fc00000#32) (by change _ ≤ 0x3fc00000; omega) (by decide)
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) xl
  have sq : real x^2 ≤ (z.top:ℝ) := square_top x0.le c2 xu top (tX.imp
    (fun h => by have := rat_le h; push_cast at this; exact this) (fun h => by have := rat_le h; push_cast at this; exact this))
  obtain ⟨hQ, tJ, tR⟩ := Low.tables hz le_rfl lT lR (sq_nonneg (real x)) sq
  obtain ⟨m1, m2, m3⟩ := logM_near s2 c1 c2 xu s1
  obtain ⟨f1, f2, e⟩ := y1Low_err hz neT neR fx (le_trans (by norm_num) xl) (by linarith) (by omega) (by omega) hQ tJ tR m1 m2 m3
  refine fits_err fit f1 f2 ?_
  push_cast
  have P : (0:ℝ) < 2^p.C.s := by positivity
  have T0 : (0:ℝ) < (p.C.t-1 : ℕ) := by linarith
  have d0 := abs_nonneg (dv (y1Low T R' x) - besselY 1 (real x))
  generalize |dv (y1Low T R' x) - besselY 1 (real x)| = d at *
  have k := (mul_le_mul_of_nonneg_right c3 d0).trans e
  rw [div_mul_eq_mul_div, div_le_iff₀ P] at k
  rw [show (z.err1 (logM p.C.s) : ℝ)*2^p.C.s/((p.C.t-1 : ℕ):ℝ)/2^48 = (z.err1 (logM p.C.s) : ℝ)/2^48*2^p.C.s/((p.C.t-1 : ℕ):ℝ) by ring, le_div_iff₀ T0]
  linarith

/-! ### The other parts -/

/-- The part of a table in `x-z` where the zero `z` is outside the cell. -/
theorem plain_part {n : ℕ} {p : Part} (N : Near p.C.loc (besselY n)) {T : List DF} {c1 c2 c3 x : W} {u δ e m w η : ℕ} {Q A E : ℚ}
    (zo : zeroOk c1 c2 c3 u = true ∧ val c1 + val c2 + val c3 = p.S.z) (fit : zeroFit T Q A E δ p.S.b = true)
    (tab : plainTab T true p.S.z p.C.loc e m w η = true) (len : T.length ≤ 2^9) (ne : T ≠ []) (E0 : p.C.E = 0) (a2 : 2 ≤ p.S.a) (room : η + 2^12 ≤ (p.S.a-2)*2^70)
    (fx : finite x) (x0 : 0 ≤ real x) (x8 : real x ≤ 8) (range : |2^p.C.s*real x - p.C.t| ≤ 1)
    (gap : 1/2^u ≤ |real x - real c1| ∨ ∃ k : ℤ, real x = k/2^u) (w0 : 0 < w) (dl : (m:ℝ) - w ≤ real x*2^e) (dh : real x*2^e ≤ (m:ℝ) + w)
    (dQ : |real x - (p.S.z:ℝ)/2^149| *(1+1/2^10) ≤ (Q:ℝ)) : Fine p (zeroOf T c1 c2 c3 x) (real x) (besselY n (real x)) := by
  have W0 : (0:ℝ) < w := by exact_mod_cast w0
  have t1 : |(real x*2^e - m)/w| ≤ 1 := by
    rw [abs_div, abs_of_pos W0, div_le_one W0, abs_le]; constructor <;> linarith
  have X := plainTab_near tab N len t1 (x := real x) (by field_simp; ring) range
  rw [Bool.cond_true] at X
  obtain ⟨d, hd⟩ : ∃ d, d = real x - (p.S.z:ℝ)/2^149 := ⟨_, rfl⟩
  rw [← hd] at X dQ
  obtain ⟨r1, r2, r3⟩ := zeroOf_near zo.1 fit ne fx (by rw [abs_of_nonneg x0]; exact x8) gap (d := d) (y := d*Erf.poly T d)
    (by rw [hd, zero_real zo.2]) dQ (by rw [_root_.sub_self, abs_zero]; positivity)
  refine ⟨by omega, r1, r2, ?_⟩
  rw [E0, pow_zero, mul_one, ← hd]
  have t := abs_sub_le (dv (zeroOf T c1 c2 c3 x)) (d*Erf.poly T d) (besselY n (real x))
  have h : ((η + 2^12 : ℕ):ℝ)/2^130 ≤ ((p.S.a:ℝ)-2)/2^60 := by
    have : ((η + 2^12 : ℕ):ℝ) ≤ ((p.S.a-2 : ℕ):ℝ)*2^70 := by exact_mod_cast room
    rw [Nat.cast_sub a2] at this
    push_cast at this ⊢
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ((p.S.a:ℝ) - 2)*2^70 := this
      _ = _ := by ring
  have e1 : ((p.S.a:ℝ)-1)/2^60 = ((p.S.a:ℝ)-2)/2^60 + 1/2^60 := by ring
  rw [e1]
  linarith

/-- The part of a table in `x-c`. -/
theorem shift_part {n : ℕ} {p : Part} (N : Near p.C.loc (besselY n)) {T : List DF} {c x : W} {Z e m w η : ℕ} {Q A E : ℚ} (hc : val c = Z)
    (fc : finite c) (fit : reachAt Q T A E = true) (tab : plainTab T false Z p.C.loc e m w η = true) (len : T.length ≤ 2^9) (ne : T ≠ []) (E0 : p.C.E = 0)
    (b0 : p.S.b = 0) (a1 : 1 ≤ p.S.a) (room : E*2^12 + (η + 2^12 : ℕ)/2^70 + 1 ≤ p.S.a)
    (fx : finite x) (x0 : 0 ≤ real x) (x8 : real x ≤ 8) (range : |2^p.C.s*real x - p.C.t| ≤ 1) (bc : |real c| ≤ 8)
    (w0 : 0 < w) (dl : (m:ℝ) - w ≤ real x*2^e) (dh : real x*2^e ≤ (m:ℝ) + w)
    (dQ : |real x - real c| *(1+1/2^22) ≤ (Q:ℝ)) : Fine p (shiftOf T c x) (real x) (besselY n (real x)) := by
  have W0 : (0:ℝ) < w := by exact_mod_cast w0
  have t1 : |(real x*2^e - m)/w| ≤ 1 := by
    rw [abs_div, abs_of_pos W0, div_le_one W0, abs_le]; constructor <;> linarith
  have X := plainTab_near tab N len t1 (x := real x) (by field_simp; ring) range
  have rc : (Z:ℝ)/2^149 = real c := by unfold real; rw [hc]; push_cast; rfl
  rw [Bool.cond_false, rc] at X
  obtain ⟨r1, r2, r3⟩ := shiftOf_near fit ne fc fx bc (by rw [abs_of_nonneg x0]; exact x8) dQ
  refine ⟨a1, r1, r2, ?_⟩
  rw [E0, pow_zero, mul_one, b0, Nat.cast_zero, zero_mul, zero_div, _root_.add_zero]
  have t := abs_sub_le (dv (shiftOf T c x)) (Erf.poly T (real x - real c)) (besselY n (real x))
  have r := rat_le room
  push_cast at r X
  have e1 : (E:ℝ)/2^48 + ((η:ℝ)+2^12)/2^130 = ((E:ℝ)*2^12 + ((η:ℝ)+2^12)/2^70)/2^60 := by ring
  have : ((E:ℝ)*2^12 + ((η:ℝ)+2^12)/2^70)/2^60 ≤ ((p.S.a:ℝ)-1)/2^60 := by gcongr; linarith
  linarith

/-- The part around a zero. -/
theorem zero_part {n : ℕ} {p : Part} (N : Near p.C.loc (besselY n)) {T : List DF} {c1 c2 c3 x : W} {u δ e w : ℕ} {q : ℤ} {Q A E : ℚ}
    (zo : zeroOk c1 c2 c3 u = true ∧ val c1 + val c2 + val c3 = p.S.z) (fit : zeroFit T Q A E δ p.S.b = true)
    (tab : zeroTab T p.S.z p.C.loc e q w δ = true) (ne : T ≠ []) (len : T.length ≤ 2^10) (he : e ≤ 149) (E0 : p.C.E = 0) (a2 : p.S.a = 2)
    (fx : finite x) (x0 : 0 ≤ real x) (x8 : real x ≤ 8) (range : |2^p.C.s*real x - p.C.t| ≤ 1) {k : ℤ} (gap : real x = k/2^u) (w0 : 0 < w)
    (dl : (q:ℝ) - w ≤ (real x - (p.S.z:ℝ)/2^149)*2^e) (dh : (real x - (p.S.z:ℝ)/2^149)*2^e ≤ (q:ℝ) + w)
    (dQ : |real x - (p.S.z:ℝ)/2^149| *(1+1/2^10) ≤ (Q:ℝ)) : Fine p (zeroOf T c1 c2 c3 x) (real x) (besselY n (real x)) := by
  obtain ⟨r1, r2, r3⟩ := around N zo fit tab ne len he fx x0 x8 (by change |2^p.C.s*real x - p.C.t| ≤ 2^0; rw [pow_zero]; exact range) gap w0 dl dh dQ
  refine ⟨by omega, r1, r2, ?_⟩
  rw [E0, pow_zero, mul_one, a2]
  exact r3

/-! ### Single inputs -/

theorem dots_rounds {D : Local} {f : ℝ → ℝ} (N : Near D f) {run : W → (ℤ → Bool) → Bool} {a n : ℕ} (ok : dotsOk D run a n = true) {x : W}
    (h1 : a ≤ x.toNat) (h2 : x.toNat < a+n) {V : DF} (code : ∀ k, run x k = true → ∃ s t, IsD V s t ∧ k (s+t) = true) :
    Rounds (f (real x)) (fadd V.hi V.lo) := by
  simp only [dotsOk, Local.lineF_eq, forceNat_eq, forceInt_eq, forceWord_eq, evalI_eq, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨⟨s1, top⟩, r1⟩, r2⟩, ok⟩ := ok
  have h := ok (x.toNat - a) (by omega)
  rw [show a + (x.toNat - a) = x.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have rx : real x = ((4*x.toNat : ℕ):ℝ)/2^151 := by
    rw [Atan.real_of_code (by omega), value_low (by omega), div_eq_div_iff (by positivity) (by positivity)]
    push_cast; ring
  have range : |2^D.s*(((4*x.toNat : ℕ):ℝ)/2^151) - D.c| ≤ 2^D.b := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le s1
    have e : (2:ℝ)^151 = 2^D.s*2^k := by rw [← pow_add, ← hk]
    rw [show 151 - D.s = k by omega] at r1 r2
    have b1 : (1:ℝ) ≤ 2^D.b := one_le_pow₀ (by norm_num)
    have q1 : (D.c:ℝ)*2^k ≤ 4*a + 2^k := by exact_mod_cast r1
    have q2 : (4:ℝ)*(a+n) ≤ (D.c+1)*2^k + 4 := by exact_mod_cast r2
    have q3 : (a:ℝ) ≤ x.toNat := by exact_mod_cast h1
    have q4 : (x.toNat:ℝ) + 1 ≤ a + n := by exact_mod_cast h2
    have P : (0:ℝ) < 2^k := by positivity
    have S : (0:ℝ) < 2^D.s := by positivity
    have e2 : 2^D.s*(((4*x.toNat : ℕ):ℝ)/2^151) = 4*x.toNat/2^k := by rw [e]; push_cast; field_simp
    have l : (D.c:ℝ) - 1 ≤ 4*x.toNat/2^k := by rw [le_div_iff₀ P]; linarith
    have u : 4*(x.toNat:ℝ)/2^k ≤ D.c + 1 := by rw [div_le_iff₀ P]; linarith
    rw [e2]
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) b1 <;> linarith
  obtain ⟨s, t, d, k⟩ := code _ h
  obtain ⟨o1, o2, e⟩ := isD_real d
  obtain ⟨big, -, R⟩ := sameR_sound k
  have ne : real V.hi + real V.lo ≠ 0 := by
    change dv V ≠ 0
    rw [e]
    have : s+t ≠ 0 := by intro c; rw [c] at big; simp at big
    have : ((s+t : ℤ) : ℝ) ≠ 0 := by exact_mod_cast this
    positivity
  have sum := nearest_sum o1 o2 ne
  change Rounds (dv V) _ at sum
  rw [e] at sum
  have := R (y := f (((4*x.toNat : ℕ):ℝ)/2^151)) (k := 0) (by norm_num) (AsIfReal.BesselJ.point_near N s1 range) (by rw [pow_zero, div_one]; exact sum)
  rw [pow_zero, div_one] at this
  rw [rx]; exact this

/-- A part with its zone. -/
theorem part_rounds {p : Part} {n : ℕ} (N : Near p.C.loc (besselY n)) {run : W → (ℤ → Bool) → Bool} {hard : List (List W)} {z : Zone} {l : List Piece}
    (O : ZoneOk p.C.loc p.S run hard z l) {V : DF} {x : W} {m : ℕ} (m1 : z.lo ≤ m) (m2 : m < z.hi) (r : real x = m/2^z.g) (w : x = AsIf.BesselI.wordOf z.g m)
    (F : Fine p V (real x) (besselY n (real x))) (code : ∀ k, run x k = true → ∃ s t, IsD V s t ∧ k (s+t) = true)
    (tab : ∀ l ∈ hard, l.getD 0 0 ≠ x) : Rounds (besselY n (real x)) (fadd V.hi V.lo) := by
  obtain ⟨a1, f1, f2, near⟩ := F
  rw [r] at near ⊢
  exact zone_rounds O N f1 f2 m1 m2 a1 near (fun k h => code k (w ▸ h)) (fun l hl => w ▸ tab l hl)

/-- The input lies in the cell of its zone. -/
theorem zone_range {C : Cell} {S : Seg} {run : W → (ℤ → Bool) → Bool} {hard : List (List W)} {z : Zone} {l : List Piece}
    (O : ZoneOk C.loc S run hard z l) {m : ℕ} (m1 : z.lo ≤ m) (m2 : m < z.hi) : |2^C.s*((m:ℝ)/2^z.g) - C.t| ≤ 1 := by
  have size := O.size
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at size
  have := (shape_sound size.1.1.1 size.1.2 O.shape).1 m m1 m2.le
  change |2^C.s*((m:ℝ)/2^z.g) - C.t| ≤ 2^0 at this
  rwa [pow_zero] at this

/-- The input of a single check lies in its cell. -/
theorem tie_range {s t : ℕ} {x : W} (h : ((t:ℤ)-1)*2^149 ≤ 2^s*val x ∧ 2^s*val x ≤ ((t:ℤ)+1)*2^149) : |2^s*real x - t| ≤ 1 := by
  have a : ((t:ℝ)-1)*2^149 ≤ 2^s*(val x:ℝ) := by exact_mod_cast h.1
  have b : 2^s*(val x:ℝ) ≤ ((t:ℝ)+1)*2^149 := by exact_mod_cast h.2
  have P : (0:ℝ) < 2^149 := by positivity
  unfold real
  rw [← mul_div_assoc, abs_le]
  constructor
  · have := (le_div_iff₀ P).mpr a; linarith
  · have := (div_le_iff₀ P).mpr b; linarith

/-! ### The numbers of a part -/

/-- An input of at least `2^-u`, up to the precision, is a multiple of `2^-u`. -/
theorem grid {x : W} {u : ℕ} (hu : u ≤ 126) (lo : (150-u)*2^23 ≤ x.toNat) (hi : x.toNat < 0x41000000) : ∃ k : ℤ, real x = k/2^u := by
  obtain ⟨g, m, g1, g2, m1, m2, e, -, -, r, -⟩ := code_parts (a := x) (by omega) (by omega)
  have le : g ≤ u := by omega
  refine ⟨(m*2^(u-g) : ℕ), ?_⟩
  rw [r]; push_cast
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, show u-g+g = u by omega]

theorem real_cast (a : W) : real a = (((val a : ℚ)/2^149 : ℚ) : ℝ) := by unfold real; push_cast; rfl

/-- The bounds of a part, as exact numbers. -/
theorem word_bounds {a b x : W} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat ≤ b.toNat) (h3 : b.toNat ≤ 0x41000000) :
    ((((val a : ℚ)/2^149 : ℚ) : ℝ) ≤ real x ∧ real x ≤ (((val b : ℚ)/2^149 : ℚ) : ℝ)) ∧ finite x ∧ 0 ≤ real x ∧ real x ≤ 8 := by
  rw [← real_cast, ← real_cast]
  refine ⟨⟨word_le h1 (by omega), word_le h2 (by omega)⟩, by unfold finite; rw [F_sign, F_inf]; omega, ?_, ?_⟩
  · rw [Atan.real_of_code (by omega)]; positivity
  · exact marks.2.2.2 ▸ word_le (b := 0x41000000#32) (by change _ ≤ 0x41000000; omega) (by decide)

theorem dist_le {x z : ℝ} {k Q x0 x1 : ℝ} (hk : 0 ≤ k) (h0 : x0 ≤ x) (h1 : x ≤ x1) (l : (z-x0)*k ≤ Q) (u : (x1-z)*k ≤ Q) : |x-z| *k ≤ Q := by
  rcases abs_cases (x-z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact le_trans (by gcongr) u
  · exact le_trans (by rw [neg_sub]; gcongr) l

theorem zero_case {n : ℕ} {p : Part} (N : Near p.C.loc (besselY n)) {T : List DF} {c1 c2 c3 x : W} {u δ e w : ℕ} {q : ℤ} {Q A E x0 x1 : ℚ}
    (zo : zeroOk c1 c2 c3 u = true ∧ val c1 + val c2 + val c3 = p.S.z) (fit : zeroFit T Q A E δ p.S.b = true)
    (tab : zeroTab T p.S.z p.C.loc e q w δ = true) (ne : T ≠ []) (len : T.length ≤ 2^10) (num : e ≤ 149 ∧ p.C.E = 0 ∧ p.S.a = 2 ∧ 0 < w)
    (range : |2^p.C.s*real x - p.C.t| ≤ 1) (gap : ∃ k : ℤ, real x = k/2^u)
    (b : ((x0:ℝ) ≤ real x ∧ real x ≤ (x1:ℝ)) ∧ finite x ∧ 0 ≤ real x ∧ real x ≤ 8)
    (ok : ((q:ℚ) - w ≤ (x0 - (p.S.z:ℚ)/2^149)*2^e ∧ (x1 - (p.S.z:ℚ)/2^149)*2^e ≤ (q:ℚ) + w) ∧
      ((p.S.z:ℚ)/2^149 - x0)*(1+1/2^10) ≤ Q ∧ (x1 - (p.S.z:ℚ)/2^149)*(1+1/2^10) ≤ Q) : Fine p (zeroOf T c1 c2 c3 x) (real x) (besselY n (real x)) := by
  obtain ⟨⟨b0, b1⟩, fx, x0', x8⟩ := b
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := ok
  have o1 := rat_le o1
  have o2 := rat_le o2
  have o3 := rat_le o3
  have o4 := rat_le o4
  push_cast at o1 o2 o3 o4
  obtain ⟨k, gap⟩ := gap
  exact zero_part N zo fit tab ne len num.1 num.2.1 num.2.2.1 fx x0' x8 range gap num.2.2.2 (o1.trans (by gcongr)) (le_trans (by gcongr) o2)
    (dist_le (by norm_num) b0 b1 o3 o4)

theorem plain_case {n : ℕ} {p : Part} (N : Near p.C.loc (besselY n)) {T : List DF} {c1 c2 c3 x : W} {u δ e m w η : ℕ} {Q A E x0 x1 : ℚ}
    (zo : zeroOk c1 c2 c3 u = true ∧ val c1 + val c2 + val c3 = p.S.z) (fit : zeroFit T Q A E δ p.S.b = true)
    (tab : plainTab T true p.S.z p.C.loc e m w η = true) (ne : T ≠ []) (len : T.length ≤ 2^9) (num : p.C.E = 0 ∧ 2 ≤ p.S.a ∧ 0 < w)
    (room : η + 2^12 ≤ (p.S.a-2)*2^70) (range : |2^p.C.s*real x - p.C.t| ≤ 1)
    (gap : x1 + 1/2^u ≤ (val c1 : ℚ)/2^149 ∨ ∃ k : ℤ, real x = k/2^u)
    (b : ((x0:ℝ) ≤ real x ∧ real x ≤ (x1:ℝ)) ∧ finite x ∧ 0 ≤ real x ∧ real x ≤ 8)
    (ok : ((m:ℚ) - w ≤ x0*2^e ∧ x1*2^e ≤ (m:ℚ) + w) ∧
      ((p.S.z:ℚ)/2^149 - x0)*(1+1/2^10) ≤ Q ∧ (x1 - (p.S.z:ℚ)/2^149)*(1+1/2^10) ≤ Q) : Fine p (zeroOf T c1 c2 c3 x) (real x) (besselY n (real x)) := by
  obtain ⟨⟨b0, b1⟩, fx, x0', x8⟩ := b
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := ok
  have o1 := rat_le o1
  have o2 := rat_le o2
  have o3 := rat_le o3
  have o4 := rat_le o4
  push_cast at o1 o2 o3 o4
  refine plain_part N zo fit tab len ne num.1 num.2.1 room fx x0' x8 range (gap.imp_left fun h => ?_) num.2.2 (o1.trans (by gcongr)) (le_trans (by gcongr) o2)
    (dist_le (by norm_num) b0 b1 o3 o4)
  have h := rat_le h
  rw [real_cast c1]
  push_cast at h ⊢
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

theorem shift_case {n : ℕ} {p : Part} (N : Near p.C.loc (besselY n)) {T : List DF} {c x : W} {Z e m w η : ℕ} {Q A E x0 x1 : ℚ} (hc : val c = Z)
    (fc : finite c) (fit : reachAt Q T A E = true) (tab : plainTab T false Z p.C.loc e m w η = true) (ne : T ≠ []) (len : T.length ≤ 2^9)
    (num : p.C.E = 0 ∧ p.S.b = 0 ∧ 1 ≤ p.S.a ∧ 0 < w ∧ (Z:ℚ)/2^149 ≤ 8) (room : E*2^12 + (η + 2^12 : ℕ)/2^70 + 1 ≤ p.S.a)
    (range : |2^p.C.s*real x - p.C.t| ≤ 1)
    (b : ((x0:ℝ) ≤ real x ∧ real x ≤ (x1:ℝ)) ∧ finite x ∧ 0 ≤ real x ∧ real x ≤ 8)
    (ok : ((m:ℚ) - w ≤ x0*2^e ∧ x1*2^e ≤ (m:ℚ) + w) ∧ ((Z:ℚ)/2^149 - x0)*(1+1/2^22) ≤ Q ∧ (x1 - (Z:ℚ)/2^149)*(1+1/2^22) ≤ Q) :
    Fine p (shiftOf T c x) (real x) (besselY n (real x)) := by
  obtain ⟨⟨b0, b1⟩, fx, x0', x8⟩ := b
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := ok
  obtain ⟨n1, n2, n3, n4, n5⟩ := num
  have rc : real c = (Z:ℝ)/2^149 := by unfold real; rw [hc]; push_cast; rfl
  have n5 := rat_le n5
  have o1 := rat_le o1
  have o2 := rat_le o2
  have o3 := rat_le o3
  have o4 := rat_le o4
  push_cast at n5 o1 o2 o3 o4
  refine shift_part N hc fc fit tab len ne n1 n2 n3 room fx x0' x8 range (by rw [rc, abs_of_nonneg (by positivity)]; exact n5) n4
    (o1.trans (by gcongr)) (le_trans (by gcongr) o2) ?_
  rw [rc]
  exact dist_le (by norm_num) b0 b1 o3 o4

/-! ### The table of hard inputs -/

theorem real_split {x : W} (h : x.toNat < 0x41000000) : real x = (mOf x.toNat : ℝ)/2^(gOf x.toNat) := by
  unfold mOf gOf
  by_cases c : 8388608 ≤ x.toNat
  · obtain ⟨g, m, g1, g2, m1, m2, e, eg, em, r, -⟩ := code_parts (a := x) (by omega) (by omega)
    rw [Nat.ble_eq_true_of_le c, Bool.cond_true, Bool.cond_true, r]
    have e1 : 8388608 + x.toNat%8388608 = m := by omega
    have e2 : 150 - x.toNat/8388608 = g := by omega
    rw [e1, e2]
  · rw [show Nat.ble 8388608 x.toNat = false from Bool.eq_false_iff.mpr fun h => c (Nat.le_of_ble_eq_true h), Bool.cond_false, Bool.cond_false,
      Atan.real_of_code (by omega), value_low (by omega)]

/-- **An input of the table below 8.** -/
theorem hard_rounds {n : ℕ} {C : Cell} {x w : W} (h : C.entry n x w = true) : Rounds (besselY n (real x)) w := by
  simp only [Cell.entry, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, ok⟩, lt⟩, hs⟩, r1⟩, r2⟩, h⟩ := h
  have N := cell_near ok
  rw [hn] at N
  rw [real_split lt]
  generalize mOf x.toNat = m at *
  generalize gOf x.toNat = g at *
  refine entry_rounds N hs ?_ h
  change |2^C.s*((m:ℝ)/2^g) - C.t| ≤ 2^0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left] at r1 r2
  have P : (0:ℝ) < 2^k := by positivity
  have q1 : (C.t:ℝ)*2^k ≤ m + 2^k := by
    have : C.t*2^k ≤ m + 2^k := by
      calc C.t*2^k ≤ (m/2^k + 1)*2^k := Nat.mul_le_mul_right _ r1
        _ = m/2^k*2^k + 2^k := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self m (2^k)) _
    exact_mod_cast this
  have q2 : (m:ℝ) ≤ (C.t+1)*2^k := by exact_mod_cast r2
  rw [show 2^C.s*((m:ℝ)/2^(C.s+k)) = m/2^k by rw [pow_add]; field_simp, pow_zero, abs_le]
  constructor
  · have : (C.t:ℝ) - 1 ≤ m/2^k := by rw [le_div_iff₀ P]; linarith
    linarith
  · have : (m:ℝ)/2^k ≤ C.t + 1 := by rw [div_le_iff₀ P]; exact q2
    linarith

end AsIfReal.BesselY
