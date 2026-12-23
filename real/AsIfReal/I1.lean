import AsIfReal.BesselINear
import AsIfReal.Sqrt1pm1
import AsIf.MathCore.I1All

/-!
**The C function `as_if_i1f_cr` rounds the modified Bessel function `I_1` correctly for every binary32 input.**
`besselI` is defined in `BesselI.lean` by its power series, and `besselI_equation` is its differential equation.
-/

namespace AsIfReal.I1
open Real
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselI AsIf.I1 Softsign
open AsIfReal.BesselI hiding F
open AsIf.Erf (Piece Band chain chain_spec inside)
open AsIfReal.Erf (ev ev_int ev_line inside_nearest piece_nearest Fit mulf_fit)
open AsIf.Arc (lineFrom)
open AsIf.Sweep (forceNat_eq)
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem I1_mono {x y : ℝ} (h : 0 ≤ x) (le : x ≤ y) : besselI 1 x ≤ besselI 1 y :=
  besselI_mono 1 (Set.mem_Ici.mpr h) (Set.mem_Ici.mpr (h.trans le)) le

theorem I1_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ besselI 1 x := by
  rw [besselI_eq]; have := F_pos 1 (z := x^2/4) (by positivity); positivity

/-! ### Below 8 -/

theorem near_line {g m : ℕ} (h : m ≤ 2^(g+3)) :
    |ev (nearLine g) (m:ℝ)/2^(nearU g) - besselI 1 ((m:ℝ)/2^g)| ≤ 1/2^122 := by
  obtain ⟨v, hv⟩ : ∃ v, v = (m:ℝ)/2^(g+3) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv, div_le_one (by positivity)]; exact_mod_cast h
  have s := I1_series v0 v1
  have e : 8*v = (m:ℝ)/2^g := by rw [hv, pow_add]; field_simp; norm_num; ring
  have l : ev (nearLine g) (m:ℝ)/2^(nearU g) = 4*v*(ev (AsIf.BesselI.besList 1) (v^2)/2^130) := by
    unfold nearLine nearU
    rw [ev_line _ _ _ _ (by decide +kernel), ← hv, ev_oddList, pow_add, mul_comm 72 (g+3)]
    field_simp
  rw [l, ← e]
  exact s.trans (by gcongr)

theorem nearOk_nearest {g m : ℕ} {y : BitVec 32} (h : nearOk (nearLine g) g m y = true) (le : m ≤ 2^(g+3)) :
    Nearest (besselI 1 ((m:ℝ)/2^g)) y := by
  simp only [nearOk, forceNat_eq, Arc.evalI_eq] at h
  refine inside_nearest h ?_
  have n := near_line le
  rw [← Int.cast_natCast (R := ℝ) m, ev_int, Int.cast_natCast, abs_sub_comm] at n
  refine n.trans (le_of_eq ?_)
  have : 122 ≤ nearU g := by unfold nearU; omega
  push_cast
  rw [show (2:ℝ)^(nearU g) = 2^(nearU g - 122)*2^122 by rw [← pow_add, Nat.sub_add_cancel this]]
  field_simp

/-- The product with `x`. -/
theorem small_product {a : BitVec 32} (fa : finite a) (lo : 1/2^40 ≤ real a) (hi : real a ≤ 4) :
    Fit (3*real a*(1+1/2^19)) (asif_df_mul_f (evalT U04 (nearArg a)) a) ∧
      |dv (asif_df_mul_f (evalT U04 (nearArg a)) a) - besselI 1 (real a)| ≤ 77/2/2^48*real a := by
  obtain ⟨-, V, v⟩ := small_value fa lo hi
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨W, w⟩ := mulf_fit V fa (abs_of_pos x0).le (by norm_num at *; linarith) (by norm_num at *; linarith)
  refine ⟨W, ?_⟩
  generalize asif_df_mul_f (evalT U04 (nearArg a)) a = p at *
  generalize dv (evalT U04 (nearArg a)) = q at *
  rw [besselI_eq, pow_one]
  generalize BesselI.F 1 (real a^2/4) = f at *
  generalize real a = x at *
  have t := abs_add_le (dv p - q*x) ((q - f/2)*x)
  rw [show dv p - q*x + (q - f/2)*x = dv p - x/2*f by ring, abs_mul (q-f/2), abs_of_pos x0] at t
  have : |q - f/2| *x ≤ 32/2^48*x := by gcongr
  norm_num [-abs_nonneg] at *; linarith

/-- The errors of the code in units of `2^-(60+g)`. -/
def nearErr (s : ℕ) : ℕ := [77*2^35, 716*2^33, 4702*2^33].getD s 0

theorem near_place {a : BitVec 32} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x41000000) : ∃ k g m,
    k ∈ List.range' 115 16 ∧ nearG k = g ∧ nearLo k ≤ m ∧ m < nearHi k ∧ m < 2^24 ∧ 21 ≤ g ∧ g ≤ 35 ∧
    a.toNat = (149-g)*2^23 + m ∧ real a = m/2^g ∧ I1.main a = fadd (nearPart (nearS k) a).hi (nearPart (nearS k) a).lo ∧
    finite (nearPart (nearS k) a).hi ∧ finite (nearPart (nearS k) a).lo ∧
    |dv (nearPart (nearS k) a) - besselI 1 (real a)| ≤ ((nearErr (nearS k) : ℕ) : ℝ)/2^(60+g) := by
  obtain ⟨g, m, g1, g2, m1, m2, e, hg, hm, r, fa⟩ := code_parts (a := a) (by omega) (by omega)
  have m1R : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2R : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have c8 : flt a 0x41000000#32 = true := by
    rw [flt_nat (by omega) (by decide), decide_eq_true_eq]; exact hi
  have c4 : flt a 0x40800000#32 = decide (a.toNat < 0x40800000) := flt_nat (by omega) (by decide)
  have c6 : flt a 0x40c00000#32 = decide (a.toNat < 0x40c00000) := flt_nat (by omega) (by decide)
  unfold I1.main nearSum
  rw [c8, cond_t, c4, c6]
  rcases Nat.lt_or_ge a.toNat 0x40800000 with h | h
  · have t : ∀ k ∈ List.range' 115 14, k ∈ List.range' 115 16 ∧ nearG k = 150-k ∧ nearLo k = 2^23 ∧ nearHi k = 2^24 ∧ nearS k = 0 := by
      decide
    obtain ⟨t1, t2, t3, t4, t5⟩ := t (a.toNat/2^23) (by rw [List.mem_range'_1]; omega)
    have x0 : 1/2^20 ≤ real a := by
      rw [r]
      calc (1:ℝ)/2^20 ≤ 2^23/2^35 := by norm_num
        _ ≤ (m:ℝ)/2^g := by gcongr <;> [norm_num; omega]
    have x4 : real a ≤ 4 := by
      rw [r]
      calc (m:ℝ)/2^g ≤ 2^24/2^22 := by gcongr <;> [norm_num; omega]
        _ = _ := by norm_num
    obtain ⟨F, v⟩ := small_product fa (le_trans (by norm_num) x0) x4
    refine ⟨a.toNat/2^23, g, m, t1, by rw [t2, hg], by rw [t3]; exact m1, by rw [t4]; exact m2, m2, by omega, by omega, e, r, ?_⟩
    rw [t5, decide_eq_true h, cond_t]
    refine ⟨rfl, F.hi, F.lo, v.trans ?_⟩
    rw [r]
    calc 77/2/2^48*((m:ℝ)/2^g) ≤ 77/2/2^48*(2^24/2^g) := by gcongr
      _ = _ := by rw [show nearErr 0 = 77*2^35 from rfl, pow_add]; push_cast; field_simp; norm_num
  · have g21 : g = 21 := by omega
    subst g21
    rw [decide_eq_false (by omega), cond_f]
    rcases Nat.lt_or_ge a.toNat 0x40c00000 with h' | h'
    · have m3 : (m:ℝ) ≤ 3*2^22 := by exact_mod_cast (by omega : m ≤ 3*2^22)
      obtain ⟨-, F, v⟩ := mid_value m1 m2 e (by rw [r, le_div_iff₀ (by positivity)]; linarith) (by
        rw [r, div_le_iff₀ (by positivity)]; linarith)
      refine ⟨129, 21, m, by decide, rfl, m1, (by omega : m < 3*2^22), m2, le_rfl, by norm_num, e, r, ?_⟩
      rw [decide_eq_true h', cond_t]
      exact ⟨rfl, F.hi, F.lo, v.trans (le_of_eq (by rw [show nearErr (nearS 129) = 716*2^33 from by decide +kernel]; push_cast; norm_num))⟩
    · have m3 : 3*2^22 ≤ (m:ℝ) := by exact_mod_cast (by omega : 3*2^22 ≤ m)
      obtain ⟨-, F, v⟩ := high_value m1 m2 e (by rw [r, le_div_iff₀ (by positivity)]; linarith) (by
        rw [r, div_le_iff₀ (by positivity)]; linarith)
      refine ⟨130, 21, m, by decide, rfl, (by omega : 3*2^22 ≤ m), m2, m2, le_rfl, by norm_num, e, r, ?_⟩
      rw [decide_eq_false (by omega), cond_f]
      exact ⟨rfl, F.hi, F.lo, v.trans (le_of_eq (by rw [show nearErr (nearS 130) = 4702*2^33 from by decide +kernel]; push_cast; norm_num))⟩

theorem near_room : ∀ k ∈ List.range' 115 16, nearErr (nearS k) + 2^9 ≤ nearNeed (nearS k)*2^9 ∧ nearErr (nearS k) ≤ 2^46 := by
  decide

theorem near_nearest {a : BitVec 32} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x41000000) (tab : a ∉ AsIf.I1.hardWords) :
    Nearest (besselI 1 (real a)) (I1.main a) := by
  obtain ⟨k, g, m, mem, hg, m1, m2, m24, g1, g2, e, r, main, f1, f2, near⟩ := near_place lo hi
  obtain ⟨room, small⟩ := near_room k mem
  have C := near_clears k mem
  have R := near_runs k mem
  have k131 : k < 131 := by rw [List.mem_range'_1] at mem; omega
  have low : 2^23 ≤ m := by
    have t : ∀ k ∈ List.range' 115 16, 2^23 ≤ nearLo k := by decide
    exact (t k mem).trans m1
  have inn := near_inside k k131
  simp only [nearClear, nearSlice, nearRuns, nearRun, hg, forceNat_eq, forceInts_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at C R inn
  obtain ⟨cover, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, ok⟩ := C u hu
  have inn := Nat.ble_eq.mp (inn u hu)
  have p24 : 2^24 ≤ 2^(g+3) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [main, r]
  rw [r] at near
  generalize nearErr (nearS k) = er at *
  generalize nearNeed (nearS k) = need at *
  by_cases skip : m ∈ u.band.skip
  · have p := R u hu m skip
    rw [forceWord_eq, BesselI.wordOf_eq e, nearF_eq,
      show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at p
    exact nearOk_nearest (p.resolve_left tab) (by omega)
  generalize nearPart (nearS k) a = V at *
  have P : (0:ℝ) < 2^g := by positivity
  have pos : 0 < dv V := by
    have h1 : (m:ℝ)/2^g/2 ≤ besselI 1 ((m:ℝ)/2^g) := by
      rw [besselI_eq, pow_one]
      have := F_ge 1 (z := ((m:ℝ)/2^g)^2/4) (by positivity)
      rw [Nat.factorial_one, Nat.cast_one, div_one] at this
      exact le_mul_of_one_le_right (by positivity) this
    have h2 : (er:ℝ)/2^(60+g) ≤ 2^46/2^(60+g) := by gcongr; exact_mod_cast small
    have h3 : (2:ℝ)^46/2^(60+g) < (m:ℝ)/2^g/2 := by
      have : (2:ℝ)^23 ≤ m := by exact_mod_cast low
      rw [pow_add, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      calc (2:ℝ)^46*(2^g*2) = 2^47*2^g := by ring
        _ < 2^83*2^g := by gcongr <;> norm_num
        _ = 2^23*(2^60*2^g) := by ring
        _ ≤ _ := by gcongr
    have := (abs_le.mp near).1
    linarith
  have N := BesselI.sum_nearest f1 f2 pos
  have at' (i : ℕ) (_ : u.band.lo ≤ i) (i2 : i < u.band.lo+u.band.n) :
      |ev (nearLine g) (((i:ℤ)-0 : ℤ) : ℝ)/2^(nearU g + 9) - besselI 1 ((i:ℝ)/2^g)/2^9| ≤ 1/2^131 := by
    have h := near_line (g := g) (m := i) (by omega)
    rw [show (((i:ℤ)-0 : ℤ) : ℝ) = i by rw [_root_.sub_zero, Int.cast_natCast], pow_add, ← div_div, ← sub_div,
      abs_div, abs_of_pos (show (0:ℝ) < 2^9 by positivity)]
    calc _ ≤ (1:ℝ)/2^122/2^9 := by gcongr
      _ = _ := by norm_num
  have mono {i j : ℕ} (h : i ≤ j) : besselI 1 ((i:ℝ)/2^g)/2^9 ≤ besselI 1 ((j:ℝ)/2^g)/2^9 := by
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    have := I1_mono (x := (i:ℝ)/2^g) (y := (j:ℝ)/2^g) (by positivity) (by gcongr)
    gcongr
  have two (z : ℝ) : (2:ℝ)^(9:ℤ)*(z/2^9) = z := by
    rw [show (2:ℝ)^(9:ℤ) = 2^9 by norm_cast]; field_simp
  have N : Nearest ((2:ℝ)^(9:ℤ)*(dv V/2^9)) (fadd V.hi V.lo) := by rwa [two]
  suffices h : Nearest ((2:ℝ)^(9:ℤ)*(besselI 1 ((m:ℝ)/2^g)/2^9)) (fadd V.hi V.lo) by rwa [two] at h
  refine piece_nearest ok (f := fun i => besselI 1 ((i:ℝ)/2^g)/2^9) (e1 := 1/2^131) (e2 := er/2^(60+g)/2^9) at' ?_ ul uh skip
    (.inl ⟨mono ul, mono (by unfold Band.last; omega)⟩) ?_ N
  · have room : (er:ℝ) + 2^9 ≤ need*2^9 := by exact_mod_cast room
    rw [ug]
    have G : (0:ℝ) < 2^(60+g) := by positivity
    have small' : (1:ℝ)/2^131 ≤ 1/2^(60+g) := by
      gcongr <;> [norm_num; omega]
    have : (er:ℝ)/2^(60+g)/2^9 + 1/2^(60+g) ≤ need/2^(60+g) := by
      rw [div_right_comm, ← add_div]; gcongr
      rw [div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]; linarith
    linarith
  · rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^9 by positivity)]
    gcongr

/-! ### Small inputs -/

/-- `I_1 x` is a little more than `x/2`. -/
theorem half_near {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1/2^12) : x/2 < besselI 1 x ∧ besselI 1 x ≤ x/2*(1+x^2/6) := by
  have z0 : 0 < x^2/4 := by positivity
  have z1 : x^2/4 ≤ 1/2^26 := by
    calc x^2/4 ≤ (1/2^12)^2/4 := by gcongr
      _ = _ := by norm_num
  have h := F_near 1 2 (z := x^2/4) (by rw [abs_of_pos z0]; norm_num at *; linarith)
  rw [abs_of_pos z0] at h
  rw [besselI_eq, pow_one]
  generalize hz : x^2/4 = z at *
  have e : x^2 = 4*z := by rw [← hz]; ring
  rw [e]
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have sq : z^2 ≤ z/2^26 := by rw [pow_two]; exact (mul_le_mul_of_nonneg_left z1 z0.le).trans (le_of_eq (by ring))
  obtain ⟨a, b⟩ := abs_le.mp h
  have x2 : 0 < x/2 := by linarith
  constructor
  · refine lt_mul_of_one_lt_right x2 ?_
    norm_num at *; linarith
  · refine mul_le_mul_of_nonneg_left ?_ x2.le
    norm_num at *; linarith

/-! ### From 8 on -/

theorem scale_length (a : ℤ) (l : List ℤ) : (Poly.scale a l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [Poly.scale, List.length_cons, ih]

theorem der_length (l : List ℤ) : (der l).length = l.length - 1 := by
  cases l with
  | nil => rfl
  | cons a l => rw [der, derFrom_length, List.length_cons, Nat.add_sub_cancel]


/-- The scale and the shift of a cell. -/
theorem cell_facts : (∀ n < 16, 8 ≤ n → cellG n = 20 ∧ cellS n = 3) ∧ (∀ n < 32, 16 ≤ n → cellG n = 19 ∧ cellS n = 1) ∧
    (∀ n < 64, 32 ≤ n → cellG n = 18 ∧ cellS n = 1) ∧ ∀ n < 128, 64 ≤ n → cellG n = 17 ∧ cellS n = 1 := by decide +kernel

/-- The line of a cell, from its start to its end. -/
theorem cell_line {n g m : ℕ} (h8 : 8 ≤ n) (h92 : n < 92) (hg : cellG n = g) (g1 : 1 ≤ g) (lo : n*2^g ≤ m) (hi : m ≤ (n+1)*2^g) :
    |ev (cellLine n) (((m:ℤ)-(cellO n:ℤ) : ℤ) : ℝ)/2^(cellU n) - besselI 1 ((m:ℝ)/2^g)| ≤ besselI 1 ((m:ℝ)/2^g)/2^79 := by
  have P : (0:ℝ) < 2^g := by positivity
  have x1 : (n:ℝ) ≤ (m:ℝ)/2^g := by rw [le_div_iff₀ P]; exact_mod_cast lo
  have x2 : (m:ℝ)/2^g ≤ n+1 := by rw [div_le_iff₀ P]; exact_mod_cast hi
  have c := (cell_ok h8 h92 _ ⟨x1, x2⟩).2
  unfold cellLine cellO cellU
  rw [hg, cell_value (N := 22) (n := n) (m := m) g1 (by rw [scale_length, der_length, taylor_length]), ev_scale, Int.cast_ofNat]
  generalize (m:ℝ)/2^g = x at *
  generalize 2*ev (der (taylor n (centers.getD (n-8) (0, 0)))) (2*x - (2*n+1)) = p at *
  rw [show p/2^90 - besselI 1 x = (p - 2^90*besselI 1 x)/2^90 by field_simp, abs_div, abs_of_pos (show (0:ℝ) < 2^90 by positivity),
    div_le_iff₀ (by positivity)]
  calc _ ≤ 2^90*besselI 1 x/2^79 := c
    _ = _ := by ring

theorem cellOk_nearest {n g m : ℕ} {y : BitVec 32} (h : cellOk (cellLine n) n m y = true) (h8 : 8 ≤ n) (h92 : n < 92)
    (hg : cellG n = g) (g1 : 1 ≤ g) (lo : n*2^g ≤ m) (hi : m ≤ (n+1)*2^g) : Nearest (besselI 1 ((m:ℝ)/2^g)) y := by
  simp only [cellOk, forceNat_eq, Arc.evalI_eq, forceInt_eq] at h
  refine inside_nearest h ?_
  have near := cell_line h8 h92 hg g1 lo hi
  rw [ev_int] at near
  have P : (0:ℝ) < 2^(cellU n) := by positivity
  generalize Poly.eval (cellLine _) _ = S at *
  have pos := I1_nonneg (x := (m:ℝ)/2^g) (by positivity)
  generalize besselI 1 ((m:ℝ)/2^g) = v at *
  obtain ⟨a, b⟩ := abs_le.mp near
  have up : v ≤ 2*(S/2^(cellU n)) := by norm_num at *; linarith
  have fl : (S:ℝ)/2^78 ≤ ((S/2^78+1 : ℤ) : ℝ) := by
    have := Int.lt_ediv_add_one_mul_self S (show (0:ℤ) < 2^78 by norm_num)
    have : (S:ℝ) < ((S/2^78 : ℤ)+1)*2^78 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; push_cast; exact this.le
  rw [abs_sub_comm]
  calc _ ≤ v/2^79 := near
    _ ≤ 2*(S/2^(cellU n))/2^79 := by gcongr
    _ = (S:ℝ)/2^78/2^(cellU n) := by ring
    _ ≤ _ := by gcongr

/-- The results overflow from `topFrom/2^17` on. -/
theorem top_low : (2:ℝ)^128 ≤ besselI 1 ((topFrom:ℝ)/2^17)*(1-1/2^37) ∧ (topFrom:ℝ)/2^17 ≤ 92 := by
  obtain ⟨t, t1, t2⟩ := top_ok
  simp only [Arc.evalI_eq, decide_eq_true_eq] at t
  have c := cell_line (n := 91) (m := topFrom) (by norm_num) (by norm_num) (show cellG 91 = 17 by decide) (by norm_num) t1 t2.le
  rw [ev_int] at c
  generalize Poly.eval (cellLine 91) _ = S at *
  have t3 : ((2^(cellU 91 + 128) : ℕ) : ℝ) + ((S/2^36+1 : ℤ) : ℝ) ≤ S := by
    have : ((2^(cellU 91 + 128) : ℕ) : ℤ) + (S/2^36+1) ≤ S := by omega
    exact_mod_cast this
  have fl : (S:ℝ)/2^36 ≤ ((S/2^36+1 : ℤ) : ℝ) := by
    have := Int.lt_ediv_add_one_mul_self S (show (0:ℤ) < 2^36 by norm_num)
    have : (S:ℝ) < ((S/2^36 : ℤ)+1)*2^36 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; push_cast; exact this.le
  have Q : (0:ℝ) < 2^(cellU 91) := by positivity
  have low : (2:ℝ)^128 ≤ (S:ℝ)/2^(cellU 91)*(1-1/2^36) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Q, ← pow_add, add_comm 128]
    rw [Nat.cast_pow, Nat.cast_ofNat] at t3
    generalize (2:ℝ)^(cellU 91 + 128) = Z at *
    linarith
  refine ⟨?_, by rw [div_le_iff₀ (by positivity)]; exact_mod_cast t2.le⟩
  have m5 := I1_nonneg (x := (topFrom:ℝ)/2^17) (by positivity)
  generalize besselI 1 ((topFrom:ℝ)/2^17) = B at *
  generalize (S:ℝ)/2^(cellU 91) = T at *
  have b1 : T ≤ B*(1+1/2^79) := by linarith [(abs_le.mp c).2]
  have b2 : T*(1-1/2^36) ≤ B*(1+1/2^79)*(1-1/2^36) := mul_le_mul_of_nonneg_right b1 (by norm_num)
  have b3 : B*((1+1/2^79)*(1-1/2^36)) ≤ B*(1-1/2^37) := mul_le_mul_of_nonneg_left (by norm_num) (by linarith)
  linarith

theorem far_nearest {a : BitVec 32} (lo : 0x41000000 ≤ a.toNat) (hi : a.toNat < 0x42b80000) (tab : a ∉ AsIf.I1.hardWords) :
    Nearest (besselI 1 (real a)) (I1.main a) := by
  obtain ⟨g, m, g1, -, m1, m2, e, hg, hm, r, fa⟩ := code_parts (a := a) (by omega) (by omega)
  have P : (0:ℝ) < 2^g := by positivity
  have gg : 17 ≤ g ∧ g ≤ 20 := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = m/2^g := ⟨_, rfl⟩
  have n1 : n*2^g ≤ m := by rw [hn]; exact Nat.div_mul_le_self _ _
  have n2 : m < (n+1)*2^g := by rw [hn]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m (Nat.pow_pos (by decide))
  -- The cell, the scale and the polynomial.
  have places : 8 ≤ n ∧ n < 92 ∧ cellG n = g ∧ (cellS n = 3 ∧ n < 16 ∧ a.toNat < 0x41800000 ∨ cellS n = 1 ∧ 16 ≤ n ∧ 0x41800000 ≤ a.toNat) := by
    obtain ⟨g17, g20⟩ := gg
    interval_cases g
    · have : 64 ≤ n ∧ n < 92 := by omega
      have f := cell_facts.2.2.2 n (by omega) this.1
      exact ⟨by omega, this.2, f.1, .inr ⟨f.2, by omega, by omega⟩⟩
    · have : 32 ≤ n ∧ n < 64 := by omega
      have f := cell_facts.2.2.1 n this.2 this.1
      exact ⟨by omega, by omega, f.1, .inr ⟨f.2, by omega, by omega⟩⟩
    · have : 16 ≤ n ∧ n < 32 := by omega
      have f := cell_facts.2.1 n this.2 this.1
      exact ⟨by omega, by omega, f.1, .inr ⟨f.2, by omega, by omega⟩⟩
    · have : 8 ≤ n ∧ n < 16 := by omega
      have f := cell_facts.1 n this.2 this.1
      exact ⟨by omega, by omega, f.1, .inl ⟨f.2, by omega, by omega⟩⟩
  obtain ⟨n8, n92, cg, sh⟩ := places
  have x1 : (n:ℝ) ≤ real a := by rw [r, le_div_iff₀ P]; exact_mod_cast n1
  have x2 : real a ≤ n+1 := by rw [r, div_le_iff₀ P]; exact_mod_cast n2.le
  have n8R : (8:ℝ) ≤ n := by exact_mod_cast n8
  have main : I1.main a = farOut (evalT (farT 1 (cellS n)) (farArg (cellS n) a)) a := by
    unfold I1.main
    rw [flt_nat (by omega) (by decide), decide_eq_false (by change ¬ a.toNat < 0x41000000; omega), cond_f,
      fle_nat (by decide) (by omega)]
    rcases sh with ⟨s, -, h⟩ | ⟨s, -, h⟩
    · rw [s, decide_eq_false (by change ¬ 0x41800000 ≤ a.toNat; omega), cond_f]
    · rw [s, decide_eq_true (by change 0x41800000 ≤ a.toNat; omega), cond_t]
  have top : real a ≤ 2^(24-g) := by
    rw [r, div_le_iff₀ P, ← pow_add, show 24-g+g = 24 by omega]; exact_mod_cast m2.le
  obtain ⟨V, N, near⟩ := far_value (n := 1) (s := cellS n) (e := 24-g) (by norm_num) (by omega) (by
    rcases sh with ⟨s, h, -⟩ | ⟨s, h, -⟩
    · have : (n:ℝ) + 1 ≤ 16 := by exact_mod_cast h
      exact .inl ⟨s, by linarith, by linarith⟩
    · have : (16:ℝ) ≤ n := by exact_mod_cast h
      exact .inr ⟨s, by linarith⟩) (by omega) top (by omega)
  rw [← main] at N
  have pos := I1_nonneg (x := real a) (by linarith)
  rcases Nat.lt_or_ge m (cellEnd n) with fin | past
  swap
  · -- The results overflow.
    have n91 : n = 91 := by
      by_contra ne
      unfold cellEnd at past
      rw [show Nat.beq n 91 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact ne, cond_f, cg] at past
      omega
    subst n91
    have g17 : g = 17 := by rw [← cg]; decide
    subst g17
    have m3 : (topFrom:ℝ)/2^17 ≤ real a := by
      rw [r]; gcongr; exact_mod_cast past
    have m4 := I1_mono (x := (topFrom:ℝ)/2^17) (y := real a) (by positivity) m3
    have m5 := top_low.1
    generalize besselI 1 ((topFrom:ℝ)/2^17) = B at *
    generalize besselI 1 (real a) = A at *
    have big : (2:ℝ)^128 ≤ A*(1-1/2^37) := m5.trans (mul_le_mul_of_nonneg_right m4 (by norm_num))
    have hV : (2:ℝ)^128 ≤ V := by
      have := (abs_le.mp near).1
      norm_num at *; linarith
    rw [N.unique (nearest_top hV)]
    exact nearest_top (by norm_num at *; linarith)
  have C := cell_clears n (by rw [List.mem_range'_1]; omega)
  have R := cell_runs n (by rw [List.mem_range'_1]; omega)
  have inn := cell_inside n n92
  simp only [cellClear, cellSlice, cellRuns, cellRun, cg, forceNat_eq, forceInts_eq, Arc.evalI_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at C R inn
  obtain ⟨cover, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover n1 fin
  obtain ⟨ug, ok⟩ := C u hu
  obtain ⟨i1, i2⟩ := inn u hu
  have i1 := Nat.ble_eq.mp i1
  have i2 := Nat.ble_eq.mp i2
  by_cases skip : m ∈ u.band.skip
  · have p := R u hu m skip
    rw [forceWord_eq, BesselI.wordOf_eq e,
      show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at p
    have k := farF_sound (p.resolve_left tab)
    rw [← main] at k
    rw [r]
    exact cellOk_nearest k n8 n92 cg g1 n1 n2.le
  -- The sweep.
  have l1 : m ≤ u.band.last := by unfold Band.last; omega
  have l2 : u.band.last < u.band.lo+u.band.n := by unfold Band.last; omega
  have line := cell_line n8 n92 cg g1 (m := u.band.last) (by omega) (by omega)
  have F1 := I1_nonneg (x := (u.band.last:ℝ)/2^g) (by positivity)
  have mono {i j : ℕ} (h : i ≤ j) : besselI 1 ((i:ℝ)/2^g) ≤ besselI 1 ((j:ℝ)/2^g) := by
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    exact I1_mono (by positivity) (by gcongr)
  have PE : (0:ℝ) < 2^(cellE n) := by positivity
  have at' (i : ℕ) (h1 : u.band.lo ≤ i) (h2 : i < u.band.lo+u.band.n) :
      |ev (cellLine n) (((i:ℤ)-(cellO n:ℤ) : ℤ) : ℝ)/2^(cellU n + cellE n) - besselI 1 ((i:ℝ)/2^g)/2^(cellE n)| ≤
        besselI 1 ((u.band.last:ℝ)/2^g)/2^79/2^(cellE n) := by
    have h := cell_line n8 n92 cg g1 (m := i) (by omega) (by omega)
    rw [show ev (cellLine n) (((i:ℤ)-(cellO n:ℤ) : ℤ) : ℝ)/2^(cellU n + cellE n) - besselI 1 ((i:ℝ)/2^g)/2^(cellE n) =
      (ev (cellLine n) (((i:ℤ)-(cellO n:ℤ) : ℤ) : ℝ)/2^(cellU n) - besselI 1 ((i:ℝ)/2^g))/2^(cellE n) by rw [pow_add, ← div_div, ← sub_div],
      abs_div, abs_of_pos PE]
    have := mono (show i ≤ u.band.last by unfold Band.last; omega)
    gcongr
    exact h.trans (by gcongr)
  have two (z : ℝ) : (2:ℝ)^((cellE n : ℕ) : ℤ)*(z/2^(cellE n)) = z := by rw [zpow_natCast]; field_simp
  have N : Nearest ((2:ℝ)^((cellE n : ℕ) : ℤ)*(V/2^(cellE n))) (I1.main a) := by rwa [two]
  suffices h : Nearest ((2:ℝ)^((cellE n : ℕ) : ℤ)*(besselI 1 ((m:ℝ)/2^g)/2^(cellE n))) (I1.main a) by rw [two] at h; rwa [r]
  have up := mono l1
  rw [r] at near
  have c1 : (0:ℝ) ≤ 5*2^(24-g)+55 := by positivity
  have c2 : (5:ℝ)*2^(24-g)+55 ≤ 695 := by
    have : (2:ℝ)^(24-g) ≤ 2^7 := by gcongr <;> [norm_num; omega]
    norm_num at *; linarith
  refine piece_nearest ok (f := fun i => besselI 1 ((i:ℝ)/2^g)/2^(cellE n)) (e1 := besselI 1 ((u.band.last:ℝ)/2^g)/2^79/2^(cellE n))
    (e2 := (5*2^(24-g)+55)/2^48*besselI 1 ((u.band.last:ℝ)/2^g)/2^(cellE n)) at' ?_ ul uh skip
    (.inl ⟨?_, ?_⟩) ?_ N
  · rw [ev_int] at line
    have U12 : 12+g ≤ cellU n + cellE n := by unfold cellU; omega
    have d0 : 0 < 2^(cellU n + cellE n - 12 - g) := Nat.pow_pos (by decide)
    have q := Nat.lt_mul_div_succ (farRel g*(Poly.eval (cellLine n) ((u.band.last:ℤ)-(cellO n:ℤ))).toNat) d0
    rw [ug]
    generalize Poly.eval (cellLine n) ((u.band.last:ℤ)-(cellO n:ℤ)) = v at *
    generalize farRel g*v.toNat/2^(cellU n + cellE n - 12 - g) + 1 = need at *
    have vt : (v:ℝ) ≤ (v.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat v
    have fr : ((farRel g : ℕ) : ℝ) = 5*2^(24-g)+55 + 1 := by unfold farRel; push_cast; ring
    have q : ((farRel g : ℕ) : ℝ)*v ≤ 2^(cellU n + cellE n - 12 - g)*need := by
      have : ((farRel g : ℕ) : ℝ)*(v.toNat:ℝ) ≤ 2^(cellU n + cellE n - 12 - g)*need := by exact_mod_cast q.le
      exact (mul_le_mul_of_nonneg_left vt (Nat.cast_nonneg _)).trans this
    have nd : ((farRel g : ℕ) : ℝ)*(v/2^(cellU n))/2^48/2^(cellE n) ≤ need/2^(60+g) := by
      have e : (2:ℝ)^(cellU n)*2^48*2^(cellE n) = 2^(cellU n + cellE n - 12 - g)*2^(60+g) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      rw [show ((farRel g : ℕ) : ℝ)*(v/2^(cellU n))/2^48/2^(cellE n) = (farRel g : ℕ)*v/(2^(cellU n)*2^48*2^(cellE n)) by field_simp, e,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (2:ℝ)^(cellU n + cellE n - 12 - g)*need*2^(60+g) := mul_le_mul_of_nonneg_right q (by positivity)
        _ = (need:ℝ)*(2^(cellU n + cellE n - 12 - g)*2^(60+g)) := by ring
    refine le_trans ?_ nd
    rw [fr, ← add_div]
    refine div_le_div_of_nonneg_right ?_ PE.le
    generalize (v:ℝ)/2^(cellU n) = T at *
    generalize besselI 1 ((u.band.last:ℝ)/2^g) = Fl at *
    generalize (5:ℝ)*2^(24-g)+55 = c at *
    have low : Fl*(1-1/2^79) ≤ T := by linarith [(abs_le.mp line).1]
    have h1 : (c+1)*(Fl*(1-1/2^79)) ≤ (c+1)*T := mul_le_mul_of_nonneg_left low (by linarith)
    have h2 : c*Fl ≤ 695*Fl := mul_le_mul_of_nonneg_right c2 (by linarith)
    have h3 : (c+1)*(Fl*(1-1/2^79)) = c*Fl + Fl - (c*Fl + Fl)/2^79 := by ring
    rw [show Fl/2^79 + c/2^48*Fl = (Fl/2^31 + c*Fl)/2^48 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at *; linarith
  · have := mono ul; exact div_le_div_of_nonneg_right this PE.le
  · exact div_le_div_of_nonneg_right up PE.le
  · rw [← sub_div, abs_div, abs_of_pos PE]
    refine div_le_div_of_nonneg_right (near.trans ?_) PE.le
    gcongr

/-! ### The table, and the assembly -/

theorem table_nearest {l : List (BitVec 32)} (hl : l ∈ ASIF_HARD_I1) :
    Nearest (besselI 1 (real (at1 l 0#32))) (at1 l 1#32) := by
  have t := List.all_eq_true.mp table_ok _ hl
  have rng : ∀ l ∈ ASIF_HARD_I1, 2^23 ≤ (at1 l 0#32).toNat ∧ (at1 l 0#32).toNat < 149*2^23 := by decide +kernel
  obtain ⟨r1, r2⟩ := rng l hl
  generalize at1 l 0#32 = a at *
  generalize at1 l 1#32 = y at *
  obtain ⟨g, m, g1, -, m1, m2, e, hg, hm, r, -⟩ := code_parts r1 r2
  simp only [tableEntry, forceNat_eq] at t
  rw [← hg, ← hm] at t
  rw [r]
  by_cases b : a.toNat/2^23 ≤ 129
  · rw [show Nat.ble (a.toNat/2^23) 129 = true from Nat.ble_eq.mpr b, cond_t, Bool.and_eq_true] at t
    exact nearOk_nearest t.2 (m2.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [show Nat.ble (a.toNat/2^23) 129 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact b, cond_f] at t
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at t
    obtain ⟨-, ⟨⟨h8, h91⟩, cg⟩, ok⟩ := t
    exact cellOk_nearest ok h8 (by omega) cg g1 (Nat.div_mul_le_self _ _)
      (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ m (Nat.pow_pos (by decide))).le)

/-! ### Halves, and the assembly -/

theorem half_word {x : BitVec 32} (h : 2^24 ≤ x.toNat % 2^31) (fx : finite x) :
    finite (fmul x 0x3f000000#32) ∧ real (fmul x 0x3f000000#32) = real x/2 := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have half : finite 0x3f000000#32 := by unfold finite; decide +kernel
  have v := (val_code x).1
  have e : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) = 2*value AsIf.EFT.Lane.F.n (x.toNat % 2^31 - 2^23) := by
    rw [value_fields (by omega), value_fields (c := x.toNat % 2^31 - 2^23) (by omega)]
    rw [show (x.toNat % 2^31 - 2^23) % 2^23 = x.toNat % 2^31 % 2^23 by omega,
      show x.toNat % 2^31 / 2^23 - 1 = ((x.toNat % 2^31 - 2^23)/2^23 - 1) + 1 by omega, Nat.pow_succ]
    ring
  rw [e] at v
  obtain ⟨y, hy, m⟩ : ∃ y : ℤ, val x = 2*y ∧ y.natAbs = value AsIf.EFT.Lane.F.n (x.toNat % 2^31 - 2^23) :=
    ⟨val x/2, by omega, by omega⟩
  obtain ⟨f, r⟩ := mul_exact (y := y) fx half (by
    rw [hy, show val 0x3f000000#32 = 2^148 by decide +kernel]; ring) ⟨_, by rw [F_inf]; omega, m.symm⟩
  refine ⟨f, ?_⟩
  unfold real
  rw [show val (fmul x 0x3f000000#32) = y from r, hy]
  push_cast; ring

/-- Below `2^-12` the result is half of `x`. -/
theorem half_rounds {x : BitVec 32} (lo : 0x1000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x39800000) :
    Rounds (besselI 1 (real x)) (as_if_i1f_cr x) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  obtain ⟨fw, e⟩ := half_word (by omega) fx
  have rm : real (AsIf.Atan.mag x) = |real x| := Hypot1.real_mag x
  have m := AsIf.Atan.mag_toNat x
  have r := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have v1 : value AsIf.EFT.Lane.F.n (AsIf.Atan.mag x).toNat ≤ 2^137 := by
    rw [← show value AsIf.EFT.Lane.F.n 0x39800000 = 2^137 by decide +kernel]; exact value_le.mpr (by omega)
  have v0 : 1 ≤ value AsIf.EFT.Lane.F.n (AsIf.Atan.mag x).toNat := by
    rw [← show value AsIf.EFT.Lane.F.n 1 = 1 by decide +kernel]; exact value_le.mpr (by omega)
  have v1 : (value AsIf.EFT.Lane.F.n (AsIf.Atan.mag x).toNat : ℝ) ≤ 2^137 := by exact_mod_cast v1
  have v0 : (1:ℝ) ≤ value AsIf.EFT.Lane.F.n (AsIf.Atan.mag x).toNat := by exact_mod_cast v0
  rw [rm] at r
  have t0 : 0 < |real x| := by rw [r]; positivity
  have t1 : |real x| ≤ 1/2^12 := by rw [r, div_le_iff₀ (by positivity)]; exact v1.trans (by norm_num)
  obtain ⟨b1, b2⟩ := half_near t0 t1
  rw [eq_half lo hi]
  refine Hypot1.rounds_close fw ?_
  rw [e, abs_div, abs_two]
  have sq : |real x|^2/6 < 1/2^25 := by
    calc |real x|^2/6 ≤ (1/2^12)^2/6 := by gcongr
      _ < _ := by norm_num
  have near : |besselI 1 |real x| - |real x|/2| < 1/2^25*(|real x|/2) := by
    rw [abs_of_pos (by linarith)]
    have := mul_lt_mul_of_pos_left sq (show 0 < |real x|/2 by linarith)
    linarith
  rcases abs_choice (real x) with c | c
  · rw [c] at near ⊢; exact near
  · have o : besselI 1 (real x) = -besselI 1 |real x| := by rw [c, besselI_zero]; ring
    have h : real x = -|real x| := by rw [c]; ring
    rw [o, show -besselI 1 |real x| - real x/2 = -(besselI 1 |real x| - |real x|/2) by linarith, abs_neg]
    exact near

/-- The smallest numbers are halved, and ties go away from zero. -/
theorem tiny_nearest {x y : BitVec 32} (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x1000000)
    (hy : y.toNat = (x.toNat % 2^31 + 1)/2) : Nearest (besselI 1 (real (AsIf.Atan.mag x))) y := by
  have m := AsIf.Atan.mag_toNat x
  have r := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  rw [m, value_low (by omega)] at r
  generalize x.toNat % 2^31 = k at *
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have k2 : (k:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : k ≤ 2^24)
  generalize real (AsIf.Atan.mag x) = t at *
  have t0 : 0 < t := by rw [r]; positivity
  have t1 : t ≤ 1/2^125 := by rw [r, div_le_iff₀ (by positivity)]; exact k2.trans (le_of_eq (by norm_num))
  obtain ⟨b1, b2⟩ := half_near t0 (t1.trans (by norm_num))
  have half : t/2*2^150 = k := by rw [r]; field_simp
  have g1 := mul_lt_mul_of_pos_right b1 (show (0:ℝ) < 2^150 by positivity)
  have g2 := mul_le_mul_of_nonneg_right b2 (show (0:ℝ) ≤ 2^150 by positivity)
  rw [half] at g1
  rw [show t/2*(1+t^2/6)*2^150 = t/2*2^150*(1+t^2/6) by ring, half] at g2
  have small : (k:ℝ)*(t^2/6) ≤ 1/2 := by
    calc (k:ℝ)*(t^2/6) ≤ 2^24*((1/2^125)^2/6) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨c, hc⟩ : ∃ c, c = (k+1)/2 := ⟨_, rfl⟩
  have c1 : 2*(c:ℝ) ≤ k+1 := by exact_mod_cast (by omega : 2*c ≤ k+1)
  have c2 : (k:ℝ) ≤ 2*c := by exact_mod_cast (by omega : k ≤ 2*c)
  exact Sqrt1pm1.nearest_unit (c := c) (by omega) (by omega) (by linarith) (by linarith)

/-- The result for `|x|`, and its sign. -/
theorem parts {x : BitVec 32} (f : x.toNat % 2^31 < 0x7f800000) (z : x.toNat % 2^31 ≠ 0)
    (h : x.toNat % 2^31 < 0x1000000 ∨ 0x39800000 ≤ x.toNat % 2^31) :
    ∃ y, Nearest (besselI 1 (real (AsIf.Atan.mag x))) y ∧ as_if_i1f_cr x = AsIf.Atan.sign x ||| y := by
  have m := AsIf.Atan.mag_toNat x
  have small : (AsIf.Atan.mag x).toNat < 2^31 := by omega
  rcases h with t | t
  · obtain ⟨y, hy, e⟩ := eq_tiny z t
    exact ⟨y, tiny_nearest z t hy, e⟩
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x42b80000 with t' | t'
  · rcases eq_main t t' with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · exact ⟨_, e ▸ table_nearest hl, r⟩
    · refine ⟨_, ?_, r⟩
      rcases Nat.lt_or_ge (x.toNat % 2^31) 0x41000000 with c | c
      · exact near_nearest (by omega) (by omega) n
      · exact far_nearest (by omega) (by omega) n
  · refine ⟨_, ?_, eq_top t' f⟩
    have r := Atan.real_of_code (a := AsIf.Atan.mag x) small
    have v : value AsIf.EFT.Lane.F.n 0x42b80000 ≤ value AsIf.EFT.Lane.F.n (AsIf.Atan.mag x).toNat := value_le.mpr (by omega)
    have v0 : value AsIf.EFT.Lane.F.n 0x42b80000 = 92*2^149 := by decide +kernel
    rw [v0] at v
    have v : (92:ℝ)*2^149 ≤ (value AsIf.EFT.Lane.F.n (AsIf.Atan.mag x).toNat : ℝ) := by exact_mod_cast v
    have x1 : 92 ≤ real (AsIf.Atan.mag x) := by rw [r, le_div_iff₀ (by positivity)]; exact v
    have m4 := I1_mono (x := (topFrom:ℝ)/2^17) (by positivity) (top_low.2.trans x1)
    have m5 := I1_nonneg (x := (topFrom:ℝ)/2^17) (by positivity)
    exact nearest_top ((top_low.1.trans (mul_le_of_le_one_right (by linarith) (by norm_num))).trans m4)

end AsIfReal.I1

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane

/-- **`as_if_i1f_cr` is correctly rounded.** For every finite `x`, subnormal numbers included, the result is the
binary32 number nearest to `I_1 x`, ties to even. It is an infinity when `I_1 x` rounds beyond the largest number.
A zero is returned with its sign. -/
theorem i1f_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_i1f_cr x = x) ∨ Rounds (besselI 1 (real x)) (as_if_i1f_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.I1.eq_zero z⟩
    rw [m, z, show Grid.value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at rm
    rw [sg, rm]; simp
  right
  by_cases h : 0x1000000 ≤ x.toNat % 2^31 ∧ x.toNat % 2^31 < 0x39800000
  · exact I1.half_rounds h.1 h.2
  obtain ⟨y, n, e⟩ := I1.parts f z (by omega)
  have pos : 0 < besselI 1 (real (AsIf.Atan.mag x)) := by
    apply BesselI.besselI_pos
    have : 0 < Grid.value F.n (AsIf.Atan.mag x).toNat := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fun c => by
      have := (AsIf.EFT.Lane.value_le (i := (AsIf.Atan.mag x).toNat) (j := 0)).mp c; omega)
    rw [rm]; positivity
  have r := rounds_flip pos n (AsIf.Sincos.neg? x)
  rw [e, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x,
    AsIf.Sincos.or_sign (by have := n.1; omega), sg]
  split at r <;> rename_i c
  · rwa [ite_eq_left c, BesselI.besselI_zero, pow_one, neg_one_mul]
  · rwa [ite_eq_right c]

/-- An infinity and a zero are returned with their sign, and a NaN gives the default NaN. -/
theorem i1f_special : as_if_i1f_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_i1f_cr 0xff800000#32 = 0xff800000#32 ∧
    as_if_i1f_cr 0#32 = 0#32 ∧ as_if_i1f_cr 0x80000000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_i1f_cr x = 0x7fc00000#32 := by
  refine ⟨AsIf.I1.eq_inf (by decide), AsIf.I1.eq_inf (by decide), AsIf.I1.eq_zero (by decide), AsIf.I1.eq_zero (by decide), fun x h => ?_⟩
  rw [AsIf.I1.eq_nan h]
  have nan : Fused.read AsIf.EFT.Lane.F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

end AsIfReal
