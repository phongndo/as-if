import AsIfReal.BesselIScaledNear
import AsIfReal.BesselIFine
import AsIf.MathCore.BesselIWide

/-!
What the checks of `AsIf/MathCore/BesselIWide.lean` prove about `W n x = e^(-x)*I_n x`, for `n = 0` and `n = 1`:
the polynomials on the grid, the sweeps, the listed inputs, and the scaling `W n (4^j*x) ≈ W n x/2^j` for large `x`.
-/

namespace AsIfReal.BesselI
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.Poly Softsign AsIfReal.Erf
open AsIf.Arc (lineFrom)
open AsIf.Cell (forceInts_eq)
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
-- The linter evaluates the statements of the corners.
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 20000

/-! ### Lengths -/

theorem len_scale (a : ℤ) (l : List ℤ) : (scale a l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [scale, List.length_cons, ih]

theorem len_der (l : List ℤ) : (der l).length = l.length - 1 := by
  cases l with
  | nil => rfl
  | cons a l => rw [der, derFrom_length, List.length_cons, Nat.add_sub_cancel]

theorem len_add {a b : List ℤ} (h : b.length ≤ a.length) : (add a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons b l => simp at h
  | cons a l ih => cases b with
    | nil => rfl
    | cons b m =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simp only [Poly.add, List.length_cons, ih h]

theorem ser_length (n k : ℕ) (c : ℤ) : (ser n k c).length = n := by
  induction n generalizing k c with
  | zero => rfl
  | succ n ih => simp only [ser, List.length_cons, ih]

theorem chained_length (c : ℤ) (l : List ℤ) : (chained c l).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => simp only [chained, List.length_cons, ih]

theorem nearW_length : nearW0.length = 107 ∧ nearW1.length = 107 := by
  have h : nearW0.length = 107 := by rw [nearW0, List.length_cons, ser_length]
  refine ⟨h, ?_⟩
  rw [nearW1, len_add (by rw [len_scale, len_der]; omega), len_scale, h]

theorem wide_length (a z : ℕ) (c : ℤ) : (wide a z c).length ≤ 25 ∧ (wide1 a z c).length ≤ 25 := by
  have h : (wide a z c).length ≤ 25 := by
    rw [wide, List.length_cons, chained_length, List.length_take]; omega
  refine ⟨h, ?_⟩
  rw [wide1, len_add (by rw [len_scale, len_scale, len_der]; omega), len_scale]
  exact h

/-! ### The polynomials on the grid -/

theorem small_line {n g m : ℕ} (hn : n < 2) (h : m ≤ 2^(g+3)) :
    |ev (smallLine n g) (m:ℝ)/2^(smallU n g) - W n ((m:ℝ)/2^g)| ≤ 1/2^112 := by
  obtain ⟨v, hv⟩ : ∃ v, v = (m:ℝ)/2^(g+3) := ⟨_, rfl⟩
  have v1 : v ≤ 1 := by rw [hv, div_le_one (by positivity)]; exact_mod_cast h
  obtain ⟨s0, s1⟩ := near_scaled (v := v) (by rw [hv]; positivity) v1 near_ok
  have e : 8*v = (m:ℝ)/2^g := by rw [hv, pow_add]; field_simp; norm_num; ring
  rw [e] at s0 s1
  obtain ⟨l0, l1⟩ := nearW_length
  unfold smallLine smallU
  interval_cases n
  · change |ev (lineFrom (g+3) 106 nearW0) (m:ℝ)/2^(130+106*(g+3)) - _| ≤ _
    rw [ev_line _ _ _ _ (by rw [l0]), ← hv, pow_add, mul_comm 106 (g+3)]
    convert s0 using 2
    field_simp
  · change |ev (lineFrom (g+3) 106 nearW1) (m:ℝ)/2^(133+106*(g+3)) - _| ≤ _
    rw [ev_line _ _ _ _ (by rw [l1]), ← hv, pow_add, mul_comm 106 (g+3)]
    convert s1 using 2
    field_simp

/-- The input of the number `m` in the cell `i`. -/
noncomputable def at' (i m : ℕ) : ℝ := m*2^(i/8)/2^20

theorem cells_ok {i : ℕ} (hi : i < 392) : WideOk i (wideCenters.getD i 0) := by
  have h := widesOk_ok
  simp only [widesOk, serI_eq, forceInts_eq, Arc.evalI_eq] at h
  change wides 0 wideCenters (Poly.eval nearW0 1/2^10) (Poly.eval nearW1 1/2^13) (2^10) = true at h
  obtain ⟨s0, s1⟩ := near_scaled (v := 1) zero_le_one le_rfl near_ok
  rw [show (1:ℝ) = ((1:ℤ):ℝ) by norm_num, ev_int] at s0 s1
  rw [Int.cast_one, mul_one] at s0 s1
  have hu : wideCenters[i]? = some (wideCenters.getD i 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [wideCenters_length]; omega)]; rfl
  have k := wides_sound h (by
    generalize Poly.eval nearW0 1 = a at *
    generalize Poly.eval nearW1 1 = b at *
    have w : ((wideAt 0 : ℕ) : ℝ) = 8 := by norm_num [wideAt, wideZ]
    rw [w]
    have fl (c : ℤ) (k : ℕ) : (c:ℝ)/2^k - 1 ≤ ((c/2^k : ℤ) : ℝ) ∧ ((c/2^k : ℤ) : ℝ) ≤ (c:ℝ)/2^k := by
      have P : (0:ℤ) < 2^k := by positivity
      have h1 := Int.lt_ediv_add_one_mul_self c P
      have h2 := Int.ediv_mul_le c P.ne'
      have h1 : (c:ℝ) < ((c/2^k : ℤ)+1)*2^k := by exact_mod_cast h1
      have h2 : ((c/2^k : ℤ) : ℝ)*2^k ≤ c := by exact_mod_cast h2
      constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; exact h1.le
      · rw [le_div_iff₀ (by positivity)]; exact h2
    have f0 := fl a 10
    have f1 := fl b 13
    generalize ((a/2^10 : ℤ) : ℝ) = x at *
    generalize ((b/2^13 : ℤ) : ℝ) = y at *
    obtain ⟨a1, a2⟩ := abs_le.mp s0
    obtain ⟨b1, b2⟩ := abs_le.mp s1
    have g0 : |x - 2^120*W 0 8| ≤ 2^9 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    have g1 : |y - 2^120*W 1 8| ≤ 2^9 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    refine (sqrt_le_sqrt (add_le_add (sq_le_sq' (abs_le.mp g0).1 (abs_le.mp g0).2)
      (sq_le_sq' (abs_le.mp g1).1 (abs_le.mp g1).2))).trans ?_
    rw [sqrt_le_left (by positivity)]; norm_num) hu
  rwa [zero_add] at k

theorem wide_line {n i m : ℕ} (hn : n < 2) (hi : i < 392) (lo : (8+i%8)*2^20 ≤ m) (up : m ≤ (9+i%8)*2^20) :
    |ev (wideLine n i) (((m:ℤ)-(wideO i:ℤ) : ℤ) : ℝ)/2^(wideU n i) - W n (at' i m)| ≤ 1/2^94 := by
  obtain ⟨next, -, -, -⟩ := wideAt_step i
  have Z : (0:ℝ) < 2^(i/8) := by positivity
  have z : ((wideZ i : ℕ) : ℝ) = 2^(i/8) := by unfold wideZ; push_cast; rfl
  have w : ((wideAt i : ℕ) : ℝ) = 2^(i/8)*(8+(i%8 : ℕ)) := by unfold wideAt wideZ; push_cast; rfl
  have lo : ((8:ℝ)+(i%8 : ℕ))*2^20 ≤ m := by exact_mod_cast lo
  have up : (m:ℝ) ≤ (9+(i%8 : ℕ))*2^20 := by exact_mod_cast up
  have c := cells_ok hi (at' i m) ⟨by
      rw [w, at', le_div_iff₀ (by positivity)]
      calc (2:ℝ)^(i/8)*(8+(i%8 : ℕ))*2^20 = 2^(i/8)*((8+(i%8 : ℕ))*2^20) := by ring
        _ ≤ (2:ℝ)^(i/8)*m := by gcongr
        _ = (m:ℝ)*2^(i/8) := by ring, by
      rw [next, w, z, at', div_le_iff₀ (by positivity)]
      calc (m:ℝ)*2^(i/8) ≤ ((9+(i%8 : ℕ))*2^20)*2^(i/8) := by gcongr
        _ = _ := by ring⟩
  have t : 2*(at' i m)/wideZ i - wideA i = (((m:ℤ)-(wideO i:ℤ) : ℤ) : ℝ)/2^19 := by
    unfold wideO at'; rw [z]; push_cast; field_simp; norm_num; ring
  rw [t, z] at c
  obtain ⟨l0, l1⟩ := wide_length (wideA i) (wideZ i) (wideCenters.getD i 0)
  have done {p w : ℝ} (h : |p - 2^120*w| ≤ 2^26) : |p/2^120 - w| ≤ 1/2^94 := by
    rw [show p/2^120 - w = (p - 2^120*w)/2^120 by field_simp, abs_div, abs_of_pos (show (0:ℝ) < 2^120 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  unfold wideLine wideU
  interval_cases n
  · change |ev (lineFrom 19 24 (wide _ _ _)) _/2^(576+0*(i/8)) - _| ≤ _
    rw [ev_line _ _ _ _ l0, zero_mul]
    convert done c.1 using 2
    norm_num; ring
  · change |ev (lineFrom 19 24 (wide1 _ _ _)) _/2^(576+1*(i/8)) - _| ≤ _
    rw [ev_line _ _ _ _ l1, one_mul, pow_add]
    convert done c.2 using 2
    field_simp; norm_num; ring

/-! ### The listed inputs -/

theorem smallOk_nearest {n g m : ℕ} {y : BitVec 32} (hn : n < 2) (h : smallOk n (smallLine n g) g m y = true) (le : m ≤ 2^(g+3)) :
    Nearest (W n ((m:ℝ)/2^g)) y := by
  simp only [smallOk, forceNat_eq, Arc.evalI_eq] at h
  refine inside_nearest h ?_
  have s := small_line hn le
  rw [← Int.cast_natCast (R := ℝ) m, ev_int, Int.cast_natCast, abs_sub_comm] at s
  refine s.trans ?_
  have : 111 ≤ smallU n g := by unfold smallU; omega
  push_cast
  rw [show (2:ℝ)^(smallU n g) = 2^(smallU n g - 111)*2^111 by rw [← pow_add, Nat.sub_add_cancel this]]
  rw [show (2:ℝ)^(smallU n g - 111)/(2^(smallU n g - 111)*2^111) = 1/2^111 by field_simp]
  norm_num

theorem wideOk_nearest {n i m : ℕ} {y : BitVec 32} (hn : n < 2) (hi : i < 392) (h : wideOk n i (wideLine n i) m y = true)
    (lo : (8+i%8)*2^20 ≤ m) (up : m ≤ (9+i%8)*2^20) : Nearest (W n (at' i m)) y := by
  simp only [wideOk, forceNat_eq, Arc.evalI_eq] at h
  refine inside_nearest h ?_
  have s := wide_line hn hi lo up
  rw [ev_int, abs_sub_comm] at s
  refine s.trans (le_of_eq ?_)
  have : 94 ≤ wideU n i := by unfold wideU; omega
  push_cast
  rw [show (2:ℝ)^(wideU n i) = 2^(wideU n i - 94)*2^94 by rw [← pow_add, Nat.sub_add_cancel this]]
  field_simp

/-! ### `W 1` below 8 -/

/-- `e^(-x)*I_1 x ≤ x/2`. -/
theorem W1_le_half {x : ℝ} (h : 0 ≤ x) : W 1 x ≤ x/2 := by
  have m : MonotoneOn (fun x => x^2/2 - x*W 1 x) (Ici 0) := by
    have c := continuous_W 1
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun y hy => ?_) fun y hy => ?_ <;>
      rw [interior_Ici, mem_Ioi] at hy <;>
      have d : HasDerivAt (fun x => x^2/2 - x*W 1 x) (y*(1 - (W 0 y - W 1 y))) y := by
        have h1 : HasDerivAt (fun x : ℝ => x^2/2) (2*y/2) y := by simpa using (hasDerivAt_pow 2 y).div_const 2
        have h2 : HasDerivAt (fun x => x*W 1 x) (1*W 1 y + y*(W 0 y - W 1 y - W 1 y/y)) y := (hasDerivAt_id y).mul (hasDerivAt_W1 hy.ne')
        have h3 : HasDerivAt (fun x => x^2/2 - x*W 1 x) (2*y/2 - (1*W 1 y + y*(W 0 y - W 1 y - W 1 y/y))) y := h1.sub h2
        exact h3.congr_deriv (by field_simp; ring)
    · exact d.differentiableAt.differentiableWithinAt
    · rw [d.deriv]
      have w0 : W 0 y ≤ 1 := W_zero.1 ▸ W0_anti hy.le
      have w1 := W_pos 1 hy
      exact mul_nonneg hy.le (by linarith)
  have t := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  simp only at t
  rcases h.eq_or_lt with z | pos
  · rw [← z, W_zero.2]; norm_num
  · have : x*W 1 x ≤ x*(x/2) := by norm_num at t; linarith
    exact le_of_mul_le_mul_left this pos

theorem W1_quarter {x : ℝ} (h0 : 0 ≤ x) (h8 : x ≤ 8) : W 1 x ≤ 1/4 := by
  have q := quarter_ok
  simp only [quarterOk, serI_eq, forceInts_eq] at q
  change below 10 _ (zoom 1 1 nearW1) = true at q
  have t1 : |x/4-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have b := below_sound q t1
  have z := ev_zoom 1 1 nearW1 t1
  rw [nearW_length.2] at z
  obtain ⟨-, s⟩ := near_scaled (v := x/8) (by linarith) (by linarith) near_ok
  rw [show 8*(x/8) = x by ring] at s
  rw [show (x/4-1+((1:ℤ):ℝ))/2^1 = x/8 by push_cast; ring] at z
  simp only [ev, mul_zero, add_zero] at b
  generalize ev (zoom 1 1 nearW1) (x/4-1) = A at *
  generalize ev nearW1 (x/8) = B at *
  have b := (abs_le.mp b).2
  have z := (abs_le.mp z).1
  have s := (abs_le.mp s).1
  push_cast at b z
  norm_num at *; linarith

theorem corner_le {n m : ℕ} (a : ℕ) {x : ℝ} (hn : n < 2) (hm : m ≤ 2^(21+3)) (hx : (m:ℝ)/2^21 = x)
    (h : 100*Poly.eval (smallLine n 21) (m:ℤ) ≤ (a:ℤ)*((2^smallU n 21 : ℕ):ℤ)) : W n x ≤ a/100 + 0.00001 := by
  have s := small_line (g := 21) hn hm
  rw [← Int.cast_natCast (R := ℝ) m, ev_int, Int.cast_natCast, hx] at s
  have h : 100*((Poly.eval (smallLine n 21) (m:ℤ) : ℤ) : ℝ) ≤ a*2^(smallU n 21) := by exact_mod_cast h
  have P : (0:ℝ) < 2^(smallU n 21) := by positivity
  generalize ((Poly.eval (smallLine n 21) (m:ℤ) : ℤ) : ℝ) = E at *
  generalize (2:ℝ)^(smallU n 21) = U at *
  have h : E/U ≤ a/100 := by rw [div_le_iff₀ P]; linarith
  have t := (abs_le.mp s).1
  have c : (1:ℝ)/2^112 ≤ 0.00001 := by norm_num
  linarith

theorem corner_ge {n m : ℕ} (a : ℕ) {x : ℝ} (hn : n < 2) (hm : m ≤ 2^(21+3)) (hx : (m:ℝ)/2^21 = x)
    (h : (a:ℤ)*((2^smallU n 21 : ℕ):ℤ) ≤ 100*Poly.eval (smallLine n 21) (m:ℤ)) : a/100 - 0.00001 ≤ W n x := by
  have s := small_line (g := 21) hn hm
  rw [← Int.cast_natCast (R := ℝ) m, ev_int, Int.cast_natCast, hx] at s
  have h : a*2^(smallU n 21) ≤ 100*((Poly.eval (smallLine n 21) (m:ℤ) : ℤ) : ℝ) := by exact_mod_cast h
  have P : (0:ℝ) < 2^(smallU n 21) := by positivity
  generalize ((Poly.eval (smallLine n 21) (m:ℤ) : ℤ) : ℝ) = E at *
  generalize (2:ℝ)^(smallU n 21) = U at *
  have h : (a:ℝ)/100 ≤ E/U := by rw [le_div_iff₀ P]; linarith
  have t := (abs_le.mp s).2
  have c : (1:ℝ)/2^112 ≤ 0.00001 := by norm_num
  linarith

/-- The values at 4 and 6. -/
theorem corners : 0.16999 ≤ W 1 4 ∧ W 0 4 ≤ 0.21001 ∧ W 0 6 ≤ 0.17001 ∧ W 1 4 ≤ 0.18001 ∧ W 1 6 ≤ 0.16001 := by
  obtain ⟨h0, h1⟩ := corner_ok
  simp only [smallLineI_eq, Arc.evalI_eq, Bool.and_eq_true, decide_eq_true_eq] at h0 h1
  have c1 := corner_ge (n := 1) (m := 2^23) (x := 4) 17 (by norm_num) (by norm_num) (by norm_num) h1.1.1
  have c2 := corner_le (n := 0) (m := 2^23) (x := 4) 21 (by norm_num) (by norm_num) (by norm_num) h0.1
  have c3 := corner_le (n := 0) (m := 3*2^22) (x := 6) 17 (by norm_num) (by norm_num) (by norm_num) h0.2
  have c4 := corner_le (n := 1) (m := 2^23) (x := 4) 18 (by norm_num) (by norm_num) (by norm_num) h1.1.2
  have c5 := corner_le (n := 1) (m := 3*2^22) (x := 6) 16 (by norm_num) (by norm_num) (by norm_num) h1.2
  clear h0 h1
  push_cast at c1 c2 c3 c4 c5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `W 1` decreases from 4 on. -/
theorem W1_anti4 : AntitoneOn (W 1) (Ici 4) := by
  refine W1_anti (by norm_num) fun y hy => ?_
  refine (H_anti (mem_Ici.mpr (by norm_num : (1:ℝ) ≤ 4)) (mem_Ici.mpr (by linarith)) hy).trans ?_
  obtain ⟨c1, c0, -⟩ := corners
  unfold H
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)

theorem W_anti {n : ℕ} (hn : n < 2) : AntitoneOn (W n) (Ici 4) := by
  interval_cases n
  · exact fun x _ y _ h => W0_anti h
  · exact W1_anti4

/-! ### The sweep below 8 -/

theorem bin_facts : ∀ k ≤ 130, 21 ≤ k → 20 ≤ binG k ∧ 2^23 ≤ binLo k ∧ binHi k ≤ 2^24 ∧ (k < 127 → 24 ≤ binG k) := by decide

/-- An input `m/2^g` is listed, or a value within the bound of the code's errors rounds like `W n (m/2^g)`. -/
theorem small_sweep {n k g : ℕ} {l : List Piece} (hn : n < 2) (hg : binG k = g) (g21 : 21 ≤ g) (g24 : k < 127 → 24 ≤ g)
    (C : SmallClear n k l) {m : ℕ} (m1 : binLo k ≤ m) (m2 : m < binHi k) :
    ∃ u ∈ l, u.band.lo ≤ m ∧ m < u.band.lo+u.band.n ∧ (m ∈ u.band.skip ∨ ∀ {e V : ℝ} {y : BitVec 32},
      |V - W n ((m:ℝ)/2^g)| ≤ e → 1/2^112 + e ≤ (smallNeed n k g : ℝ)/2^(60+g) → Nearest V y → Nearest (W n ((m:ℝ)/2^g)) y) := by
  obtain ⟨cover, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  have good := C u hu
  unfold SmallGood at good
  rw [hg] at good
  obtain ⟨ug, u24, form, ok⟩ := good
  refine ⟨u, hu, ul, uh, ?_⟩
  by_cases skip : m ∈ u.band.skip
  · exact .inl skip
  refine .inr fun {e V y} near room N => ?_
  have P : (0:ℝ) < 2^g := by positivity
  have p24 : 2^24 ≤ 2^(g+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have l1 : m ≤ u.band.last := by unfold Band.last; omega
  have l2 : u.band.last ≤ 2^24 := by unfold Band.last; omega
  have grid {i j : ℕ} (h : i ≤ j) : (i:ℝ)/2^g ≤ (j:ℝ)/2^g := by gcongr
  have one (z : ℝ) : (2:ℝ)^(0:ℤ)*z = z := by rw [zpow_zero, one_mul]
  rw [← one V] at N
  rw [← one (W n _)]
  have x0 (i : ℕ) : 0 ≤ (i:ℝ)/2^g := by positivity
  refine fine_between ok (f := fun i => W n ((i:ℝ)/2^g)) (e1 := 1/2^112) (e2 := e) (fun i _ i2 => ?_) (by rw [ug]; exact room) ul uh skip
    ?_ ?_ near N
  · have h := small_line (g := g) (m := i) hn (by omega)
    rwa [show (((i:ℤ)-0 : ℤ) : ℝ) = i by push_cast; ring]
  · interval_cases n
    · exact .inr (W0_anti (grid l1))
    · exact W1_dip (x0 _) (grid ul) (grid l1)
  · interval_cases n
    · exact .inl (W0_anti (grid ul))
    · rcases Nat.lt_or_ge k 127 with c | c
      · refine .inr (.inl ?_)
        have top : (u.band.last:ℝ)/2^g ≤ 1 := by
          rw [div_le_one P]
          have : u.band.last ≤ 2^g := l2.trans (Nat.pow_le_pow_right (by decide) (g24 c))
          exact_mod_cast this
        exact W1_mono (m := 1) (fun y y0 y1 => H_nonneg y0.le y1) ⟨x0 _, (grid l1).trans top⟩ ⟨x0 _, top⟩ (grid l1)
      · have j3 : u.j = 3 := by
          rcases form with h | h | h
          · exact absurd h (by norm_num)
          · omega
          · exact h
        refine .inr (.inr ?_)
        have x8 : (m:ℝ)/2^g ≤ 8 := by
          rw [div_le_iff₀ P]
          have : m ≤ 2^(g+3) := by omega
          calc (m:ℝ) ≤ 2^(g+3) := by exact_mod_cast this
            _ = _ := by rw [pow_add]; ring
        have q := W1_quarter (x0 m) x8
        rw [j3]; norm_num at *; linarith

/-! ### Large arguments -/

/-- `(1-4n²)/8` -/
noncomputable def firstTerm (n : ℕ) : ℝ := (1-4*(n:ℝ)^2)/8

theorem W_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : W n x = G n x/√(2*π*x) := by
  have s1 : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
  have s2 : 0 < √x := sqrt_pos.mpr hx
  unfold W G
  rw [sqrt_mul (by positivity) x, one_mul]
  field_simp

theorem G_first {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 32 ≤ x) : |G n x - (1 + firstTerm n/x)| ≤ 1/x^2 + 1/2^66 := by
  have x0 : 0 < x := by linarith
  have f := (far_near hn (x := x)).2 (by linarith)
  have low : startsWell (1-4*(n:ℤ)^2) (AsIf.Sweep.move (-1) (star n 1)) = true := by
    interval_cases n
    · exact star_low.1
    · exact star_low.2
  have mv := ev_move (-1) (star n 1) (32/x)
  unfold startsWell at low
  split at low
  · rename_i p q l e
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at low
    obtain ⟨⟨h1, h2⟩, h3⟩ := low
    have h1 := natAbs_le h1
    have h2 := natAbs_le h2
    have h3 : (total l : ℝ) ≤ 2^90 := by exact_mod_cast h3
    push_cast at h1 h2 mv
    have h1 : |(p:ℝ)-2^100| ≤ 2^20 := by norm_num at h1 ⊢; exact h1
    have h2 : |32*(q:ℝ) - (1-4*(n:ℝ)^2)*2^97| ≤ 2^30 := by norm_num at h2 ⊢; exact h2
    obtain ⟨v, hv⟩ : ∃ v, v = 32/x := ⟨_, rfl⟩
    have v0 : 0 < v := by rw [hv]; positivity
    have v1 : v ≤ 1 := by rw [hv, div_le_iff₀ x0]; linarith
    rw [e, ev, ev, ← hv] at mv
    have tail := (ev_total l (x := v) (by rw [abs_of_pos v0]; exact v1)).trans h3
    have hS : S n 1 x = (p + v*(q + v*ev l v))/2^100 := by
      unfold S; rw [mv, ← hv]; congr 2
    have split : S n 1 x - (1 + firstTerm n/x) = (p-2^100)/2^100 + v*((32*q - (1-4*(n:ℝ)^2)*2^97)/2^105) + v^2*(ev l v/2^100) := by
      rw [hS, show firstTerm n/x = firstTerm n*(v/32) by rw [hv]; field_simp]
      unfold firstTerm; ring
    have t1 : |((p:ℝ)-2^100)/2^100| ≤ 1/2^80 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), div_le_iff₀ (by positivity)]; exact h1.trans (by norm_num)
    have t2 : |v*((32*q - (1-4*(n:ℝ)^2)*2^97)/2^105)| ≤ 1*(1/2^75) := by
      rw [abs_mul, abs_of_pos v0, abs_div, abs_of_pos (show (0:ℝ) < 2^105 by positivity)]
      refine mul_le_mul v1 ?_ (by positivity) zero_le_one
      rw [div_le_iff₀ (by positivity)]; exact h2.trans (by norm_num)
    have t3 : |v^2*(ev l v/2^100)| ≤ 1/x^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg v), abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
      calc v^2*(|ev l v|/2^100) ≤ v^2*(2^90/2^100) := by gcongr
        _ = 1/x^2 := by rw [hv, div_pow]; norm_num
    have a1 := abs_sub_le (G n x) (S n 1 x) (1 + firstTerm n/x)
    have a2 := abs_add_three (((p:ℝ)-2^100)/2^100) (v*((32*q - (1-4*(n:ℝ)^2)*2^97)/2^105)) (v^2*(ev l v/2^100))
    rw [← split] at a2
    norm_num [-abs_nonneg, -one_div] at *; linarith
  · simp at low

theorem firstTerm_le {n : ℕ} (hn : n < 2) : |firstTerm n| ≤ 3/8 := by
  unfold firstTerm; interval_cases n <;> norm_num [abs_le]

/-- **Four times the input, half of the result.** -/
theorem W_shift {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 2^50 ≤ x) (j : ℕ) :
    |2^j*W n (4^j*x) - W n x| ≤ W n x*(769/2^61) := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have four : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  have y0 : 0 < 4^j*x := by positivity
  have xy : x ≤ 4^j*x := le_mul_of_one_le_left x0.le four
  obtain ⟨r, hr⟩ : ∃ r, r = √(2*π*x) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr (by positivity)
  have e : √(2*π*(4^j*x)) = 2^j*r := by
    rw [show 2*π*(4^j*x) = (2^j)^2*(2*π*x) by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num; ring,
      sqrt_mul (by positivity), sqrt_sq (by positivity), hr]
  rw [W_eq n y0, W_eq n x0, e, ← hr, show 2^j*(G n (4^j*x)/(2^j*r)) - G n x/r = (G n (4^j*x) - G n x)/r by field_simp,
    abs_div, abs_of_pos r0, div_mul_eq_mul_div]
  gcongr
  have b32 : (32:ℝ) ≤ x := le_trans (by norm_num) hx
  have g1 := G_first hn b32
  have g2 := G_first hn (b32.trans xy)
  have c := firstTerm_le hn
  have ix : 1/x ≤ 1/2^50 := one_div_le_one_div_of_le (by positivity) hx
  have iy : 1/(4^j*x) ≤ 1/x := one_div_le_one_div_of_le x0 xy
  have iy0 : 0 < 1/(4^j*x) := by positivity
  have sx : 1/x^2 ≤ 1/2^100 := by
    calc 1/x^2 = (1/x)^2 := by ring
      _ ≤ (1/2^50)^2 := by gcongr
      _ = _ := by norm_num
  have sy : 1/(4^j*x)^2 ≤ 1/2^100 := by
    calc 1/(4^j*x)^2 = (1/(4^j*x))^2 := by ring
      _ ≤ (1/2^50)^2 := pow_le_pow_left₀ iy0.le (iy.trans ix) 2
      _ = _ := by norm_num
  have d : |firstTerm n/(4^j*x) - firstTerm n/x| ≤ 3/8*(1/2^50) := by
    rw [show firstTerm n/(4^j*x) - firstTerm n/x = firstTerm n*(1/(4^j*x) - 1/x) by ring, abs_mul]
    refine mul_le_mul c ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have c1 : |firstTerm n/x| ≤ 3/8*(1/2^50) := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos (show 0 < 1/x by positivity)]; gcongr
  obtain ⟨a1, a2⟩ := abs_le.mp g1
  obtain ⟨b1, b2⟩ := abs_le.mp g2
  obtain ⟨d1, d2⟩ := abs_le.mp d
  obtain ⟨e1, e2⟩ := abs_le.mp c1
  rw [abs_le]; constructor <;> norm_num [-one_div] at * <;> linarith

/-! ### The arithmetic of the code from 8 on -/

/-- Codes and values, at a number `v` with the code `c`. -/
theorem real_ge {a : BitVec 32} (small : a.toNat < 2^31) {c v : ℕ} (hv : value AsIf.EFT.Lane.F.n c = v*2^149) :
    c ≤ a.toNat ↔ (v:ℝ) ≤ real a := by
  rw [Atan.real_of_code small, le_div_iff₀ (by positivity), ← value_le, hv]
  constructor <;> intro h <;> exact_mod_cast h

theorem marks : value AsIf.EFT.Lane.F.n 0x41000000 = 8*2^149 ∧ value AsIf.EFT.Lane.F.n 0x41800000 = 16*2^149 ∧
    value AsIf.EFT.Lane.F.n 0x4c800000 = 2^26*2^149 ∧ value AsIf.EFT.Lane.F.n 0x57800000 = 2^48*2^149 := by decide +kernel

theorem wide_poly {n : ℕ} (hn : n < 2) {a : BitVec 32} (lo : 0x41000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    Fit 1.021 (wideP n a) ∧ 0.93 ≤ G n (real a) ∧ G n (real a) ≤ 1.022 ∧ |dv (wideP n a) - G n (real a)| ≤ 4.5/2^48*G n (real a) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have small : a.toNat < 2^31 := by omega
  obtain ⟨v8, v16, v26, v48⟩ := marks
  have x8 := (real_ge small v8).mp lo
  have k16 := real_ge small v16
  have k26 := real_ge small v26
  have k48 := real_ge small v48
  push_cast at x8 k16 k26 k48
  unfold wideP
  rw [flt_nat (by omega) (by decide), fle_nat (by decide) (by omega)]
  change Fit 1.021 (cond (decide (a.toNat < 0x4c800000)) (cond (decide (0x41800000 ≤ a.toNat)) _ _) _) ∧ _ ∧ _ ∧ |dv (cond (decide
    (a.toNat < 0x4c800000)) (cond (decide (0x41800000 ≤ a.toNat)) _ _) _) - _| ≤ _
  by_cases c26 : a.toNat < 0x4c800000
  · rw [decide_eq_true c26, cond_t]
    have x26 : real a < 2^26 := by by_contra c; exact absurd (k26.mpr (le_trans (by norm_num) (not_lt.mp c))) (by omega)
    by_cases c16 : 0x41800000 ≤ a.toNat
    · rw [decide_eq_true c16, cond_t]
      exact far_poly hn fa (.inr ⟨rfl, k16.mp c16, x26.le.trans (by norm_num)⟩)
    · rw [decide_eq_false c16, cond_f]
      have x16 : real a < 16 := by by_contra c; exact c16 (k16.mpr (not_lt.mp c))
      exact far_poly hn fa (.inl ⟨rfl, x8, x16.le⟩)
  rw [decide_eq_false c26, cond_f]
  have x26 : (2:ℝ)^26 ≤ real a := le_trans (by norm_num) (k26.mp (by omega))
  have x0 : 0 < real a := by linarith
  have g := G_first hn (x := real a) (le_trans (by norm_num) x26)
  have ft := firstTerm_le hn
  have ix : 1/real a ≤ 1/2^26 := one_div_le_one_div_of_le (by positivity) x26
  have ix0 : 0 < 1/real a := by positivity
  have sx : 1/real a^2 ≤ 1/2^52 := by
    calc 1/real a^2 = (1/real a)^2 := by ring
      _ ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  have c1 : |firstTerm n/real a| ≤ 3/8*(1/2^26) := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos ix0]; gcongr
  obtain ⟨a1, a2⟩ := abs_le.mp g
  obtain ⟨c2, c3⟩ := abs_le.mp c1
  have G0 : 0.99 ≤ G n (real a) := by norm_num [-one_div] at *; linarith
  have G1 : G n (real a) ≤ 1.01 := by norm_num [-one_div] at *; linarith
  -- Any pair near `G`.
  have close {P : DF} (o : Ok P) (h : |dv P - G n (real a)| ≤ 1/2^48) : Fit 1.021 P ∧ 0.93 ≤ G n (real a) ∧
      G n (real a) ≤ 1.022 ∧ |dv P - G n (real a)| ≤ 4.5/2^48*G n (real a) := by
    obtain ⟨h1, h2⟩ := abs_le.mp h
    refine ⟨fit_mono (fit_ok o) ((Rsqrt1p.ok_parts o).1.trans ?_), by linarith, by linarith, h.trans ?_⟩
    · rw [abs_of_pos (by norm_num at *; linarith)]; norm_num at *; linarith
    · norm_num at *; linarith
  obtain ⟨fo, one⟩ := Hypot1.real_one
  rcases Bool.eq_false_or_eq_true (BitVec.ult a 0x57800000#32) with c | c
  · rw [c, cond_t]
    obtain ⟨w, hw⟩ : ∃ w, w = cond (Nat.beq n 0) 0x3e000000#32 (fneg 0x3ec00000#32) := ⟨_, rfl⟩
    have vw : finite w ∧ real w = firstTerm n := by
      rw [hw]
      interval_cases n
      · refine ⟨by unfold finite; decide +kernel, ?_⟩
        have v : val 0x3e000000#32 = 2^146 := by decide +kernel
        change real 0x3e000000#32 = _
        unfold real firstTerm; rw [v]; norm_num
      · refine ⟨by unfold finite; decide +kernel, ?_⟩
        have v : val (fneg 0x3ec00000#32) = -(3*2^146) := by decide +kernel
        change real (fneg 0x3ec00000#32) = _
        unfold real firstTerm; rw [v]; norm_num
    rw [← hw]
    obtain ⟨fw, rw'⟩ := vw
    obtain ⟨fd, ed⟩ := div_real fw fa x0.ne' (by rw [rw', abs_of_pos x0]; norm_num at *; linarith)
    generalize fdiv w a = d at *
    rw [rw', abs_of_pos x0] at ed
    have ed : |real d - firstTerm n/real a| ≤ 1/2^24 * |real d| + 1/2^150 := by
      have : real d - firstTerm n/real a = (real a*real d - firstTerm n)/real a := by field_simp
      rw [this, abs_div, abs_of_pos x0, div_le_iff₀ x0]; linarith
    have nd : |real d| ≤ 1/2^27 := by
      have := abs_near ed
      norm_num [-one_div, -abs_nonneg] at *; linarith
    obtain ⟨ok, e⟩ := fast_real fo fd (by
      have := abs_add_le (real 0x3f800000#32) (real d)
      rw [one, abs_one] at this; rw [one]; norm_num [-abs_nonneg] at *; linarith) (by rw [one, abs_one]; norm_num [-abs_nonneg] at *; linarith)
    rw [one] at e
    refine close ok ?_
    rw [e]
    obtain ⟨e1, e2⟩ := abs_le.mp ed
    rw [abs_le]; constructor <;> norm_num [-one_div, -abs_nonneg] at * <;> linarith
  · rw [c, cond_f]
    have c48 : 0x57800000 ≤ a.toNat := by
      by_contra h
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult, decide_eq_true_eq] at c
      exact c (by change a.toNat < 0x57800000; omega)
    have x48 : (2:ℝ)^48 ≤ real a := le_trans (by norm_num) (k48.mp c48)
    have ix : 1/real a ≤ 1/2^48 := one_div_le_one_div_of_le (by positivity) x48
    have c1 : |firstTerm n/real a| ≤ 3/8*(1/2^48) := by
      rw [div_eq_mul_one_div, abs_mul, abs_of_pos ix0]; gcongr
    have sx : 1/real a^2 ≤ 1/2^96 := by
      calc 1/real a^2 = (1/real a)^2 := by ring
        _ ≤ (1/2^48)^2 := by gcongr
        _ = _ := by norm_num
    obtain ⟨o1, d1⟩ := ok_word fo
    refine close o1 ?_
    rw [d1, one]
    obtain ⟨c2, c3⟩ := abs_le.mp c1
    rw [abs_le]; constructor <;> norm_num [-one_div] at * <;> linarith

/-- **From 8 on** the C code rounds a value near `e^(-x)*I_n x`. -/
theorem wide_value {n : ℕ} (hn : n < 2) {a : BitVec 32} (lo : 0x41000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    ∃ V, Nearest V (wideOut (wideP n a) a) ∧ |V - W n (real a)| ≤ 28/2^48*W n (real a) := by
  obtain ⟨F, T0, T1, near⟩ := wide_poly hn lo hi
  have x8 := (real_ge (by omega) marks.1).mp lo
  have x0 : 0 < real a := by push_cast at x8; linarith
  rw [W_eq n x0]
  exact wide_core (by omega) hi F T0 T1 near

/-! ### The sweep from 8 on -/

theorem at_mono (i : ℕ) {a b : ℕ} (h : a ≤ b) : at' i a ≤ at' i b := by
  unfold at'; have : (a:ℝ) ≤ b := by exact_mod_cast h
  gcongr

theorem at_ge {i m : ℕ} (h : (8+i%8)*2^20 ≤ m) : 2^(i/8+3) ≤ at' i m := by
  have : (2^23:ℝ) ≤ m := by exact_mod_cast (by omega : 2^23 ≤ m)
  unfold at'
  rw [le_div_iff₀ (by positivity), pow_add]
  calc (2:ℝ)^(i/8)*2^3*2^20 = 2^23*2^(i/8) := by ring
    _ ≤ _ := by gcongr

theorem at_ge8 {i m : ℕ} (h : (8+i%8)*2^20 ≤ m) : 8 ≤ at' i m := by
  refine le_trans ?_ (at_ge h)
  calc (8:ℝ) = 2^3 := by norm_num
    _ ≤ _ := by gcongr <;> [norm_num; omega]

/-- The checks of a piece know the scale of the results only through the subnormal numbers. -/
theorem piece_shift {L : List ℤ} {U need : ℕ} {o E E' : ℤ} {u : Piece} (h : u.Fine L U o E need) (a : -126 ≤ E - u.j)
    (b : -126 ≤ E' - u.j) : u.Fine L U o E' need :=
  { h with grid := by have := h.grid; omega }

/-- An input of the cell `i` is listed, or a value within the errors of the code rounds like `f m/2^t`, where `f` is
close to `W n`. -/
theorem wide_sweep {n i t : ℕ} {l : List Piece} (hn : n < 2) (hi : i < 392) (t40 : t ≤ 40) (C : WideClear n i l) {f : ℕ → ℝ}
    (anti : ∀ {a b : ℕ}, (8+i%8)*2^20 ≤ a → a ≤ b → f b ≤ f a)
    (near : ∀ j : ℕ, (8+i%8)*2^20 ≤ j → |f j - W n (at' i j)| ≤ W n (at' i j)*(769/2^61))
    {m : ℕ} (m1 : (8+i%8)*2^20 ≤ m) (m2 : m < (9+i%8)*2^20) :
    ∃ u ∈ l, u.band.lo ≤ m ∧ m < u.band.lo+u.band.n ∧ (m ∈ u.band.skip ∨ ∀ {V : ℝ} {y : BitVec 32},
      |V - f m| ≤ 28/2^48*f m → Nearest (V/2^t) y → Nearest (f m/2^t) y) := by
  obtain ⟨cover, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, uj, u1, u2, big, ok⟩ := C u hu
  refine ⟨u, hu, ul, uh, ?_⟩
  by_cases skip : m ∈ u.band.skip
  · exact .inl skip
  refine .inr fun {V y} hV N => ?_
  obtain ⟨s, hs⟩ : ∃ s, s = i/16 := ⟨_, rfl⟩
  have s24 : s ≤ 24 := by omega
  rw [← hs] at ok big
  have U576 : 576 ≤ wideU n i := by unfold wideU; omega
  obtain ⟨U, hU⟩ : ∃ U, U = wideU n i - s := ⟨_, rfl⟩
  rw [← hU] at ok big
  have PS : (0:ℝ) < 2^s := by positivity
  have pU : (2:ℝ)^(wideU n i) = 2^U*2^s := by rw [← pow_add]; congr 1; omega
  have PU : (0:ℝ) < 2^U := by positivity
  have two (z : ℝ) : (2:ℝ)^(-(s:ℤ) - t)*(2^s*z) = z/2^t := by
    rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast]; field_simp
  have ok := piece_shift ok (E' := -(s:ℤ) - t) (by omega) (by omega)
  have l1 : m ≤ u.band.last := by unfold Band.last; omega
  have l0 : u.band.lo ≤ u.band.last := ul.trans l1
  have first := wide_line hn hi u1 (by omega : u.band.lo ≤ (9+i%8)*2^20)
  rw [ev_int] at first
  generalize Poly.eval (wideLine n i) ((u.band.lo:ℤ)-(wideO i:ℤ)) = v at *
  obtain ⟨F, hF⟩ : ∃ F, F = W n (at' i u.band.lo) := ⟨_, rfl⟩
  rw [← hF] at first
  have top (j : ℕ) (h : u.band.lo ≤ j) : W n (at' i j) ≤ F := by
    rw [hF]
    have h8 := at_ge8 u1
    have m' := at_mono i h
    exact W_anti hn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) m'
  have f0 := near u.band.lo u1
  rw [← hF] at f0
  have fm : f m ≤ f u.band.lo := anti u1 ul
  rw [← two V] at N
  rw [← two (f m)]
  refine fine_nearest ok (f := fun j => 2^s*f j) (e1 := 2^s*(1/2^94 + F*(769/2^61))) (e2 := 2^s*(28/2^48*f u.band.lo))
    (fun j j1 j2 => ?_) ?_ ul uh skip (.inr ⟨?_, ?_⟩) ?_ N
  · have h := wide_line hn hi (u1.trans j1) (by omega : j ≤ (9+i%8)*2^20)
    have h2 := near j (u1.trans j1)
    have h3 := top j j1
    rw [show ev (wideLine n i) (((j:ℤ)-(wideO i:ℤ) : ℤ) : ℝ)/2^U - 2^s*f j =
      2^s*(ev (wideLine n i) (((j:ℤ)-(wideO i:ℤ) : ℤ) : ℝ)/2^(wideU n i) - f j) by rw [pU]; field_simp, abs_mul, abs_of_pos PS]
    gcongr
    have t := abs_sub_le (ev (wideLine n i) (((j:ℤ)-(wideO i:ℤ) : ℤ) : ℝ)/2^(wideU n i)) (W n (at' i j)) (f j)
    rw [abs_sub_comm (W n (at' i j))] at t
    have : W n (at' i j)*(769/2^61) ≤ F*(769/2^61) := by gcongr
    linarith
  · -- The bound of the errors.
    have d0 : 0 < 2^(U-12) := Nat.pow_pos (by decide)
    have q := Nat.lt_mul_div_succ (30*v.toNat) d0
    generalize 30*v.toNat/2^(U-12) + 1 = need at *
    have vt : (v:ℝ) ≤ (v.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat v
    have q : 30*(v:ℝ) ≤ 2^(U-12)*need := by
      have : (30:ℝ)*(v.toNat:ℝ) ≤ 2^(U-12)*need := by exact_mod_cast q.le
      linarith
    have nd : 30*((v:ℝ)/2^U)/2^48 ≤ need/2^60 := by
      have e : (2:ℝ)^U*2^48 = 2^(U-12)*2^60 := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [show 30*((v:ℝ)/2^U)/2^48 = 30*v/(2^U*2^48) by field_simp, e, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 30*(v:ℝ)*2^60 ≤ 2^(U-12)*need*2^60 := by gcongr
        _ = _ := by ring
    have b1 : (1:ℝ)/32 ≤ v/2^U := by
      rw [le_div_iff₀ PU]
      have : ((2^(U-5) : ℕ) : ℝ) ≤ v := by exact_mod_cast big
      rw [Nat.cast_pow, Nat.cast_ofNat] at this
      rw [show (2:ℝ)^U = 2^(U-5)*2^5 by rw [← pow_add]; congr 1; omega]
      linarith
    rw [ug, Nat.add_zero]
    refine le_trans ?_ nd
    have e : (v:ℝ)/2^U = 2^s*(v/2^(wideU n i)) := by rw [pU]; field_simp
    rw [e] at b1 ⊢
    have PS1 : (2:ℝ)^s ≤ 2^24 := by gcongr; norm_num
    generalize (v:ℝ)/2^(wideU n i) = T at *
    generalize (2:ℝ)^s = Q at *
    have F1 := (abs_le.mp first).1
    have F2 := (abs_le.mp f0).2
    have h1 : Q*(1/2^94 + F*(769/2^61)) + Q*(28/2^48*f u.band.lo) ≤ Q*(T*(29/2^48) + 1/2^90) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ PS.le
      have F3 : F ≤ T + 1/2^94 := by linarith
      have T0 : 0 < T := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) b1) PS.le
      norm_num at *; linarith
    have h2 : Q*(1/2^90) ≤ 2^24*(1/2^90) := by gcongr
    norm_num at *; linarith
  · exact mul_le_mul_of_nonneg_left (anti m1 l1) PS.le
  · exact mul_le_mul_of_nonneg_left fm PS.le
  · rw [← mul_sub, abs_mul, abs_of_pos PS]
    refine mul_le_mul_of_nonneg_left (hV.trans ?_) PS.le
    gcongr

/-! ### Words from 8 on -/

/-- The cell of a word and its place in the cell. -/
theorem cell_word {a : BitVec 32} (lo : 0x41000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) : ∃ e m, 130 ≤ e ∧ e ≤ 254 ∧
    2^23 ≤ m ∧ m < 2^24 ∧ a.toNat = (e-1)*2^23 + m ∧ e = a.toNat/2^23 ∧ m = 2^23 + a.toNat%2^23 ∧ real a = m*2^(e-130)/2^20 := by
  obtain ⟨r, -⟩ := code_real (a := a) (b := a.toNat/2^23) (m := 2^23 + a.toNat%2^23) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨a.toNat/2^23, 2^23 + a.toNat%2^23, by omega, by omega, by omega, by omega, by omega, rfl, rfl, ?_⟩
  rw [r]
  have h : 130 ≤ a.toNat/2^23 := by omega
  generalize a.toNat/2^23 = e at *
  rw [show (2:ℝ)^150 = 2^130*2^20 by rw [← pow_add], show (2:ℝ)^e = 2^(e-130)*2^130 by rw [← pow_add]; congr 1; omega]
  field_simp

theorem wideWord_eq {a : BitVec 32} {i m : ℕ} (h : a.toNat = (129+i/8)*2^23+m) : wideWord i m = a := by
  apply BitVec.eq_of_toNat_eq
  unfold wideWord
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt a.isLt]

theorem low_bits (a : BitVec 32) : (a &&& 0xffffff#32).toNat = a.toNat % 2^24 := by
  rw [BitVec.toNat_and, show (0xffffff#32).toNat = 2^24-1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem isClosest_iff (a : BitVec 32) : isClosest a = true ↔ a.toNat % 2^24 = 0xd36d77 := by
  unfold isClosest
  rw [beq_iff_eq, ← low_bits]
  constructor
  · intro h; rw [h]; decide
  · intro h; exact BitVec.eq_of_toNat_eq h

theorem isSpecial_iff (n : ℕ) (a : BitVec 32) : isSpecial n a = true ↔
    (if n = 0 then 0x56800000 else 0x58800000) ≤ a.toNat ∧ a.toNat % 2^24 = 0xd36d77 := by
  unfold isSpecial
  rw [Bool.and_eq_true, isClosest_iff]
  refine and_congr ?_ Iff.rfl
  rw [BitVec.ule, decide_eq_true_eq]
  rcases n with _ | n
  · exact Iff.rfl
  · exact Iff.rfl

/-- The base of the result depends on the significand and the parity of the exponent. -/
theorem farBase_shift {a b : BitVec 32} (P : DF) (la : 0x3f800000 ≤ a.toNat) (hb : b.toNat < 0x7f800000) {j : ℕ}
    (h : b.toNat = a.toNat + j*2^24) : farBase P b = farBase P a := by
  have s1 := (expo_spec la (by omega : a.toNat < 0x7f800000)).2
  have s2 := (expo_spec (by omega : 0x3f800000 ≤ b.toNat) hb).2
  have e : mant b = mant a := by
    apply BitVec.eq_of_toNat_eq
    rw [s1, s2, show b.toNat%2^23 = a.toNat%2^23 by omega, show (b.toNat/2^23-127)%2 = (a.toNat/2^23-127)%2 by omega]
  unfold farBase
  rw [e]

theorem wideP_top (n : ℕ) {a : BitVec 32} (lo : 0x57800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    wideP n a = DF.mk 0x3f800000#32 0x00000000#32 := by
  unfold wideP
  rw [flt_nat (by omega) (by decide), decide_eq_false (by change ¬ a.toNat < 0x4c800000; omega), cond_f,
    show BitVec.ult a 0x57800000#32 = false by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult, decide_eq_true_eq]; change ¬ a.toNat < 0x57800000; omega, cond_f]

/-! ### From `2^52` on -/

theorem W_low {n : ℕ} (hn : n < 2) {x : ℝ} (h1 : 32 ≤ x) (h2 : x ≤ 2^52) : 1/2^30 ≤ W n x := by
  have x0 : 0 < x := by linarith
  have g := G_first hn h1
  have ft := firstTerm_le hn
  have ix : 1/x ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) h1
  have ix0 : 0 < 1/x := by positivity
  have sx : 1/x^2 ≤ 1/2^10 := by
    calc 1/x^2 = (1/x)^2 := by ring
      _ ≤ (1/32)^2 := by gcongr
      _ = _ := by norm_num
  have c1 : |firstTerm n/x| ≤ 3/8*(1/32) := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos ix0]; gcongr
  have G0 : 0.5 ≤ G n x := by
    have := (abs_le.mp g).1
    have := (abs_le.mp c1).1
    norm_num [-one_div] at *; linarith
  have r : √(2*π*x) ≤ 2^28 := by
    rw [sqrt_le_left (by positivity)]
    calc 2*π*x ≤ 2*4*2^52 := by gcongr; exact pi_le_four
      _ ≤ _ := by norm_num
  have r0 : 0 < √(2*π*x) := sqrt_pos.mpr (by positivity)
  rw [W_eq n x0, le_div_iff₀ r0]
  calc 1/2^30*√(2*π*x) ≤ 1/2^30*2^28 := by gcongr
    _ ≤ 0.5 := by norm_num
    _ ≤ _ := G0

theorem tail_nearest {n i m t : ℕ} {y : BitVec 32} (hn : n < 2) (i1 : 376 ≤ i) (i2 : i < 392) (lo : (8+i%8)*2^20 ≤ m)
    (up : m ≤ (9+i%8)*2^20) (h : inside (wideU n i + t) (Poly.eval (wideLine n i) ((m:ℤ)-(wideO i:ℤ)))
      (Poly.eval (wideLine n i) ((m:ℤ)-(wideO i:ℤ))*97/2^58+1) y.toNat = true) : Nearest (W n (4^t*at' i m)) y := by
  refine inside_nearest h ?_
  have l := wide_line hn i2 lo up
  rw [ev_int] at l
  generalize Poly.eval (wideLine n i) ((m:ℤ)-(wideO i:ℤ)) = S at *
  have x50 : (2:ℝ)^50 ≤ at' i m := by
    refine le_trans ?_ (at_ge lo)
    gcongr <;> [norm_num; omega]
  have x52 : at' i m ≤ 2^52 := by
    unfold at'
    have : (m:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : m ≤ 2^24)
    rw [div_le_iff₀ (by positivity)]
    calc (m:ℝ)*2^(i/8) ≤ 2^24*2^48 := by gcongr <;> [norm_num; omega]
      _ = _ := by norm_num
  have w := W_shift hn x50 t
  have low := W_low hn (le_trans (by norm_num) x50) x52
  have fl : (S:ℝ)*97/2^58 ≤ ((S*97/2^58+1 : ℤ) : ℝ) := by
    have := Int.lt_ediv_add_one_mul_self (S*97) (show (0:ℤ) < 2^58 by norm_num)
    have : (S:ℝ)*97 < ((S*97/2^58 : ℤ)+1)*2^58 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; push_cast; exact this.le
  have PU : (0:ℝ) < 2^(wideU n i) := by positivity
  have PT : (0:ℝ) < 2^t := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right fl (by positivity))
  rw [pow_add, show W n (4^t*at' i m) - S/(2^(wideU n i)*2^t) = (2^t*W n (4^t*at' i m) - S/2^(wideU n i))/2^t by field_simp,
    abs_div, abs_of_pos PT, show (S:ℝ)*97/2^58/(2^(wideU n i)*2^t) = S/2^(wideU n i)*97/2^58/2^t by field_simp]
  refine div_le_div_of_nonneg_right ?_ PT.le
  generalize (S:ℝ)/2^(wideU n i) = s at *
  generalize W n (at' i m) = v at *
  generalize 2^t*W n (4^t*at' i m) = v' at *
  obtain ⟨a1, a2⟩ := abs_le.mp l
  obtain ⟨b1, b2⟩ := abs_le.mp w
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-! ### All words from 8 on -/

/-- **`e^(-x)*I_n x` from 8 on.** `P` lists the pieces of the cells and `tab` the inputs of the code's table. -/
theorem wide_nearest {n : ℕ} (hn : n < 2) {tab : List (BitVec 32)} {P : ℕ → List Piece}
    (C : ∀ i < 392, WideClear n i (P i)) (R : ∀ i < 392, wideRuns n i (P i) tab = true)
    (T : ∀ i < 392, 376 ≤ i → tailRuns n i (P i) = true) (Sp : specialsOk n = true)
    {a : BitVec 32} (lo : 0x41000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) (nt : a ∉ tab) :
    Nearest (W n (real a)) (cond (isSpecial n a) (closest a) (wideOut (wideP n a) a)) := by
  obtain ⟨e, m, e1, e2, m1, m2, code, he, hm, r⟩ := cell_word lo hi
  simp only [specialsOk, wideLineI_eq, forceNat_eq, Arc.evalI_eq, forceInt_eq, Bool.and_eq_true, List.all_eq_true] at Sp
  obtain ⟨S1, S2⟩ := Sp
  by_cases sp : isSpecial n a = true
  · -- The inputs with the pattern.
    rw [sp, cond_t]
    obtain ⟨t1, t2⟩ := (isSpecial_iff n a).mp sp
    have m3 : m = 0xd36d77 := by omega
    have odd : e % 2 = 1 := by omega
    have aw : patternWord e = a := by
      apply BitVec.eq_of_toNat_eq
      unfold patternWord
      rw [BitVec.toNat_ofNat, show e*2^23+0x536d77 = a.toNat by omega, Nat.mod_eq_of_lt a.isLt]
    have i5 : ((e-130)*8+5)/8 = e-130 ∧ ((e-130)*8+5)%8 = 5 := by omega
    by_cases small : e ≤ 177
    · have mem : e ∈ cond (Nat.beq n 0) [173, 175, 177] [177] := by
        interval_cases n
        · change e ∈ [173, 175, 177]
          rw [ite_eq_left rfl] at t1
          have : e = 173 ∨ e = 175 ∨ e = 177 := by omega
          rcases this with h | h | h <;> rw [h] <;> decide
        · change e ∈ [177]
          rw [ite_eq_right (by norm_num)] at t1
          have : e = 177 := by omega
          rw [this]; decide
      have h := S1 e mem
      rw [aw] at h
      have N := wideOk_nearest hn (by omega) h (by rw [i5.2]; norm_num) (by rw [i5.2]; norm_num)
      rwa [r, m3, show ((0xd36d77 : ℕ) : ℝ)*2^(e-130)/2^20 = at' ((e-130)*8+5) 0xd36d77 by unfold at'; rw [i5.1]]
    · obtain ⟨j, hj⟩ : ∃ j, e = 177+2*j := ⟨(e-177)/2, by omega⟩
      have h := S2 j (by rw [List.mem_range'_1]; omega)
      rw [← hj, aw] at h
      have N := tail_nearest hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
      rwa [r, m3, show ((0xd36d77 : ℕ) : ℝ)*2^(e-130)/2^20 = 4^j*at' 381 0xd36d77 by
        unfold at'; rw [hj, show 177+2*j-130 = 2*j+381/8 by omega, pow_add, pow_mul]; norm_num; ring]
  have sp : isSpecial n a = false := by rwa [Bool.not_eq_true] at sp
  rw [sp, cond_f]
  obtain ⟨V, N, near⟩ := wide_value hn lo hi
  obtain ⟨c, hc⟩ : ∃ c, c = m/2^20-8 := ⟨_, rfl⟩
  have c8 : c < 8 ∧ (8+c)*2^20 ≤ m ∧ m < (9+c)*2^20 := by omega
  by_cases small : e ≤ 178
  · -- The cells up to `2^52`.
    obtain ⟨i, hi'⟩ : ∃ i, i = (e-130)*8+c := ⟨_, rfl⟩
    have i8 : i/8 = e-130 ∧ i%8 = c := by omega
    have i392 : i < 392 := by omega
    have ra : real a = at' i m := by rw [r]; unfold at'; rw [i8.1]
    rw [ra] at near ⊢
    obtain ⟨u, hu, ul, uh, h⟩ := wide_sweep (t := 0) hn i392 (by norm_num) (C i i392) (f := fun j => W n (at' i j))
      (fun {x y} h1 h2 => by
        have h8 := at_ge8 h1
        have m' := at_mono i h2
        exact W_anti hn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) m')
      (fun j hj => by
        rw [_root_.sub_self, abs_zero]
        have := W_pos n (lt_of_lt_of_le (by norm_num) (at_ge8 hj))
        positivity) (m := m) (by rw [i8.2]; exact c8.2.1) (by rw [i8.2]; exact c8.2.2)
    rcases h with skip | h
    · have k := R i i392
      simp only [wideRuns, wideLineI_eq, List.all_eq_true] at k
      have p := k u hu m skip
      rw [forceWord_eq, wideWord_eq (a := a) (by rw [i8.1, code, show 129+(e-130) = e-1 by omega]),
        show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
        Bool.false_or, sp, Bool.or_false, Bool.or_eq_true, List.contains_iff_mem] at p
      exact wideOk_nearest hn i392 (wideF_sound (p.resolve_left nt)) (by rw [i8.2]; exact c8.2.1) (by rw [i8.2]; exact c8.2.2.le)
    · simpa using h (V := V) near (by simpa using N)
  · -- The two binades below `2^52` for all larger numbers.
    obtain ⟨j, e0, hj, h0⟩ : ∃ j e0, e = e0+2*j ∧ (e0 = 177 ∨ e0 = 178) := ⟨(e-177)/2, 177+(e-177)%2, by omega, by omega⟩
    obtain ⟨i, hi'⟩ : ∃ i, i = (e0-130)*8+c := ⟨_, rfl⟩
    have i8 : i/8 = e0-130 ∧ i%8 = c := by omega
    have i392 : i < 392 := by omega
    have i376 : 376 ≤ i := by omega
    have ra : real a = 4^j*at' i m := by
      rw [r]; unfold at'
      rw [i8.1, hj, show e0+2*j-130 = 2*j+(e0-130) by omega, pow_add, pow_mul]; norm_num; ring
    rw [ra] at near ⊢
    have PJ : (0:ℝ) < 2^j := by positivity
    have sc (z : ℝ) : 2^j*z/2^j = z := by field_simp
    obtain ⟨u, hu, ul, uh, h⟩ := wide_sweep (t := j) hn i392 (by omega) (C i i392) (f := fun k => 2^j*W n (4^j*at' i k))
      (fun {x y} h1 h2 => by
        have h8 := at_ge8 h1
        have m' := at_mono i h2
        have four : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
        have h9 : at' i x ≤ 4^j*at' i x := le_mul_of_one_le_left (by linarith) four
        have h10 : 4^j*at' i x ≤ 4^j*at' i y := by gcongr
        exact mul_le_mul_of_nonneg_left (W_anti hn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) h10) PJ.le)
      (fun k hk => W_shift hn (le_trans (by gcongr <;> [norm_num; omega]) (at_ge hk)) j)
      (m := m) (by rw [i8.2]; exact c8.2.1) (by rw [i8.2]; exact c8.2.2)
    rcases h with skip | h
    · have k := T i i392 i376
      simp only [tailRuns, wideLineI_eq, forceNat_eq, List.all_eq_true] at k
      have p := k u hu m skip
      obtain ⟨b, hb⟩ : ∃ b : BitVec 32, b.toNat = (129+i/8)*2^23+m :=
        ⟨BitVec.ofNat 32 ((129+i/8)*2^23+m), by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
      have ab : a.toNat = b.toNat + j*2^24 := by omega
      have sh : shifted b j = a := by
        apply BitVec.eq_of_toNat_eq
        unfold shifted
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have nb : isClosest b = false := by
        rw [Bool.eq_false_iff, ne_eq, isClosest_iff]
        intro h
        rw [Bool.eq_false_iff, ne_eq, isSpecial_iff] at sp
        exact sp ⟨by split <;> omega, by omega⟩
      rw [forceWord_eq, wideWord_eq (a := b) hb,
        show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
        Bool.false_or, nb, Bool.false_or, farBaseF_eq, Arc.evalI_eq, forceInt_eq, List.all_eq_true] at p
      have p := p j (by rw [List.mem_range'_1]; omega)
      rw [forceWord_eq, forceInt_eq, sh, ← farBase_shift _ (by omega) hi ab, ← wideP_top n (by omega) hi] at p
      have q := AsIf.Expm1.scale_pair p
      exact tail_nearest hn i376 i392 (by rw [i8.2]; exact c8.2.1) (by rw [i8.2]; exact c8.2.2.le) q
    · have h := h (V := 2^j*V) (y := wideOut (wideP n a) a) (by
        rw [← mul_sub, abs_mul, abs_of_pos PJ, show 28/2^48*(2^j*W n (4^j*at' i m)) = 2^j*(28/2^48*W n (4^j*at' i m)) by ring]
        gcongr) (by rw [sc]; exact N)
      rwa [sc] at h

/-! ### The table -/

theorem scaledEntry_nearest {n : ℕ} (hn : n < 2) {a y : BitVec 32} (h : scaledEntry n a y = true) : Nearest (W n (real a)) y := by
  simp only [scaledEntry, forceNat_eq] at h
  by_cases b : a.toNat/2^23 ≤ 129
  · rw [show Nat.ble (a.toNat/2^23) 129 = true from Nat.ble_eq.mpr b, cond_t, Bool.and_eq_true, Nat.ble_eq, smallLineI_eq] at h
    obtain ⟨g, m, g1, -, m1, m2, e, hg, hm, r, -⟩ := code_parts (a := a) (by omega) (by omega)
    rw [← hg, ← hm] at h
    rw [r]
    exact smallOk_nearest hn h.2 (m2.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [show Nat.ble (a.toNat/2^23) 129 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact b, cond_f, Bool.and_eq_true,
      Nat.ble_eq, wideLineI_eq] at h
    obtain ⟨e, m, e1, e2, m1, m2, code, he, hm, r⟩ := cell_word (a := a) (by omega) (by omega)
    rw [← he, ← hm] at h
    have i8 : ((e-130)*8+(m/2^20-8))/8 = e-130 ∧ ((e-130)*8+(m/2^20-8))%8 = m/2^20-8 := by omega
    rw [r, show (m:ℝ)*2^(e-130)/2^20 = at' ((e-130)*8+(m/2^20-8)) m by unfold at'; rw [i8.1]]
    exact wideOk_nearest hn (by omega) h.2 (by rw [i8.2]; omega) (by rw [i8.2]; omega)

end AsIfReal.BesselI
