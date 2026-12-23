import AsIfReal.BesselKTable
import AsIfReal.BesselIWide
import AsIf.MathCore.BesselKFacts

/-!
What the checks of `AsIf/MathCore/BesselKWide.lean` prove: the polynomials on the grid of the inputs, the sweeps, the listed
inputs, and the scaling `e^(4^j*x)*K_n (4^j*x) ≈ e^x*K_n x/2^j` for large `x`.
-/

namespace AsIfReal.BesselK
open Real Set MeasureTheory AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK AsIf.Poly Softsign AsIfReal.Erf
open AsIf.Arc (lineFrom)
open AsIf.Cell (forceInts_eq)
open AsIf.Sweep (forceNat_eq)
open AsIf.BesselI (der halfExpo mant)
open AsIfReal.BesselI (len_scale len_der len_add piece_shift fine_nearest low_bits real_ge code_real expo_spec ok_word fit_ok fit_mono ev_add natAbs_le
  flt_nat fle_nat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Lengths -/

theorem grow_length (g : ℕ → ℤ → ℤ → ℤ → ℤ) (n k : ℕ) (p c d : ℤ) : (grow g n k p c d).length = n := by
  induction n generalizing k p c d with
  | zero => rfl
  | succ n ih => rw [grow, List.length_cons, ih]

theorem chained_length (c : ℤ) (l : List ℤ) : (AsIf.BesselK.chained c l).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons r l ih => rw [AsIf.BesselK.chained, List.length_cons, ih, List.length_cons]

theorem poly_length (v : Bool) (a s : ℕ) (c d : ℤ) : (AsIf.BesselK.poly v a s c d).length ≤ 31 := by
  unfold AsIf.BesselK.poly
  cases v
  · exact le_of_eq (by simp only [Bool.cond_false, List.length_cons, grow_length])
  · cases Nat.ble s 55
    · simp only [Bool.cond_true, Bool.cond_false, List.length_cons, chained_length, List.length_take]; omega
    · exact le_of_eq (by simp only [Bool.cond_true, List.length_cons, grow_length])

theorem poly1_length (v : Bool) (a s : ℕ) (c d : ℤ) : (poly1 v a s c d).length ≤ 31 := by
  have h := poly_length v a s c d
  unfold poly1
  generalize AsIf.BesselK.poly v a s c d = p at *
  have n (l : List ℤ) : (add [] l).length = l.length := by cases l <;> rfl
  cases v
  · rw [Bool.cond_false, n, len_scale, len_der]; omega
  · rw [Bool.cond_true, len_add (by rw [len_scale, len_scale, len_der]; omega), len_scale]; exact h

/-! ### The polynomials on the grid -/

theorem pick {v : Bool} {U i : ℕ} {l : List (ℤ × ℤ)} (h : Cells v U i l) {k : ℕ} (ki : k ≤ i) (len : i-k < l.length) :
    CellOk v U (cellA v k) (cellS v k) (l.getD (i-k) (0, 0)).1 (l.getD (i-k) (0, 0)).2 := by
  have := h (i-k) (l.getD (i-k) (0, 0)) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem len]; rfl)
  rwa [show i-(i-k) = k by omega] at this

theorem blt_true {i n : ℕ} (h : i < n) : Nat.blt i n = true := Nat.blt_eq.mpr h
theorem blt_false {i n : ℕ} (h : n ≤ i) : Nat.blt i n = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega

theorem center_ok {v : Bool} {i : ℕ} (hi : i < cond v 816 520) :
    CellOk v (cellU v i) (cellA v i) (cellS v i) (center v i).1 (center v i).2 := by
  obtain ⟨⟨c1, c2, c3⟩, c4, c5⟩ := all_cells
  obtain ⟨l1, l2, l3, l4, l5⟩ := lengths
  unfold AsIf.BesselK.center cellU
  cases v
  · rw [Bool.cond_false] at hi
    rcases Nat.lt_or_ge i 408 with h | h
    · rw [blt_true h]; exact pick c5 (by omega) (by rw [l5]; omega)
    · rw [blt_false h]; exact pick c4 (by omega) (by rw [l4]; omega)
  · rw [Bool.cond_true] at hi
    rcases Nat.lt_or_ge i 408 with h | h
    · rw [blt_true h]; exact pick c3 (by omega) (by rw [l3]; omega)
    rw [blt_false h]
    rcases Nat.lt_or_ge i 453 with h | h
    · rw [blt_true h]; exact pick c2 (by omega) (by rw [l2]; omega)
    · rw [blt_false h]; exact pick c1 (by omega) (by rw [l1]; omega)

/-- The inputs of a cell are 24-bit numbers. -/
theorem cell_facts : ∀ v : Bool, ∀ i < cond v 816 520, 2^23 ≤ cellLo v i ∧ cellHi v i ≤ 2^24 ∧ 17 ≤ cellA v i ∧ 17 ≤ cellG v i ∧
    cellG v i ≤ 20 ∧ cellS v i ≤ 101 := by decide +kernel

/-- The input of the number `m` in the cell `i`. -/
noncomputable def at' (v : Bool) (i m : ℕ) : ℝ := wid (cellS v i)*m/2^(cellG v i)

theorem wid_pos (s : ℕ) : 0 < wid s := by unfold wid; positivity

theorem at_mono (v : Bool) (i : ℕ) {a b : ℕ} (h : a ≤ b) : at' v i a ≤ at' v i b := by
  have := wid_pos (cellS v i)
  have h : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold at'; gcongr

theorem at_pos {v : Bool} {i : ℕ} (hi : i < cond v 816 520) {m : ℕ} (h : cellLo v i ≤ m) : 0 < at' v i m := by
  have := (cell_facts v i hi).1
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have := wid_pos (cellS v i)
  unfold at'; positivity

theorem cell_line {v : Bool} {n i m : ℕ} (hn : n < 2) (hi : i < cond v 816 520) (lo : cellLo v i ≤ m) (up : m ≤ cellHi v i) :
    |ev (cellLine v n i) (((m:ℤ)-(cellO v i:ℤ) : ℤ) : ℝ)/2^(lineU v n i) - Y v n (at' v i m)| ≤ Y v n (at' v i m)/2^72 := by
  have c := center_ok hi
  obtain ⟨-, -, a17, g17, -, -⟩ := cell_facts v i hi
  obtain ⟨g, hg⟩ : ∃ g, cellG v i = g+1 := ⟨cellG v i-1, by omega⟩
  unfold cellLo at lo
  unfold cellHi at up
  unfold cellLine lineU cellO at'
  rw [hg, Nat.add_sub_cancel] at lo up
  rw [hg, Nat.add_sub_cancel]
  have len := poly_length v (cellA v i) (cellS v i) (center v i).1 (center v i).2
  have len1 := poly1_length v (cellA v i) (cellS v i) (center v i).1 (center v i).2
  have zA2 : (zA (cellS v i) : ℝ) = 2^(cellS v i-53) := by unfold zA; push_cast; rfl
  unfold CellOk at c
  generalize AsIf.BesselK.poly v (cellA v i) (cellS v i) (center v i).1 (center v i).2 = p at *
  generalize poly1 v (cellA v i) (cellS v i) (center v i).1 (center v i).2 = p1 at *
  generalize cellU v i = U at *
  generalize cellS v i = s at *
  generalize cellA v i = a at *
  obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
  have z0 := wid_pos s
  have lo : (b:ℝ)*2^g ≤ m := by rw [Nat.add_sub_cancel] at lo; exact_mod_cast lo
  have up : (m:ℝ) ≤ (b+1+1)*2^g := by exact_mod_cast up
  have G0 : (0:ℝ) < 2^g := by positivity
  have k := c (wid s*m/2^(g+1)) ⟨by
      push_cast
      rw [pow_succ, div_le_div_iff₀ two_pos (by positivity)]
      calc wid s*((b:ℝ)+1-1)*(2^g*2) = wid s*(b*2^g)*2 := by ring
        _ ≤ _ := by gcongr, by
      push_cast
      rw [pow_succ, div_le_div_iff₀ (by positivity) two_pos]
      calc wid s*(m:ℝ)*2 ≤ wid s*((b+1+1)*2^g)*2 := by gcongr
        _ = _ := by ring⟩
  have t : 2*(wid s*m/2^(g+1))/wid s - ((b+1 : ℕ) : ℝ) = (((m:ℤ)-(((b+1)*2^g : ℕ) : ℤ) : ℤ) : ℝ)/2^g := by
    push_cast; rw [pow_succ]; field_simp
  rw [t] at k
  generalize (((m:ℤ)-(((b+1)*2^g : ℕ) : ℤ) : ℤ) : ℝ) = T at *
  generalize wid s*m/2^(g+1) = x at *
  have P : (0:ℝ) < 2^U := by positivity
  have done {q w : ℝ} (h : |q - 2^U*w| ≤ 2^U*w/2^72) : |q/2^U - w| ≤ w/2^72 := by
    rw [show q/2^U - w = (q - 2^U*w)/2^U by field_simp, abs_div, abs_of_pos P, div_le_iff₀ P]
    exact h.trans (le_of_eq (by ring))
  interval_cases n
  · change |ev (lineFrom g 30 p) T/2^(U+30*g+0*(s-53)) - _| ≤ _
    rw [ev_line _ _ _ _ len, show 2^(g*30)*ev p (T/2^g)/2^(U+30*g+0*(s-53)) = ev p (T/2^g)/2^U by
      rw [zero_mul, add_zero, pow_add, mul_comm 30 g]; field_simp]
    exact done k.1
  · change |ev (lineFrom g 30 p1) T/2^(U+30*g+1*(s-53)) - _| ≤ _
    rw [ev_line _ _ _ _ len1, show 2^(g*30)*ev p1 (T/2^g)/2^(U+30*g+1*(s-53)) = ev p1 (T/2^g)/zA s/2^U by
      rw [one_mul, pow_add, pow_add, mul_comm 30 g, zA2]; field_simp]
    exact done k.2

/-! ### Both functions decrease -/

theorem J_anti {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) (g0 : ∀ t, 0 < t → 0 ≤ g t) (v : Bool) {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) :
    cond v (exp y) 1*J g y ≤ cond v (exp x) 1*J g x := by
  unfold J
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((h.integrable (hx.trans_le xy)).const_mul _) ((h.integrable hx).const_mul _) measurableSet_Ioi
    fun t ht => ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (g0 t ht)
  have c := mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr (Real.one_le_cosh t))
  cases v
  · rw [Bool.cond_false, Bool.cond_false, one_mul, one_mul]; exact exp_le_exp.mpr (by linarith)
  · rw [Bool.cond_true, Bool.cond_true, ← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem Y_anti {v : Bool} {n : ℕ} (hn : n < 2) {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) : Y v n y ≤ Y v n x := by
  unfold Y
  interval_cases n
  · rw [K0_eq]; exact J_anti Tame.one (fun _ _ => zero_le_one) v hx xy
  · rw [K1_eq]; exact J_anti Tame.cosh (fun t _ => (Real.cosh_pos t).le) v hx xy

theorem Y_pos (v : Bool) {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 0 < x) : 0 < Y v n x := by
  interval_cases n
  exacts [Y0_pos v hx, Y1_pos v hx]

/-! ### The sweeps -/

/-- An input between `lo` and `hi` is listed, or a value within the errors of the code rounds like `f m/2^t`. Here `L` at
`m-o` is the decreasing function `g` in units of `2^-W`, and `f` is close to `g`. -/
theorem sweep_line {κ W o lo hi t : ℕ} {L : List ℤ} {l : List Piece} {g f : ℕ → ℝ} (κ1 : 1 ≤ κ) (κ2 : κ ≤ 2^20)
    (cover : chain hi l lo = true) (C : sliceL L W o lo hi κ l = true)
    (line : ∀ j : ℕ, lo ≤ j → j ≤ hi → |ev L (((j:ℤ)-(o:ℤ) : ℤ) : ℝ)/2^W - g j| ≤ g j/2^72)
    (pos : ∀ j : ℕ, lo ≤ j → 0 < g j) (mono : ∀ {a b : ℕ}, lo ≤ a → a ≤ b → g b ≤ g a)
    (anti : ∀ {a b : ℕ}, lo ≤ a → a ≤ b → f b ≤ f a) (near : ∀ j : ℕ, lo ≤ j → j ≤ hi → |f j - g j| ≤ g j*(3/2^51))
    (norm : t = 0 ∨ (2:ℝ)^t ≤ 2^70*g lo) {m : ℕ} (m1 : lo ≤ m) (m2 : m < hi) :
    ∃ u ∈ l, u.band.lo ≤ m ∧ m < u.band.lo+u.band.n ∧ (m ∈ u.band.skip ∨ ∀ {V : ℝ} {y : BitVec 32},
      |V - f m| ≤ (κ-1/2)/2^48*f m → Nearest (V/2^t) y → Nearest (f m/2^t) y) := by
  simp only [sliceL, forceNat_eq, forceInt_eq, Arc.evalI_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq] at C
  obtain ⟨U12, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨⟨⟨ug, u1⟩, u2⟩, ok⟩ := C u hu
  refine ⟨u, hu, ul, uh, ?_⟩
  by_cases skip : m ∈ u.band.skip
  · exact .inl skip
  refine .inr fun {V y} hV N => ?_
  -- The scale is known well enough for normal results.
  have scale : t = 0 ∨ W + t ≤ (Poly.eval L ((lo:ℤ)-(o:ℤ))).toNat.log2 + 1 + 71 := by
    rcases norm with h | low
    · exact .inl h
    refine .inr ?_
    have b := line lo le_rfl (m1.trans m2.le)
    rw [ev_int] at b
    generalize Poly.eval L ((lo:ℤ)-(o:ℤ)) = S at *
    obtain ⟨w, hw⟩ : ∃ w, g lo = w := ⟨_, rfl⟩
    rw [hw] at low b
    have PW : (0:ℝ) < 2^W := by positivity
    have b := (abs_le.mp b).1
    have w0 : 0 < w := by rw [← hw]; exact pos lo le_rfl
    have b1 : (2:ℝ)^t ≤ 2^71*((S:ℝ)/2^W) := by generalize (2:ℝ)^t = q at *; norm_num at *; linarith
    rw [← mul_div_assoc, le_div_iff₀ PW, ← pow_add] at b1
    by_contra h
    have h := not_le.mp h
    have T : (S:ℝ) ≤ (S.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat S
    have L : S.toNat < 2^(S.toNat.log2+1) := Nat.lt_log2_self
    have L : (S.toNat : ℝ) < 2^(S.toNat.log2+1) := by exact_mod_cast L
    have : (2:ℝ)^(t+W) < 2^(71+(S.toNat.log2+1)) := by
      rw [pow_add 2 71]; exact b1.trans_lt (mul_lt_mul_of_pos_left (T.trans_lt L) (by positivity))
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  generalize (Poly.eval L ((lo:ℤ)-(o:ℤ))).toNat.log2 + 1 = U at *
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2^((W:ℤ)-U) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have PU : (0:ℝ) < 2^U := by positivity
  have PW : (0:ℝ) < 2^W := by positivity
  have QU (z : ℝ) : z/2^U = Q*(z/2^W) := by
    rw [hQ, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; field_simp
  have two (z : ℝ) : (2:ℝ)^((U:ℤ)-W-t)*(Q*z) = z/2^t := by
    rw [hQ, ← mul_assoc, ← zpow_add₀ (by norm_num), show (U:ℤ)-W-t+(W-U) = -(t:ℤ) by ring, zpow_neg, zpow_natCast]; field_simp
  obtain ⟨need, hneed⟩ : ∃ need, need = κ*(Poly.eval L ((u.band.lo:ℤ)-(o:ℤ))).toNat/2^(U-12)+1 := ⟨_, rfl⟩
  rw [← hneed] at ok
  have ok : u.Fine L U o ((U:ℤ)-W-t) need := by
    have F := ok_sound ok
    rcases scale with rfl | s
    · rwa [Nat.cast_zero, _root_.sub_zero]
    · have j32 : u.j ≤ 32 := by
        have k := F.small
        rw [ug] at k
        by_contra h
        have h2 : 2^61 ≤ 2^(u.j+28) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 1*2^(u.j+28) ≤ need*2^(u.j+28) := Nat.mul_le_mul_right _ (by rw [hneed]; exact Nat.le_add_left 1 _)
        omega
      exact piece_shift F (by omega) (by omega)
  have l1 : m ≤ u.band.last := by unfold Band.last; omega
  have first := line u.band.lo u1 (by omega)
  rw [ev_int] at first
  generalize Poly.eval L ((u.band.lo:ℤ)-(o:ℤ)) = S at *
  obtain ⟨F, hF⟩ : ∃ F, F = g u.band.lo := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; exact pos _ u1
  rw [← hF] at first
  have f0 := near u.band.lo u1 (by omega)
  rw [← hF] at f0
  have fm : f m ≤ f u.band.lo := anti u1 ul
  have K1 : (1:ℝ) ≤ κ := by exact_mod_cast κ1
  have K2 : (κ:ℝ) ≤ 2^20 := by exact_mod_cast κ2
  rw [← two V] at N
  rw [← two (f m)]
  refine fine_nearest ok (f := fun j => Q*f j) (e1 := Q*(F*(1/2^72+3/2^51))) (e2 := Q*((κ-1/2)/2^48*f u.band.lo))
    (fun j j1 j2 => ?_) ?_ ul uh skip (.inr ⟨?_, ?_⟩) ?_ N
  · have h := line j (u1.trans j1) (by omega)
    have h2 := near j (u1.trans j1) (by omega)
    have h3 : g j ≤ F := by rw [hF]; exact mono u1 j1
    rw [QU, ← mul_sub, abs_mul, abs_of_pos Q0]
    gcongr
    have t := abs_sub_le (ev L (((j:ℤ)-(o:ℤ) : ℤ) : ℝ)/2^W) (g j) (f j)
    rw [abs_sub_comm (g j)] at t
    linarith
  · -- The bound of the errors.
    rw [ug, Nat.add_zero]
    have nd : κ*(Q*((S:ℝ)/2^W))/2^48 ≤ need/2^60 := by
      have q := nat_div_lt (κ*S.toNat) (2^(U-12)) (Nat.pow_pos (by decide))
      have st : (S:ℝ) ≤ (S.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat S
      rw [← QU, hneed]
      push_cast at q ⊢
      refine le_trans ?_ (div_le_div_of_nonneg_right q (by positivity))
      have e : (2:ℝ)^U = 2^(U-12)*2^12 := by rw [← pow_add]; congr 1; omega
      rw [e, show (κ:ℝ)*(S/(2^(U-12)*2^12))/2^48 = κ*S/2^(U-12)/2^60 by field_simp]
      gcongr
    refine le_trans ?_ nd
    rw [← mul_add, show κ*(Q*((S:ℝ)/2^W))/2^48 = Q*(κ*(S/2^W)/2^48) by ring]
    refine mul_le_mul_of_nonneg_left ?_ Q0.le
    generalize (S:ℝ)/2^W = T at *
    have a1 := mul_le_mul_of_nonneg_left (abs_le.mp first).1 (by linarith : (0:ℝ) ≤ κ)
    have a2 := mul_le_mul_of_nonneg_left (abs_le.mp f0).2 (by linarith : (0:ℝ) ≤ κ-1/2)
    have a3 := mul_le_mul_of_nonneg_right K2 F0.le
    have a4 := mul_le_mul_of_nonneg_right K1 F0.le
    have r1 : κ*(T-F) = κ*T - κ*F := by ring
    have r2 : (κ-1/2)*(f u.band.lo-F) = (κ-1/2)*f u.band.lo - κ*F + 1/2*F := by ring
    have r3 : (κ-1/2)*(F*(3/2^51)) = κ*F*(3/2^51) - F*(3/2^52) := by ring
    have r4 : κ*-(F/2^72) = -(κ*F/2^72) := by ring
    have r5 : (κ-1/2)/2^48*f u.band.lo = (κ-1/2)*f u.band.lo/2^48 := by ring
    rw [r1, r4] at a1
    rw [r2, r3] at a2
    rw [r5]
    generalize (κ-1/2)*f u.band.lo = x1 at *
    generalize (κ:ℝ)*T = x2 at *
    generalize (κ:ℝ)*F = x3 at *
    norm_num at *; linarith
  · exact mul_le_mul_of_nonneg_left (anti m1 l1) Q0.le
  · exact mul_le_mul_of_nonneg_left fm Q0.le
  · rw [← mul_sub, abs_mul, abs_of_pos Q0]
    refine mul_le_mul_of_nonneg_left (hV.trans ?_) Q0.le
    have : (0:ℝ) ≤ (κ-1/2)/2^48 := div_nonneg (by linarith) (by positivity)
    gcongr

/-- The sweep of a cell. `f` is close to the function. -/
theorem sweep {v : Bool} {κ n i t : ℕ} {l : List Piece} (hn : n < 2) (hi : i < cond v 816 520) (κ1 : 1 ≤ κ) (κ2 : κ ≤ 2^20)
    (C : clear v κ n i l = true) {f : ℕ → ℝ} (anti : ∀ {a b : ℕ}, cellLo v i ≤ a → a ≤ b → f b ≤ f a)
    (near : ∀ j : ℕ, cellLo v i ≤ j → |f j - Y v n (at' v i j)| ≤ Y v n (at' v i j)*(769/2^61))
    (norm : t = 0 ∨ t ≤ 40 ∧ 1/2^30 ≤ Y v n (at' v i (cellLo v i)))
    {m : ℕ} (m1 : cellLo v i ≤ m) (m2 : m < cellHi v i) :
    ∃ u ∈ l, u.band.lo ≤ m ∧ m < u.band.lo+u.band.n ∧ (m ∈ u.band.skip ∨ ∀ {V : ℝ} {y : BitVec 32},
      |V - f m| ≤ (κ-1/2)/2^48*f m → Nearest (V/2^t) y → Nearest (f m/2^t) y) := by
  simp only [clear, slice, cellLineI_eq, Bool.and_eq_true] at C
  refine sweep_line (g := fun j => Y v n (at' v i j)) κ1 κ2 C.1 C.2 (fun j a b => cell_line hn hi a b)
    (fun j h => Y_pos v hn (at_pos hi h)) (fun h1 h2 => Y_anti hn (at_pos hi h1) (at_mono v i h2)) anti
    (fun j h _ => (near j h).trans (mul_le_mul_of_nonneg_left (by norm_num) (Y_pos v hn (at_pos hi h)).le)) (norm.imp_right fun h => ?_) m1 m2
  calc (2:ℝ)^t ≤ 2^40 := by gcongr; exacts [by norm_num, h.1]
    _ = 2^70*(1/2^30) := by norm_num
    _ ≤ _ := by gcongr; exact h.2

/-! ### Words -/

theorem word_real {v : Bool} {i m : ℕ} (hi : i < cond v 816 520) (lo : cellLo v i ≤ m) (up : m < cellHi v i) :
    (cellWord v i m).toNat = (cellS v i+96-cellG v i)*2^23+m ∧ finite (cellWord v i m) ∧ real (cellWord v i m) = at' v i m := by
  obtain ⟨f1, f2, -, f3, f4, f5⟩ := cell_facts v i hi
  unfold at' wid cellWord
  generalize cellS v i = s at *
  generalize cellG v i = g at *
  have t : (BitVec.ofNat 32 ((s+96-g)*2^23+m)).toNat = (s+96-g)*2^23+m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r, fin⟩ := code_real (a := BitVec.ofNat 32 ((s+96-g)*2^23+m)) (b := s+97-g) (m := m) (by omega) (by omega) (by omega)
    (by omega) (by rw [t, show s+97-g-1 = s+96-g by omega])
  refine ⟨t, fin, ?_⟩
  rw [r]
  have e : (2:ℝ)^(s+97-g)*2^g = 2^s*2^97 := by rw [← pow_add, ← pow_add]; congr 1; omega
  have G0 : (0:ℝ) < 2^g := by positivity
  rw [show (2:ℝ)^150 = 2^97*2^53 by rw [← pow_add], div_eq_div_iff (by positivity) (by positivity)]
  calc (m:ℝ)*2^(s+97-g)*2^g = m*(2^(s+97-g)*2^g) := by ring
    _ = _ := by rw [e]; field_simp

theorem half_lo (m : ℕ) {k d : ℕ} (h : d = 2*k) : 2*(m/d)*k ≤ m := by
  subst h
  calc 2*(m/(2*k))*k = m/(2*k)*(2*k) := by ring
    _ ≤ m := Nat.div_mul_le_self m _

theorem half_hi (m : ℕ) {k d : ℕ} (h : d = 2*k) (k0 : 0 < k) : m < (2*(m/d)+2)*k := by
  subst h
  calc m < m/(2*k)*(2*k)+2*k := Nat.lt_div_mul_add (by omega)
    _ = _ := by ring

/-- The cell of a word, from `2^-50` on. -/
theorem find_cell (v : Bool) {a : BitVec 32} (lo : 77*2^23 ≤ a.toNat) (hi : a.toNat < cond v 0x59800000 0x42d00000) :
    ∃ i m, i < cond v 816 520 ∧ cellLo v i ≤ m ∧ m < cellHi v i ∧ cellWord v i m = a := by
  obtain ⟨e, he⟩ : ∃ e, e = a.toNat/2^23 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + a.toNat%2^23 := ⟨_, rfl⟩
  have code : a.toNat = (e-1)*2^23+m := by omega
  have word {s g i : ℕ} (hs : cellS v i = s) (hg : cellG v i = g) (h : s+96-g = e-1) : cellWord v i m = a := by
    apply BitVec.eq_of_toNat_eq
    unfold cellWord
    rw [hs, hg, h, BitVec.toNat_ofNat, ← code, Nat.mod_eq_of_lt a.isLt]
  have binary (small : v = true ∨ e < 130) (h : a.toNat < 0x59800000) :
      ∃ i m, i < cond v 816 520 ∧ cellLo v i ≤ m ∧ m < cellHi v i ∧ cellWord v i m = a := by
    obtain ⟨c, hc⟩ : ∃ c, c = m/2^20-8 := ⟨_, rfl⟩
    have c8 : c < 8 ∧ (8+c)*1048576 ≤ m ∧ m < (9+c)*1048576 := by omega
    obtain ⟨i, hi'⟩ : ∃ i, i = (e-77)*8+c := ⟨_, rfl⟩
    have i8 : i/8 = e-77 ∧ i%8 = c := by omega
    have A : cellA v i = 17+2*c ∧ cellS v i = e-77 ∧ cellG v i = 20 ∧ i < cond v 816 520 := by
      rw [← i8.1, ← i8.2]
      cases v
      · have h' : i < 424 := by rcases small with h | h <;> [exact absurd h (by decide); omega]
        obtain ⟨p, q⟩ := cell_low false h'
        exact ⟨p, q, by unfold cellG; rw [blt_true (by omega : i < 432)]; rfl, by rw [Bool.cond_false]; omega⟩
      · exact ⟨rfl, rfl, rfl, by rw [Bool.cond_true]; omega⟩
    obtain ⟨A1, A2, A3, A4⟩ := A
    refine ⟨i, m, A4, ?_, ?_, word A2 A3 (by omega)⟩
    · unfold cellLo; rw [A1, A3]; rw [show 17+2*c-1 = 16+2*c by omega]; exact le_trans (le_of_eq (show (16+2*c)*524288 = (8+c)*1048576 by ring)) c8.2.1
    · unfold cellHi; rw [A1, A3]; change m < (17+2*c+1)*524288; omega
  cases v
  · rw [Bool.cond_false] at hi
    rcases Nat.lt_or_ge e 130 with s | s
    · exact binary (.inr s) (by omega)
    have unit {g n k : ℕ} (hk : 2^(g-1) = k) (hg : g+e = 150) (hG : cellG false (416+n) = g) (n8 : 8 ≤ n) (n104 : n < 104)
        (h1 : 2*n*k ≤ m) (h2 : m < (2*n+2)*k) :
        ∃ i m, i < cond false 816 520 ∧ cellLo false i ≤ m ∧ m < cellHi false i ∧ cellWord false i m = a := by
      obtain ⟨p, q⟩ := cell_high (j := 416+n) (by omega)
      rw [show 416+n-416 = n by omega] at p
      refine ⟨416+n, m, by rw [Bool.cond_false]; omega, ?_, ?_, word q hG (by omega)⟩
      · unfold cellLo; rw [p, hG, Nat.add_sub_cancel, hk]; exact h1
      · unfold cellHi; rw [p, hG, hk]; exact h2
    have big : e = 130 ∨ e = 131 ∨ e = 132 ∨ e = 133 := by omega
    have G {i : ℕ} : cellG false i = cond (Nat.blt i 432) 20 (cond (Nat.blt i 448) 19 (cond (Nat.blt i 480) 18 17)) := rfl
    rcases big with h | h | h | h
    · exact unit (g := 20) (n := m/1048576) (k := 524288) (by norm_num) (by omega) (by rw [G, blt_true (by omega)]; rfl) (by omega) (by omega)
        (half_lo m (by norm_num)) (half_hi m (by norm_num) (by norm_num))
    · exact unit (g := 19) (n := m/524288) (k := 262144) (by norm_num) (by omega) (by rw [G, blt_false (by omega), blt_true (by omega)]; rfl) (by omega) (by omega)
        (half_lo m (by norm_num)) (half_hi m (by norm_num) (by norm_num))
    · exact unit (g := 18) (n := m/262144) (k := 131072) (by norm_num) (by omega) (by rw [G, blt_false (by omega), blt_false (by omega), blt_true (by omega)]; rfl)
        (by omega) (by omega) (half_lo m (by norm_num)) (half_hi m (by norm_num) (by norm_num))
    · exact unit (g := 17) (n := m/131072) (k := 65536) (by norm_num) (by omega) (by rw [G, blt_false (by omega), blt_false (by omega), blt_false (by omega)]; rfl)
        (by omega) (by omega) (half_lo m (by norm_num)) (half_hi m (by norm_num) (by norm_num))
  · exact binary (.inl rfl) hi

/-! ### The listed inputs -/

theorem lineOk_nearest {L : List ℤ} {W o m : ℕ} {y : BitVec 32} {w : ℝ} (h : lineOk L W o m y = true) (w0 : 0 < w)
    (l : |ev L (((m:ℤ)-(o:ℤ) : ℤ) : ℝ)/2^W - w| ≤ w/2^72) : Nearest w y := by
  simp only [lineOk, forceNat_eq, Arc.evalI_eq, forceInt_eq] at h
  refine inside_nearest h ?_
  rw [ev_int] at l
  generalize Poly.eval L ((m:ℤ)-(o:ℤ)) = S at *
  have P : (0:ℝ) < 2^W := by positivity
  have fl : (S:ℝ)/2^71 ≤ ((S/2^71+1 : ℤ) : ℝ) := by
    have := Int.lt_ediv_add_one_mul_self S (show (0:ℤ) < 2^71 by norm_num)
    have : (S:ℝ) < ((S/2^71 : ℤ)+1)*2^71 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; push_cast; exact this.le
  refine le_trans ?_ (div_le_div_of_nonneg_right fl P.le)
  rw [show (S:ℝ)/2^71/2^W = S/2^W/2^71 by ring]
  generalize (S:ℝ)/2^W = σ at *
  obtain ⟨l1, l2⟩ := abs_le.mp l
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem cellOk_nearest {v : Bool} {n i m : ℕ} {y : BitVec 32} (hn : n < 2) (hi : i < cond v 816 520) (lo : cellLo v i ≤ m)
    (up : m ≤ cellHi v i) (h : cellOk v n i (cellLine v n i) m y = true) : Nearest (Y v n (at' v i m)) y :=
  lineOk_nearest h (Y_pos v hn (at_pos hi lo)) (cell_line hn hi lo up)

/-- The code on a listed input. -/
theorem runs_nearest {v : Bool} {n i m : ℕ} {other : BitVec 32 → Bool} {run : BitVec 32 → (BitVec 32 → Bool) → Bool} {code : BitVec 32 → BitVec 32}
    (sound : ∀ a k, run a k = true → k (code a) = true) {l : List Piece} (hn : n < 2) (hi : i < cond v 816 520)
    (h : runs v n i other run l = true) {u : Piece} (hu : u ∈ l) (skip : m ∈ u.band.skip) (uh : m < u.band.lo+u.band.n)
    (lo : cellLo v i ≤ m) (up : m ≤ cellHi v i) (no : other (cellWord v i m) = false) :
    Nearest (Y v n (at' v i m)) (code (cellWord v i m)) := by
  simp only [AsIf.BesselK.runs, cellLineI_eq, List.all_eq_true] at h
  have p := h u hu m skip
  rw [forceWord_eq, show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
    Bool.false_or, no, Bool.false_or] at p
  exact cellOk_nearest hn hi lo up (sound _ _ p)

theorem entry_nearest {v : Bool} {n i : ℕ} {a y : BitVec 32} (hn : n < 2) (hi : i < cond v 816 520) (h : entry v n i a y = true) :
    Nearest (Y v n (real a)) y := by
  simp only [entry, forceNat_eq, cellLineI_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨lo, up⟩, e⟩, -⟩, k⟩ := h
  have e := BitVec.eq_of_toNat_eq e
  rw [← e, (word_real hi lo up).2.2]
  exact cellOk_nearest hn hi lo up.le k

/-! ### Large arguments -/

/-- `(4n²-1)/8` -/
noncomputable def firstTerm (n : ℕ) : ℝ := (4*(n:ℝ)^2-1)/8

theorem G_first {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 16 ≤ x) : |G n x - (1 + firstTerm n/x)| ≤ 1/x^2 + 1/2^66 := by
  have x0 : 0 < x := by linarith
  have f := (star_near hn (x := x)).1 (by linarith)
  have f : |G n x - S n 0 x| ≤ 1/2^80 := f.trans (by
    rw [div_le_iff₀ x0]
    calc (1:ℝ)/2^83 ≤ 1/2^80*16 := by norm_num
      _ ≤ _ := by gcongr)
  have low : startsWell (4*(n:ℤ)^2-1) (AsIf.Sweep.move (-1) (star n 0)) = true := by
    interval_cases n
    · exact star_low.1
    · exact star_low.2
  have mv := ev_move (-1) (star n 0) (16/x)
  unfold startsWell at low
  split at low
  · rename_i p q l e
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at low
    obtain ⟨⟨h1, h2⟩, h3⟩ := low
    have h1 := natAbs_le h1
    have h2 := natAbs_le h2
    have h3 : (total l : ℝ) ≤ 2^90 := by exact_mod_cast h3
    push_cast at h1 h2 mv
    obtain ⟨v, hv⟩ : ∃ v, v = 16/x := ⟨_, rfl⟩
    have v0 : 0 < v := by rw [hv]; positivity
    have v1 : v ≤ 1 := by rw [hv, div_le_iff₀ x0]; linarith
    rw [e, ev, ev, ← hv] at mv
    have tail := (ev_total l (x := v) (by rw [abs_of_pos v0]; exact v1)).trans h3
    have hS : S n 0 x = (p + v*(q + v*ev l v))/2^100 := by
      unfold S
      rw [mv, show (starC 0 : ℝ)/x - starS 0 = v + -1 by rw [hv]; simp only [starC, starS]; norm_num; ring]
    have split : S n 0 x - (1 + firstTerm n/x) = (p-2^100)/2^100 + v*((128*q - (4*(n:ℝ)^2-1)*2^100)/2^107) + v^2*(ev l v/2^100) := by
      rw [hS, show firstTerm n/x = firstTerm n*(v/16) by rw [hv]; field_simp]
      unfold firstTerm; ring
    have t1 : |((p:ℝ)-2^100)/2^100| ≤ 1/2^80 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), div_le_iff₀ (by positivity)]; norm_num at h1 ⊢; linarith
    have t2 : |v*((128*q - (4*(n:ℝ)^2-1)*2^100)/2^107)| ≤ 1*(1/2^77) := by
      rw [abs_mul, abs_of_pos v0, abs_div, abs_of_pos (show (0:ℝ) < 2^107 by positivity)]
      refine mul_le_mul v1 ?_ (by positivity) zero_le_one
      rw [div_le_iff₀ (by positivity)]; norm_num at h2 ⊢; linarith
    have t3 : |v^2*(ev l v/2^100)| ≤ 1/x^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg v), abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
      calc v^2*(|ev l v|/2^100) ≤ v^2*(2^90/2^100) := by gcongr
        _ = 1/4*(1/x^2) := by rw [hv, div_pow]; norm_num; ring
        _ ≤ 1/x^2 := by have : 0 < 1/x^2 := by positivity
                        linarith
    have a1 := abs_sub_le (G n x) (S n 0 x) (1 + firstTerm n/x)
    have a2 := abs_add_three (((p:ℝ)-2^100)/2^100) (v*((128*q - (4*(n:ℝ)^2-1)*2^100)/2^107)) (v^2*(ev l v/2^100))
    rw [← split] at a2
    norm_num [-abs_nonneg, -one_div] at *; linarith
  · simp at low

theorem firstTerm_le {n : ℕ} (hn : n < 2) : |firstTerm n| ≤ 3/8 := by
  unfold firstTerm; interval_cases n <;> norm_num [abs_le]

theorem Y_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : Y true n x = G n x*√(π/2)/√x := by
  unfold Y; rw [Bool.cond_true, G_eq n hx]

/-- `G` is near 1 from `2^26` on. -/
theorem G_one {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 2^26 ≤ x) : 0.99 ≤ G n x ∧ G n x ≤ 1.01 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have g := G_first hn (x := x) (le_trans (by norm_num) hx)
  have ix : 1/x ≤ 1/2^26 := one_div_le_one_div_of_le (by positivity) hx
  have ix0 : 0 < 1/x := by positivity
  have sx : 1/x^2 ≤ 1/2^52 := by
    calc 1/x^2 = (1/x)^2 := by ring
      _ ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  have c1 : |firstTerm n/x| ≤ 3/8*(1/2^26) := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos ix0]; exact mul_le_mul (firstTerm_le hn) ix ix0.le (by norm_num)
  obtain ⟨a1, a2⟩ := abs_le.mp g
  obtain ⟨c2, c3⟩ := abs_le.mp c1
  constructor <;> norm_num [-one_div] at * <;> linarith

/-- **Four times the input, half of the result.** -/
theorem Y_shift {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 2^50 ≤ x) (j : ℕ) :
    |2^j*Y true n (4^j*x) - Y true n x| ≤ Y true n x*(769/2^61) := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have four : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  have y0 : 0 < 4^j*x := by positivity
  have xy : x ≤ 4^j*x := le_mul_of_one_le_left x0.le four
  obtain ⟨r, hr⟩ : ∃ r, r = √x := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr x0
  have e : √(4^j*x) = 2^j*r := by
    rw [show (4:ℝ)^j = (2^j)^2 by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num, sqrt_mul (by positivity), sqrt_sq (by positivity), hr]
  have K0 := root_pos
  rw [Y_eq n y0, Y_eq n x0, e, ← hr]
  generalize √(π/2) = K at *
  rw [show 2^j*(G n (4^j*x)*K/(2^j*r)) - G n x*K/r = (G n (4^j*x) - G n x)*(K/r) by field_simp, abs_mul,
    abs_of_pos (show 0 < K/r by positivity), show G n x*K/r*(769/2^61) = G n x*(769/2^61)*(K/r) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have b16 : (16:ℝ) ≤ x := le_trans (by norm_num) hx
  have g1 := G_first hn b16
  have g2 := G_first hn (b16.trans xy)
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
      _ ≤ (1/2^50)^2 := by gcongr; exact hx.trans xy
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

/-- The same with the first term of the difference. -/
theorem Y_move {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 2^50 ≤ x) (j : ℕ) :
    |2^j*Y true n (4^j*x) - Y true n x*(1 + (moveC n : ℝ)/2^55)| ≤ Y true n x*((moveR n : ℝ)/2^62 - 1/2^63) := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have four : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  have y0 : 0 < 4^j*x := by positivity
  have xy : x ≤ 4^j*x := le_mul_of_one_le_left x0.le four
  obtain ⟨r, hr⟩ : ∃ r, r = √x := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr x0
  have e : √(4^j*x) = 2^j*r := by
    rw [show (4:ℝ)^j = (2^j)^2 by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num, sqrt_mul (by positivity), sqrt_sq (by positivity), hr]
  have K0 := root_pos
  rw [Y_eq n y0, Y_eq n x0, e, ← hr]
  generalize √(π/2) = K at *
  rw [show 2^j*(G n (4^j*x)*K/(2^j*r)) - G n x*K/r*(1 + (moveC n : ℝ)/2^55) =
      (G n (4^j*x) - G n x - G n x*((moveC n : ℝ)/2^55))*(K/r) by field_simp; ring, abs_mul,
    abs_of_pos (show 0 < K/r by positivity), show G n x*K/r*((moveR n : ℝ)/2^62 - 1/2^63) = G n x*((moveR n : ℝ)/2^62 - 1/2^63)*(K/r) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have b16 : (16:ℝ) ≤ x := le_trans (by norm_num) hx
  have g1 := G_first hn b16
  have g2 := G_first hn (b16.trans xy)
  have ix : 1/x ≤ 1/2^50 := one_div_le_one_div_of_le (by positivity) hx
  have ix0 : 0 < 1/x := by positivity
  have iy : 1/(4^j*x) ≤ 1/x := one_div_le_one_div_of_le x0 xy
  have iy0 : 0 < 1/(4^j*x) := by positivity
  have sx : 1/x^2 ≤ 1/2^100 := by
    calc 1/x^2 = (1/x)^2 := by ring
      _ ≤ (1/2^50)^2 := by gcongr
      _ = _ := by norm_num
  have sy : 1/(4^j*x)^2 ≤ 1/2^100 := by
    calc 1/(4^j*x)^2 = (1/(4^j*x))^2 := by ring
      _ ≤ (1/2^50)^2 := by gcongr; exact hx.trans xy
      _ = _ := by norm_num
  rw [div_eq_mul_one_div (firstTerm n)] at g1 g2
  generalize 1/x^2 = q1 at *
  generalize 1/(4^j*x)^2 = q2 at *
  generalize 1/x = u at *
  generalize 1/(4^j*x) = w at *
  generalize G n (4^j*x) = g' at *
  generalize G n x = g at *
  obtain ⟨a1, a2⟩ := abs_le.mp g1
  obtain ⟨b1, b2⟩ := abs_le.mp g2
  unfold firstTerm at *
  interval_cases n
  · rw [show moveC 0 = 2 from rfl, show moveR 0 = 257 from rfl]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · rw [show moveC 1 = -6 from rfl, show moveR 1 = 769 from rfl]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem Y_low {n : ℕ} (hn : n < 2) {x : ℝ} (h1 : 2^26 ≤ x) (h2 : x ≤ 2^52) : 1/2^30 ≤ Y true n x := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h1
  have G0 := (G_one hn h1).1
  have r : √x ≤ 2^26 := by rw [sqrt_le_left (by positivity)]; norm_num at h2 ⊢; linarith
  have K1 : 1 ≤ √(π/2) := one_le_sqrt.mpr (by linarith [pi_gt_three])
  rw [Y_eq n x0, le_div_iff₀ (sqrt_pos.mpr x0)]
  calc 1/2^30*√x ≤ 1/2^30*2^26 := by gcongr
    _ ≤ 0.99*1 := by norm_num
    _ ≤ _ := by gcongr

/-! ### The arithmetic of the code from 2 on -/

theorem marks : value AsIf.EFT.Lane.F.n 0x40000000 = 2*2^149 ∧ value AsIf.EFT.Lane.F.n 0x40800000 = 4*2^149 ∧
    value AsIf.EFT.Lane.F.n 0x41000000 = 8*2^149 ∧ value AsIf.EFT.Lane.F.n 0x4c800000 = 2^26*2^149 ∧
    value AsIf.EFT.Lane.F.n 0x57800000 = 2^48*2^149 := by decide +kernel

theorem far_sum {n : ℕ} (hn : n < 2) {a : BitVec 32} (lo : 0x40000000 ≤ a.toNat) (hi : a.toNat < 0x4c800000) :
    ∃ A, Good (farSum n a) A (G n (real a)) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have small : a.toNat < 2^31 := by omega
  obtain ⟨v2, v4, v8, v26, -⟩ := marks
  have x2 := (real_ge small v2).mp lo
  have k4 := real_ge small v4
  have k8 := real_ge small v8
  push_cast at x2 k4 k8
  have k26 := real_ge small v26
  rw [Nat.cast_pow, Nat.cast_ofNat] at k26
  have x26 : real a ≤ 2^26 := by by_contra c; exact absurd (k26.mpr (not_le.mp c).le) (by omega)
  unfold farSum
  rw [fle_nat (by decide) (by omega), fle_nat (by decide) (by omega)]
  change ∃ A, Good (cond (decide (0x41000000 ≤ a.toNat)) _ (cond (decide (0x40800000 ≤ a.toNat)) _ _)) A _
  by_cases c8 : 0x41000000 ≤ a.toNat
  · rw [decide_eq_true c8, Bool.cond_true]
    exact far_poly hn fa (.inl ⟨rfl, k8.mp c8⟩) x26
  rw [decide_eq_false c8, Bool.cond_false]
  have x8 : real a ≤ 8 := by by_contra c; exact c8 (k8.mpr (not_le.mp c).le)
  by_cases c4 : 0x40800000 ≤ a.toNat
  · rw [decide_eq_true c4, Bool.cond_true]
    exact far_poly hn fa (.inr (.inl ⟨rfl, k4.mp c4, x8⟩)) x26
  · rw [decide_eq_false c4, Bool.cond_false]
    have x4 : real a ≤ 4 := by by_contra c; exact c4 (k4.mpr (not_le.mp c).le)
    exact far_poly hn fa (.inr (.inr ⟨rfl, x2, x4⟩)) x26

theorem wide_sum {n : ℕ} (hn : n < 2) {a : BitVec 32} (lo : 0x40000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    ∃ A, Good (wideSum n a) A (G n (real a)) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have small : a.toNat < 2^31 := by omega
  obtain ⟨-, -, -, v26, v48⟩ := marks
  have k26 := real_ge small v26
  have k48 := real_ge small v48
  rw [Nat.cast_pow, Nat.cast_ofNat] at k26 k48
  unfold wideSum
  rw [flt_nat (by omega) (by decide)]
  change ∃ A, Good (cond (decide (a.toNat < 0x4c800000)) _ _) A _
  by_cases c26 : a.toNat < 0x4c800000
  · rw [decide_eq_true c26, Bool.cond_true]; exact far_sum hn lo c26
  rw [decide_eq_false c26, Bool.cond_false]
  have x26 := k26.mp (by omega)
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) x26
  have g := G_first hn (x := real a) (le_trans (by norm_num) x26)
  obtain ⟨G0, G1⟩ := G_one hn x26
  have ft := firstTerm_le hn
  have ix : 1/real a ≤ 1/2^26 := one_div_le_one_div_of_le (by positivity) x26
  have ix0 : 0 < 1/real a := by positivity
  have sx : 1/real a^2 ≤ 1/2^52 := by
    calc 1/real a^2 = (1/real a)^2 := by ring
      _ ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  have c1 : |firstTerm n/real a| ≤ 3/8*(1/2^26) := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos ix0]; gcongr
  -- Any pair near `G`.
  have close {P : DF} (o : Ok P) (h : |dv P - G n (real a)| ≤ 1/2^48) : ∃ A, Good P A (G n (real a)) := by
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have p0 : 0 < dv P := by norm_num at *; linarith
    obtain ⟨p1, p2, -⟩ := Rsqrt1p.ok_parts o
    rw [abs_of_pos p0] at p1 p2
    refine ⟨_, fit_ok o, by linarith, by linarith, ?_, ?_, h.trans ?_⟩ <;> norm_num at * <;> linarith
  obtain ⟨fo, one⟩ := Hypot1.real_one
  rcases Bool.eq_false_or_eq_true (BitVec.ult a 0x57800000#32) with c | c
  · rw [c, Bool.cond_true]
    obtain ⟨w, hw⟩ : ∃ w, w = cond (Nat.beq n 0) (fneg 0x3e000000#32) 0x3ec00000#32 := ⟨_, rfl⟩
    have vw : finite w ∧ real w = firstTerm n := by
      rw [hw]
      interval_cases n
      · refine ⟨by unfold finite; decide +kernel, ?_⟩
        have v : val (fneg 0x3e000000#32) = -2^146 := by decide +kernel
        change real (fneg 0x3e000000#32) = _
        unfold real firstTerm; rw [v]; norm_num
      · refine ⟨by unfold finite; decide +kernel, ?_⟩
        have v : val 0x3ec00000#32 = 3*2^146 := by decide +kernel
        change real 0x3ec00000#32 = _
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
    obtain ⟨a1, a2⟩ := abs_le.mp g
    rw [abs_le]; constructor <;> norm_num [-one_div, -abs_nonneg] at * <;> linarith
  · rw [c, Bool.cond_false]
    have c48 : 0x57800000 ≤ a.toNat := by
      by_contra h
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult, decide_eq_true_eq] at c
      exact c (by change a.toNat < 0x57800000; omega)
    have x48 := k48.mp c48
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
    obtain ⟨a1, a2⟩ := abs_le.mp g
    rw [abs_le]; constructor <;> norm_num [-one_div] at * <;> linarith

/-- **From 2 on** the C code rounds a value near `e^x*K_n x`. -/
theorem wide_value {n : ℕ} (hn : n < 2) {a : BitVec 32} (lo : 0x40000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    ∃ V, Nearest V (wideOut (wideSum n a) a) ∧ |V - Y true n (real a)| ≤ 28.5/2^48*Y true n (real a) := by
  obtain ⟨A, g⟩ := wide_sum hn lo hi
  have x2 := (real_ge (by omega) marks.1).mp lo
  have x0 : 0 < real a := by push_cast at x2; linarith
  rw [Y_eq n x0]
  exact wide_core g (by omega) hi

/-- The same for `K_n x`, up to `2^e`. -/
theorem far_value {n : ℕ} (hn : n < 2) {a : BitVec 32} {e : ℕ} (lo : 0x40000000 ≤ a.toNat) (hi : a.toNat < 0x4c800000)
    (xe : real a ≤ 2^e) (e7 : e ≤ 7) : ∃ V, Nearest V (farOut (farSum n a) a) ∧
      |V - Y false n (real a)| ≤ (5*2^e+53)/2^48*Y false n (real a) := by
  obtain ⟨A, g⟩ := far_sum hn lo hi
  have x2 := (real_ge (by omega) marks.1).mp lo
  have x0 : 0 < real a := by push_cast at x2; linarith
  have e : Y false n (real a) = G n (real a)*√(π/2)/√(real a)*exp (-real a) := by
    rw [← Y_eq n x0]; unfold Y
    rw [Bool.cond_true, Bool.cond_false, mul_right_comm, ← exp_add, add_neg_cancel, exp_zero]
  rw [e]
  exact far_core g (by omega) (by omega) xe e7

end AsIfReal.BesselK
