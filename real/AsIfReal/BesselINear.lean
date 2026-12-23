import AsIfReal.BesselIFar

/-!
The arithmetic of the C code below 8, where `I_0`, `I_1` and `I_1 x/x` are polynomials, and lemmas on words
that the final theorems share.
-/

namespace AsIfReal.BesselI
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI Softsign AsIfReal.Erf
open AsIf.Arc (lineFrom)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Words -/

/-- The scale and the significand of a word. -/
theorem code_parts {a : BitVec 32} (lo : 2^23 ≤ a.toNat) (hi : a.toNat < 149*2^23) : ∃ g m, 1 ≤ g ∧ g ≤ 149 ∧
    2^23 ≤ m ∧ m < 2^24 ∧ a.toNat = (149-g)*2^23 + m ∧ g = 150 - a.toNat/2^23 ∧ m = 2^23 + a.toNat%2^23 ∧
      real a = m/2^g ∧ finite a := by
  refine ⟨150 - a.toNat/2^23, 2^23 + a.toNat%2^23, by omega, by omega, by omega, by omega, by omega, rfl, rfl, ?_⟩
  have b1 : 1 ≤ a.toNat/2^23 := by omega
  have b2 : a.toNat/2^23 ≤ 149 := by omega
  obtain ⟨r, f⟩ := code_real (a := a) (b := a.toNat/2^23) (m := 2^23 + a.toNat%2^23) b1 (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, f⟩
  rw [r]
  generalize a.toNat/2^23 = b at *
  rw [show (2:ℝ)^150 = 2^(150-b)*2^b by rw [← pow_add]; congr 1; omega]
  field_simp

theorem wordOf_eq {a : BitVec 32} {g m : ℕ} (e : a.toNat = (149-g)*2^23 + m) : AsIf.BesselI.wordOf g m = a := by
  apply BitVec.eq_of_toNat_eq
  unfold AsIf.BesselI.wordOf
  rw [BitVec.toNat_ofNat, ← e, Nat.mod_eq_of_lt a.isLt]

/-- The comparisons of two positive words. -/
theorem fle_nat {a b : BitVec 32} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) :
    fle a b = decide (a.toNat ≤ b.toNat) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite b := by unfold finite; rw [F_sign, F_inf]; omega
  have ca := val_code a
  have cb := val_code b
  rw [Nat.mod_eq_of_lt (by omega)] at ca cb
  have a0 := ca.2.1 (by omega)
  have b0 := cb.2.1 (by omega)
  rw [Bool.eq_iff_iff, fle_iff fa fb, decide_eq_true_eq, ← value_le]
  omega

theorem flt_nat {a b : BitVec 32} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) :
    flt a b = decide (a.toNat < b.toNat) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite b := by unfold finite; rw [F_sign, F_inf]; omega
  have h := fle_nat hb ha
  rw [Bool.eq_iff_iff, fle_iff fb fa, decide_eq_true_eq] at h
  rw [Bool.eq_iff_iff, AsIf.Exp.flt_iff fa fb, decide_eq_true_eq]
  omega

/-- The last addition rounds a positive pair to the nearest word. -/
theorem sum_nearest {r : DF} (h : finite r.hi) (l : finite r.lo) (pos : 0 < dv r) :
    Nearest (dv r) (fadd r.hi r.lo) := by
  rcases nearest_sum h l (show real r.hi + real r.lo ≠ 0 from pos.ne') with n | n
  · exact n.2
  · exact absurd n.1 (not_lt.mpr pos.le)

/-! ### Below 4 -/

/-- `x^2/8-1`. -/
theorem near_arg {a : BitVec 32} (fa : finite a) (lo : 1/2^40 ≤ real a) (hi : real a ≤ 4) :
    Fit (1+1/2^17) (nearArg a) ∧ |dv (nearArg a) - (real a^2/8 - 1)| ≤ 5.06/2^48 := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have sq : real a*real a ≤ 16 := by nlinarith
  have sq0 : 0 < real a*real a := by positivity
  have fm := (mul_real fa fa (by rw [abs_of_pos sq0]; exact sq.trans (by norm_num))).1
  obtain ⟨o, e⟩ := Asin.prod_ok fa fa fm (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  unfold nearArg
  generalize asif_df_2prod a a = t at *
  generalize real a = x at *
  have k := (Rsqrt1p.ok_parts o).1
  rw [e, abs_of_pos sq0] at k
  have r8 : real (fneg 0x41000000#32) = -8 := by
    have := real_of_val (w := fneg 0x41000000#32) (z := -8) (by decide +kernel); rw [this]; norm_num
  have r1 : real 0x3e000000#32 = 1/8 := by
    have v : val 0x3e000000#32 = 2^146 := by decide +kernel
    unfold real; rw [v]; norm_num
  obtain ⟨F, e1⟩ := addf_fit (q := fneg 0x41000000#32) (A := 16*(1+1/2^23)) (C := 8) (E := 24.001) o
    (k.trans (by norm_num at *; linarith)) (by unfold finite; decide +kernel)
    (by rw [e, r8, abs_le]; constructor <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [r8]; norm_num)
  rw [e, r8] at e1
  generalize asif_df_add_f t (fneg 0x41000000#32) = w at *
  obtain ⟨G, e2⟩ := mulf_fit (q := 0x3e000000#32) (Q := 1/8) F (by unfold finite; decide +kernel) (by rw [r1]; norm_num)
    (by norm_num) (by norm_num)
  rw [r1] at e2
  refine ⟨fit_mono G (by norm_num), ?_⟩
  obtain ⟨a1, a2⟩ := abs_le.mp e1
  obtain ⟨b1, b2⟩ := abs_le.mp e2
  rw [pow_two, abs_le]; constructor <;> norm_num at * <;> linarith

/-- The polynomials for `I_0 x` and `I_1 x/x`. -/
theorem small_value {a : BitVec 32} (fa : finite a) (lo : 1/2^40 ≤ real a) (hi : real a ≤ 4) :
    (Fit 12 (evalT T04 (nearArg a)) ∧ |dv (evalT T04 (nearArg a)) - besselI 0 (real a)| ≤ 176/2^48) ∧
    (Fit 3 (evalT U04 (nearArg a)) ∧ |dv (evalT U04 (nearArg a)) - F 1 (real a^2/4)/2| ≤ 32/2^48) := by
  obtain ⟨Fu, eu⟩ := near_arg fa lo hi
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨u, hu⟩ : ∃ u, u = real a^2/8 - 1 := ⟨_, rfl⟩
  have u1 : |u| ≤ 1 := by rw [hu, abs_le]; constructor <;> nlinarith
  have z : 2*(u+1) = real a^2/4 := by rw [hu]; ring
  rw [← hu] at eu
  have i0 : besselI 0 (real a) = F 0 (real a^2/4) := by rw [besselI_eq, pow_zero, one_mul]
  obtain ⟨t0, t1⟩ := near_table u1
  rw [z] at t0 t1
  rw [i0]
  have Q : (argMax:ℝ) = 1+1/2^10 := by unfold argMax; push_cast; rfl
  have b := fit_dv Fu
  obtain ⟨r0, -, -, r1, -⟩ := reach_near
  obtain ⟨l0, l1⟩ := AsIf.BesselI.slope_near
  have l0 : ((slope T04).2:ℝ) ≤ 99/10 := (rat_le l0).trans (by norm_num)
  have l1 : ((slope U04).2:ℝ) ≤ 17/10 := (rat_le l1).trans (by norm_num)
  obtain ⟨F0, e0⟩ := evalT_near r0 (by decide) Fu
  obtain ⟨F1, e1⟩ := evalT_near r1 (by decide) Fu
  have s0 := (slope_near (T := T04) (x := dv (nearArg a)) (y := u) (by rw [Q]; exact b.trans (by norm_num))
    (by rw [Q]; exact u1.trans (by norm_num))).2
  have s1 := (slope_near (T := U04) (x := dv (nearArg a)) (y := u) (by rw [Q]; exact b.trans (by norm_num))
    (by rw [Q]; exact u1.trans (by norm_num))).2
  have s0 := s0.trans (show _ ≤ 99/10*(5.06/2^48) by gcongr)
  have s1 := s1.trans (show _ ≤ 17/10*(5.06/2^48) by gcongr)
  push_cast at F0 F1 e0 e1
  refine ⟨⟨F0, ?_⟩, ⟨F1, ?_⟩⟩
  · obtain ⟨a1, a2⟩ := abs_le.mp e0
    obtain ⟨b1, b2⟩ := abs_le.mp s0
    obtain ⟨c1, c2⟩ := abs_le.mp t0
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · obtain ⟨a1, a2⟩ := abs_le.mp e1
    obtain ⟨b1, b2⟩ := abs_le.mp s1
    obtain ⟨c1, c2⟩ := abs_le.mp t1
    rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-! ### From 4 to 8 -/

/-- With a variable `S`, since the casts would unfold a literal in unary. -/
theorem natAbs_sub_le {m z S : ℕ} (h : |(m:ℝ) - z*S| ≤ S) : ((m:ℤ) - z*S).natAbs ≤ S := by
  have h : |(m:ℤ) - z*S| ≤ S := by exact_mod_cast h
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The difference to the center is exact. -/
theorem seg_arg {a c : BitVec 32} {z m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) (e : a.toNat = 128*2^23 + m)
    (vc : val c = z*2^149) (fc : finite c) (h : |real a - z| ≤ 1) :
    Fit (1+1/2^17) (segArg c a) ∧ dv (segArg c a) = real a - z := by
  obtain ⟨r, fa⟩ := code_real (a := a) (b := 129) (m := m) (by norm_num) (by norm_num) m1 m2 e
  have va : val a = m*2^128 := by
    have : (val a : ℝ) = m*2^128 := by
      have h : real a*2^149 = val a := by unfold real; field_simp
      rw [← h, r]; norm_num; ring
    exact_mod_cast this
  have d : (val a - val c).natAbs = ((m:ℤ) - z*2^21).natAbs*2^128 := by
    rw [va, vc, show (m:ℤ)*2^128 - z*2^149 = (m - z*2^21)*2^128 by ring, Int.natAbs_mul, Int.natAbs_pow, show (2:ℤ).natAbs = 2 from rfl]
  have small : ((m:ℤ) - z*2^21).natAbs ≤ 2^21 := by
    have : real a - z = ((m:ℝ) - z*2^21)/2^21 := by rw [r]; norm_num; ring
    rw [this, abs_div, abs_of_pos (show (0:ℝ) < 2^21 by positivity), div_le_iff₀ (by positivity), one_mul] at h
    have t := natAbs_sub_le (S := 2^21) (m := m) (z := z) (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact h)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at t
  obtain ⟨f, v⟩ := fsub_exact fa fc (fits_of _ 128 d (small.trans (by norm_num)) (by norm_num))
  obtain ⟨o, w⟩ := ok_word f
  have rs : real (fsub a c) = real a - z := by
    have h2 : real c = z := by have := real_of_val vc; push_cast at this; exact this
    rw [← h2]; unfold real; rw [v]; push_cast; ring
  unfold segArg
  refine ⟨fit_mono (fit_ok o) ?_, by rw [w, rs]⟩
  change |real (fsub a c)| ≤ _
  rw [rs]; exact h.trans (by norm_num)

theorem seg_value {T : List DF} {A E : ℚ} {δ y t : ℝ} {u : DF} (ok : reachOk T A E = true) (ne : T ≠ [])
    (hu : Fit (1+1/2^17) u) (ht : dv u = t) (h : |Erf.poly T t - y| ≤ δ/2^48) :
    Fit (A:ℝ) (evalT T u) ∧ |dv (evalT T u) - y| ≤ (E+δ)/2^48 := by
  obtain ⟨F, e⟩ := evalT_near ok ne hu
  rw [ht] at e
  refine ⟨F, (abs_sub_le _ _ _).trans ((add_le_add e h).trans (le_of_eq (by ring)))⟩

theorem centers_val : val 0x40a00000#32 = (5:ℕ)*2^149 ∧ val 0x40e00000#32 = (7:ℕ)*2^149 ∧
    finite 0x40a00000#32 ∧ finite 0x40e00000#32 := by
  refine ⟨by decide +kernel, by decide +kernel, by unfold finite; decide +kernel, by unfold finite; decide +kernel⟩

theorem mid_value {a : BitVec 32} {m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) (e : a.toNat = 128*2^23 + m)
    (lo : 4 ≤ real a) (hi : real a ≤ 6) :
    (Fit 68 (evalT T46 (segArg 0x40a00000#32 a)) ∧ |dv (evalT T46 (segArg 0x40a00000#32 a)) - besselI 0 (real a)| ≤ 773/2^48) ∧
    (Fit 62 (evalT U46 (segArg 0x40a00000#32 a)) ∧ |dv (evalT U46 (segArg 0x40a00000#32 a)) - besselI 1 (real a)| ≤ 716/2^48) := by
  obtain ⟨c5, -, f5, -⟩ := centers_val
  obtain ⟨-, r0, -, -, r1, -⟩ := reach_near
  obtain ⟨F, d⟩ := seg_arg m1 m2 e c5 f5 (by push_cast; rw [abs_le]; constructor <;> linarith)
  push_cast at d
  have v0 := seg_value r0 (by decide) F d ((seg_table (x := real a)).1 lo hi)
  have v1 := seg_value r1 (by decide) F d ((seg_table' (x := real a)).1 lo hi)
  push_cast at v0 v1
  exact ⟨⟨v0.1, v0.2.trans (by norm_num)⟩, ⟨v1.1, v1.2.trans (by norm_num)⟩⟩

theorem high_value {a : BitVec 32} {m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) (e : a.toNat = 128*2^23 + m)
    (lo : 6 ≤ real a) (hi : real a ≤ 8) :
    (Fit 430 (evalT T68 (segArg 0x40e00000#32 a)) ∧ |dv (evalT T68 (segArg 0x40e00000#32 a)) - besselI 0 (real a)| ≤ 5010/2^48) ∧
    (Fit 402 (evalT U68 (segArg 0x40e00000#32 a)) ∧ |dv (evalT U68 (segArg 0x40e00000#32 a)) - besselI 1 (real a)| ≤ 4702/2^48) := by
  obtain ⟨-, c7, -, f7⟩ := centers_val
  obtain ⟨-, -, r0, -, -, r1⟩ := reach_near
  obtain ⟨F, d⟩ := seg_arg m1 m2 e c7 f7 (by push_cast; rw [abs_le]; constructor <;> linarith)
  push_cast at d
  have v0 := seg_value r0 (by decide) F d ((seg_table (x := real a)).2 lo hi)
  have v1 := seg_value r1 (by decide) F d ((seg_table' (x := real a)).2 lo hi)
  push_cast at v0 v1
  exact ⟨⟨v0.1, v0.2.trans (by norm_num)⟩, ⟨v1.1, v1.2.trans (by norm_num)⟩⟩

/-! ### The cells on the grid -/

theorem grow_length (a : ℤ) (n j : ℕ) (p c d : ℤ) : (grow a n j p c d).length = n := by
  induction n generalizing j p c d with
  | zero => rfl
  | succ n ih => simp only [grow, List.length_cons, ih]

theorem taylor_length (n : ℕ) (u : ℤ × ℤ) : (taylor n u).length = 24 := by
  rw [AsIf.BesselI.taylor, List.length_cons, List.length_cons, grow_length]

theorem derFrom_length (k : ℕ) (l : List ℤ) : (derFrom k l).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [derFrom, List.length_cons, ih]

/-- A polynomial of a cell at `m/2^g`. -/
theorem cell_value {n g N m : ℕ} (hg : 1 ≤ g) {p : List ℤ} (hp : p.length ≤ N+1) :
    ev (lineFrom (g-1) N p) (((m:ℤ) - (((2*n+1)*2^(g-1) : ℕ) : ℤ) : ℤ) : ℝ)/2^(90+N*(g-1)) =
      ev p (2*((m:ℝ)/2^g) - (2*n+1))/2^90 := by
  rw [ev_line _ _ _ _ hp, pow_add, mul_comm N (g-1)]
  have e : (((m:ℤ) - (((2*n+1)*2^(g-1) : ℕ) : ℤ) : ℤ) : ℝ)/2^(g-1) = 2*((m:ℝ)/2^g) - (2*n+1) := by
    rw [show (2:ℝ)^g = 2^(g-1)*2 by rw [← pow_succ]; congr 1; omega]
    push_cast; field_simp
  rw [e]
  field_simp

end AsIfReal.BesselI
