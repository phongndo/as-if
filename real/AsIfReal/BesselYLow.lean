import AsIfReal.BesselYCells
import AsIfReal.BesselYSum
import AsIf.MathCore.BesselYTab

/-!
The code of `y0f` and `y1f` below 8 against the exact functions: the ranges with the logarithm, and the tables of the other ranges.
-/

namespace AsIfReal.BesselY
open Real Set Finset AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.Poly AsIf.BesselI AsIf.BesselJ AsIf.BesselY Softsign AsIfReal.Erf
open AsIfReal.BesselI (fit_ok fit_mono fit_dv ok_word rat_le fact_pos)
open AsIfReal.BesselJ
open AsIf.Sweep (forceNat_eq)
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

/-! ### The part of the series without the logarithm -/

/-- `Y_n x = 2/π*(log x*J_n x - 1/x) + x^n*R_n (x^2)`, where `1/x` is there only for `n = 1`. -/
noncomputable def R (n : ℕ) (z : ℝ) : ℝ := 2/π/2^n*T n (eulerMascheroniConstant - log 2) (-(z/4))

theorem ev_sum (x : ℝ) : ∀ l : List ℤ, ev l x = ∑ k ∈ Finset.range l.length, ((l.getD k 0 : ℤ) : ℝ)*x^k
  | [] => by rw [List.length_nil, Finset.range_zero, Finset.sum_empty]; rfl
  | a::l => by
    change (a:ℝ) + x*ev l x = _
    rw [List.length_cons, Finset.sum_range_succ', ev_sum x l, Finset.mul_sum, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [List.getD_cons_succ, pow_succ]; ring
    · rw [List.getD_cons_zero, pow_zero, mul_one]

theorem of_scaled {a b c d : ℝ} (hc : 0 < c) (h : |a*c - b*c| ≤ d) : |a - b| ≤ d/c := by
  rw [← sub_mul, abs_mul, abs_of_pos hc] at h
  exact (le_div_iff₀ hc).mpr h

theorem T_summable (n : ℕ) (l w : ℝ) : Summable fun j : ℕ => (l - wt n j)*w^j/(j.factorial*(j+n).factorial) := by
  obtain ⟨I, hI⟩ := exists_nat_ge (4 * |w|)
  have I0 : (0:ℝ) ≤ I := Nat.cast_nonneg I
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  exact (T_tail (n := n) (I := I) (l := l) (A := 1+|l|+n) (by linarith [abs_nonneg l]) (by linarith) (le_refl |w|)
    (by nlinarith [mul_nonneg I0 n0, mul_nonneg I0 I0])).1

theorem T_add (n : ℕ) (a b w : ℝ) : T n (a+b) w = a*BesselI.F n w + T n b w := by
  unfold T BesselI.F
  rw [← tsum_mul_left, ← ((BesselI.summable n w).mul_left a).tsum_add (T_summable n b w)]
  exact tsum_congr fun j => by ring

theorem Y_split {n : ℕ} (hn : n ≤ 1) {x : ℝ} (hx : 0 < x) :
    besselY n x = 2/π*(log x*besselJ n x - cond (Nat.beq n 0) 0 (1/x)) + x^n*R n (x^2) := by
  rw [Y_series hn hx, log_div hx.ne' two_ne_zero, show log x - log 2 + eulerMascheroniConstant = log x + (eulerMascheroniConstant - log 2) by ring,
    T_add, besselJ_eq, R, div_pow]
  ring

theorem rest_coefs : ∀ n < 2, ∀ j < 24, |(((restList n).getD j 0 : ℤ) : ℚ)/2^179 - (ratioN:ℚ)/2^140*(((eulerN:ℚ) - ln2N)/2^140 -
    (harmonic j + harmonic (j+n))/2)*(-1)^j/(2^n*4^j*(j.factorial*(j+n).factorial))| ≤ 1/2^149/4^j + 1/2^178 := by decide +kernel

theorem rest_sizes : ∀ n < 2, (restList n).length = 24 ∧ weight 1 n 24 0 1 0 ≤ 3 ∧ 2*((2+24)*nextTerm 1 n 24) ≤ 1/2^140 := by decide +kernel

theorem shift_size : |eulerMascheroniConstant - log 2| ≤ 1 := by
  have g1 := Real.one_half_lt_eulerMascheroniConstant
  have g2 := Real.eulerMascheroniConstant_lt_two_thirds
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  rw [abs_le]; norm_num at *; constructor <;> linarith

/-- The list of the check. -/
theorem rest_near {n : ℕ} (hn : n ≤ 1) {z : ℝ} (z0 : 0 ≤ z) (z4 : z ≤ 4) : |ev (restList n) z/2^179 - R n z| ≤ 1/2^126 := by
  obtain ⟨len, mass3, tail⟩ := rest_sizes n (by omega)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (ratioN:ℝ)/2^140 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((eulerN:ℝ) - ln2N)/2^140 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -(z/4) := ⟨_, rfl⟩
  have w1 : |w| ≤ 1 := by rw [hw, abs_neg, abs_of_nonneg (by positivity)]; linarith
  have P : (0:ℝ) < 2^n := by positivity
  -- The coefficients.
  have h1 : |ev (restList n) z/2^179 - C/2^n*part n A w 24| ≤ 1/2^127 := by
    rw [ev_sum, len, Finset.sum_div, part, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j ∈ Finset.range 24, ((1:ℝ)/2^149 + 2^46/2^178) := Finset.sum_le_sum fun j hj => ?_
      _ ≤ _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    have hj := Finset.mem_range.mp hj
    have c := (Rat.cast_le (K := ℝ)).mpr (rest_coefs n (by omega) j hj)
    push_cast at c
    rw [← hC, ← hA] at c
    have f1 := fact_pos j
    have f2 := fact_pos (j+n)
    have e : (((restList n).getD j 0 : ℤ) : ℝ)*z^j/2^179 - C/2^n*((A - wt n j)*w^j/(j.factorial*(j+n).factorial)) =
        ((((restList n).getD j 0 : ℤ) : ℝ)/2^179 - C*(A - ((harmonic j : ℝ) + (harmonic (j+n) : ℝ))/2)*(-1)^j/(2^n*4^j*(j.factorial*(j+n).factorial)))*z^j := by
      rw [hw, show -(z/4) = (-1)*(z*(1/4)) by ring, mul_pow, mul_pow, one_div, inv_pow]
      unfold wt H
      field_simp
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg z0 j)]
    have q1 : z^j ≤ 4^j := pow_le_pow_left₀ z0 z4 j
    have q2 : (4:ℝ)^j ≤ 2^46 := by
      calc (4:ℝ)^j ≤ 4^23 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = _ := by norm_num
    calc _ ≤ ((1:ℝ)/2^149/4^j + 1/2^178)*4^j := mul_le_mul c q1 (pow_nonneg z0 j) (by positivity)
      _ = 1/2^149 + 4^j/2^178 := by field_simp
      _ ≤ _ := by gcongr
  -- The constants and the tail.
  have g := shift_size
  have ge : |A - (eulerMascheroniConstant - log 2)| ≤ 1/2^135 := by
    have a := euler_near
    have b := ln2_fine
    have t := abs_add_le (-(eulerMascheroniConstant - (eulerN:ℝ)/2^140)) (log 2 - (ln2N:ℝ)/2^140)
    rw [abs_neg, show -(eulerMascheroniConstant - (eulerN:ℝ)/2^140) + (log 2 - (ln2N:ℝ)/2^140) = A - (eulerMascheroniConstant - log 2) by rw [hA]; ring] at t
    refine t.trans ((add_le_add a b).trans (by norm_num))
  have ce := ratio_fine
  rw [← hC] at ce
  have n1 : (n:ℝ) ≤ 1 := by exact_mod_cast hn
  obtain ⟨-, tl⟩ := T_tail (n := n) (I := 24) (l := eulerMascheroniConstant - log 2) (A := 2) (by norm_num) (by linarith) w1
    (by push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have m3 : mass n 1 24 ≤ 3 := by
    have a := weight_mass hn 1 24
    have b := (Rat.cast_le (K := ℝ)).mpr mass3
    rw [a] at b; push_cast at b; exact b
  have m0 := mass_nonneg (n := n) (W := 1) (by norm_num) 24
  have sh := part_shift n A (eulerMascheroniConstant - log 2) w w1 24
  have sz := part_size (n := n) (l := eulerMascheroniConstant - log 2) (A := 2) (by linarith) w1 24
  have tl : |T n (eulerMascheroniConstant - log 2) w - part n (eulerMascheroniConstant - log 2) w 24| ≤ 1/2^140 := by
    refine tl.trans ?_
    have a := nextTerm_eq hn 1 24
    have b := (Rat.cast_le (K := ℝ)).mpr tail
    push_cast at a b
    rw [a] at b; push_cast; exact b
  obtain ⟨r0, r1⟩ := ratio_size
  have R1 : R n z = 2/π/2^n*T n (eulerMascheroniConstant - log 2) w := by rw [R, hw]
  rw [R1]
  generalize T n (eulerMascheroniConstant - log 2) w = t at *
  generalize part n (eulerMascheroniConstant - log 2) w 24 = p at *
  generalize part n A w 24 = p' at *
  generalize mass n 1 24 = m at *
  have i1 : 1/(2:ℝ)^n ≤ 1 := by rw [div_le_one P]; exact one_le_pow₀ (by norm_num)
  have i0 : 0 < 1/(2:ℝ)^n := by positivity
  have k1 : |2/π*(t - p)| ≤ 1*(1/2^140) := by rw [abs_mul, abs_of_pos r0]; gcongr; linarith
  have k2 := mul_le_abs ce (show |p| ≤ 78 by push_cast at sz; linarith)
  have k3 : |C*(p' - p)| ≤ 1*(1/2^135*3) := by
    refine mul_le_abs ?_ (sh.trans (mul_le_mul ge m3 m0 (by positivity)))
    have := abs_near (x := C) (y := 2/π) ((abs_sub_comm _ _).trans_le ce)
    rw [abs_of_pos r0] at this
    norm_num [-abs_nonneg] at *; linarith
  have t1 := abs_add_le (2/π*(t-p) + (2/π - C)*p) (-(C*(p'-p)))
  have t2 := abs_add_le (2/π*(t-p)) ((2/π - C)*p)
  rw [abs_neg, show 2/π*(t-p) + (2/π - C)*p + -(C*(p'-p)) = 2/π*t - C*p' by ring] at t1
  have near : |2/π*t - C*p'| ≤ 1/2^130 := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have e : C/2^n*p' - 2/π/2^n*t = -((1/2^n)*(2/π*t - C*p')) := by ring
  have h2 : |C/2^n*p' - 2/π/2^n*t| ≤ 1/2^130 := by
    rw [e, abs_neg, abs_mul, abs_of_pos i0]
    calc _ ≤ 1*((1:ℝ)/2^130) := mul_le_mul i1 near (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have := abs_sub_le (ev (restList n) z/2^179) (C/2^n*p') (2/π/2^n*t)
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

theorem restTab_near {T : List DF} {n q c w δ : ℕ} (ok : restTab T n q c w δ = true) (hn : n ≤ 1) (len : T.length ≤ 2^10) {t z : ℝ} (ht : |t| ≤ 1)
    (hz : z = (c+w*t)/2^q) (z0 : 0 ≤ z) (z4 : z ≤ 4) : |Erf.poly T z - R n z| ≤ ((δ+2^29 : ℕ):ℝ)/2^149 := by
  simp only [restTab, forceInts_eq, spanF_eq, floorI_eq] at ok
  have b := below_sound ok ht
  have s1 := span_near q c w (ints T) ht
  have s2 := span_near q c w (restList n) ht
  have fl := ev_floor (M := 2^30) (by norm_num) (span q c w (restList n)) ht
  have ls : (span q c w (restList n)).length = 24 := by
    unfold span
    rw [floorAll_length, wide_length, Sweep.move_length, AsIfReal.Erf.line_length, (rest_sizes n (by omega)).1]
  rw [ls] at fl
  rw [Int.cast_natCast, ← hz, ev_ints, ints_length] at s1
  rw [Int.cast_natCast, ← hz, (rest_sizes n (by omega)).1] at s2
  have r := rest_near hn z0 z4
  rw [ev_sub] at b
  simp only [ev, mul_zero, add_zero] at b
  push_cast at b fl s2
  have lT : (T.length : ℝ) ≤ 2^10 := by exact_mod_cast len
  generalize ev (floorAll (2^30) (span q c w (restList n))) t = B at *
  generalize ev (span q c w (restList n)) t = B' at *
  generalize ev (span q c w (ints T)) t = A at *
  generalize ev (restList n) z = E at *
  generalize Erf.poly T z = P at *
  generalize R n z = Y at *
  have r' : |E/2^30 - Y*2^149| ≤ 2^23 := by
    rw [show E/2^30 - Y*2^149 = (E/2^179 - Y)*2^149 by ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
    calc _ ≤ 1/2^126*(2:ℝ)^149 := by gcongr
      _ = _ := by norm_num
  have s2' : |B'/2^30 - E/2^30| ≤ 24/2^30 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^30)]; gcongr
  refine of_scaled (by positivity) ?_
  have t1 := abs_sub_le (P*2^149) A (Y*2^149)
  have t2 := abs_sub_le A B (Y*2^149)
  have t3 := abs_sub_le B (B'/2^30) (Y*2^149)
  have t4 := abs_sub_le (B'/2^30) (E/2^30) (Y*2^149)
  rw [abs_sub_comm (P*2^149) A] at t1
  rw [show (1073741824:ℝ) = 2^30 by norm_num] at fl
  refine (t1.trans (add_le_add s1 (t2.trans (add_le_add b (t3.trans (add_le_add fl (t4.trans (add_le_add s2' r')))))))).trans ?_
  push_cast; linarith only [lT]

/-! ### The polynomials in `x^2` -/

theorem square_fit {x : W} (fx : finite x) (lo : 1/2^30 ≤ real x) (hi : real x ≤ 2) {Q : ℝ} (hQ : real x^2*(1+1/2^10) ≤ Q) :
    Fit Q (asif_df_2prod x x) ∧ |dv (asif_df_2prod x x) - real x^2| ≤ 1/2^150 ∧ |dv (asif_df_2prod x x)| ≤ Q := by
  have x0 : 0 ≤ real x := le_trans (by positivity) lo
  have l : 1/2^60 ≤ real x^2 := by
    calc (1:ℝ)/2^60 = (1/2^30)^2 := by norm_num
      _ ≤ _ := by gcongr
  have b : |real x*real x| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  obtain ⟨f1, f2, s, p1, p2⟩ := prod_real fx fx (b.trans (by norm_num))
  have n1 := abs_near p1
  have n2 := abs_near s
  rw [← pow_two] at *
  rw [abs_of_nonneg (by positivity : 0 ≤ real x^2)] at *
  refine ⟨⟨f1, f2, ?_, ?_⟩, s, ?_⟩ <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith

theorem evenAt_near {T : List DF} {Q A E : ℚ} (ok : reachAt Q T A E = true) (sl : (slopeAt Q T).2 ≤ 2^10) (ne : T ≠ []) {x : W} (fx : finite x)
    (lo : 1/2^30 ≤ real x) (hi : real x ≤ 2) (hQ : real x^2*(1+1/2^10) ≤ (Q:ℝ)) {y : ℝ} {ε : ℕ}
    (tab : |Erf.poly T (real x^2) - y| ≤ ((ε+2^29 : ℕ):ℝ)/2^149) :
    Fit (A:ℝ) (evenOf T x) ∧ |dv (evenOf T x) - y| ≤ ((E:ℝ) + ((ε:ℝ)+2^30)/2^101)/2^48 := by
  obtain ⟨Fq, eq, bq⟩ := square_fit fx lo hi hQ
  obtain ⟨G, e⟩ := horner_gen ok ne Fq
  have sl : ((slopeAt Q T).2:ℝ) ≤ 2^10 := by have := rat_le sl; push_cast at this; exact this
  have x2 := sq_nonneg (real x)
  have m := (slopeAt_near (T := T) bq (y := real x^2) (by rw [abs_of_nonneg x2]; linarith)).2
  refine ⟨G, ?_⟩
  change |dv (evalJ T (asif_df_2prod x x)) - _| ≤ _
  have m' : |Erf.poly T (dv (asif_df_2prod x x)) - Erf.poly T (real x^2)| ≤ 1/2^140 := by
    refine m.trans ?_
    calc _ ≤ (2:ℝ)^10*(1/2^150) := by gcongr
      _ = _ := by norm_num
  have t1 := abs_sub_le (dv (evalJ T (asif_df_2prod x x))) (Erf.poly T (dv (asif_df_2prod x x))) y
  have t2 := abs_sub_le (Erf.poly T (dv (asif_df_2prod x x))) (Erf.poly T (real x^2)) y
  have : ((E:ℝ) + ((ε:ℝ)+2^30)/2^101)/2^48 = (E:ℝ)/2^48 + ((ε+2^29 : ℕ):ℝ)/2^149 + 1/2^120 := by push_cast; ring
  rw [this]
  norm_num [-abs_nonneg] at *; linarith

theorem Low.facts {n : ℕ} {z : Low} {T R : List DF} (ok : z.ok n T R = true) : reachAt z.Q T z.A z.E = true ∧ reachAt z.Q R z.B z.F = true ∧
    (slopeAt z.Q T).2 ≤ 2^10 ∧ (slopeAt z.Q R).2 ≤ 2^10 ∧ (1:ℝ)/2^10 ≤ z.A ∧ (z.A:ℝ) ≤ 2^10 ∧ (1:ℝ)/2^10 ≤ z.B ∧ (z.B:ℝ) ≤ 2^10 ∧ (0:ℝ) ≤ z.E ∧ (0:ℝ) ≤ z.F ∧
    203/100*(z.A:ℝ) + ((z.E:ℝ) + ((z.δ:ℝ)+2^30)/2^101) ≤ 2^20 := by
  simp only [Low.ok, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, a⟩, -⟩, -⟩ := ok
  obtain ⟨a1, a2, b1, b2, e, f, -, -, l, -⟩ := of_decide_eq_true a
  unfold Low.e at l
  refine ⟨h1, h2, of_decide_eq_true h3, of_decide_eq_true h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := rat_le a1; push_cast at this; exact this
  · have := rat_le a2; push_cast at this; exact this
  · have := rat_le b1; push_cast at this; exact this
  · have := rat_le b2; push_cast at this; exact this
  · have := rat_le e; push_cast at this; exact this
  · have := rat_le f; push_cast at this; exact this
  · have := rat_le l; push_cast at this; rw [show (2:ℝ)^30 = 1073741824 by norm_num]; exact this

/-- Both tables for `y = x^2`. -/
theorem Low.tables {n : ℕ} {z : Low} {T R' : List DF} (ok : z.ok n T R' = true) (hn : n ≤ 1) (lT : T.length ≤ 2^10) (lR : R'.length ≤ 2^10)
    {y : ℝ} (y0 : 0 ≤ y) (hy : y ≤ (z.top : ℝ)) : y*(1+1/2^10) ≤ (z.Q:ℝ) ∧
      |Erf.poly T y - BesselI.F n (-(y/4))/2^n| ≤ ((z.δ+2^29 : ℕ):ℝ)/2^149 ∧ |Erf.poly R' y - R n y| ≤ ((z.ε+2^29 : ℕ):ℝ)/2^149 := by
  simp only [Low.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨-, -, -, -, -, -, -, q, t4, -, c1⟩, even⟩, rest⟩ := ok
  have q := rat_le q
  have t4 := rat_le t4
  push_cast at q t4
  have y4 : y ≤ 4 := hy.trans t4
  have C : (0:ℝ) < z.c := by exact_mod_cast c1
  have P : (0:ℝ) < 2^z.q := by positivity
  have top : (z.top:ℝ) = 2*z.c/2^z.q := by unfold Low.top; push_cast; rfl
  have k0 : 0 ≤ y*2^z.q/z.c := by positivity
  have k2 : y*2^z.q/z.c ≤ 2 := by
    rw [top, le_div_iff₀ P] at hy
    rw [div_le_iff₀ C]; exact hy
  refine ⟨le_trans (by gcongr) q, evenPoly_near even hn lT y0 y4, ?_⟩
  refine restTab_near rest hn lR (t := y*2^z.q/z.c - 1) (abs_le.mpr ⟨by linarith, by linarith⟩) ?_ y0 y4
  field_simp; ring

/-! ### The ranges with the logarithm -/

theorem logM_near {s : ℕ} (s2 : 2 ≤ s) {x : ℝ} (lo : 4/2^s ≤ x) (hi : x ≤ 8/2^s) (x1 : x ≤ 3/2) (s150 : s ≤ 151) :
    |log x| ≤ (logM s : ℝ) ∧ (77:ℝ)/100 ≤ (logM s : ℝ) ∧ (logM s : ℝ) ≤ 104 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) lo
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  unfold logM
  by_cases c : s ≤ 3
  · rw [show Nat.ble s 3 = true from Nat.ble_eq.mpr c, Bool.cond_true]
    push_cast
    have a : 1/2 ≤ x := by
      refine le_trans ?_ lo
      interval_cases s <;> norm_num
    have h1 := log_le_sub_one_of_pos x0
    have h2 := log_le_log (by norm_num) a
    rw [one_div, log_inv] at h2
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num at * <;> linarith
  · rw [show Nat.ble s 3 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact c, Bool.cond_false]
    push_cast
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ s by omega)
    rw [show 4+k-2 = k+2 by omega]
    have e : (4:ℝ)/2^(4+k) = (2^(k+2))⁻¹ := by rw [pow_add, pow_add]; field_simp; norm_num
    have x2 : x ≤ 1 := hi.trans (by
      rw [div_le_one (by positivity), pow_add]
      have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      linarith)
    have h1 := log_nonpos x0.le x2
    have h2 := log_le_log (by positivity) lo
    rw [e, log_inv, log_pow] at h2
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have k1 : (k:ℝ) ≤ 147 := by exact_mod_cast (by omega : k ≤ 147)
    push_cast at h2 ⊢
    have h3 : ((k:ℝ)+2)*log 2 ≤ ((k:ℝ)+2)*(6932/10000) := by gcongr; norm_num [-abs_nonneg] at *; linarith
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **`y0f` from `2^-26` to 3/4.** -/
theorem y0Low_near {T R' : List DF} {z : Low} (ok : z.ok 0 T R' = true) (neT : T ≠ []) (neR : R' ≠ []) {x : W} (fx : finite x)
    (lo : 1/2^30 ≤ real x) (hi : real x ≤ 5/4) (x1 : x.toNat ≤ 0x3fa00000) (x0 : 0 < x.toNat) (hQ : real x^2*(1+1/2^10) ≤ (z.Q:ℝ))
    (tJ : |Erf.poly T (real x^2) - besselJ 0 (real x)| ≤ ((z.δ+2^29 : ℕ):ℝ)/2^149)
    (tR : |Erf.poly R' (real x^2) - R 0 (real x^2)| ≤ ((z.ε+2^29 : ℕ):ℝ)/2^149) {M : ℚ}
    (hM : |log (real x)| ≤ (M:ℝ)) (M1 : (77:ℝ)/100 ≤ (M:ℝ)) (M2 : (M:ℝ) ≤ 104) :
    finite (y0Low T R' x).hi ∧ finite (y0Low T R' x).lo ∧ |dv (y0Low T R' x) - besselY 0 (real x)| ≤ (z.err0 M : ℝ)/2^48 := by
  obtain ⟨r1, r2, s1, s2, A0, A1, B0, B1, E0, F0, l⟩ := Low.facts ok
  have x' : 0 < real x := lt_of_lt_of_le (by positivity) lo
  obtain ⟨FL, eL⟩ := lnOf_near x0 (by omega) hM M1 (by linarith)
  obtain ⟨FJ, eJ⟩ := evenAt_near r1 s1 neT fx lo (by linarith) hQ tJ
  obtain ⟨FR, eR⟩ := evenAt_near r2 s2 neR fx lo (by linarith) hQ tR
  obtain ⟨f1, f2, e⟩ := logSum_near FL eL FJ eJ FR eR (by linarith) (by linarith) A0 A1 B1 (by linarith)
  refine ⟨f1, f2, ?_⟩
  rw [Y_split (by omega : 0 ≤ 1) x', show Nat.beq 0 0 = true from rfl, Bool.cond_true, _root_.sub_zero, pow_zero, one_mul]
  refine e.trans (le_of_eq ?_)
  unfold Low.err0 Low.e Low.f
  push_cast; ring

theorem one2_ok : Fit 1 one2 ∧ dv one2 = 1 := by
  obtain ⟨f1, one⟩ := Hypot1.real_one
  obtain ⟨o, d⟩ := ok_word f1
  refine ⟨fit_mono (fit_ok o) ?_, d.trans one⟩
  change |real 0x3f800000#32| ≤ 1
  rw [one, abs_one]

/-- The first coefficient against `R_0`. -/
theorem R0_zero {r : DF} (h : |((val r.hi : ℚ) + val r.lo)/2^149 - (ratioN:ℚ)/2^140*(((eulerN:ℚ) - ln2N)/2^140)| ≤ 1/2^50) {z : ℝ} (z0 : 0 ≤ z)
    (z1 : z ≤ 1/2^52) : |dv r - R 0 z| ≤ 1/2/2^48 := by
  have g := shift_size
  have g' := euler_near
  have g2 := ln2_fine
  have g3 := ratio_fine
  obtain ⟨r0, r1⟩ := ratio_size
  have h := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h
  have dr : dv r = ((val r.hi : ℝ) + val r.lo)/2^149 := by unfold dv real; ring
  rw [← dr] at h
  have w1 : |(-(z/4))| ≤ 1/2^54 := by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  obtain ⟨-, tl⟩ := T_tail (n := 0) (I := 1) (l := eulerMascheroniConstant - log 2) (A := 1) (by norm_num) (by simpa using g) w1 (by norm_num)
  rw [Finset.sum_range_one] at tl
  have wz : wt 0 0 = 0 := by unfold wt; rw [H_zero]; norm_num
  rw [wz] at tl
  unfold R
  generalize T 0 (eulerMascheroniConstant - log 2) (-(z/4)) = t at *
  simp only [_root_.sub_zero, pow_zero, mul_one, Nat.factorial, Nat.cast_one, div_one, pow_one] at tl
  norm_num at tl
  rw [pow_zero, div_one]
  generalize eulerMascheroniConstant = γ at *
  generalize log 2 = L at *
  generalize 2/π = c at *
  generalize (ratioN:ℝ)/2^140 = c' at *
  have q : ((eulerN:ℝ) - ln2N)/2^140 = (eulerN:ℝ)/2^140 - (ln2N:ℝ)/2^140 := sub_div _ _ _
  rw [q] at h
  generalize (eulerN:ℝ)/2^140 = γ' at *
  generalize (ln2N:ℝ)/2^140 = L' at *
  have l1 : |γ - L - (γ' - L')| ≤ 1/2^135 := by
    have := abs_sub (γ - γ') (L - L')
    rw [show γ - γ' - (L - L') = γ - L - (γ' - L') by ring] at this
    refine this.trans ((add_le_add g' g2).trans (by norm_num))
  have p1 := mul_le_abs (show |c| ≤ 1 by rw [abs_of_pos r0]; linarith) tl
  have p2 := mul_le_abs g3 g
  have p3 : |c'*(γ - L - (γ' - L'))| ≤ 2*(1/2^135) := by
    refine mul_le_abs ?_ l1
    have := abs_near (x := c') (y := c) ((abs_sub_comm _ _).trans_le g3)
    rw [abs_of_pos r0] at this
    norm_num [-abs_nonneg] at *; linarith
  have t1 := abs_sub (dv r - c'*(γ' - L') - c*(t - (γ - L)) - (c-c')*(γ-L)) (c'*(γ - L - (γ' - L')))
  have t2 := abs_sub (dv r - c'*(γ' - L') - c*(t - (γ - L))) ((c-c')*(γ-L))
  have t3 := abs_sub (dv r - c'*(γ' - L')) (c*(t - (γ - L)))
  rw [show dv r - c'*(γ' - L') - c*(t - (γ - L)) - (c-c')*(γ-L) - c'*(γ - L - (γ' - L')) = dv r - c*t by ring] at t1
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-- **`y0f` below `2^-26`.** -/
theorem y0Tiny_near {r : DF} (h : |((val r.hi : ℚ) + val r.lo)/2^149 - (ratioN:ℚ)/2^140*(((eulerN:ℚ) - ln2N)/2^140)| ≤ 1/2^50) (Fr : Fit (1/8) r)
    {x : W} (x0 : 0 < x.toNat) (hx : 0 < real x) (hi : real x ≤ 1/2^26) (x1 : x.toNat ≤ 0x3fa00000) {M : ℚ}
    (hM : |log (real x)| ≤ (M:ℝ)) (M1 : (77:ℝ)/100 ≤ (M:ℝ)) (M2 : (M:ℝ) ≤ 104) :
    finite (y0Tiny r x).hi ∧ finite (y0Tiny r x).lo ∧ |dv (y0Tiny r x) - besselY 0 (real x)| ≤ (tinyErr M : ℝ)/2^48 := by
  have sq : real x^2 ≤ 1/2^52 := by
    calc real x^2 ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  have sq0 := sq_nonneg (real x)
  obtain ⟨FL, eL⟩ := lnOf_near x0 (by omega) hM M1 (by linarith)
  obtain ⟨F1, d1⟩ := one2_ok
  have eJ : |dv one2 - besselJ 0 (real x)| ≤ 1/2^5/2^48 := by
    have g := BesselI.F_near 0 1 (z := -(real x^2/4)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; norm_num [-abs_nonneg] at *; linarith)
    simp only [Finset.sum_range_one, pow_zero, pow_one, Nat.factorial] at g
    rw [abs_neg, abs_of_nonneg (show 0 ≤ real x^2/4 by positivity)] at g
    norm_num at g
    rw [d1, besselJ_eq, pow_zero, one_mul, abs_sub_comm]
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨f1, f2, e⟩ := logSum_near FL eL F1 eJ Fr (R0_zero h sq0 sq) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f1, f2, ?_⟩
  rw [Y_split (by omega : 0 ≤ 1) hx, show Nat.beq 0 0 = true from rfl, Bool.cond_true, _root_.sub_zero, pow_zero, one_mul]
  refine e.trans (le_of_eq ?_)
  unfold tinyErr
  push_cast; ring

/-- **`y1f` from `2^-26` to 3/2**, with the error multiplied by `x`. -/
theorem y1Low_err {T R' : List DF} {z : Low} (ok : z.ok 1 T R' = true) (neT : T ≠ []) (neR : R' ≠ []) {x : W} (fx : finite x)
    (lo : 1/2^30 ≤ real x) (hi : real x ≤ 2) (x1 : x.toNat ≤ 0x3fc00000) (x0 : 0 < x.toNat) (hQ : real x^2*(1+1/2^10) ≤ (z.Q:ℝ))
    (tJ : |Erf.poly T (real x^2) - BesselI.F 1 (-(real x^2/4))/2^1| ≤ ((z.δ+2^29 : ℕ):ℝ)/2^149)
    (tR : |Erf.poly R' (real x^2) - R 1 (real x^2)| ≤ ((z.ε+2^29 : ℕ):ℝ)/2^149) {M : ℚ}
    (hM : |log (real x)| ≤ (M:ℝ)) (M1 : (77:ℝ)/100 ≤ (M:ℝ)) (M2 : (M:ℝ) ≤ 104) :
    finite (y1Low T R' x).hi ∧ finite (y1Low T R' x).lo ∧ real x * |dv (y1Low T R' x) - besselY 1 (real x)| ≤ (z.err1 M : ℝ)/2^48 := by
  obtain ⟨r1, r2, s1, s2, A0, A1, B0, B1, E0, F0, l⟩ := Low.facts ok
  have Q0 : (0:ℝ) ≤ z.Q := le_trans (by positivity) hQ
  have x' : 0 < real x := lt_of_lt_of_le (by positivity) lo
  obtain ⟨FL, eL⟩ := lnOf_near x0 x1 hM M1 (by linarith)
  obtain ⟨FJ, eJ⟩ := evenAt_near r1 s1 neT fx lo hi hQ tJ
  obtain ⟨FR, eR⟩ := evenAt_near r2 s2 neR fx lo hi hQ tR
  -- The product with `x`.
  have times {S : List DF} {A E y : ℝ} (F : Fit A (evenOf S x)) (e : |dv (evenOf S x) - y| ≤ E/2^48) (a0 : 1/2^10 ≤ A) (a1 : A ≤ 2^10) :
      Fit (A*real x*(1+1/2^19)) (oddOf S x) ∧ |dv (oddOf S x) - real x*y| ≤ (203/100*A + E)*real x/2^48 := by
    obtain ⟨G, g⟩ := mulf_fit F fx (Q := real x) (by rw [abs_of_pos x']) (by
      calc (1:ℝ)/2^60 ≤ 1/2^10*(1/2^30) := by norm_num
        _ ≤ _ := by gcongr) (by
      calc A*real x ≤ 2^10*2 := by gcongr
        _ ≤ _ := by norm_num)
    change Fit _ (oddOf S x) at G
    change |dv (oddOf S x) - _| ≤ _ at g
    refine ⟨G, ?_⟩
    have t := abs_add_le (dv (oddOf S x) - dv (evenOf S x)*real x) (real x*(dv (evenOf S x) - y))
    rw [show dv (oddOf S x) - dv (evenOf S x)*real x + real x*(dv (evenOf S x) - y) = dv (oddOf S x) - real x*y by ring, abs_mul, abs_of_pos x'] at t
    have k := mul_le_mul_of_nonneg_left e x'.le
    have ax : 0 ≤ A*real x := by positivity
    rw [show (203/100*A + E)*real x/2^48 = 203/100*(A*real x)/2^48 + real x*(E/2^48) by ring]
    have : (2+1/2^6)/2^48*(A*real x) ≤ 203/100*(A*real x)/2^48 := by norm_num; linarith
    linarith
  obtain ⟨GJ, gJ⟩ := times FJ eJ A0 A1
  obtain ⟨GR, gR⟩ := times FR eR B0 B1
  have J : real x*(BesselI.F 1 (-(real x^2/4))/2^1) = besselJ 1 (real x) := by rw [besselJ_eq]; ring
  rw [J] at gJ
  obtain ⟨f1, f2, e⟩ := y1Low_near fx lo hi FL eL GJ gJ GR gR (by linarith) (by linarith) A0 A1 l (by linarith) B1
  refine ⟨f1, f2, ?_⟩
  rw [Y_split le_rfl x', show Nat.beq 1 0 = false from rfl, Bool.cond_false, pow_one]
  refine e.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have X : real x^2 ≤ z.Q := by have := sq_nonneg (real x); linarith
  have d0 : (0:ℝ) ≤ ((z.δ:ℝ)+2^30)/2^101 := by positivity
  have d1 : (0:ℝ) ≤ ((z.ε:ℝ)+2^30)/2^101 := by positivity
  have M0 : (0:ℝ) ≤ M := by linarith
  have A2 : (0:ℝ) ≤ z.A := le_trans (by positivity) A0
  have B2 : (0:ℝ) ≤ z.B := le_trans (by positivity) B0
  unfold Low.err1 Low.e Low.f
  push_cast
  rw [show ((z.δ:ℝ)+1073741824)/2^101 = ((z.δ:ℝ)+2^30)/2^101 by norm_num, show ((z.ε:ℝ)+1073741824)/2^101 = ((z.ε:ℝ)+2^30)/2^101 by norm_num]
  generalize ((z.δ:ℝ)+2^30)/2^101 = u at *
  generalize ((z.ε:ℝ)+2^30)/2^101 = v at *
  gcongr

/-! ### The behaviour at 0

`Y_0 x - 2/π*(log (x/2) + γ)` goes to 0 with `x`. Together with Bessel's equation (`besselY_equation`) this determines `Y_0`, because the other
solutions differ by multiples of `J_0`, which is 1 at 0, and of `Y_0`. `Y_1` is `-Y_0'` (`hasDerivAt_Y0`). -/

theorem Y0_near_zero {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) : |besselY 0 x - 2/π*(log (x/2) + eulerMascheroniConstant)| ≤ 4*x := by
  have sq : x^2 ≤ 1 := by nlinarith
  have w1 : |(-(x^2/4))| ≤ x^2/4 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have f := BesselI.F_near 0 1 (z := -(x^2/4)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; norm_num; linarith)
  have g := shift_size
  obtain ⟨-, t⟩ := T_tail (n := 0) (I := 1) (l := eulerMascheroniConstant - log 2) (A := 1) (by norm_num) (by push_cast; linarith) w1
    (by push_cast; linarith)
  have wz : wt 0 0 = 0 := by unfold wt; rw [H_zero]; norm_num
  rw [Finset.sum_range_one, wz] at t
  rw [Finset.sum_range_one, abs_neg, abs_of_nonneg (show 0 ≤ x^2/4 by positivity)] at f
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, _root_.sub_zero, mul_one, div_one] at t f
  have lx := (Real.abs_log_mul_self_lt x x0 x1).le
  rw [Y_split (by omega : 0 ≤ 1) x0, show Nat.beq 0 0 = true from rfl, Bool.cond_true, besselJ_eq, R, log_div x0.ne' two_ne_zero]
  simp only [pow_zero, div_one, one_mul, _root_.sub_zero]
  obtain ⟨r0, r1⟩ := ratio_size
  generalize BesselI.F 0 (-(x^2/4)) = F at *
  generalize T 0 (eulerMascheroniConstant - log 2) (-(x^2/4)) = t0 at *
  generalize eulerMascheroniConstant = γ at *
  generalize log 2 = l2 at *
  generalize log x = L at *
  generalize 2/π = c at *
  have a1 : |L*(F-1)| ≤ x/2 := by
    rw [abs_mul]
    calc |L| * |F-1| ≤ |L| * (2*(x^2/4)) := by gcongr
      _ = |L*x| * (x/2) := by rw [abs_mul, abs_of_pos x0]; ring
      _ ≤ 1*(x/2) := by gcongr
      _ = _ := one_mul _
  have a2 : |t0 - (γ - l2)| ≤ x := t.trans (by nlinarith)
  rw [show c*(L*F) + c*t0 - c*(L - l2 + γ) = c*(L*(F-1) + (t0 - (γ-l2))) by ring, abs_mul, abs_of_pos r0]
  have := abs_add_le (L*(F-1)) (t0 - (γ-l2))
  calc _ ≤ 1*(x/2 + x) := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

theorem besselY_at_zero : Filter.Tendsto (fun x => besselY 0 x - 2/π*(log (x/2) + eulerMascheroniConstant)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ => 4*x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun x : ℝ => 4*x) (nhds 0) (nhds (4*0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
  rw [Real.norm_eq_abs]
  exact Y0_near_zero hx.1 hx.2.le

/-! ### The other ranges -/

/-- **The table of a range** against the exact function for `x = (p+w*t)/2^e` with `|t| ≤ 1`: `T(x-c)`, or `(x-c)*T(x-c)` for `dist`. -/
theorem plainTab_near {T : List DF} {dist : Bool} {Z : ℕ} {D : Local} {e p w δ : ℕ} (ok : plainTab T dist Z D e p w δ = true) {f : ℝ → ℝ}
    (N : Near D f) (len : T.length ≤ 2^9) {t x : ℝ} (ht : |t| ≤ 1) (hx : x = (p + w*t)/2^e) (range : |2^D.s*x - D.c| ≤ 1) :
    |cond dist ((x - (Z:ℝ)/2^149)*Erf.poly T (x - (Z:ℝ)/2^149)) (Erf.poly T (x - (Z:ℝ)/2^149)) - f x| ≤ ((δ+2^12 : ℕ):ℝ)/2^130 := by
  simp only [plainTab, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, forceInts_eq, spanF_eq, floorI_eq] at ok
  obtain ⟨⟨⟨⟨⟨E0, b0⟩, se⟩, e149⟩, U⟩, ok⟩ := ok
  obtain ⟨d, hd⟩ : ∃ d, d = x - (Z:ℝ)/2^149 := ⟨_, rfl⟩
  rw [← hd]
  have n := N.near x (by rw [b0, pow_zero]; exact range)
  rw [b0, pow_zero, div_one, E0, pow_zero, div_one, U] at n
  have b := below_sound ok ht
  have s1 := span_near (e-D.s) ((p:ℤ) - ((D.c*2^(e-D.s) : ℕ) : ℤ)) w D.L ht
  have s2 := span_near 149 (((p*2^(149-e) : ℕ) : ℤ) - (Z:ℤ)) (w*2^(149-e)) (cond dist (0 :: ints T) (ints T)) ht
  have P1 : (2:ℝ)^e = 2^(e-D.s)*2^D.s := by rw [← pow_add]; congr 1; omega
  have P2 : (2:ℝ)^149 = 2^(149-e)*2^e := by rw [← pow_add]; congr 1; omega
  have e1 : (((p:ℤ) - ((D.c*2^(e-D.s) : ℕ) : ℤ) : ℤ) + (w:ℝ)*t)/2^(e-D.s) = 2^D.s*x - D.c := by
    rw [hx, P1]; push_cast
    have a1 : (0:ℝ) < 2^(e-D.s) := by positivity
    have a2 : (0:ℝ) < 2^D.s := by positivity
    generalize (2:ℝ)^(e-D.s) = u at *
    generalize (2:ℝ)^D.s = v at *
    field_simp; ring
  have e2 : ((((p*2^(149-e) : ℕ) : ℤ) - (Z:ℤ) : ℤ) + ((w*2^(149-e) : ℕ) : ℝ)*t)/2^149 = d := by
    rw [hd, hx, P2]; push_cast
    have a1 : (0:ℝ) < 2^(149-e) := by positivity
    have a2 : (0:ℝ) < 2^e := by positivity
    generalize (2:ℝ)^(149-e) = u at *
    generalize (2:ℝ)^e = v at *
    field_simp; ring
  rw [e1] at s1
  rw [e2] at s2
  have val : ev (cond dist (0 :: ints T) (ints T)) d = cond dist (d*Erf.poly T d) (Erf.poly T d)*2^149 := by
    cases dist
    · rw [Bool.cond_false, Bool.cond_false, ev_ints]
    · rw [Bool.cond_true, Bool.cond_true, ev, ev_ints]; push_cast; ring
  have ln : (cond dist (0 :: ints T) (ints T)).length ≤ 2^9+1 := by
    cases dist
    · rw [Bool.cond_false, ints_length]; omega
    · rw [Bool.cond_true, List.length_cons, ints_length]; omega
  rw [val] at s2
  have fl := ev_floor (M := 2^19) (by norm_num) (span 149 (((p*2^(149-e) : ℕ) : ℤ) - (Z:ℤ)) (w*2^(149-e)) (cond dist (0 :: ints T) (ints T))) ht
  have ls : (span 149 (((p*2^(149-e) : ℕ) : ℤ) - (Z:ℤ)) (w*2^(149-e)) (cond dist (0 :: ints T) (ints T))).length = (cond dist (0 :: ints T) (ints T)).length := by
    unfold span
    rw [floorAll_length, wide_length, Sweep.move_length, AsIfReal.Erf.line_length]
  rw [ls] at fl
  have ln : ((cond dist (0 :: ints T) (ints T)).length : ℝ) ≤ 2^9+1 := by exact_mod_cast ln
  have lL : (D.L.length : ℝ) ≤ 2^10 := by exact_mod_cast N.len
  rw [ev_sub] at b
  simp only [ev, mul_zero, add_zero] at b
  rw [Int.cast_natCast] at b
  rw [Nat.cast_pow, Nat.cast_ofNat] at fl
  generalize cond dist (d*Erf.poly T d) (Erf.poly T d) = Y at *
  generalize ((cond dist (0 :: ints T) (ints T)).length : ℝ) = k at *
  generalize ev (floorAll (2^19) (span 149 (((p*2^(149-e) : ℕ) : ℤ) - (Z:ℤ)) (w*2^(149-e)) (cond dist (0 :: ints T) (ints T)))) t = B at *
  generalize ev (span 149 (((p*2^(149-e) : ℕ) : ℤ) - (Z:ℤ)) (w*2^(149-e)) (cond dist (0 :: ints T) (ints T))) t = B' at *
  generalize ev (span (e-D.s) ((p:ℤ) - ((D.c*2^(e-D.s) : ℕ) : ℤ)) w D.L) t = A at *
  generalize ev D.L (2^D.s*x - D.c) = A' at *
  generalize f x = F at *
  have s2' : |B'/2^19 - Y*2^130| ≤ k/2^19 := by
    rw [show B'/2^19 - Y*2^130 = (B' - Y*2^149)/2^19 by ring, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^19)]; gcongr
  have n' : |A' - F*2^130| ≤ 2^9 := by
    rw [show A' - F*2^130 = (A'/2^130 - F)*2^130 by field_simp, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^130)]
    calc _ ≤ 1/2^121*(2:ℝ)^130 := by gcongr
      _ = _ := by norm_num
  refine of_scaled (by positivity) ?_
  have t1 := abs_sub_le (Y*2^130) (B'/2^19) (F*2^130)
  have t2 := abs_sub_le (B'/2^19) B (F*2^130)
  have t3 := abs_sub_le B A (F*2^130)
  have t4 := abs_sub_le A A' (F*2^130)
  rw [abs_sub_comm (Y*2^130) (B'/2^19)] at t1
  rw [abs_sub_comm (B'/2^19) B] at t2
  rw [abs_sub_comm B A] at t3
  refine (t1.trans (add_le_add s2' (t2.trans (add_le_add fl (t3.trans (add_le_add b (t4.trans (add_le_add s1 n')))))))).trans ?_
  push_cast; linarith only [ln, lL]

/-- `T(x-c)`. -/
theorem shiftOf_near {T : List DF} {Q A E : ℚ} (ok : reachAt Q T A E = true) (ne : T ≠ []) {c x : W} (fc : finite c) (fx : finite x)
    (bc : |real c| ≤ 8) (bx : |real x| ≤ 8) (hQ : |real x - real c| *(1+1/2^22) ≤ (Q:ℝ)) :
    finite (shiftOf T c x).hi ∧ finite (shiftOf T c x).lo ∧ |dv (shiftOf T c x) - Erf.poly T (real x - real c)| ≤ (E:ℝ)/2^48 := by
  obtain ⟨o, e⟩ := two_real (b := fneg c) fx (finite_neg fc) (by rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith)
  rw [real_neg, ← sub_eq_add_neg] at e
  change Ok (asif_df_2sum x (fneg c)) at o
  change dv (asif_df_2sum x (fneg c)) = _ at e
  have F : Fit (Q:ℝ) (asif_df_2sum x (fneg c)) := Fit.of_ok (B := |real x - real c|) o (by rw [e]) hQ (abs_nonneg _)
  obtain ⟨G, g⟩ := horner_gen ok ne F
  rw [e] at g
  exact ⟨G.hi, G.lo, g⟩

end AsIfReal.BesselY
