import AsIfReal.Cauchy
import AsIfReal.ExpCore
import AsIf.MathCore.AtanCore
import AsIf.MathCore.AtanAll
import AsIf.MathCore.RsqrtTools
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
**The C function `as_if_atanf_cr` rounds `arctan x` correctly for every binary32 input.** The error
of the double-word arctangent `asif_atan_pos_df` is a separate theorem, `atan_pos_near`.
-/

namespace AsIfReal.Atan
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Atan Real
open AsIf.Cauchy (Far far_normal right_of_far)

set_option maxRecDepth 10000
set_option exponentiation.threshold 400

/-! ### The arctangent and its series -/

theorem arctan_lipschitz (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (s := Set.univ)
    (x := b) (y := a) (fun x _ => differentiableAt_arctan x) (fun x _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      linarith [sq_nonneg x]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using h

theorem arctan_sub_eq {a b : ℝ} (h : -1 < a*b) :
    arctan a - arctan b = arctan ((a - b)/(1 + a*b)) := by
  have := arctan_add (x := a) (y := -b) (by linarith)
  rw [arctan_neg] at this
  rw [sub_eq_add_neg, this]
  congr 1
  ring

/-- The first `n` terms, for `z = r^2`. -/
noncomputable def ser (n : ℕ) (z : ℝ) : ℝ := ∑ j ∈ Finset.range n, (-1)^j*(z^j/(2*j+1))

theorem arctan_series_pos {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (n : ℕ) :
    |arctan r - r*ser n (r^2)| ≤ r^(2*n+1)/(2*n+1) := by
  have s := Real.hasSum_arctan (x := r) (by rw [Real.norm_of_nonneg r0]; exact r1)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun j : ℕ => r^(2*j+1)/(2*(j:ℝ)+1) := ⟨_, rfl⟩
  have e : (fun j : ℕ => (-1:ℝ)^j*r^(2*j+1)/((2*j+1 : ℕ) : ℝ)) = fun j => (-1)^j*f j := by
    funext j; rw [hf]; push_cast; ring
  rw [e] at s
  have anti : Antitone f := by
    refine antitone_nat_of_succ_le fun j => ?_
    rw [hf]
    dsimp only
    have p : r^(2*(j+1)+1) ≤ r^(2*j+1) := pow_le_pow_of_le_one r0 r1.le (by omega)
    have p0 : 0 ≤ r^(2*(j+1)+1) := pow_nonneg r0 _
    push_cast
    gcongr
    linarith
  have sum : Summable f := by
    have := s.summable.abs
    refine this.congr fun j => ?_
    have : 0 ≤ f j := by rw [hf]; positivity
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg this]
  have b := alternating_series_error_bound f anti sum n
  rw [s.tsum_eq] at b
  have fin : ∑ i ∈ Finset.range n, (-1)^i*f i = r*ser n (r^2) := by
    unfold ser
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
    dsimp only
    rw [pow_succ, pow_mul]
    ring
  rw [fin, hf] at b
  exact b

theorem arctan_series {r : ℝ} (r1 : |r| < 1) (n : ℕ) :
    |arctan r - r*ser n (r^2)| ≤ |r|^(2*n+1)/(2*n+1) := by
  have h := arctan_series_pos (abs_nonneg r) r1 n
  rcases le_or_gt 0 r with p | p
  · rw [abs_of_nonneg p] at h ⊢; exact h
  · rw [abs_of_neg p] at h ⊢
    rw [arctan_neg, neg_sq] at h
    rwa [show -arctan r - -r*ser n (r^2) = -(arctan r - r*ser n (r^2)) by ring, abs_neg] at h

/-- The same sum from the inside out. -/
noncomputable def nest : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c::l, z => c - z*nest l z

theorem nest_sum (c : ℕ → ℝ) (n a : ℕ) (z : ℝ) :
    nest ((List.range' a n).map c) z = ∑ j ∈ Finset.range n, (-1)^j*(z^j*c (a+j)) := by
  induction n generalizing a with
  | zero => simp [nest]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, nest, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.add_zero, sub_eq_add_neg]
    rw [add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show a+1+j = a+(j+1) by ring, pow_succ, pow_succ]
    ring

theorem ser_nest (n : ℕ) (z : ℝ) :
    ser n z = nest ((List.range n).map fun j : ℕ => 1/(2*(j:ℝ)+1)) z := by
  rw [List.range_eq_range', nest_sum (fun j : ℕ => 1/(2*(j:ℝ)+1))]
  unfold ser
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.zero_add]
  ring

/-! ### The integer arctangent of the sweeps -/

theorem U_real : (U : ℝ) = 2^128 := by
  have : U = 2^128 := by decide +kernel
  rw [this]; norm_num

/-- The alternating sum with integers. -/
theorem alt_near {v : ℕ} {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/256) (hv : |(v:ℝ)/U - z| ≤ 3/2/U)
    (v1 : 256*v ≤ U) (n a : ℕ) (h : a + n ≤ 13) :
    alt ((List.range' a n).map fun j => U/(2*j+1)) v ≤ U ∧
    0 ≤ nest ((List.range' a n).map fun j : ℕ => 1/(2*(j:ℝ)+1)) z ∧
    nest ((List.range' a n).map fun j : ℕ => 1/(2*(j:ℝ)+1)) z ≤ 1 ∧
    |(alt ((List.range' a n).map fun j => U/(2*j+1)) v : ℝ)/U -
      nest ((List.range' a n).map fun j : ℕ => 1/(2*(j:ℝ)+1)) z| ≤ 4/U := by
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  induction n generalizing a with
  | zero =>
    simp only [List.range'_zero, List.map_nil, alt, nest]
    refine ⟨Nat.zero_le _, le_rfl, zero_le_one, ?_⟩
    rw [Nat.cast_zero, zero_div, _root_.sub_zero, abs_zero]
    positivity
  | succ n ih =>
    obtain ⟨A1, N0, N1, d⟩ := ih (a+1) (by omega)
    simp only [List.range'_succ, List.map_cons, alt, nest]
    generalize alt ((List.range' (a+1) n).map fun j => U/(2*j+1)) v = A at *
    generalize nest ((List.range' (a+1) n).map fun j : ℕ => 1/(2*(j:ℝ)+1)) z = N at *
    have c1 : (((U/(2*a+1) : ℕ) : ℝ)) ≤ U*(1/(2*a+1)) := by
      refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
    have c2 : (U:ℝ)*(1/(2*a+1)) < ((U/(2*a+1) : ℕ) : ℝ) + 1 := by
      refine lt_of_eq_of_lt ?_ (div_lt_next U (show 0 < 2*a+1 by omega)); push_cast; ring
    have t1 : ((v*A/U : ℕ) : ℝ) ≤ v*A/U := by
      refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
    have t2 : (v:ℝ)*A/U < ((v*A/U : ℕ) : ℝ) + 1 := by
      refine lt_of_eq_of_lt ?_ (div_lt_next (v*A) (show 0 < U by exact_mod_cast up)); push_cast; ring
    have tv : v*A/U ≤ v := by
      have := Nat.div_le_div_right (c := U) (Nat.mul_le_mul_left v A1)
      rwa [Nat.mul_div_cancel _ (show 0 < U by exact_mod_cast up)] at this
    have big : U/25 ≤ U/(2*a+1) := Nat.div_le_div_left (by omega) (by omega)
    have num : 256*25 ≤ U := by decide +kernel
    have le : v*A/U ≤ U/(2*a+1) := by
      refine tv.trans (le_trans ?_ big)
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
    have top : U/(2*a+1) ≤ U := Nat.div_le_self _ _
    rw [Nat.cast_sub le]
    have q1 : (1:ℝ)/(2*a+1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (0:ℝ) ≤ a from Nat.cast_nonneg a]
    have q0 : (1:ℝ)/25 ≤ 1/(2*a+1) := by
      have : (a:ℝ) ≤ 12 := by exact_mod_cast (by omega : a ≤ 12)
      gcongr
      linarith
    have zN : z*N ≤ 1/256 := by nlinarith
    have zN0 : 0 ≤ z*N := by positivity
    refine ⟨(Nat.sub_le _ _).trans top, by linarith, by linarith, ?_⟩
    -- Every error in units of `2^-128`.
    have hv := abs_le.mp hv
    have d := abs_le.mp d
    have A1 : (A:ℝ)/U ≤ 1 := by rw [div_le_one up]; exact_mod_cast A1
    have A0 : 0 ≤ (A:ℝ)/U := by positivity
    generalize hα : (A:ℝ)/U = α at *
    generalize hw : (v:ℝ)/U = w at *
    have e1 : (v:ℝ)*A/U = w*α*U := by rw [← hα, ← hw]; field_simp
    rw [e1] at t1 t2
    generalize ((U/(2*a+1) : ℕ) : ℝ) = C at *
    generalize ((v*A/U : ℕ) : ℝ) = T at *
    generalize (1:ℝ)/(2*a+1) = q at *
    have key : |w*α - z*N| ≤ (3/2 + 4/256)/U := by
      have : w*α - z*N = (w-z)*α + z*(α-N) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg A0, abs_of_nonneg z0]
      calc |w-z| * α + z*|α-N| ≤ 3/2/U*1 + 1/256*(4/U) := by
            gcongr
        _ = _ := by ring
    have key := abs_le.mp key
    have g : (C - T)/U - (q - z*N) = (C - U*q)/U - (T - w*α*U)/U + (z*N - w*α) := by
      field_simp; ring
    rw [g]
    have i : (0:ℝ) < 1/U := by positivity
    have s1 : -(1/(U:ℝ)) ≤ (C - U*q)/U ∧ (C - U*q)/U ≤ 0 := by
      constructor
      · rw [← neg_div]; gcongr; linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) up.le
    have s2 : -(1/(U:ℝ)) ≤ (T - w*α*U)/U ∧ (T - w*α*U)/U ≤ 0 := by
      constructor
      · rw [← neg_div]; gcongr; linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) up.le
    have e4 : (4:ℝ)/U = 4*(1/U) := by ring
    have e5 : ((3:ℝ)/2 + 4/256)/U = (3/2+4/256)*(1/U) := by ring
    rw [e4]
    rw [e5] at key
    rw [abs_le]
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, key.1, key.2]

/-- What the rest of the series contributes. -/
noncomputable def rest (n : ℕ) (r : ℝ) : ℝ := r/(2^(8*n)*(2*n+1))

theorem rest_bound {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1/16) (n : ℕ) :
    r^(2*n+1)/(2*n+1) ≤ rest n r := by
  unfold rest
  rw [← div_div]
  gcongr
  rw [pow_succ', pow_mul, div_eq_mul_inv]
  have : (r^2)^n ≤ ((1/16:ℝ)^2)^n := by gcongr
  calc r*(r^2)^n ≤ r*((1/16:ℝ)^2)^n := by gcongr
    _ = r*(2^(8*n))⁻¹ := by rw [pow_mul 2 8, ← inv_pow]; norm_num

/-- The arctangent of a small fraction `N/e`. -/
theorem part_near {N e : ℕ} (he : 0 < e) (small : 16*N ≤ e) {n : ℕ} (hn : n ≤ 12) :
    |(part (terms n) (N*U/e) : ℝ)/U - arctan ((N:ℝ)/e)| ≤ 3/U + rest n ((N:ℝ)/e) ∧
      part (terms n) (N*U/e) ≤ U/16 := by
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  have upN : 0 < U := by exact_mod_cast up
  have eR : (0:ℝ) < e := by exact_mod_cast he
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (N:ℝ)/e := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ 1/16 := by
    rw [hr, div_le_iff₀ eR]
    have : (16:ℝ)*N ≤ e := by exact_mod_cast small
    linarith
  rw [← hr]
  have u1 : ((N*U/e : ℕ) : ℝ) ≤ r*U := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); rw [hr]; push_cast; ring
  have u2 : r*U < ((N*U/e : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (N*U) he); rw [hr]; push_cast; ring
  have u16 : N*U/e ≤ U/16 := by
    rw [Nat.div_le_iff_le_mul_add_pred he]
    have d := Nat.div_add_mod U 16
    have : U % 16 = 0 := by decide +kernel
    have := Nat.mul_le_mul_right (U/16) small
    generalize U/16 = V at *
    calc N*U ≤ 16*N*V := by rw [← d, ‹U % 16 = 0›]; exact le_of_eq (by ring)
      _ ≤ e*V := this
      _ ≤ _ := Nat.le_add_right _ _
  unfold part
  generalize N*U/e = u at *
  have v1 : ((u*u/U : ℕ) : ℝ) ≤ (u:ℝ)*u/U := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have v2 : (u:ℝ)*u/U < ((u*u/U : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (u*u) upN); push_cast; ring
  have v3 : 256*(u*u/U) ≤ U := by
    have h1 : u*u/U ≤ U/16*(U/16)/U := Nat.div_le_div_right (Nat.mul_le_mul u16 u16)
    have h2 : 256*(U/16*(U/16)/U) ≤ U := by decide +kernel
    omega
  generalize u*u/U = v at *
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (u:ℝ)/U := ⟨_, rfl⟩
  have w1 : w ≤ r := by rw [hw, div_le_iff₀ up]; exact u1
  have w2 : r - 1/U < w := by
    rw [hw, lt_div_iff₀ up, sub_mul, one_div_mul_cancel up.ne']; linarith
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have i0 : (0:ℝ) < 1/U := by positivity
  have vw : |(v:ℝ)/U - r^2| ≤ 3/2/U := by
    have e : (u:ℝ)*u/U = w*w*U := by rw [hw]; field_simp
    rw [e] at v1 v2
    have a1 : (v:ℝ)/U ≤ w*w := by rw [div_le_iff₀ up]; exact v1
    have a2 : w*w - 1/U < (v:ℝ)/U := by
      rw [lt_div_iff₀ up, sub_mul, one_div_mul_cancel up.ne']; linarith
    have b1 : w*w ≤ r^2 := by nlinarith
    have b2 : r^2 - w*w ≤ 1/8*(1/U) := by nlinarith
    rw [show (3:ℝ)/2/U = 3/2*(1/U) by ring, abs_le]
    constructor <;> linarith
  obtain ⟨A1, N0, N1, d⟩ := alt_near (sq_nonneg r) (by nlinarith) vw v3 n 0 (by omega)
  have t : (List.range' 0 n).map (fun j => U/(2*j+1)) = terms n := by
    unfold terms; rw [List.range_eq_range']
  rw [← List.range_eq_range' (n := n), ← ser_nest, List.range_eq_range', t] at d
  rw [← List.range_eq_range' (n := n), ← ser_nest] at N0 N1
  rw [t] at A1
  generalize alt (terms n) v = A at *
  have p1 : ((u*A/U : ℕ) : ℝ) ≤ (u:ℝ)*A/U := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have p2 : (u:ℝ)*A/U < ((u*A/U : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (u*A) upN); push_cast; ring
  refine ⟨?_, ?_⟩
  · have tail := (arctan_series_pos r0 (by linarith) n).trans (rest_bound r0 r1 n)
    have mid : |((u*A/U : ℕ) : ℝ)/U - r*ser n (r^2)| ≤ 3/U := by
      have A1 : (A:ℝ)/U ≤ 1 := by rw [div_le_one up]; exact_mod_cast A1
      have A0 : 0 ≤ (A:ℝ)/U := by positivity
      have e : (u:ℝ)*A/U = w*((A:ℝ)/U)*U := by rw [hw]; field_simp
      rw [e] at p1 p2
      generalize (A:ℝ)/U = α at *
      generalize ser n (r^2) = S at *
      have a1 : ((u*A/U : ℕ) : ℝ)/U ≤ w*α := by rw [div_le_iff₀ up]; exact p1
      have a2 : w*α - 1/U < ((u*A/U : ℕ) : ℝ)/U := by
        rw [lt_div_iff₀ up, sub_mul, one_div_mul_cancel up.ne']; linarith
      have d := abs_le.mp d
      have b1 : |w*α - r*S| ≤ 5/4*(1/U) := by
        have : w*α - r*S = (w-r)*α + r*(α-S) := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg A0, abs_of_nonneg r0]
        calc |w-r| * α + r*|α-S| ≤ 1/U*1 + 1/16*(4/U) := by
              gcongr; rw [abs_le]; constructor <;> linarith
          _ = _ := by ring
      have b1 := abs_le.mp b1
      rw [show (3:ℝ)/U = 3*(1/U) by ring, abs_le]
      constructor <;> linarith [b1.1, b1.2]
    have := abs_sub_le (((u*A/U : ℕ) : ℝ)/U) (r*ser n (r^2)) (arctan r)
    rw [abs_sub_comm (r*ser n (r^2))] at this
    linarith
  · have := Nat.div_le_div_right (c := U) (Nat.mul_le_mul_left u A1)
    rw [Nat.mul_div_cancel _ upN] at this
    omega

/-! ### The table -/

/-- The partial sum for `arctan (8/(64+k*(k+1)))`, the difference of two table entries. -/
def stepArg (k : ℕ) : ℚ := 8/(64+k*(k+1))
def stepSum (k : ℕ) : ℚ := stepArg k*∑ j ∈ Finset.range 22, (-1)^j*((stepArg k^2)^j/(2*j+1))

theorem table_check : (∀ k < 9, |(steps.getD k 0 : ℚ)/U - ∑ i ∈ Finset.range k, stepSum i| ≤ 3/4/U) ∧
    |(halfPi : ℚ)/U - 2*∑ i ∈ Finset.range 8, stepSum i| ≤ 3/4/U := by decide +kernel

theorem step_near (k : ℕ) : |arctan (stepArg k : ℝ) - (stepSum k : ℝ)| ≤ 1/2^135 := by
  have a0 : (0:ℝ) ≤ stepArg k := by unfold stepArg; push_cast; positivity
  have a1 : (stepArg k : ℝ) ≤ 1/8 := by
    unfold stepArg; push_cast
    rw [div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h := arctan_series_pos a0 (by linarith) 22
  have e : (stepSum k : ℝ) = stepArg k*ser 22 ((stepArg k : ℝ)^2) := by
    unfold stepSum ser; push_cast; rfl
  rw [← e] at h
  refine h.trans ?_
  calc (stepArg k : ℝ)^(2*22+1)/(2*(22:ℕ)+1) ≤ (1/8)^(2*22+1)/1 := by
        gcongr
        push_cast; norm_num
    _ = _ := by norm_num

theorem arctan_steps (k : ℕ) : arctan ((k:ℝ)/8) = ∑ i ∈ Finset.range k, arctan (stepArg i : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have := arctan_sub_eq (a := ((k+1 : ℕ):ℝ)/8) (b := (k:ℝ)/8) (by
      have : 0 ≤ ((k+1 : ℕ):ℝ)/8*((k:ℝ)/8) := by positivity
      linarith)
    have e : (((k+1 : ℕ):ℝ)/8 - (k:ℝ)/8)/(1 + ((k+1 : ℕ):ℝ)/8*((k:ℝ)/8)) = (stepArg k : ℝ) := by
      unfold stepArg; push_cast; field_simp; ring
    rw [e] at this
    linarith

theorem sums_near (k : ℕ) (h : k ≤ 8) :
    |arctan ((k:ℝ)/8) - ((∑ i ∈ Finset.range k, stepSum i : ℚ) : ℝ)| ≤ 1/16/U := by
  rw [arctan_steps, Rat.cast_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => step_near i).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, U_real]
  have : (k:ℝ) ≤ 8 := by exact_mod_cast h
  calc (k:ℝ)*(1/2^135) ≤ 8*(1/2^135) := by gcongr
    _ ≤ _ := by norm_num

theorem steps_near {k : ℕ} (h : k ≤ 8) : |(steps.getD k 0 : ℝ)/U - arctan ((k:ℝ)/8)| ≤ 1/U := by
  have a := (Rat.cast_le (K := ℝ)).mpr (table_check.1 k (by omega))
  have b := sums_near k h
  push_cast at a b
  rw [abs_sub_comm] at b
  have := abs_sub_le ((steps.getD k 0 : ℝ)/U) (∑ i ∈ Finset.range k, (stepSum i : ℝ)) (arctan ((k:ℝ)/8))
  have i0 : (0:ℝ) < 1/U := by rw [U_real]; positivity
  have e1 : (3:ℝ)/4/U = 3/4*(1/U) := by ring
  have e2 : (1:ℝ)/16/U = 1/16*(1/U) := by ring
  rw [e1] at a; rw [e2] at b
  linarith

theorem halfPi_near : |(halfPi : ℝ)/U - π/2| ≤ 1/U := by
  have a := (Rat.cast_le (K := ℝ)).mpr table_check.2
  have b := sums_near 8 le_rfl
  rw [show ((8:ℕ):ℝ)/8 = 1 by norm_num, arctan_one] at b
  push_cast at a b
  have i0 : (0:ℝ) < 1/U := by rw [U_real]; positivity
  have e1 : (3:ℝ)/4/U = 3/4*(1/U) := by ring
  have e2 : (1:ℝ)/16/U = 1/16*(1/U) := by ring
  rw [e1] at a; rw [e2] at b
  have a := abs_le.mp a
  have b := abs_le.mp b
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The integer arctangent of `a/d ≤ 1`.** -/
theorem centre_near {a d : ℕ} (hd : 0 < d) (le : a ≤ d) {n : ℕ} (hn : n ≤ 12) :
    |(centre (terms n) a d : ℝ)/U - arctan ((a:ℝ)/d)| ≤ 4/U + rest n (min ((a:ℝ)/d) (1/16)) := by
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨k, hk⟩ : ∃ k, k = near8 a d := ⟨_, rfl⟩
  have k1 : 2*d*k ≤ 16*a+d := by rw [hk]; exact Nat.mul_div_le _ _
  have k2 : 16*a+d < 2*d*(k+1) := by rw [hk]; exact Nat.lt_mul_div_succ _ (by omega)
  have k8 : k ≤ 8 := by
    rw [hk]; unfold near8
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  have e0 : 0 < 8*d+k*a := by omega
  have k1' : 2*(k*d) ≤ 16*a+d := by calc _ = 2*d*k := by ring
                                    _ ≤ _ := k1
  have k2' : 16*a+d < 2*(k*d)+2*d := by calc _ < 2*d*(k+1) := k2
                                       _ = _ := by ring
  have st := steps_near k8
  have eR : (0:ℝ) < 8*d+k*a := by exact_mod_cast e0
  -- The remaining angle.
  have ang : arctan ((a:ℝ)/d) - arctan ((k:ℝ)/8) = arctan ((8*a-k*d)/(8*d+k*a)) := by
    rw [arctan_sub_eq (by
      have : 0 ≤ (a:ℝ)/d*((k:ℝ)/8) := by positivity
      linarith)]
    congr 1
    have : (1:ℝ) + a/d*(k/8) ≠ 0 := by positivity
    field_simp
  -- The rest of the series grows with the argument, which is at most `a/d` and at most 1/16.
  have mono {N : ℕ} (h16 : 16*N ≤ 8*d+k*a) (hN : k = 0 → N = 8*a) :
      rest n ((N:ℝ)/((8*d+k*a : ℕ) : ℝ)) ≤ rest n (min ((a:ℝ)/d) (1/16)) := by
    unfold rest
    gcongr
    refine le_min ?_ ?_
    · rcases Nat.eq_zero_or_pos k with z | pos
      · rw [hN z, z]; push_cast; rw [zero_mul, add_zero, mul_div_mul_left _ _ (by norm_num)]
      · refine le_trans (b := 1/16) ?_ ?_
        · rw [div_le_iff₀ (by exact_mod_cast e0)]
          have : (16:ℝ)*N ≤ ((8*d+k*a : ℕ) : ℝ) := by exact_mod_cast h16
          linarith
        · rw [le_div_iff₀ dR]
          have : d ≤ k*d := Nat.le_mul_of_pos_left d pos
          have : (d:ℝ) ≤ 16*a := by exact_mod_cast (by omega : d ≤ 16*a)
          linarith
    · rw [div_le_iff₀ (by exact_mod_cast e0)]
      have : (16:ℝ)*N ≤ ((8*d+k*a : ℕ) : ℝ) := by exact_mod_cast h16
      linarith
  have i0 : (0:ℝ) < 1/U := by positivity
  have e3 : (3:ℝ)/U = 3*(1/U) := by ring
  have e4 : (4:ℝ)/U = 4*(1/U) := by ring
  unfold centre
  rw [← hk]
  dsimp only
  cases c : Nat.ble (k*d) (8*a) with
  | true =>
    have c := Nat.le_of_ble_eq_true c
    have h16 : 16*(8*a-k*d) ≤ 8*d+k*a := by omega
    obtain ⟨p, -⟩ := part_near e0 h16 hn
    have m := mono h16 (fun z => by rw [z]; omega)
    have e : ((8*a-k*d : ℕ) : ℝ)/((8*d+k*a : ℕ) : ℝ) = (8*a-k*d)/(8*d+k*a) := by
      rw [Nat.cast_sub c]; push_cast; rfl
    rw [e] at p m
    rw [← ang] at p
    rw [Bool.cond_true]
    push_cast
    generalize (part (terms n) ((8*a-k*d)*U/(8*d+k*a)) : ℝ) = P at *
    generalize (steps.getD k 0 : ℝ) = A at *
    rw [add_div]
    rw [e3] at p
    rw [e4]
    have p := abs_le.mp p
    have st := abs_le.mp st
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, st.1, st.2]
  | false =>
    have c : 8*a < k*d := Nat.lt_of_not_le fun h => by rw [Nat.ble_eq_true_of_le h] at c; cases c
    have h16 : 16*(k*d-8*a) ≤ 8*d+k*a := by omega
    have k0 : k ≠ 0 := fun z => by rw [z] at c; omega
    obtain ⟨p, small⟩ := part_near e0 h16 hn
    have m := mono h16 (fun z => absurd z k0)
    have e : ((k*d-8*a : ℕ) : ℝ)/((8*d+k*a : ℕ) : ℝ) = -((8*a-k*d)/(8*d+k*a)) := by
      rw [Nat.cast_sub c.le]; push_cast; ring
    rw [e] at p m
    rw [arctan_neg, ← ang] at p
    have tab : ∀ k < 9, k = 0 ∨ U/16 ≤ steps.getD k 0 := by decide +kernel
    have big := (tab k (by omega)).resolve_left k0
    rw [Bool.cond_false, Nat.cast_sub (small.trans big)]
    generalize (part (terms n) ((k*d-8*a)*U/(8*d+k*a)) : ℝ) = P at *
    generalize (steps.getD k 0 : ℝ) = A at *
    rw [sub_div]
    rw [e3] at p
    rw [e4]
    have p := abs_le.mp p
    have st := abs_le.mp st
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, st.1, st.2]

theorem rest_nonneg {r : ℝ} (r0 : 0 ≤ r) (n : ℕ) : 0 ≤ rest n r := by unfold rest; positivity

/-- **The integer arctangent of `a/d`.** -/
theorem value_near {a d : ℕ} (ha : 0 < a) (hd : 0 < d) {n : ℕ} (hn : n ≤ 12) :
    |(value (terms n) a d : ℝ)/U - arctan ((a:ℝ)/d)| ≤ 5/U + rest n (min ((a:ℝ)/d) (1/16)) := by
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  have i0 : (0:ℝ) < 1/U := by positivity
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  have aR : (0:ℝ) < a := by exact_mod_cast ha
  have e4 : (4:ℝ)/U = 4*(1/U) := by ring
  have e5 : (5:ℝ)/U = 5*(1/U) := by ring
  unfold Atan.value
  cases c : Nat.ble a d with
  | true =>
    have := centre_near hd (Nat.le_of_ble_eq_true c) hn
    rw [Bool.cond_true]
    rw [e4] at this; rw [e5]
    linarith
  | false =>
    have c : d < a := Nat.lt_of_not_le fun h => by rw [Nat.ble_eq_true_of_le h] at c; cases c
    have h := centre_near ha c.le hn
    have hp := halfPi_near
    have inv : arctan ((d:ℝ)/a) = π/2 - arctan ((a:ℝ)/d) := by
      rw [← arctan_inv_of_pos (by positivity), inv_div]
    have one : (1:ℝ) ≤ a/d := by rw [one_le_div dR]; exact_mod_cast c.le
    have r : rest n (min ((d:ℝ)/a) (1/16)) ≤ rest n (min ((a:ℝ)/d) (1/16)) := by
      unfold rest
      rw [min_eq_right (show (1:ℝ)/16 ≤ a/d by linarith)]
      gcongr
      exact min_le_right _ _
    have small : rest n (min ((d:ℝ)/a) (1/16)) ≤ 1/16 := by
      unfold rest
      rw [div_le_iff₀ (by positivity)]
      have : (1:ℝ) ≤ 2^(8*n)*(2*n+1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by
          linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n])
      have := min_le_right ((d:ℝ)/a) (1/16)
      nlinarith
    have quarter : arctan ((d:ℝ)/a) ≤ π/4 := by
      rw [← arctan_one]
      exact arctan_strictMono.monotone (by rw [div_le_one aR]; exact_mod_cast c.le)
    rw [Bool.cond_false]
    have tiny : 1/(U:ℝ) ≤ 1/16 := by rw [U_real]; norm_num
    rw [e4] at h; rw [e5]
    have h := abs_le.mp h
    have hp := abs_le.mp hp
    have le : centre (terms n) d a ≤ halfPi := by
      have : (centre (terms n) d a : ℝ)/U ≤ (halfPi : ℝ)/U := by
        linarith [h.2, hp.1, Real.pi_gt_three]
      have := (div_le_div_iff_of_pos_right up).mp this
      exact_mod_cast this
    rw [Nat.cast_sub le, sub_div]
    rw [inv] at h
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hp.1, hp.2]

/-! ### The Taylor cubic -/

theorem arctan_taylor {y δ : ℝ} (y0 : 0 ≤ y) (d0 : 0 ≤ δ) (small : δ/(1+y^2) < 1) :
    |arctan (y+δ) - (arctan y + δ/(1+y^2) - y*(δ/(1+y^2))^2 + (y^2-1/3)*(δ/(1+y^2))^3)| ≤
      y*(1+y^2)*(δ/(1+y^2))^4 + (δ/(1+y^2))^5/5 := by
  have M0 : (0:ℝ) < 1+y^2 := by positivity
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = δ/(1+y^2) := ⟨_, rfl⟩
  have eδ : δ = τ*(1+y^2) := by rw [hτ]; field_simp
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ] at small ⊢
  have D0 : 0 < 1+y*τ := by positivity
  obtain ⟨w, hw⟩ : ∃ w, w = τ/(1+y*τ) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have w1 : w ≤ τ := by rw [hw]; exact div_le_self τ0 (by linarith [mul_nonneg y0 τ0])
  have ew : w*(1+y*τ) = τ := by rw [hw]; field_simp
  have add : arctan (y+δ) = arctan y + arctan w := by
    have := arctan_sub_eq (a := y+δ) (b := y) (lt_of_lt_of_le neg_one_lt_zero (by positivity))
    have e : (y+δ-y)/(1+(y+δ)*y) = w := by
      rw [hw, eδ]
      have : 1+(y+τ*(1+y^2))*y = (1+y^2)*(1+y*τ) := by ring
      rw [this]
      field_simp
      ring
    rw [e] at this
    linarith
  have ser2 := arctan_series_pos w0 (w1.trans_lt small) 2
  have e2 : ser 2 (w^2) = 1 - w^2/3 := by
    unfold ser; simp [Finset.sum_range_succ]; ring
  rw [e2] at ser2
  push_cast at ser2
  have p5 : w^(2*2+1)/(2*2+1) ≤ τ^5/5 := by
    norm_num
    gcongr
  have ser2 := abs_le.mp (ser2.trans p5)
  -- The two remainders of the geometric series.
  have r1 : -(y^3*τ^4) ≤ w - (τ - y*τ^2 + y^2*τ^3) ∧ w - (τ - y*τ^2 + y^2*τ^3) ≤ 0 := by
    have e : w - (τ - y*τ^2 + y^2*τ^3) = -(y^3*τ^3*w) := by
      have : τ = w*(1+y*τ) := ew.symm
      have h : (w - (τ - y*τ^2 + y^2*τ^3))*(1+y*τ) = -(y^3*τ^3*w)*(1+y*τ) := by
        rw [sub_mul, ew]
        have : y^3*τ^3*w*(1+y*τ) = y^3*τ^3*τ := by rw [mul_assoc, ew]
        rw [neg_mul, this]; ring
      exact mul_right_cancel₀ D0.ne' h
    rw [e]
    have : y^3*τ^3*w ≤ y^3*τ^3*τ := by gcongr
    have : 0 ≤ y^3*τ^3*w := by positivity
    constructor <;> nlinarith
  have r2 : 0 ≤ τ^3 - w^3 ∧ τ^3 - w^3 ≤ 3*(y*τ^4) := by
    have a : w^3 ≤ τ^3 := by gcongr
    have d : τ - w ≤ y*τ^2 := by
      have : τ - w = w*(y*τ) := by linarith [ew]
      rw [this]
      calc w*(y*τ) ≤ τ*(y*τ) := by gcongr
        _ = _ := by ring
    have f : τ^3 - w^3 = (τ-w)*(τ^2+τ*w+w^2) := by ring
    have g : τ^2+τ*w+w^2 ≤ 3*τ^2 := by nlinarith
    refine ⟨by linarith, ?_⟩
    rw [f]
    calc (τ-w)*(τ^2+τ*w+w^2) ≤ y*τ^2*(3*τ^2) := by
          have : 0 ≤ τ^2+τ*w+w^2 := by positivity
          have : 0 ≤ y*τ^2 := by positivity
          gcongr
      _ = _ := by ring
  have y4 : 0 ≤ y*τ^4 := by positivity
  have y5 : 0 ≤ y^3*τ^4 := by positivity
  rw [add, abs_le]
  constructor <;> nlinarith [ser2.1, ser2.2, r1.1, r1.2, r2.1, r2.2]

/-- `c` is `C` with its fraction, up to a small relative error. -/
structure Scale (C : ℕ) (c : ℝ) : Prop where
  lo : (C:ℝ) ≤ c + c/2^100
  hi : c ≤ C + 1 + c/2^100
  one : 1 ≤ C
  top : C ≤ 2^118

theorem Scale.size {C : ℕ} {c : ℝ} (h : Scale C c) : 0 ≤ c ∧ c ≤ 3*C ∧ c ≤ 2^120 ∧ |c - C| ≤ 1 + c/2^100 := by
  have o : (1:ℝ) ≤ C := by exact_mod_cast h.one
  have t : (C:ℝ) ≤ 2^118 := by exact_mod_cast h.top
  have lo := h.lo
  have hi := h.hi
  have c0 : 0 ≤ c := by
    by_contra n
    have : c/2^100 < 0 := div_neg_of_neg_of_pos (not_le.mp n) (by positivity)
    linarith
  have e : c/2^100 ≤ c/2^2 := by gcongr <;> norm_num
  refine ⟨c0, by linarith, by linarith, ?_⟩
  rw [abs_le]; constructor <;> linarith

/-- A floor of a product whose factor is known up to `e`. -/
theorem floor_step {A e x s T : ℝ} (hs : 0 ≤ s) (h : -e ≤ x - A ∧ x - A ≤ 1 + e) (f1 : T ≤ A*s)
    (f2 : A*s < T + 1) (small : (1+e)*s ≤ 1/64) (_ : 0 ≤ e) : -(1/64) ≤ x*s - T ∧ x*s - T ≤ 1 + 1/64 := by
  have a := mul_le_mul_of_nonneg_right h.1 hs
  have b := mul_le_mul_of_nonneg_right h.2 hs
  constructor <;> nlinarith

/-- The constant term of the cubic. -/
theorem constant_near {C p q X B : ℕ} {c y : ℝ} (hp : 0 < p) (hq : 0 < q) (hX : 0 < X) (hc : Scale C c)
    (tail : C ≤ 13*2^52*Sweep.powers B ∨ C*(p*X) ≤ 13*2^48*Sweep.powers B*q) (hB : Sweep.powers B ≤ 2^43)
    (hy : y = p*X/q) :
    |((C*value (terms 6) (p*X) q/U : ℕ) : ℝ) - c*arctan y| ≤ (Sweep.powers B : ℕ) + 5 := by
  obtain ⟨c00, cC, c120, cd⟩ := hc.size
  have pR : (0:ℝ) < p := by exact_mod_cast hp
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  have X0 : (0:ℝ) < X := by exact_mod_cast hX
  have C0 : (0:ℝ) ≤ C := Nat.cast_nonneg C
  have y0 : 0 < y := by rw [hy]; positivity
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = value (terms 6) (p*X) q := ⟨_, rfl⟩
  have vn := value_near (a := p*X) (d := q) (Nat.mul_pos hp (by omega)) hq (n := 6) (by norm_num)
  rw [← hV] at vn ⊢
  have ey : ((p*X : ℕ) : ℝ)/q = y := by rw [hy]; push_cast; rfl
  rw [ey] at vn
  have f1 : ((C*V/U : ℕ) : ℝ) ≤ C*(V/U) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have f2 : (C:ℝ)*(V/U) < ((C*V/U : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (C*V) (by exact_mod_cast up)); push_cast; ring
  have hp43 : ((Sweep.powers B : ℕ) : ℝ) ≤ 2^43 := by exact_mod_cast hB
  have P0 : (0:ℝ) ≤ (Sweep.powers B : ℕ) := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min y (1/16) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact lt_min y0 (by norm_num)
  have Cμ : (C:ℝ)*μ ≤ 13*2^48*(Sweep.powers B : ℕ) := by
    rcases tail with t | t
    · have t : (C:ℝ) ≤ 13*2^52*(Sweep.powers B : ℕ) := by exact_mod_cast t
      have : μ ≤ 1/16 := by rw [hμ]; exact min_le_right _ _
      calc (C:ℝ)*μ ≤ 13*2^52*(Sweep.powers B : ℕ)*(1/16) := by gcongr
        _ = _ := by ring
    · have t : (C:ℝ)*(p*X) ≤ 13*2^48*(Sweep.powers B : ℕ)*q := by exact_mod_cast t
      calc (C:ℝ)*μ ≤ C*y := by gcongr; rw [hμ]; exact min_le_left _ _
        _ = C*(p*X)/q := by rw [hy]; ring
        _ ≤ _ := by rw [div_le_iff₀ qR]; exact t
  have at0 : 0 ≤ arctan y := arctan_nonneg.mpr y0.le
  have at2 : arctan y ≤ 8/5 := (arctan_lt_pi_div_two y).le.trans (by linarith [Real.pi_lt_d2])
  have atμ : arctan y ≤ 26*μ := by
    rw [hμ]
    rcases le_total y (1/16) with l | l
    · rw [min_eq_left l]
      have := arctan_lipschitz y 0
      rw [arctan_zero, _root_.sub_zero, _root_.sub_zero, abs_of_nonneg at0, abs_of_pos y0] at this
      linarith
    · rw [min_eq_right l]; linarith
  rw [← hμ] at vn
  have r6 : (C:ℝ)*(5/U + rest 6 μ) ≤ (Sweep.powers B : ℕ) + 1/16 := by
    have t1 : (C:ℝ)*(5/U) ≤ 1/16 := by
      have : (C:ℝ) ≤ 2^118 := by exact_mod_cast hc.top
      calc (C:ℝ)*(5/U) ≤ 2^118*(5/U) := by gcongr
        _ ≤ _ := by rw [U_real]; norm_num
    have t2 : (C:ℝ)*rest 6 μ ≤ (Sweep.powers B : ℕ) := by
      unfold rest
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      push_cast; norm_num at Cμ ⊢; linarith
    rw [mul_add]; linarith
  have x1 : |(C:ℝ)*(V/U) - C*arctan y| ≤ (Sweep.powers B : ℕ) + 1/16 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg C0]
    exact (mul_le_mul_of_nonneg_left vn C0).trans r6
  have x2 : |c - C| * arctan y ≤ 37/10 := by
    have : c/2^100*arctan y ≤ 2 := by
      calc c/2^100*arctan y ≤ 3*C/2^100*(26*μ) := by gcongr
        _ = 78/2^100*(C*μ) := by ring
        _ ≤ 78/2^100*(13*2^48*(Sweep.powers B : ℕ)) := by gcongr
        _ ≤ 78/2^100*(13*2^48*2^43) := by gcongr
        _ ≤ 2 := by norm_num
    calc |c - C| * arctan y ≤ (1 + c/2^100)*arctan y := by gcongr
      _ = arctan y + c/2^100*arctan y := by ring
      _ ≤ 37/10 := by linarith
  have x3 : |c*arctan y - C*arctan y| ≤ 37/10 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg at0]; exact x2
  have x1 := abs_le.mp x1
  have x3 := abs_le.mp x3
  rw [abs_le]
  constructor <;> linarith [x1.1, x1.2, x3.1, x3.2]

/-- The step `p*q/S` of the scaled argument and the quotient `p^2*X/S` are small. -/
theorem step_sizes {p q X S : ℕ} (hp : 0 < p) (hq : 0 < q) (hX : 2^23 ≤ X) (hS : S = q*q + p*X*(p*X)) :
    0 < S ∧ (S:ℝ) = q*q + p*X*(p*X) ∧ (p*q/S : ℝ) ≤ 1/2^24 ∧ (p*(p*X)/S : ℝ) ≤ 1/2^23 := by
  have pR : (0:ℝ) < p := by exact_mod_cast hp
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  have XR : (2:ℝ)^23 ≤ X := by exact_mod_cast hX
  have X0 : (0:ℝ) < X := lt_of_lt_of_le (by positivity) XR
  have SN : 0 < S := by rw [hS]; positivity
  have SR : (S:ℝ) = q*q + p*X*(p*X) := by rw [hS]; push_cast; rfl
  have S0 : (0:ℝ) < S := by exact_mod_cast SN
  -- The step of the scaled argument, and the quotient `p^2*X/S`.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = p*q/S := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = p*(p*X)/S := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have sX : s*X ≤ 1/2 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ S0, SR]
    nlinarith [sq_nonneg ((q:ℝ) - p*X)]
  have gX : g*X ≤ 1 := by
    rw [hg, div_mul_eq_mul_div, div_le_one S0, SR]
    nlinarith [mul_pos qR qR]
  have s24 : s ≤ 1/2^24 := by
    rw [le_div_iff₀ (by positivity)]
    calc s*2^24 = s*2^23*2 := by ring
      _ ≤ s*X*2 := by gcongr
      _ ≤ 1 := by linarith
  have g23 : g ≤ 1/2^23 := by
    rw [le_div_iff₀ (by positivity)]
    calc g*2^23 ≤ g*X := by gcongr
      _ ≤ 1 := gX
  exact ⟨SN, SR, hs ▸ s24, hg ▸ g23⟩

/-- The other coefficients of the cubic against their floors. -/
theorem coefs_near {C p q X S : ℕ} {c s g : ℝ} (hp : 0 < p) (hq : 0 < q) (hX : 2^23 ≤ X) (hc : Scale C c)
    (hS : S = q*q + p*X*(p*X)) (hs : s = p*q/S) (hg : g = p*(p*X)/S) :
    |((C*p*q/S : ℕ) : ℝ) - c*s| ≤ 2 ∧ |((C*p*q/S*(p*(p*X))/S : ℕ) : ℝ) - c*s*g| ≤ 2 ∧
      |((C*p*q/S*(p*(p*X))/S*(p*(p*X))/S : ℕ) : ℝ) - ((C*p*q/S*(p*p*(q*q))/(3*(S*S)) : ℕ) : ℝ) -
        (c*s*g*g - c*s*(s*s/3))| ≤ 2 := by
  obtain ⟨c00, cC, c120, cd⟩ := hc.size
  obtain ⟨SN, -, s24, g23⟩ := step_sizes hp hq hX hS
  rw [← hs] at s24
  rw [← hg] at g23
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have g0 : 0 ≤ g := by rw [hg]; positivity
  obtain ⟨d1, hd1⟩ : ∃ d : ℕ, d = C*p*q/S := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d : ℕ, d = d1*(p*(p*X))/S := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d : ℕ, d = d2*(p*(p*X))/S := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ d : ℕ, d = d1*(p*p*(q*q))/(3*(S*S)) := ⟨_, rfl⟩
  have ce : c/2^100*s ≤ 1/2^4 := by
    calc c/2^100*s ≤ 2^120/2^100*(1/2^24) := by gcongr
      _ = _ := by norm_num
  have a1 : -(1/8) ≤ c*s - d1 ∧ c*s - d1 ≤ 1 + 1/8 := by
    have f1 : (d1:ℝ) ≤ C*s := by
      rw [hd1, hs]; refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
    have f2 : (C:ℝ)*s < d1 + 1 := by
      rw [hd1, hs]; refine lt_of_eq_of_lt ?_ (div_lt_next (C*p*q) SN); push_cast; ring
    have d := abs_le.mp cd
    have x := mul_le_mul_of_nonneg_right d.1 s0
    have y := mul_le_mul_of_nonneg_right d.2 s0
    have : s ≤ 1/2^4 := s24.trans (by norm_num)
    constructor <;> nlinarith
  have a2 : -(1/64) ≤ c*s*g - d2 ∧ c*s*g - d2 ≤ 1 + 1/64 := by
    refine floor_step (e := 1/8) g0 a1 ?_ ?_ (by linarith [show (1:ℝ)/2^23 ≤ 1/128 by norm_num]) (by norm_num)
    · rw [hd2, hg]; refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
    · rw [hd2, hg]; refine lt_of_eq_of_lt ?_ (div_lt_next (d1*(p*(p*X))) SN); push_cast; ring
  have a3 : -(1/64) ≤ c*s*g*g - d3 ∧ c*s*g*g - d3 ≤ 1 + 1/64 := by
    refine floor_step (e := 1/64) g0 a2 ?_ ?_ (by linarith [show (1:ℝ)/2^23 ≤ 1/128 by norm_num]) (by norm_num)
    · rw [hd3, hg]; refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
    · rw [hd3, hg]; refine lt_of_eq_of_lt ?_ (div_lt_next (d2*(p*(p*X))) SN); push_cast; ring
  have b3 : -(1/64) ≤ c*s*(s*s/3) - e3 ∧ c*s*(s*s/3) - e3 ≤ 1 + 1/64 := by
    have ss : s*s/3 ≤ 1/128 := by nlinarith [show (1:ℝ)/2^24 ≤ 1/128 by norm_num]
    refine floor_step (e := 1/8) (by positivity) a1 ?_ ?_ (by linarith) (by norm_num)
    · rw [he3, hs]; refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; field_simp
    · rw [he3, hs]
      refine lt_of_eq_of_lt ?_ (div_lt_next (d1*(p*p*(q*q))) (show 0 < 3*(S*S) by positivity))
      push_cast; field_simp
  rw [← hd1, ← hd2, ← hd3, ← he3, abs_le, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b3.1, b3.2]

/-- The Taylor polynomial, scaled by `c`. -/
theorem taylor_near {C p q X B E i S : ℕ} {c y s g : ℝ} (hp : 0 < p) (hq : 0 < q) (hX : 2^23 ≤ X) (hi : i < B)
    (hc : Scale C c) (hB : Sweep.powers B ≤ 2^43) (EC : E ≤ C) (E90 : E ≤ 2^90) (hS : S = q*q + p*X*(p*X))
    (hy : y = p*X/q) (hs : s = p*q/S) (hg : g = p*(p*X)/S)
    (rem : (C:ℝ)*((p*B)^4*(p*X)*q/S^3 + (p*B)^5*q^5/(5*S^5)) ≤ E) :
    |c*arctan (((p*(X+i) : ℕ) : ℝ)/q) - (c*arctan y + c*s*i - c*s*g*(i*i) +
      (c*s*g*g - c*s*(s*s/3))*(i*i*i))| ≤ (E:ℝ) + 2 := by
  obtain ⟨c00, cC, c120, cd⟩ := hc.size
  obtain ⟨SN, SR, s24, -⟩ := step_sizes hp hq hX hS
  rw [← hs] at s24
  have pR : (0:ℝ) < p := by exact_mod_cast hp
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  have X0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have S0 : (0:ℝ) < S := by exact_mod_cast SN
  have C0 : (0:ℝ) ≤ C := Nat.cast_nonneg C
  have C1 : (1:ℝ) ≤ C := by exact_mod_cast hc.one
  have y0 : 0 < y := by rw [hy]; positivity
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have iB : (i:ℝ) ≤ B := by exact_mod_cast hi.le
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have ys : 1 + y^2 = S/(q*q) := by rw [hy, SR]; field_simp
  have τe : (p*i/q : ℝ)/(1+y^2) = i*s := by rw [ys, hs]; field_simp
  have yg : y*s = g := by rw [hy, hs, hg]; field_simp
  have B14 : (B:ℝ) ≤ 2^15 := by
    have : B*B*B ≤ 2^43 := le_trans (by unfold Sweep.powers; omega) hB
    by_contra n
    have n : 2^15 < B := by exact_mod_cast not_le.mp n
    have := Nat.mul_le_mul (Nat.mul_le_mul n.le n.le) n.le
    omega
  have τ1 : (i:ℝ)*s < 1 := by
    calc (i:ℝ)*s ≤ 2^15*(1/2^24) := by gcongr; exact iB.trans B14
      _ < 1 := by norm_num
  have ty := arctan_taylor (y := y) (δ := p*i/q) y0.le (by positivity) (by rw [τe]; exact τ1)
  rw [τe] at ty
  have arg : y + p*i/q = ((p*(X+i) : ℕ) : ℝ)/q := by rw [hy]; push_cast; ring
  rw [arg] at ty
  generalize arctan (((p*(X+i) : ℕ) : ℝ)/q) = T at *
  generalize arctan y = T0 at *
  obtain ⟨R, hR⟩ : ∃ R, R = y*(1+y^2)*(i*s)^4 + (i*s)^5/5 := ⟨_, rfl⟩
  rw [← hR] at ty
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have CR : (C:ℝ)*R ≤ E := by
    refine le_trans ?_ rem
    gcongr
    rw [hR]
    have r1 : y*(1+y^2)*(i*s)^4 = (p*i)^4*(p*X)*q/S^3 := by rw [ys, hy, hs]; field_simp
    have r2 : (i*s)^5/5 = (p*i)^5*q^5/(5*S^5) := by rw [hs]; field_simp
    rw [r1, r2]
    gcongr
  have cR : c*R ≤ E + 2 := by
    have E1 : (E:ℝ) ≤ C := by exact_mod_cast EC
    have E2 : (E:ℝ) ≤ 2^90 := by exact_mod_cast E90
    have R1 : R ≤ 1 := by
      by_contra n
      have := not_le.mp n
      nlinarith
    have : c/2^100*R ≤ 1 := by
      calc c/2^100*R ≤ 3*C/2^100*R := by gcongr
        _ = 3/2^100*(C*R) := by ring
        _ ≤ 3/2^100*2^90 := by gcongr; exact CR.trans E2
        _ ≤ 1 := by norm_num
    nlinarith [hc.hi]
  have cT : |c*T - c*(T0 + i*s - y*(i*s)^2 + (y^2-1/3)*(i*s)^3)| ≤ (E:ℝ) + 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg c00]
    exact (mul_le_mul_of_nonneg_left ty c00).trans cR
  have expand : c*(T0 + i*s - y*(i*s)^2 + (y^2-1/3)*(i*s)^3) =
      c*T0 + c*s*i - c*s*g*(i*i) + (c*s*g*g - c*s*(s*s/3))*(i*i*i) := by rw [← yg]; ring
  rwa [expand] at cT

theorem cubic_near {C p q X B E i : ℕ} {c : ℝ} {c0 c1 c2 c3 : ℤ} (cub : Cubic C p q X c0 c1 c2 c3)
    (hp : 0 < p) (hq : 0 < q) (hX : 2^23 ≤ X) (hi : i < B) (hc : Scale C c)
    (tail : C ≤ 13*2^52*Sweep.powers B ∨ C*(p*X) ≤ 13*2^48*Sweep.powers B*q) (hB : Sweep.powers B ≤ 2^43)
    (EC : E ≤ C) (E90 : E ≤ 2^90)
    (rem : (C:ℝ)*((p*B)^4*(p*X)*q/(q*q+p*X*(p*X))^3 + (p*B)^5*q^5/(5*(q*q+p*X*(p*X))^5)) ≤ E) :
    |(Alg.cubicAt c0 c1 c2 c3 i : ℝ) - c*arctan (((p*(X+i) : ℕ) : ℝ)/q)| ≤ 3*(Sweep.powers B : ℕ) + E + 8 := by
  have X0 : 0 < X := by omega
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = q*q + p*X*(p*X) := ⟨_, rfl⟩
  obtain ⟨-, SR, -, -⟩ := step_sizes hp hq hX hS
  rw [← SR] at rem
  obtain ⟨h0, h1, h2, h3⟩ := cub
  rw [← hS] at h1 h2 h3
  have cz := constant_near hp hq X0 hc tail hB rfl
  obtain ⟨m1, m2, m3⟩ := coefs_near hp hq hX hc hS rfl rfl
  have cT := taylor_near hp hq hX hi hc hB EC E90 hS rfl rfl rfl rem
  have cub (v a b d e : ℕ) : (Alg.cubicAt v a (-b) ((d:ℤ) - e) i : ℝ) = v + a*i - b*(i*i) + (d-e)*(i*i*i) := by
    unfold Alg.cubicAt; push_cast; ring
  rw [h0, h1, h2, h3, cub]
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have iB : (i:ℝ) ≤ B := by exact_mod_cast hi.le
  generalize ((C*value (terms 6) (p*X) q/U : ℕ) : ℝ) = V at *
  generalize ((C*p*q/S : ℕ) : ℝ) = d1 at *
  generalize ((C*p*q/S*(p*(p*X))/S : ℕ) : ℝ) = d2 at *
  generalize ((C*p*q/S*(p*(p*X))/S*(p*(p*X))/S : ℕ) : ℝ) = d3 at *
  generalize ((C*p*q/S*(p*p*(q*q))/(3*(S*S)) : ℕ) : ℝ) = e3 at *
  generalize c*arctan (((p*(X+i) : ℕ) : ℝ)/q) = T at *
  generalize c*arctan (p*X/q : ℝ) = T0 at *
  generalize c*(p*q/S : ℝ)*(p*(p*X)/S)*(p*(p*X)/S) - c*(p*q/S)*(p*q/S*(p*q/S)/3) = k3 at *
  generalize c*(p*q/S : ℝ)*(p*(p*X)/S) = k2 at *
  generalize c*(p*q/S : ℝ) = k1 at *
  have pw : ((Sweep.powers B : ℕ) : ℝ) = 1 + B + B*B + B*B*B := by unfold Sweep.powers; push_cast; rfl
  have n1 : |(d1 - k1)*(i:ℝ)| ≤ 2*B := by
    rw [abs_mul, abs_of_nonneg i0]; gcongr
  have n2 : |(d2 - k2)*((i:ℝ)*i)| ≤ 2*(B*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ i*i by positivity)]; gcongr
  have n3 : |(d3 - e3 - k3)*((i:ℝ)*i*i)| ≤ 2*(B*B*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ i*i*i by positivity)]; gcongr
  have n1 := abs_le.mp n1
  have n2 := abs_le.mp n2
  have n3 := abs_le.mp n3
  have cT := abs_le.mp cT
  have cz := abs_le.mp cz
  rw [pw] at cz ⊢
  rw [abs_le]
  constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, cT.1, cT.2, cz.1, cz.2]

/-! ### The double-word core -/

theorem cast_sum (o : DF) : ((AsIf.Sincos.sum o : ℚ) : ℝ) = realPair o := by
  unfold AsIf.Sincos.sum realPair; push_cast; rw [real_rv, real_rv]

theorem horner_sum (l : List ℤ) (z : ℚ) : ((Stage.horner l z : ℚ) : ℝ) =
    ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℤ) : ℝ)/2^160*(z:ℝ)^i := by
  induction l with
  | nil => simp [Stage.horner]
  | cons c l ih =>
    rw [Stage.horner, List.length_cons, Finset.sum_range_succ']
    push_cast
    rw [ih, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [show ((Model.unit : ℚ) : ℝ) = 2^160 by unfold Model.unit; push_cast; rfl, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem half_check : ∀ i < 12, |((atanHalf.getD i 0 : ℤ) : ℚ)/2^160 - (-1)^i*(1/(2*i+1))| ≤ 1/2^159 := by
  decide +kernel

/-- The polynomial of the core is the arctangent. -/
theorem poly_near {V : ℚ} (h : |(V:ℝ)| ≤ 1/15) : |((AsIf.Atan.poly V : ℚ) : ℝ) - arctan V| ≤ |(V:ℝ)| /2^98 := by
  have len : atanHalf.length = 12 := by decide +kernel
  have z0 : (0:ℝ) ≤ (V:ℝ)^2 := sq_nonneg _
  have z1 : (V:ℝ)^2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have co : |∑ i ∈ Finset.range 12, ((atanHalf.getD i 0 : ℤ) : ℝ)/2^160*((V:ℝ)^2)^i - ser 12 ((V:ℝ)^2)| ≤
      12*(1/2^159) := by
    unfold ser
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ i ∈ Finset.range 12, |((atanHalf.getD i 0 : ℤ) : ℝ)/2^160*((V:ℝ)^2)^i -
        (-1)^i*(((V:ℝ)^2)^i/(2*i+1))| ≤ 1/2^159 := by
      intro i hi
      have c := (Rat.cast_le (K := ℝ)).mpr (half_check i (Finset.mem_range.mp hi))
      push_cast at c
      rw [show ((atanHalf.getD i 0 : ℤ) : ℝ)/2^160*((V:ℝ)^2)^i - (-1)^i*(((V:ℝ)^2)^i/(2*i+1)) =
        (((atanHalf.getD i 0 : ℤ) : ℝ)/2^160 - (-1)^i*(1/(2*i+1)))*((V:ℝ)^2)^i by ring, abs_mul,
        abs_of_nonneg (pow_nonneg z0 i)]
      calc _ ≤ 1/2^159*(1:ℝ) := by
            gcongr
            exact pow_le_one₀ z0 z1
        _ = _ := mul_one _
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl
  have s := arctan_series (r := (V:ℝ)) (h.trans_lt (by norm_num)) 12
  have t : |(V:ℝ)|^(2*12+1)/(2*(12:ℕ)+1) ≤ |(V:ℝ)| * (1/2^98 - 1/2^155) := by
    calc |(V:ℝ)|^(2*12+1)/(2*(12:ℕ)+1) = |(V:ℝ)| * (|(V:ℝ)|^24/25) := by push_cast; ring
      _ ≤ |(V:ℝ)| * ((1/15)^24/25) := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have e : ((AsIf.Atan.poly V : ℚ) : ℝ) = V*∑ i ∈ Finset.range 12, ((atanHalf.getD i 0 : ℤ) : ℝ)/2^160*((V:ℝ)^2)^i := by
    unfold AsIf.Atan.poly; push_cast; rw [horner_sum, len]; push_cast; rw [← pow_two]
  have d : |((AsIf.Atan.poly V : ℚ) : ℝ) - V*ser 12 ((V:ℝ)^2)| ≤ |(V:ℝ)| * (12*(1/2^159)) := by
    rw [e, ← mul_sub, abs_mul]; gcongr
  have := abs_sub_le ((AsIf.Atan.poly V : ℚ) : ℝ) (V*ser 12 ((V:ℝ)^2)) (arctan V)
  rw [abs_sub_comm (V*ser 12 ((V:ℝ)^2))] at this
  have f : |(V:ℝ)| * (12*(1/2^159)) + |(V:ℝ)| * (1/2^98 - 1/2^155) ≤ |(V:ℝ)| /2^98 := by
    rw [← mul_add, div_eq_mul_one_div |(V:ℝ)|]
    gcongr
    norm_num
  linarith

theorem table_sums : (∀ n < 9, |tableSum n - (steps.getD n 0 : ℚ)/U| ≤ 31/64/2^49) ∧ tableSum 0 = 0 ∧
    |halfSum - (halfPi : ℚ)/U| ≤ 31/32/2^49 := by decide +kernel

theorem entry_near {n : ℕ} (h : n ≤ 8) : |((tableSum n : ℚ) : ℝ) - arctan ((n:ℝ)/8)| ≤ 1/2^50 := by
  have a := (Rat.cast_le (K := ℝ)).mpr (table_sums.1 n (by omega))
  have b := steps_near h
  push_cast at a
  have := abs_sub_le ((tableSum n : ℚ) : ℝ) ((steps.getD n 0 : ℝ)/U) (arctan ((n:ℝ)/8))
  have i : 1/(U:ℝ) ≤ 1/2^60 := by rw [U_real]; norm_num
  have : (31:ℝ)/64/2^49 + 1/2^60 ≤ 1/2^50 := by norm_num
  linarith

theorem half_near : |((halfSum : ℚ) : ℝ) - π/2| ≤ 1/2^49 := by
  have a := (Rat.cast_le (K := ℝ)).mpr table_sums.2.2
  have b := halfPi_near
  push_cast at a
  have := abs_sub_le ((halfSum : ℚ) : ℝ) ((halfPi : ℝ)/U) (π/2)
  have i : 1/(U:ℝ) ≤ 1/2^60 := by rw [U_real]; norm_num
  have : (31:ℝ)/32/2^49 + 1/2^60 ≤ 1/2^49 := by norm_num
  linarith

/-- What the computed sums say about the arctangent of the argument. -/
theorem result_near {t o : DF} {n : ℕ} {V e1 e2 : ℚ} (r : Result t o n V e1 e2) :
    |realPair o - arctan (realPair t)| ≤ e1 + e2 + (if n = 0 then 0 else 1/2^50) + |(V:ℝ)| /2^98 := by
  have a := cast_within r.arg
  have s := cast_within r.small
  have b := cast_within r.near
  have p := (Rat.cast_le (K := ℝ)).mpr r.pos
  unfold quotient frac at a
  unfold frac at p
  push_cast at a s b p
  rw [cast_sum] at a b p
  have q := poly_near s
  have l := arctan_lipschitz (V:ℝ) ((realPair t - n/8)/(1 + realPair t*(n/8)))
  rw [← arctan_sub_eq (by linarith)] at l
  have tab : |((tableSum n : ℚ) : ℝ) - arctan ((n:ℝ)/8)| ≤ if n = 0 then 0 else 1/2^50 := by
    split
    · rename_i z; rw [z, table_sums.2.1]; simp
    · exact entry_near r.bound
  have a := abs_le.mp (l.trans a)
  have b := abs_le.mp b
  have q := abs_le.mp q
  have tab := abs_le.mp tab
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, q.1, q.2, tab.1, tab.2]

/-- The absolute error of the core. -/
noncomputable def coreErr (h : ℝ) : ℝ := if h ≤ 1/16 then 41/2^49*h else (11+20*h)/2^49

theorem to_rat {t : DF} (lo : 1/2^40 ≤ real t.hi) (hi : real t.hi ≤ 1 + 1/2^20)
    (tl : |real t.lo| ≤ 260/2^32*real t.hi) : 1/2^40 ≤ Real32.rv t.hi ∧ Real32.rv t.hi ≤ 1 + 1/2^20 ∧
      Model.Within (Real32.rv t.lo) (260/2^32*Real32.rv t.hi) := by
  rw [← real_rv] at lo hi
  rw [← real_rv, ← real_rv] at tl
  have tl := abs_le.mp tl
  have cast {a b : ℚ} (h : (a:ℝ) ≤ b) : a ≤ b := Rat.cast_le.mp h
  exact ⟨cast (by push_cast; exact lo), cast (by push_cast; exact hi), cast (by push_cast; exact tl.1),
    cast (by push_cast; exact tl.2)⟩

/-- **The shared double-word core**: `core t` is the arctangent of the pair `t` in `[2^-40, 1]`. -/
theorem core_near {t : DF} (f1 : finite t.hi) (f2 : finite t.lo) (lo : 1/2^40 ≤ real t.hi)
    (hi : real t.hi ≤ 1 + 1/2^20) (tl : |real t.lo| ≤ 260/2^32*real t.hi) :
    finite (core t).hi ∧ finite (core t).lo ∧ fadd (core t).hi (core t).lo = (core t).hi ∧
      |realPair (core t) - arctan (realPair t)| ≤ coreErr (real t.hi) := by
  obtain ⟨q1, q2, q3⟩ := to_rat lo hi tl
  obtain ⟨n, V, e1, e2, r⟩ := core_correct f1 f2 q1 q2 q3
  refine ⟨r.fits.fh, r.fits.fl, r.normal, ?_⟩
  have near := result_near r
  unfold coreErr
  by_cases n0 : n = 0
  · obtain ⟨z1, z2, z3, z4⟩ := r.zero n0
    have z1 := (Rat.cast_le (K := ℝ)).mpr z1
    rw [real_rv] at z1
    push_cast at z1
    rw [ite_eq_left z1]
    rw [ite_eq_left n0, z2, z3, z4, cast_sum] at near
    push_cast at near
    rw [real_rv] at near
    have p0 : 0 ≤ real t.hi := le_trans (by positivity) lo
    have size : |realPair t| ≤ 2*real t.hi := by
      unfold realPair
      have := abs_le.mp tl
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have : |realPair t| /2^98 ≤ 2*real t.hi/2^98 := by gcongr
    refine near.trans ?_
    linarith
  · obtain ⟨z1, z2⟩ := r.other n0
    have z1 := (Rat.cast_lt (K := ℝ)).mpr z1
    have z2 := (Rat.cast_le (K := ℝ)).mpr z2
    push_cast at z1 z2
    rw [real_rv] at z1 z2
    rw [ite_eq_right (not_le.mpr z1)]
    rw [ite_eq_right n0] at near
    have s := cast_within r.small
    push_cast at s
    have : |(V:ℝ)| /2^98 ≤ 1/15/2^98 := by gcongr
    refine near.trans ?_
    linarith

/-- The error of the positive arctangent. -/
noncomputable def posErr (x : ℝ) : ℝ := if x ≤ 1 then coreErr x else (11+15/x)/2^47

theorem one_word : finite (0x3f800000#32 : W) ∧ finite (0#32 : W) ∧ real 0x3f800000#32 = 1 ∧ real 0#32 = 0 ∧
    val 0x3f800000#32 = 2^149 := by
  have v : val 0x3f800000#32 = 2^149 ∧ val 0#32 = 0 := by decide +kernel
  refine ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_, ?_, v.1⟩
  · unfold real; rw [v.1]; push_cast; norm_num
  · unfold real; rw [v.2]; simp

/-- The reciprocal that the function uses for `x > 1`. -/
theorem inverse_near {x : W} (fx : finite x) (lo : 1 < real x) (hi : real x ≤ 2^39) :
    finite (inverse x).hi ∧ finite (inverse x).lo ∧ |realPair (inverse x) - 1/real x| ≤ 25/2^48/real x ∧
      |real (inverse x).lo| ≤ 260/2^32*real (inverse x).hi := by
  obtain ⟨o1, o2, o3, o4, -⟩ := one_word
  have rq : (1:ℚ) < Real32.rv x := by rw [← real_rv] at lo; exact_mod_cast lo
  have hq : Real32.rv x ≤ 2^39 := by rw [← real_rv] at hi; exact_mod_cast hi
  have r1 : Real32.rv 0x3f800000#32 = 1 := by decide +kernel
  have r0 : Real32.rv 0#32 = 0 := by decide +kernel
  have d := div_wide (a := ⟨0x3f800000#32, 0#32⟩) (b := ⟨x, 0#32⟩) (X := 1) (L := 0) o1 o2 fx o2
    (by rw [r1]; exact ⟨by norm_num, by norm_num⟩) (by rw [r0]; exact ⟨by norm_num, by norm_num⟩) le_rfl
    (by norm_num) (by norm_num) (by norm_num) ⟨by linarith, hq.trans (by norm_num)⟩ rq.le
    (by rw [show val (0#32 : W) = 0 by decide +kernel]; simp)
  dsimp only at d
  change finite (inverse x).hi ∧ finite (inverse x).lo ∧ _ ∧ _ at d
  obtain ⟨f1, f2, d1, d2⟩ := d
  refine ⟨f1, f2, ?_, ?_⟩
  all_goals
    have d1 := cast_within d1
    have d2 := cast_within d2
    rw [r1, r0] at d1
    push_cast at d1 d2
    change |((Real32.rv (inverse x).hi : ℚ) + (Real32.rv (inverse x).lo : ℚ) : ℝ)*_ - _| ≤ _ at d1
    change |_*((Real32.rv (inverse x).lo : ℚ) : ℝ)| ≤ _ at d2
    rw [real_rv, real_rv, real_rv] at d1
    rw [real_rv, real_rv] at d2
    have u : ((Real32.u : ℚ) : ℝ) = 8388609/140737488355328 := by unfold Real32.u; push_cast; rfl
    rw [u] at d1 d2
    have x0 : 0 < real x := by linarith
  · have e : realPair (inverse x) - 1/real x =
        ((real (inverse x).hi + real (inverse x).lo)*(real x + 0) - (1+0))/real x := by
      unfold realPair; field_simp; ring
    rw [e, abs_div, abs_of_pos x0]
    gcongr
    refine d1.trans (le_of_eq ?_); norm_num
  · have d1 := abs_le.mp d1
    rw [abs_mul, abs_of_pos x0] at d2
    have l : real (inverse x).lo*real x ≤ real x * |real (inverse x).lo| := by
      rw [mul_comm]; gcongr; exact le_abs_self _
    have e : (real (inverse x).hi + real (inverse x).lo)*(real x + 0) =
      real (inverse x).hi*real x + real (inverse x).lo*real x := by ring
    rw [e] at d1
    refine le_of_mul_le_mul_right ?_ x0
    rw [mul_assoc, mul_comm |_|]
    linarith [d1.1]

/-- **`asif_atan_pos_df x` is the arctangent of `x`** for `2^-40 ≤ x ≤ 2^39`, as a normalized pair.
Its error is relative below 1/16, at most `31/2^49` up to 1, and at most `26/2^47` above 1. -/
theorem atan_pos_near {x : W} (fx : finite x) (lo : 1/2^40 ≤ real x) (hi : real x ≤ 2^39) :
    finite (asif_atan_pos_df x).hi ∧ finite (asif_atan_pos_df x).lo ∧
      fadd (asif_atan_pos_df x).hi (asif_atan_pos_df x).lo = (asif_atan_pos_df x).hi ∧
      |realPair (asif_atan_pos_df x) - arctan (real x)| ≤ posErr (real x) := by
  obtain ⟨o1, o2, o3, o4, ov⟩ := one_word
  have cmp : AsIf.MathCore.flt 0x3f800000#32 x = true ↔ 1 < real x := by
    rw [AsIf.MathCore.flt_iff o1 fx, ov]
    unfold real
    rw [lt_div_iff₀ (by positivity), one_mul]
    constructor <;> intro h <;> exact_mod_cast h
  rw [pos_eq]
  unfold posErr
  by_cases big : 1 < real x
  · rw [cmp.mpr big, Bool.cond_true, ite_eq_right (not_le.mpr big)]
    obtain ⟨f1, f2, near, tl⟩ := inverse_near fx big hi
    have x0 : 0 < real x := by linarith
    have near' := abs_le.mp near
    have tl' := abs_le.mp tl
    have i1 : 1/real x < 1 := by rw [div_lt_one x0]; exact big
    have i0 : 1/2^39 ≤ 1/real x := by gcongr
    have e25 : 25/2^48/real x = 25/2^48*(1/real x) := by ring
    rw [e25] at near'
    unfold realPair at near'
    have t1 : 1/2^40 ≤ real (inverse x).hi := by nlinarith [near'.1, near'.2, tl'.1, tl'.2]
    have t2 : real (inverse x).hi ≤ 1.001*(1/real x) := by nlinarith [near'.1, near'.2, tl'.1, tl'.2]
    have t3 : real (inverse x).hi ≤ 1 + 1/2^20 := by nlinarith [near'.1, near'.2, tl'.1, tl'.2]
    obtain ⟨q1, q2, q3⟩ := to_rat t1 t3 tl
    obtain ⟨n, V, e1, e2, r⟩ := core_correct f1 f2 q1 q2 q3
    obtain ⟨fc, ec, nc⟩ := complement_stage r.bound r.fits
    refine ⟨fc.fh, fc.fl, nc, ?_⟩
    have a := result_near r
    have b := cast_within (in_within0 ec)
    have h := half_near
    have fl := (Rat.cast_le (K := ℝ)).mpr r.flip
    push_cast at b fl
    rw [cast_sum, cast_sum] at b
    rw [real_rv] at fl
    have s := cast_within r.small
    push_cast at s
    have s : |(V:ℝ)| /2^98 ≤ 1/15/2^98 := by gcongr
    have l := (arctan_lipschitz (realPair (inverse x)) (1/real x)).trans near
    have inv : arctan (1/real x) = π/2 - arctan (real x) := by
      rw [one_div]; exact arctan_inv_of_pos x0
    rw [inv, e25] at l
    have a : |realPair (core (inverse x)) - arctan (realPair (inverse x))| ≤ e1 + e2 + 1/2^50 + 1/15/2^98 := by
      refine a.trans ?_
      have : (if n = 0 then (0:ℝ) else 1/2^50) ≤ 1/2^50 := by split <;> norm_num
      linarith
    have a := abs_le.mp a
    have b := abs_le.mp b
    have h := abs_le.mp h
    have l := abs_le.mp l
    have goal : (11 + 15/real x)/2^47 = (44 + 60*(1/real x))/2^49 := by ring
    rw [goal, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, h.1, h.2, l.1, l.2]
  · have c : AsIf.MathCore.flt 0x3f800000#32 x = false := by
      cases h : AsIf.MathCore.flt 0x3f800000#32 x with
      | false => rfl
      | true => exact absurd (cmp.mp h) big
    rw [c, Bool.cond_false, ite_eq_left (not_lt.mp big)]
    have p0 : 0 ≤ real x := le_trans (by positivity) lo
    have h := core_near (t := ⟨x, 0#32⟩) fx o2 lo ((not_lt.mp big).trans (by norm_num))
      (by change |real 0#32| ≤ _; rw [o4, abs_zero]; positivity)
    have e : realPair ⟨x, 0#32⟩ = real x := by unfold realPair; rw [o4, add_zero]
    rwa [e] at h

/-! ### The distance from the midpoints -/

/-- `K` is `κ*2^200`. -/
structure Const (K : ℕ) (κ : ℝ) : Prop where
  pos : 0 < κ
  one : κ ≤ 1
  near : |κ*2^200 - K| ≤ κ*2^94
  top : K ≤ 2^200

theorem Const.scale {K : ℕ} {κ : ℝ} (h : Const K κ) {j : ℕ} (hj : j ≤ 200) (one : 1 ≤ K/2^(200-j))
    (top : K/2^(200-j) ≤ 2^118) : Scale (K/2^(200-j)) (κ*2^j) := by
  have w0 : (0:ℝ) < 2^(200-j) := by positivity
  have e : κ*2^j*2^(200-j) = κ*2^200 := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  have l : ((K/2^(200-j) : ℕ) : ℝ)*2^(200-j) ≤ K := by
    have := Nat.div_mul_le_self K (2^(200-j)); exact_mod_cast this
  have r : (K:ℝ) < (((K/2^(200-j) : ℕ) : ℝ) + 1)*2^(200-j) := by
    have := div_lt_next K (show 0 < 2^(200-j) by positivity)
    rw [div_lt_iff₀ (by positivity)] at this
    push_cast at this ⊢; exact this
  have n := abs_le.mp h.near
  have f : κ*2^94 ≤ κ*2^j/2^100*2^(200-j) := by
    have := h.pos
    rw [div_mul_eq_mul_div, e, le_div_iff₀ (by positivity)]
    calc κ*2^94*2^100 = κ*2^194 := by ring
      _ ≤ κ*2^200 := by gcongr <;> norm_num
  refine ⟨?_, ?_, one, top⟩
  · refine le_of_mul_le_mul_right ?_ w0
    rw [add_mul, e]; linarith [n.1, n.2]
  · refine le_of_mul_le_mul_right ?_ w0
    rw [add_mul, e]; linarith [n.1, n.2]

/-- The rest of the Taylor series is largest at the start of a run. -/
theorem rem_real {C p q B X Y Z E : ℕ} (hp : 0 < p) (hq : 0 < q) (XY : X ≤ Y) (YZ : Y ≤ Z)
    (h : C*(p*B)^4*(p*Z)*q*(5*(q*q+p*X*(p*X))^2) + C*(p*B)^5*q^5 ≤ E*(5*(q*q+p*X*(p*X))^5)) :
    (C:ℝ)*((p*B)^4*(p*Y)*q/(q*q+p*Y*(p*Y))^3 + (p*B)^5*q^5/(5*(q*q+p*Y*(p*Y))^5)) ≤ E := by
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = q*q+p*X*(p*X) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have SY : S ≤ q*q+p*Y*(p*Y) := by rw [hS]; gcongr
  have h : (C:ℝ)*(p*B)^4*(p*Z)*q*(5*S^2) + C*(p*B)^5*q^5 ≤ E*(5*S^5) := by rw [hS]; exact_mod_cast h
  calc _ ≤ (C:ℝ)*((p*B)^4*(p*Z)*q/S^3 + (p*B)^5*q^5/(5*S^5)) := by gcongr
    _ = (C*(p*B)^4*(p*Z)*q*(5*S^2) + C*(p*B)^5*q^5)/(5*S^5) := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; exact h

theorem top_pos (b : ℕ) : 0 < top b := by unfold top; cases Nat.ble b 150 <;> simp
theorem bot_pos (b : ℕ) : 0 < bot b := by unfold bot; cases Nat.ble b 150 <;> simp

/-- What a run proves about the real function. -/
theorem run_margin {K : ℕ} {κ : ℝ} (hK : Const K κ) {u : Run} (ok : u.ok K = true)
    (clear : u.clear K (Packed.moments (28+6*u.k) u.k) = true) {m : ℕ} (lo : u.lo ≤ m) (hi : m < u.hi)
    (hl : m ∉ u.skip) : ∀ z : ℤ, z % 2 = 1 →
      (u.margin : ℝ) ≤ |κ*arctan (((top u.b*m : ℕ) : ℝ)/bot u.b)*2^200 - z*2^(200-u.h)| := by
  simp only [Run.ok, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, -⟩, k13⟩, -⟩, -⟩, -⟩, -⟩ := ok
  obtain ⟨Z, c0, c1, c2, c3, z1, z2, z3, cub, far⟩ := run_cubic clear (k3.trans lo) (hi.trans_le k4) hl
  have sc : Scale (u.const K) (κ*2^(26+3*u.k+u.h)) := by
    unfold Run.const Run.unit at *
    exact hK.scale k1 k6 k7
  have near := cubic_near cub (top_pos _) (bot_pos _) (k2.trans z1) (i := m-Z) (B := 2^u.k) (E := u.E)
    (by omega) sc (by
      rcases k11 with t | t
      · exact .inl t
      · refine .inr (le_trans ?_ t)
        have : Z ≤ u.X + u.n*2^u.k := by omega
        gcongr) k10 k8 k9 (rem_real (Z := u.X + u.n*2^u.k) (top_pos _) (bot_pos _) z1 (by omega) k5)
  rw [show Z + (m-Z) = m by omega] at near
  intro z hz
  have far := far z hz
  obtain ⟨T, hT⟩ : ∃ T, T = arctan (((top u.b*m : ℕ) : ℝ)/bot u.b) := ⟨_, rfl⟩
  rw [← hT] at near ⊢
  have far : (u.D:ℝ) ≤ |(Alg.cubicAt c0 c1 c2 c3 (m-Z) : ℝ) - z*2^(26+3*u.k)| := by
    have : ((u.D : ℤ) : ℝ) ≤ ((|Alg.cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)| : ℤ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast far
    push_cast at this; exact this
  have sl : (u.slack : ℝ) = 3*(Sweep.powers (2^u.k) : ℕ) + u.E + 8 := by unfold Run.slack; push_cast; rfl
  have mg : (u.margin : ℝ) = (u.D - u.slack)*2^(200-(26+3*u.k+u.h)) := by
    unfold Run.margin Run.unit; rw [Nat.cast_mul, Nat.cast_sub k13]; push_cast; rfl
  have step : (u.D:ℝ) - u.slack ≤ |κ*2^(26+3*u.k+u.h)*T - z*2^(26+3*u.k)| := by
    rw [sl]
    have := abs_sub_le (Alg.cubicAt c0 c1 c2 c3 (m-Z) : ℝ) (κ*2^(26+3*u.k+u.h)*T) (z*2^(26+3*u.k))
    linarith
  have e : κ*T*2^200 - z*2^(200-u.h) = (κ*2^(26+3*u.k+u.h)*T - z*2^(26+3*u.k))*2^(200-(26+3*u.k+u.h)) := by
    have e1 : (2:ℝ)^200 = 2^(26+3*u.k+u.h)*2^(200-(26+3*u.k+u.h)) := by rw [← pow_add]; congr 1; omega
    have e2 : (2:ℝ)^(200-u.h) = 2^(26+3*u.k)*2^(200-(26+3*u.k+u.h)) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]; ring
  rw [mg, e, abs_mul, abs_of_pos (show (0:ℝ) < 2^(200-(26+3*u.k+u.h)) by positivity)]
  gcongr

/-- The integer result with twelve terms. -/
theorem exact_near' {K : ℕ} {κ : ℝ} (hK : Const K κ) (b : ℕ) {m : ℕ} (hm : 0 < m) :
    |κ*arctan (((top b*m : ℕ) : ℝ)/bot b)*2^200 - Atan.exact K b m| ≤ 2^97 := by
  have v := value_near (Nat.mul_pos (top_pos b) hm) (bot_pos b) (n := 12) le_rfl
  have up : (0:ℝ) < U := by rw [U_real]; positivity
  unfold Atan.exact
  generalize value (terms 12) (top b*m) (bot b) = V at *
  have r : rest 12 (min (((top b*m : ℕ) : ℝ)/bot b) (1/16)) ≤ 1/2^104 - 5/U := by
    unfold rest
    calc _ ≤ (1/16:ℝ)/(2^(8*12)*(2*(12:ℕ)+1)) := by gcongr; exact min_le_right _ _
      _ ≤ _ := by rw [U_real]; norm_num
  have at0 : 0 ≤ arctan (((top b*m : ℕ) : ℝ)/bot b) := arctan_nonneg.mpr (by positivity)
  have at2 : arctan (((top b*m : ℕ) : ℝ)/bot b) ≤ 2 := (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d2])
  generalize arctan (((top b*m : ℕ) : ℝ)/bot b) = T at *
  have f1 : ((K*V/U : ℕ) : ℝ) ≤ K*(V/U) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have f2 : (K:ℝ)*(V/U) < ((K*V/U : ℕ) : ℝ) + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (K*V) (by exact_mod_cast up)); push_cast; ring
  have K1 : (K:ℝ) ≤ 2^200 := by exact_mod_cast hK.top
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have a : |(K:ℝ)*(V/U) - K*T| ≤ 2^200*(1/2^104) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg K0]
    gcongr
    linarith
  have c : |κ*2^200*T - K*T| ≤ 2^94*2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg at0]
    have : κ*2^94 ≤ 1*2^94 := by gcongr; exact hK.one
    have := hK.near
    gcongr
    linarith
  have a := abs_le.mp a
  have c := abs_le.mp c
  rw [show κ*T*2^200 = κ*2^200*T by ring, abs_le]
  constructor <;> nlinarith [a.1, a.2, c.1, c.2]

/-! ### From the error to the rounded result -/

/-- The sum of a pair rounds like `v` when no midpoint is near `v`. All sizes are in units of `2^-200`. -/
theorem nearest_sum {o : DF} (fh : finite o.hi) (fl : finite o.lo) {v : ℝ} (v0 : 0 ≤ v) {h D e : ℕ}
    (h150 : h ≤ 150) (small : 4*D ≤ 2^(200-h)) (near : |realPair o - v| * 2^200 ≤ (e:ℝ))
    (room : e + 2^120 + 2^100 ≤ D) (low : (2:ℝ)^24*2^(200-h) ≤ v*2^200 + 2^120 + 2^98)
    (high : v*2^200 ≤ (2:ℝ)^25*2^(200-h))
    (odd : ∀ z : ℤ, z % 2 = 1 → (D:ℝ) ≤ |v*2^200 - z*2^(200-h)|) : Nearest v (fadd o.hi o.lo) := by
  obtain ⟨t, ht⟩ : ∃ t, t = v*2^200 := ⟨_, rfl⟩
  rw [← ht] at low high odd
  have t0 : 0 ≤ t := by rw [ht]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌊t⌋₊ := ⟨_, rfl⟩
  have p1 : (P:ℝ) ≤ t := by rw [hP]; exact Nat.floor_le t0
  have p2 : t < P + 1 := by rw [hP]; exact Nat.lt_floor_add_one t
  have DR : (e:ℝ) + 2^120 + 2^100 ≤ D := by exact_mod_cast room
  have HR : 4*(D:ℝ) ≤ 2^(200-h) := by exact_mod_cast small
  have far : Far 0 (D-1) (P:ℤ) := by
    refine far_normal (a := h) (by omega) (by omega) ?_ ?_ fun z hz => ?_
    · have l : 2^24*2^(200-h) < P + 1 + 2^120 + 2^98 := by
        have : (2:ℝ)^24*2^(200-h) < P + 1 + 2^120 + 2^98 := by linarith
        exact_mod_cast this
      generalize 2^24*2^(200-h) = G at *
      omega
    · have : (P:ℝ) ≤ 2^25*2^(200-h) := p1.trans high
      exact_mod_cast this
    · have a := abs_sub_le t (P:ℝ) (z*2^(200-h))
      have b : |t - P| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have c : (D:ℝ) - 1 ≤ |(P:ℝ) - z*2^(200-h)| := by linarith [odd z hz]
      have c : (D:ℤ) - 1 ≤ |(P:ℤ) - z*((2^(200-h) : ℕ) : ℤ)| := by exact_mod_cast c
      rw [Int.abs_eq_natAbs] at c
      omega
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = val o.hi + val o.lo := ⟨_, rfl⟩
  have eT : realPair o*2^200 = (T:ℝ)*2^51 := by
    rw [hT]; unfold realPair real
    rw [show (2:ℝ)^200 = 2^149*2^51 by norm_num]; push_cast; field_simp
  have n : |(T:ℝ)*2^51 - t| ≤ (e:ℝ) := by
    rw [← eT, ht, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^200 by positivity)]; exact near
  have n' := abs_le.mp n
  have T0 : 0 < T := by
    have : (0:ℝ) < T*2^51 := by
      have : (0:ℝ) ≤ e := Nat.cast_nonneg e
      linarith [n'.1]
    exact_mod_cast pos_of_mul_pos_left this (by positivity)
  obtain ⟨V, hV⟩ : ∃ V : ℕ, (V:ℤ) = T := ⟨T.natAbs, by omega⟩
  have code := (LogTools.sum_code fh fl (by omega)).1
  rw [← hT, ite_eq_right (by omega), show T.natAbs = V by omega, Nat.add_zero] at code
  have r1 : T*2^51 ≤ (P:ℤ) + e + 1 := by
    have : (T:ℝ)*2^51 ≤ P + e + 1 := by linarith [n'.2]
    exact_mod_cast this
  have r2 : (P:ℤ) ≤ T*2^51 + e + 1 := by
    have : (P:ℝ) ≤ T*2^51 + e + 1 := by linarith [n'.1]
    exact_mod_cast this
  have right := right_of_far (s := 0) (E := e+1) (V := V) far (by rw [code, Nat.pow_zero]) (by omega) (by omega)
  refine nearest_of_right right ?_
  simp only [pow_zero, mul_one, Nat.mul_zero, Nat.add_zero, Int.cast_natCast]
  rw [← ht, abs_le]
  constructor <;> linarith [show (1:ℝ) ≤ 2^120 by norm_num]

/-- A checked run of the arithmetic. -/
theorem nearest_inside {y : BitVec 32} {P : ℕ} (h : inside y.toNat P = true) {v : ℝ}
    (near : |v*2^200 - P| ≤ 2^97) : Nearest v y := by
  unfold inside at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨y0, y1⟩, lo⟩, hi⟩ := h
  have lo : (mid (y.toNat-1) : ℝ)*2^50 + 2^98 < P := by exact_mod_cast lo
  have hi : (P:ℝ) + 2^98 < (mid y.toNat : ℝ)*2^50 := by exact_mod_cast hi
  have c (i : ℕ) : cut i*2^200 = (mid i : ℝ)*2^50 := by
    unfold cut; rw [show (2:ℝ)^200 = 2^150*2^50 by norm_num]; field_simp
  have near := abs_le.mp near
  have s : (2:ℝ)^97 < 2^98 := by norm_num
  have p : (0:ℝ) ≤ 2^200 := by positivity
  refine nearest_of_cuts y0 y1.le (lt_of_mul_lt_mul_right ?_ p) (lt_of_mul_lt_mul_right ?_ p) <;>
    rw [c] <;> linarith [near.1, near.2]

/-! ### Words -/

theorem real_of_code {a : BitVec 32} (h : a.toNat < 2^31) : real a = (value F.n a.toNat : ℝ)/2^149 := by
  unfold real
  rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt h, Int.cast_natCast]

theorem real_code {a : BitVec 32} {b m : ℕ} (hb : b = a.toNat/2^23) (hm : m = 2^23 + a.toNat%2^23)
    (h : 2^23 ≤ a.toNat) (h' : a.toNat < 2^31) : real a = ((top b*m : ℕ) : ℝ)/bot b ∧ real a = m*2^b/2^150 := by
  have b1 : 1 ≤ b := by omega
  have r : real a = m*2^b/2^150 := by
    rw [real_of_code h', value_fields h, ← hb, ← hm, show (2:ℝ)^150 = 2^149*2 by norm_num,
      show (2:ℝ)^b = 2^(b-1)*2 by rw [← pow_succ]; congr 1; omega]
    push_cast; field_simp
  refine ⟨?_, r⟩
  rw [r]
  unfold top bot
  rcases Nat.lt_or_ge 150 b with c | c
  · rw [show Nat.ble b 150 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega]
    simp only [Bool.cond_false]
    rw [show (2:ℝ)^b = 2^(b-150)*2^150 by rw [← pow_add]; congr 1; omega]
    push_cast; field_simp
  · rw [show Nat.ble b 150 = true from Nat.ble_eq.mpr c]
    simp only [Bool.cond_true]
    rw [show (2:ℝ)^150 = 2^b*2^(150-b) by rw [← pow_add]; congr 1; omega]
    push_cast; field_simp

theorem coreErr_le {x : ℝ} : coreErr x ≤ (11+20*x)/2^49 := by
  unfold coreErr
  split
  · have : 41/2^49*x = 41*x/2^49 := by ring
    rw [this]; gcongr; linarith
  · exact le_rfl

/-- The error of the pair, in units of `2^-200`. -/
theorem err_bound {b m lo hi : ℕ} {x : ℝ} (hx : x = m*2^b/2^150) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (lo0 : 0 < lo)
    (l : lo ≤ m) (h : m < hi) : posErr x*2^200 ≤ errAt b lo hi := by
  have mR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have mR' : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have hR : (m:ℝ) ≤ hi := by exact_mod_cast h.le
  have lR : (lo:ℝ) ≤ m := by exact_mod_cast l
  have l0 : (0:ℝ) < lo := by exact_mod_cast lo0
  have m0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) mR
  unfold errAt
  rcases Nat.lt_or_ge b 123 with c | c
  · have p : (2:ℝ)^b ≤ 2^122 := by gcongr <;> [norm_num; omega]
    have x1 : x ≤ 1/16 := by
      rw [hx]
      calc (m:ℝ)*2^b/2^150 ≤ 2^24*2^122/2^150 := by gcongr
        _ = _ := by norm_num
    rw [Nat.blt_eq.mpr c, Bool.cond_true]
    unfold posErr coreErr
    rw [ite_eq_left (by linarith), ite_eq_left x1, hx]
    calc 41/2^49*(m*2^b/2^150)*2^200 = 41*(m:ℝ)*2^(b+1) := by rw [pow_succ]; norm_num; ring
      _ ≤ 41*hi*2^(b+1) := by gcongr
      _ = _ := by push_cast; rfl
  rw [show Nat.blt b 123 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false]
  rcases Nat.lt_or_ge b 127 with c | c
  · have p : (2:ℝ)^b ≤ 2^126 := by gcongr <;> [norm_num; omega]
    have x1 : x ≤ 1 := by
      rw [hx]
      calc (m:ℝ)*2^b/2^150 ≤ 2^24*2^126/2^150 := by gcongr
        _ = _ := by norm_num
    rw [Nat.blt_eq.mpr c, Bool.cond_true]
    unfold posErr
    rw [ite_eq_left x1]
    calc coreErr x*2^200 ≤ (11+20*x)/2^49*2^200 := by gcongr; exact coreErr_le
      _ = 11*2^151 + 20*(m:ℝ)*2^(b+1) := by rw [hx, pow_succ]; norm_num; ring
      _ ≤ 11*2^151 + 20*hi*2^(b+1) := by gcongr
      _ = _ := by push_cast; norm_num
  · have p : (2:ℝ)^127 ≤ 2^b := pow_le_pow_right₀ (by norm_num) c
    have x1 : 1 ≤ x := by
      rw [hx]
      calc (1:ℝ) = 2^23*2^127/2^150 := by norm_num
        _ ≤ _ := by gcongr
    rw [show Nat.blt b 127 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false]
    have g : posErr x ≤ (11+15/x)/2^47 := by
      unfold posErr
      split
      · rename_i y
        have e : x = 1 := le_antisymm y x1
        refine coreErr_le.trans ?_
        rw [e]; norm_num
      · exact le_rfl
    have q : (15:ℝ)*2^303/(2^b*(lo:ℝ)) < ((15*2^303/(2^b*lo) : ℕ) : ℝ) + 1 := by
      refine lt_of_eq_of_lt ?_ (div_lt_next (15*2^303) (show 0 < 2^b*lo by positivity)); push_cast; norm_num
    calc posErr x*2^200 ≤ (11+15/x)/2^47*2^200 := by gcongr
      _ = 11*2^153 + 15*2^303/(2^b*(m:ℝ)) := by
        rw [hx, show (2:ℝ)^303 = 2^150*2^153 by norm_num, show (2:ℝ)^200 = 2^47*2^153 by norm_num]; field_simp
      _ ≤ 11*2^153 + 15*2^303/(2^b*(lo:ℝ)) := by gcongr
      _ ≤ 11*2^153 + ((15*2^303/(2^b*lo) : ℕ) : ℝ) + 1 := by linarith
      _ = _ := by rw [Nat.cast_add, Nat.cast_add]; norm_num

/-! ### The main branch -/

theorem one_scale : Const scale 1 := by
  have e : (scale : ℝ) = 2^200 := by
    have : scale = 2^200 := by decide +kernel
    rw [this]; norm_num
  exact ⟨one_pos, le_rfl, by rw [e, one_mul, _root_.sub_self, abs_zero]; positivity, by decide +kernel⟩

/-- The rounded sum, for every input that is not in the table of the function. -/
theorem main_nearest {a : BitVec 32} (fa : finite a) (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x4d000000)
    (tab : a.toNat ∉ table.map Prod.fst) : Nearest (arctan (real a)) (AsIf.Atan.main a) := by
  obtain ⟨b, hb⟩ : ∃ b, b = a.toNat/2^23 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + a.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨r1, r2⟩ := real_code hb hm (by omega) (by omega)
  have code : codeOf b m = a.toNat := by unfold codeOf; omega
  have b1 : 115 ≤ b := by omega
  have b2 : b < 154 := by omega
  have m1 : 2^23 ≤ m := by omega
  have m2 : m < 2^24 := by omega
  have ex := exact_near' one_scale b (show 0 < m by omega)
  rw [one_mul, ← r1] at ex
  -- The error of the pair.
  have mR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have mR' : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have x1 : 1/2^40 ≤ real a := by
    have p : (2:ℝ)^115 ≤ 2^b := by gcongr; norm_num
    rw [r2]
    calc (1:ℝ)/2^40 ≤ 2^23*2^115/2^150 := by norm_num
      _ ≤ _ := by gcongr
  have x2 : real a ≤ 2^39 := by
    have p : (2:ℝ)^b ≤ 2^153 := by gcongr <;> [norm_num; omega]
    rw [r2]
    calc (m:ℝ)*2^b/2^150 ≤ 2^24*2^153/2^150 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨f1, f2, -, near⟩ := atan_pos_near fa x1 x2
  have v0 : 0 ≤ arctan (real a) := arctan_nonneg.mpr (le_trans (by positivity) x1)
  -- The run of this input.
  obtain ⟨u, hu, ub, ul, uh⟩ := run_of b1 b2 m1 m2
  have ok := List.all_eq_true.mp runs_ok u hu
  rw [Bool.and_eq_true, Nat.ble_eq, ub] at ok
  obtain ⟨ok, room⟩ := ok
  have ok' := ok
  simp only [Run.ok, Bool.and_eq_true, Nat.ble_eq] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, k2⟩, k3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, k12⟩, -⟩, -⟩, k15⟩, k16⟩, k17⟩ := ok'
  rw [ub] at k16 k17
  have lo0 : 0 < u.lo := by omega
  have mono {i j : ℕ} (h : i ≤ j) : arctan (((top b*i : ℕ) : ℝ)/bot b) ≤ arctan (((top b*j : ℕ) : ℝ)/bot b) := by
    apply arctan_mono; gcongr
  have low : (2:ℝ)^24*2^(200-u.h) ≤ arctan (real a)*2^200 + 2^120 + 2^98 := by
    have e := abs_le.mp (exact_near' one_scale b lo0)
    rw [one_mul] at e
    have k : (2:ℝ)^24*2^(200-u.h) ≤ Atan.exact scale b u.lo + 2^120 := by exact_mod_cast k16
    have := mul_le_mul_of_nonneg_right (mono ul) (show (0:ℝ) ≤ 2^200 by positivity)
    rw [← r1] at this
    linarith [e.1, show (2:ℝ)^97 ≤ 2^98 by norm_num]
  have high : arctan (real a)*2^200 ≤ (2:ℝ)^25*2^(200-u.h) := by
    have e := abs_le.mp (exact_near' one_scale b (show 0 < u.hi-1 by omega))
    rw [one_mul] at e
    have k : (Atan.exact scale b (u.hi-1) : ℝ) + 2^110 ≤ 2^25*2^(200-u.h) := by exact_mod_cast k17
    have := mul_le_mul_of_nonneg_right (mono (show m ≤ u.hi-1 by omega)) (show (0:ℝ) ≤ 2^200 by positivity)
    rw [← r1] at this
    linarith [e.2, show (2:ℝ)^97 ≤ 2^110 by norm_num]
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp points_ok u hu) m hl
    rw [ub, code, Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, Bool.or_eq_true] at p
    rcases p with (p | p) | p
    · unfold pointFar at p
      rw [ub, Nat.ble_eq] at p
      have g (z : ℤ) (hz : z % 2 = 1) := Cauchy.gap_le (Atan.exact scale b m) (2^(200-u.h)) hz
      have q : 4*Cauchy.gap (Atan.exact scale b m) (2^(200-u.h)) ≤ 2^(200-u.h) := by
        unfold Cauchy.gap; omega
      generalize Cauchy.gap (Atan.exact scale b m) (2^(200-u.h)) = G at *
      have s : (2:ℕ)^97 + 2^120 + 2^100 ≤ 2^121 := by norm_num
      refine nearest_sum (D := G - 2^97) (e := errAt b m (m+1)) f1 f2 v0 (h := u.h) k15 (by omega) ?_ (by omega) low
        high fun z hz => ?_
      · exact (mul_le_mul_of_nonneg_right near (by positivity)).trans
          (err_bound r2 m1 m2 (by omega) le_rfl (Nat.lt_succ_self m))
      · have c : (G:ℝ) ≤ |(Atan.exact scale b m : ℝ) - z*2^(200-u.h)| := by
          have : (G:ℤ) ≤ |((Atan.exact scale b m : ℕ) : ℤ) - z*((2^(200-u.h) : ℕ) : ℤ)| := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast g z hz
          exact_mod_cast this
        have t := abs_sub_le (Atan.exact scale b m : ℝ) (arctan (real a)*2^200) (z*2^(200-u.h))
        have ex' := ex
        rw [abs_sub_comm] at ex'
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
    · exact absurd (List.contains_iff_mem.mp p) tab
    · obtain ⟨l, hl, p⟩ := List.any_eq_true.mp p
      have r := List.all_eq_true.mp (hard_ok l hl) _ (List.contains_iff_mem.mp p)
      simp only [runOk, Sweep.forceNat_eq, mainF_eq] at r
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, exactAt, ← hb, ← hm] at r
      exact nearest_inside r ex
  · have cl := binade_run hu (by rw [ub]; exact binades_clear b (List.mem_range'_1.mpr (by omega)))
    have marg := run_margin one_scale ok cl ul uh hl
    rw [one_mul, ub, ← r1] at marg
    exact nearest_sum (D := u.margin) (e := errAt b u.lo u.hi) f1 f2 v0 k15 k12
      ((mul_le_mul_of_nonneg_right near (by positivity)).trans (err_bound r2 m1 m2 lo0 ul uh))
      (by have s : (2:ℕ)^120 + 2^100 ≤ 2^121 := by norm_num
          omega) low high marg

/-! ### The other branches -/

/-- Small inputs are their own result. -/
theorem tiny_nearest {a : BitVec 32} (n0 : 0 < a.toNat) (h : a.toNat < 0x39800000) :
    Nearest (arctan (real a)) a := by
  obtain ⟨n, hn⟩ : ∃ n, n = a.toNat := ⟨_, rfl⟩
  have r := real_of_code (a := a) (by omega)
  have s := steps_low (n := n) (by omega)
  have up : value F.n n < value F.n (n+1) := Nat.lt_of_not_le fun c => by have := value_le.mp c; omega
  have v0 : 0 < value F.n n := lt_of_le_of_lt (Nat.zero_le _)
    (Nat.lt_of_not_le fun c => by have := (value_le (i := n) (j := 0)).mp c; omega)
  have top := value_le.mpr (show n ≤ 0x39800000 by omega)
  rw [show value F.n 0x39800000 = 2^137 by decide +kernel] at top
  have c1 : cut (n-1) = ((value F.n (n-1) : ℝ) + value F.n n)/2^150 := by
    unfold cut mid; rw [show n-1+1 = n by omega]; push_cast; rfl
  have c2 : cut n = ((value F.n n : ℝ) + value F.n (n+1))/2^150 := by
    unfold cut mid; push_cast; rfl
  rw [← hn] at r
  generalize value F.n n = V at *
  generalize value F.n (n+1) = V1 at *
  generalize value F.n (n-1) = V2 at *
  have s : (V:ℝ) + 2^24*V2 ≤ 2^24*V := by exact_mod_cast s
  have up : (V:ℝ) < V1 := by exact_mod_cast up
  have v0 : (0:ℝ) < V := by exact_mod_cast v0
  have top : (V:ℝ) ≤ 2^137 := by exact_mod_cast top
  generalize real a = x at *
  have x0 : 0 ≤ x := by rw [r]; positivity
  have x1 : x ≤ 1/2^12 := by
    rw [r]
    calc (V:ℝ)/2^149 ≤ 2^137/2^149 := by gcongr
      _ = _ := by norm_num
  have eV : (V:ℝ) = x*2^149 := by rw [r]; field_simp
  have a1 := arctan_lipschitz x 0
  rw [arctan_zero, _root_.sub_zero, _root_.sub_zero, abs_of_nonneg x0] at a1
  have a2 := arctan_series_pos x0 (by linarith) 1
  have one : ser 1 (x^2) = 1 := by unfold ser; simp
  rw [one, mul_one] at a2
  have cube : x^(2*1+1)/(2*((1:ℕ):ℝ)+1) ≤ x/(3*2^24) := by
    calc x^(2*1+1)/(2*((1:ℕ):ℝ)+1) = x*x^2/3 := by push_cast; ring
      _ ≤ x*(1/2^12)^2/3 := by gcongr
      _ = _ := by ring
  have a1 := abs_le.mp a1
  have a2 := abs_le.mp (a2.trans cube)
  have x00 : 0 < x := by rw [r]; positivity
  refine nearest_of_cuts n0 (by omega) ?_ ?_
  · rw [← hn, c1, div_lt_iff₀ (by positivity)]
    have : (arctan x)*2^150 ≥ (x - x/(3*2^24))*2^150 := by gcongr; linarith [a2.1]
    rw [eV] at s ⊢
    linarith
  · rw [← hn, c2, lt_div_iff₀ (by positivity)]
    have : (arctan x)*2^150 ≤ x*2^150 := by gcongr; exact a1.2
    rw [eV] at up ⊢
    linarith

theorem half_cuts : cut ((0x3fc90fdb#32 : BitVec 32).toNat - 1) = 26353589/2^24 ∧
    cut (0x3fc90fdb#32 : BitVec 32).toNat = 26353591/2^24 := by
  unfold cut
  rw [show mid ((0x3fc90fdb#32 : BitVec 32).toNat - 1) = 26353589*2^126 by decide +kernel,
    show mid (0x3fc90fdb#32 : BitVec 32).toNat = 26353591*2^126 by decide +kernel]
  push_cast
  constructor <;> norm_num

/-- Large inputs give `π/2`. -/
theorem large_nearest {x : ℝ} (h : 2^27 ≤ x) : Nearest (arctan x) 0x3fc90fdb#32 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h
  have p1 := Real.pi_gt_d20
  have i := arctan_inv_of_pos x0
  have l := (abs_le.mp (arctan_lipschitz x⁻¹ 0)).2
  have s : |x⁻¹ - 0| ≤ 1/2^27 := by
    rw [_root_.sub_zero, abs_of_nonneg (by positivity), ← one_div]; gcongr
  rw [arctan_zero, _root_.sub_zero, i] at l
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [half_cuts.1]; linarith
  · rw [half_cuts.2]; linarith [arctan_lt_pi_div_two x, Real.pi_lt_d20]

theorem half_pi_nearest : Nearest (π/2) 0x3fc90fdb#32 := by
  have p1 := Real.pi_gt_d20
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [half_cuts.1]; linarith
  · rw [half_cuts.2]; linarith [Real.pi_lt_d20]

/-- An entry of the table. -/
theorem table_nearest {l : List (BitVec 32)} (hl : l ∈ ASIF_HARD_ATAN) :
    Nearest (arctan (real (at1 l 0#32))) (at1 l 1#32) := by
  have t := List.all_eq_true.mp table_ok _ (List.mem_map_of_mem hl)
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at t
  obtain ⟨⟨t, lo⟩, hi⟩ := t
  have r := (real_code (a := at1 l 0#32) rfl rfl (by omega) (by omega)).1
  have ex := exact_near' one_scale ((at1 l 0#32).toNat/2^23) (show 0 < 2^23 + (at1 l 0#32).toNat%2^23 by omega)
  rw [one_mul, ← r] at ex
  exact nearest_inside t ex

/-- The result for `|x|`, and its sign. -/
theorem parts {x : BitVec 32} (f : x.toNat % 2^31 < 0x7f800000) (z : x.toNat % 2^31 ≠ 0) :
    ∃ y, Nearest (arctan (real (AsIf.Atan.mag x))) y ∧ as_if_atanf_cr x = AsIf.Atan.sign x ||| y := by
  have m := AsIf.Atan.mag_toNat x
  have fm : finite (AsIf.Atan.mag x) := by unfold finite; rw [F_sign, F_inf, m]; omega
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39800000 with s | s
  · refine ⟨AsIf.Atan.mag x, tiny_nearest (by omega) (by omega), ?_⟩
    rw [eq_tiny s]
    unfold AsIf.Atan.sign AsIf.Atan.mag
    rw [← BitVec.and_or_distrib_left, show (0x80000000#32 ||| 0x7fffffff#32 : BitVec 32) = BitVec.allOnes 32 by decide,
      BitVec.and_allOnes]
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x4d000000 with t | t
  · rcases eq_main s t with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · exact ⟨_, e ▸ table_nearest hl, r⟩
    · refine ⟨_, main_nearest fm (by omega) (by omega) fun c => n ?_, r⟩
      unfold table at c
      rw [List.map_map] at c
      obtain ⟨l, hl, e⟩ := List.mem_map.mp c
      exact List.mem_map.mpr ⟨l, hl, BitVec.eq_of_toNat_eq e⟩
  · refine ⟨_, large_nearest ?_, eq_large t f.le⟩
    have v := value_le.mpr t
    rw [show value F.n 0x4d000000 = 2^176 by decide +kernel, ← m] at v
    have v : (2:ℝ)^176 ≤ value F.n (AsIf.Atan.mag x).toNat := by exact_mod_cast v
    rw [real_of_code (by omega)]
    calc (2:ℝ)^27 = 2^176/2^149 := by norm_num
      _ ≤ _ := by gcongr

end AsIfReal.Atan

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

/-- **Every finite input.** A zero is returned with its sign. -/
theorem atanf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_atanf_cr x = x) ∨ Rounds (arctan (real x)) (as_if_atanf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.Atan.eq_tiny (by omega)⟩
    rw [m, z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at rm
    rw [sg, rm]; simp
  · right
    obtain ⟨y, n, e⟩ := Atan.parts f z
    have pos : 0 < arctan (real (AsIf.Atan.mag x)) := by
      apply arctan_pos.mpr
      have : 0 < value F.n (AsIf.Atan.mag x).toNat := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fun c => by
        have := (value_le (i := (AsIf.Atan.mag x).toNat) (j := 0)).mp c; omega)
      rw [rm]; positivity
    have r := rounds_flip pos n (AsIf.Sincos.neg? x)
    rw [e, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x,
      AsIf.Sincos.or_sign (by have := n.1; omega), sg]
    split at r <;> rename_i c
    · rwa [ite_eq_left c, arctan_neg]
    · rwa [ite_eq_right c]

/-- The infinities give the word nearest to `π/2`, with their sign. -/
theorem atanf_infinity : as_if_atanf_cr 0x7f800000#32 = 0x3fc90fdb#32 ∧
    as_if_atanf_cr 0xff800000#32 = 0xbfc90fdb#32 ∧ Nearest (π/2) 0x3fc90fdb#32 :=
  ⟨by decide +kernel, by decide +kernel, Atan.half_pi_nearest⟩

/-- A NaN gives the default NaN. -/
theorem atanf_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_atanf_cr x = 0x7fc00000#32 := by
  rw [AsIf.Atan.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

end AsIfReal
