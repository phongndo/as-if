import AsIfReal.BesselINear
import AsIf.MathCore.BesselITight

/-!
The errors of the polynomials of `i0ef` and `i1ef` below 4 from the sizes of the partial sums, for the short ranges of
`AsIf/MathCore/BesselITight.lean`. `near_sound` holds for any table.
-/

namespace AsIfReal.BesselI
open Real
open AsIf AsIf.Erf AsIf.BesselI AsIf.MathCore AsIf.EFT.Lane Softsign AsIfReal.Erf

set_option maxRecDepth 10000

theorem size_cast (x : ℚ) : ((size x : ℚ) : ℝ) = |(x:ℝ)| := by
  unfold size
  split
  · rename_i h
    rw [abs_of_nonpos (by exact_mod_cast h)]; push_cast; rfl
  · rename_i h
    rw [abs_of_pos (by exact_mod_cast not_le.mp h)]

theorem word_cast (w : BitVec 32) : ((wordRat w : ℚ) : ℝ) = real w := by
  unfold wordRat real; push_cast; rfl

/-- A product with the argument `u`, whose value is `y`. -/
theorem prod_part {r u : DF} {A Q P E Y : ℝ} (F : Fit A r) (hu : Fit Q u) (lo : 1/2^60 ≤ A*Q) (hi : A*Q ≤ 2^60)
    (e : |dv r - P| ≤ E/2^48) (hy : |dv u| ≤ Y) : Fit (A*Q*(1+1/2^19)) (asif_df_mul r u) ∧
      |dv (asif_df_mul r u) - dv u*P| ≤ (E*Y + (6+1/2^4)*(A*Q))/2^48 := by
  obtain ⟨G, g⟩ := mul_fit F hu lo hi
  refine ⟨G, ?_⟩
  have t1 := mul_le_abs e hy
  have t2 := abs_add_le (dv (asif_df_mul r u) - dv r*dv u) ((dv r - P)*dv u)
  rw [show dv (asif_df_mul r u) - dv r*dv u + (dv r - P)*dv u = dv (asif_df_mul r u) - dv u*P by ring] at t2
  rw [show (E*Y + (6+1/2^4)*(A*Q))/2^48 = E/2^48*Y + (6+1/2^4)/2^48*(A*Q) by ring]
  linarith

/-- The sum with the next coefficient. `T` is the exact product and `M` is near the exact sum. -/
theorem sum_part {c p : DF} {B T M R L w e E : ℝ} (c1 : finite c.hi) (c2 : finite c.lo) (G : Fit B p)
    (hp : |dv p - T| ≤ e/2^48) (hm : |dv c + T - M| ≤ R) (hL : |real c.lo| + (1+1/2^9)/2^24*B ≤ L)
    (hw : w = R + L + e/2^48) (sm : L ≤ 1/2^12*(|M| - w)) (big : |real c.hi| + B ≤ 2^60)
    (hE : E = e + (1+1/2^10)*(2*(|M| + w) + L*2^24)) :
    Ok (asif_df_add c p) ∧ |dv (asif_df_add c p) - (dv c + T)| ≤ E/2^48 ∧
      |real (asif_df_add c p).hi| ≤ (|M| + w + E/2^48)*(1+1/2^22) := by
  obtain ⟨h, hh⟩ : ∃ h, h = real c.hi + real p.hi := ⟨_, rfl⟩
  have lows : |real c.lo| + |real p.lo| ≤ L := (add_le_add le_rfl G.small).trans hL
  have l1 := abs_le.mp (abs_add_le (real c.lo) (real p.lo) |>.trans lows)
  have p1 := abs_le.mp hp
  have m1 := abs_le.mp hm
  have dc : dv c = real c.hi + real c.lo := rfl
  have dp : dv p = real p.hi + real p.lo := rfl
  have d : |h - M| ≤ w := by
    rw [abs_le, hw, hh]; constructor <;> linarith [l1.1, l1.2, p1.1, p1.2, m1.1, m1.2]
  have up : |h| ≤ |M| + w := by linarith [abs_sub_abs_le_abs_sub h M]
  have dn : |M| - w ≤ |h| := by rw [abs_sub_comm] at d; linarith [abs_sub_abs_le_abs_sub M h]
  have L0 : 0 ≤ L := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans lows
  obtain ⟨o, s⟩ := Asin.df_add_real (r := c) (s := p) c1 c2 G.hi G.lo lows (by
    rw [← hh]; exact sm.trans (mul_le_mul_of_nonneg_left dn (by norm_num))) (by
    exact (add_le_add le_rfl G.big).trans (big.trans (by norm_num)))
  rw [← hh] at s
  have s : |dv (asif_df_add c p) - (dv c + dv p)| ≤ (1+1/2^10)*(2*(|M| + w) + L*2^24)/2^48 := by
    refine s.trans ?_
    rw [show 1/2^24*(1+1/2^10)*(2/2^24 * |h| + L) = (1+1/2^10)*(2 * |h| + L*2^24)/2^48 by ring]
    gcongr
  have v : |dv (asif_df_add c p) - (dv c + T)| ≤ E/2^48 := by
    have t := abs_add_le (dv (asif_df_add c p) - (dv c + dv p)) (dv p - T)
    rw [show dv (asif_df_add c p) - (dv c + dv p) + (dv p - T) = dv (asif_df_add c p) - (dv c + T) by ring] at t
    rw [hE, add_div]; linarith
  refine ⟨o, v, ?_⟩
  have k := (Rsqrt1p.ok_parts o).1
  have e0 : 0 ≤ e/2^48 := (abs_nonneg _).trans hp
  have b : |dv (asif_df_add c p)| ≤ |M| + w + E/2^48 := by
    have a1 := abs_add_le (dv (asif_df_add c p) - (dv c + T)) (dv c + T - M)
    have a2 := abs_add_le (dv (asif_df_add c p) - (dv c + T) + (dv c + T - M)) M
    rw [show dv (asif_df_add c p) - (dv c + T) + (dv c + T - M) + M = dv (asif_df_add c p) by ring] at a2
    linarith
  have b0 := (abs_nonneg _).trans b
  calc _ ≤ (1+1/2^23) * |dv (asif_df_add c p)| := k
    _ ≤ (1+1/2^23)*(|M| + w + E/2^48) := by gcongr
    _ ≤ _ := by rw [mul_comm]; gcongr <;> norm_num

/-- **Horner's scheme near `μ`.** `y` is the value of the code's argument and `z` another number near `μ`. -/
theorem near_sound {μ δ : ℚ} {u : DF} {z : ℝ} (hu : Fit (argMax:ℝ) u) (hy : |dv u - μ| ≤ δ) (hz : |z - μ| ≤ δ) {l : List DF}
    (ok : (BesselI.near μ δ l).1 = true) :
    Ok (evalT l u) ∧ |real (evalT l u).hi| ≤ ((BesselI.near μ δ l).2.A : ℝ) ∧
      |dv (evalT l u) - Erf.poly l (dv u)| ≤ ((BesselI.near μ δ l).2.E : ℝ)/2^48 ∧
      |Erf.poly l (dv u) - ((BesselI.near μ δ l).2.m : ℝ)| ≤ ((BesselI.near μ δ l).2.r : ℝ) ∧
      ∃ q : ℝ, |q - ((BesselI.near μ δ l).2.d : ℝ)| ≤ ((BesselI.near μ δ l).2.s : ℝ) ∧
        Erf.poly l (dv u) - Erf.poly l z = (dv u - z)*q := by
  have word {c : DF} (h : wordsOk c = true) : Ok c := by
    simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, natAbs_real h.2⟩
  have dc (c : DF) : ((wordRat c.hi + wordRat c.lo : ℚ) : ℝ) = dv c := by
    push_cast; rw [word_cast, word_cast]; rfl
  induction l with
  | nil => simp only [BesselI.near] at ok; exact absurd ok (by simp)
  | cons c l ih =>
    cases l with
    | nil =>
      simp only [BesselI.near] at ok ⊢
      have v : evalT [c] u = c := rfl
      have p (x : ℝ) : Erf.poly [c] x = dv c := by simp [Erf.poly]
      rw [v, p, p, dc, size_cast, word_cast, Rat.cast_zero, zero_div, _root_.sub_self, abs_zero]
      exact ⟨word ok, le_rfl, le_rfl, le_rfl, 0, by simp, by simp⟩
    | cons d l =>
      simp only [BesselI.near, Bool.and_eq_true] at ok ⊢
      obtain ⟨ok, st⟩ := ok
      obtain ⟨o, hA, hE, hm, q, hq, eq⟩ := ih ok
      have ev : evalT (c::d::l) u = asif_df_add c (asif_df_mul (evalT (d::l) u) u) := rfl
      have ep (x : ℝ) : Erf.poly (c::d::l) x = dv c + x*Erf.poly (d::l) x := rfl
      rw [ev, ep, ep]
      generalize BesselI.near μ δ (d::l) = n at *
      generalize evalT (d::l) u = r at *
      generalize Erf.poly (d::l) (dv u) = P at *
      generalize Erf.poly (d::l) z = P' at *
      obtain ⟨_b, ⟨m, r0, d', s, A, E⟩⟩ := n
      simp only [nearStep, Bool.and_eq_true, decide_eq_true_eq] at st hA hE hm hq ⊢
      obtain ⟨⟨⟨⟨⟨w, δ0⟩, x0⟩, x1⟩, c1⟩, sm⟩ := st
      have wo := word w
      have δ0 : (0:ℝ) ≤ δ := by exact_mod_cast δ0
      have x0 := rat_le x0
      have x1 := rat_le x1
      have c1 := rat_le c1
      have sm := rat_le sm
      push_cast [size_cast, word_cast, prodErr] at x0 x1 c1 sm ⊢
      rw [← show dv c = real c.hi + real c.lo from rfl] at *
      have yb : |dv u| ≤ |(μ:ℝ)| + δ := by linarith [abs_sub_abs_le_abs_sub (dv u) (μ:ℝ)]
      have zb : |z| ≤ |(μ:ℝ)| + δ := by linarith [abs_sub_abs_le_abs_sub z (μ:ℝ)]
      have Pb : |P| ≤ |(m:ℝ)| + r0 := by linarith [abs_sub_abs_le_abs_sub P (m:ℝ)]
      have qb : |q| ≤ |(d':ℝ)| + s := by linarith [abs_sub_abs_le_abs_sub q (d':ℝ)]
      obtain ⟨G, g⟩ := prod_part (fit_mono (fit_ok o) hA) hu x0 x1 hE yb
      have mid : |dv c + dv u*P - (dv c + μ*m)| ≤ |(μ:ℝ)| * r0 + δ*(|(m:ℝ)| + r0) := by
        have t := abs_add_le (μ*(P-m)) ((dv u-μ)*P)
        rw [show (μ:ℝ)*(P-m) + (dv u-μ)*P = dv c + dv u*P - (dv c + μ*m) by ring] at t
        exact t.trans (add_le_add (mul_le_abs le_rfl hm) (mul_le_abs hy Pb))
      obtain ⟨o', v, a⟩ := sum_part wo.hi wo.lo G g mid le_rfl rfl sm c1 rfl
      refine ⟨o', a, v, mid, P + z*q, ?_, ?_⟩
      · have t1 := abs_add_le (P - m) (μ*(q-d') + (z-μ)*q)
        have t2 := abs_add_le (μ*(q-d')) ((z-μ)*q)
        have t3 := mul_le_abs (le_refl |(μ:ℝ)|) hq
        have t4 := mul_le_abs hz qb
        rw [show P - m + (μ*(q-d') + (z-μ)*q) = P + z*q - (m + μ*d') by ring] at t1
        linarith
      · linear_combination z*eq

/-! ### The argument, and the polynomials -/

/-- `addf_fit` for a sum that does not cancel. -/
theorem addf_large {r : DF} {q : BitVec 32} {A C : ℝ} (o : Ok r) (hA : |real r.hi| ≤ A) (fq : finite q)
    (hC : |dv r + real q| ≤ C) (C0 : 1/2^20 ≤ C) (C1 : C ≤ 2^40) (AC : A ≤ 8*C) (big : 1/2^10*(C+A) ≤ |dv r + real q|) :
    |dv (asif_df_add_f r q) - (dv r + real q)| ≤ (1+1/2^7)/2^48*(C+A) := by
  have s := o.small
  have r0 := abs_nonneg (real r.hi)
  have qa : |real q| ≤ C + (1+1/2^24)*A := by
    have t := abs_sub (dv r + real q) (dv r)
    rw [add_sub_cancel_left] at t
    have t2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨oS, eS⟩ := two_real o.hi fq (by norm_num [-abs_nonneg] at *; linarith)
  have qS := oS.small
  have aS : |dv (asif_df_2sum r.hi q)| ≤ C + 1/2^24*A := by
    have t := abs_sub (dv r + real q) (real r.lo)
    rw [show dv r + real q - real r.lo = real r.hi + real q by unfold dv; ring, ← eS] at t
    norm_num [-abs_nonneg] at *; linarith
  have p := (Rsqrt1p.ok_parts oS).1
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have e0 : dv r + real q = real S.hi + (real S.lo + real r.lo) := by
    have : dv r + real q = dv S + real r.lo := by rw [eS]; unfold dv; ring
    rw [this]; unfold dv; ring
  have tl := abs_add_le (real S.lo) (real r.lo)
  have tt := abs_add_le (real S.hi) (real S.lo + real r.lo)
  obtain ⟨fl, el⟩ := add_real oS.lo o.lo (by norm_num [-abs_nonneg] at *; linarith)
  have nl := abs_near el
  generalize fadd S.lo r.lo = l at *
  have S0 := abs_nonneg (real S.hi)
  have ll : |real l| ≤ (1+1/2^8)/2^24*(C+A) := by norm_num [-abs_nonneg] at *; linarith
  have A0 : 0 ≤ A := r0.trans hA
  obtain ⟨-, c⟩ := join_wide (X := C) (Y := (1+1/2^8)/2^24*(C+A)) oS.hi fl
    (by norm_num [-abs_nonneg] at *; linarith) ll (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num at *; linarith) (by norm_num at *; linarith)
  rw [e0] at big ⊢
  rcases c with c | ⟨c, -⟩
  · rw [c, show real S.hi + real l - (real S.hi + (real S.lo + real r.lo)) = real l - (real S.lo + real r.lo) by ring]
    norm_num [-abs_nonneg] at *; linarith
  · exfalso
    clear hC qa eS e0 aS p
    norm_num [-abs_nonneg] at *; linarith

/-- `near_arg` for arguments up to `b ≤ 2`. -/
theorem near_arg2 {a : BitVec 32} {b : ℝ} (fa : finite a) (lo : 1/2^40 ≤ real a) (hb : real a ≤ b) (b2 : b ≤ 2) :
    |dv (nearArg a) - (real a^2/8 - 1)| ≤ ((b^2+8001/1000)*(1008/1000)/8+2016/1000)/2^48 := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have sq : real a*real a ≤ b^2 := by rw [pow_two]; exact mul_le_mul hb hb x0.le (x0.le.trans hb)
  have b4 : b^2 ≤ 4 := by nlinarith
  have sq0 : 0 < real a*real a := by positivity
  generalize b^2 = B at *
  have fm := (mul_real fa fa (by rw [abs_of_pos sq0]; exact sq.trans (b4.trans (by norm_num)))).1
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
  have f8 : finite (fneg 0x41000000#32) := by unfold finite; decide +kernel
  have k1 : |real t.hi| ≤ B*(1+1/2^23) := k.trans (by rw [mul_comm]; gcongr)
  have s8 : |dv t + real (fneg 0x41000000#32)| ≤ 8 := by rw [e, r8, abs_le]; constructor <;> linarith
  obtain ⟨F, -⟩ := addf_fit (A := 16*(1+1/2^23)) (C := 8) (E := 24.001) o (k1.trans (by norm_num at *; linarith)) f8
    s8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [r8]; norm_num)
  have e1 := addf_large (C := 8) o k1 f8 s8 (by norm_num) (by norm_num) (by norm_num at *; linarith) (by
    rw [e, r8, abs_of_neg (by linarith)]; norm_num at *; linarith)
  rw [e, r8] at e1
  generalize asif_df_add_f t (fneg 0x41000000#32) = w at *
  obtain ⟨-, e2⟩ := mulf_fit (q := 0x3e000000#32) (Q := 1/8) F (by unfold finite; decide +kernel) (by rw [r1]; norm_num)
    (by norm_num) (by norm_num)
  rw [r1] at e2
  obtain ⟨a1, a2⟩ := abs_le.mp e1
  obtain ⟨b1, b2⟩ := abs_le.mp e2
  rw [pow_two, abs_le]; constructor <;> norm_num at * <;> linarith

theorem expLow_le {a : ℚ} (h : 0 ≤ a) : ((expLow a : ℚ) : ℝ) ≤ exp a := by
  have h : (0:ℝ) ≤ a := by exact_mod_cast h
  have s := Real.sum_le_exp_of_nonneg h 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at s
  unfold expLow; push_cast
  refine (le_of_eq ?_).trans s
  ring

/-- What the checks of a span give for a table `T` of the function `f`. -/
theorem span_near {s : Span} {T : List DF} {f : ℝ} {a : BitVec 32} (rng : s.range = true) (ok : (s.near T).1 = true)
    (com : s.common (s.near T).2 = true) (fa : finite a) (lo : 1/2^40 ≤ real a) (h1 : (s.a:ℝ) ≤ real a) (h2 : real a ≤ s.b)
    (tab : |Erf.poly T (real a^2/8-1) - f| ≤ 0.64/2^48) :
    Fit ((s.near T).2.A : ℝ) (evalT T (nearArg a)) ∧ |dv (evalT T (nearArg a)) - f| ≤ (s.dist (s.near T).2 : ℝ)/2^48 ∧
      f ≤ (Span.top (s.near T).2 : ℝ) ∧ ((s.near T).2.A : ℝ) ≤ 498*f ∧ (s.dist (s.near T).2 : ℝ) ≤ 97*((s.near T).2.A : ℝ) ∧
      (1:ℝ)/2^10 ≤ ((s.near T).2.A : ℝ) ∧ ((s.near T).2.A : ℝ) ≤ 2^7 := by
  simp only [Span.range, Bool.and_eq_true, decide_eq_true_eq] at rng
  obtain ⟨⟨⟨⟨a0, ab⟩, b4⟩, -⟩, -⟩ := rng
  have a0 : (0:ℝ) ≤ s.a := by exact_mod_cast a0
  have b4 : (s.b:ℝ) ≤ 4 := by exact_mod_cast b4
  have x0 : 0 ≤ real a := a0.trans h1
  obtain ⟨Fu, eu⟩ := near_arg fa lo (h2.trans b4)
  have arg : |dv (nearArg a) - (real a^2/8-1)| ≤ (s.arg:ℝ)/2^48 := by
    unfold Span.arg
    split
    · rename_i h
      have h : (s.b:ℝ) ≤ 2 := by exact_mod_cast h
      exact (near_arg2 fa lo h2 h).trans (le_of_eq (by push_cast; ring))
    · exact eu.trans (le_of_eq (by norm_num))
  have sq1 : (s.a:ℝ)^2 ≤ real a^2 := by gcongr
  have sq2 : real a^2 ≤ (s.b:ℝ)^2 := by gcongr
  have mid : |real a^2/8-1 - (((s.a^2/8-1+(s.b^2/8-1))/2 : ℚ) : ℝ)| ≤ ((s.b:ℝ)^2/8-(s.a:ℝ)^2/8)/2 := by
    push_cast; rw [abs_le]; constructor <;> linarith
  have wide : (((s.b^2/8-s.a^2/8)/2+1/2^20 : ℚ) : ℝ) = ((s.b:ℝ)^2/8-(s.a:ℝ)^2/8)/2 + 1/2^20 := by push_cast; ring
  have Fu : Fit (argMax:ℝ) (nearArg a) := fit_mono Fu (by unfold argMax; push_cast; norm_num)
  obtain ⟨o, hA, hE, hm, q, hq, eq⟩ := near_sound (u := nearArg a) (z := real a^2/8-1) Fu (by
      rw [wide]
      have t := abs_sub_le (dv (nearArg a)) (real a^2/8-1) (((s.a^2/8-1+(s.b^2/8-1))/2 : ℚ) : ℝ)
      have : (5.06:ℝ)/2^48 ≤ 1/2^20 := by norm_num
      linarith) (by rw [wide]; exact mid.trans (by linarith [show (0:ℝ) < 1/2^20 by positivity])) ok
  change |_| ≤ ((s.near T).2.A : ℝ) at hA
  change |_| ≤ ((s.near T).2.E : ℝ)/2^48 at hE
  change |_ - ((s.near T).2.m : ℝ)| ≤ ((s.near T).2.r : ℝ) at hm
  change |_ - ((s.near T).2.d : ℝ)| ≤ ((s.near T).2.s : ℝ) at hq
  generalize (s.near T).2 = n at *
  simp only [Span.common, Bool.and_eq_true, decide_eq_true_eq] at com
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := com
  have k1 := rat_le k1
  have k2 := rat_le k2
  have k3 := rat_le k3
  have k4 := rat_le k4
  have dist : ((s.dist n : ℚ) : ℝ) = n.E + (|(n.d:ℝ)| + n.s)*s.arg + 65/100 := by
    unfold Span.dist; push_cast; rw [size_cast]
  have top : ((Span.top n : ℚ) : ℝ) = n.m + n.r + 1/2^30 := by unfold Span.top; push_cast; rfl
  rw [dist] at k2 ⊢
  rw [top]
  push_cast at k1 k2 k3 k4
  have qb : |q| ≤ |(n.d:ℝ)| + n.s := by linarith [abs_sub_abs_le_abs_sub q (n.d:ℝ)]
  have E0 : 0 ≤ (n.E:ℝ)/2^48 := (abs_nonneg _).trans hE
  have E0 : 0 ≤ (n.E:ℝ) := by
    by_contra h
    exact absurd E0 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp h) (by positivity)))
  have t := mul_le_abs arg qb
  rw [← eq, div_mul_eq_mul_div, mul_comm (s.arg:ℝ)] at t
  generalize (|(n.d:ℝ)| + n.s)*(s.arg:ℝ) = D at *
  have D1 : D ≤ 97*2^7 := by linarith
  obtain ⟨t1, t2⟩ := abs_le.mp t
  obtain ⟨u1, u2⟩ := abs_le.mp tab
  obtain ⟨v1, v2⟩ := abs_le.mp hE
  obtain ⟨w1, w2⟩ := abs_le.mp hm
  have D2 : D/2^48 ≤ 97*2^7/2^48 := by gcongr
  have small : (97:ℝ)*2^7/2^48 + 0.64/2^48 ≤ 1/2^30 := by norm_num
  have sum : ((n.E:ℝ) + D + 65/100)/2^48 = n.E/2^48 + D/2^48 + 65/100/2^48 := by ring
  have last : (0.64:ℝ)/2^48 ≤ 65/100/2^48 := by norm_num
  refine ⟨fit_mono (fit_ok o) hA, ?_, by linarith, by linarith, k2, k3, k4⟩
  rw [sum, abs_le]
  constructor <;> linarith

/-- The polynomials for `I_0 x` and `I_1 x/x` on a span. -/
theorem span_values {k : ℕ} {s : Span} (mem : (k, s) ∈ spans) {a : BitVec 32} (fa : finite a) (lo : 1/2^40 ≤ real a)
    (h1 : (s.a:ℝ) ≤ real a) (h2 : real a ≤ s.b) :
    (∃ A D V : ℝ, Fit A (evalT T04 (nearArg a)) ∧ |dv (evalT T04 (nearArg a)) - besselI 0 (real a)| ≤ D/2^48 ∧
      besselI 0 (real a) ≤ V ∧ A ≤ 498*besselI 0 (real a) ∧ D ≤ 97*A ∧ 1/2^10 ≤ A ∧ A ≤ 2^7 ∧
      1001/1000*D + 61/10*A + (17+5*2^s.e)*V ≤ s.B0*exp s.a) ∧
    ∃ A D V : ℝ, Fit A (evalT U04 (nearArg a)) ∧ |dv (evalT U04 (nearArg a)) - F 1 (real a^2/4)/2| ≤ D/2^48 ∧
      F 1 (real a^2/4)/2 ≤ V ∧ A ≤ 498*(F 1 (real a^2/4)/2) ∧ D ≤ 97*A ∧ 1/2^10 ≤ A ∧ A ≤ 2^7 ∧
      1001/1000*(D+202/100*A) + 611/100*A + (17+5*2^s.e)*V ≤ s.B1*exp s.a := by
  have rng := List.all_eq_true.mp spans_range _ mem
  have c0 := List.all_eq_true.mp spans_ok0 _ mem
  have c1 := List.all_eq_true.mp spans_ok1 _ mem
  dsimp only at rng c0 c1
  have b4 : (0:ℚ) ≤ s.a ∧ s.b ≤ 4 := by
    simp only [Span.range, Bool.and_eq_true, decide_eq_true_eq] at rng
    exact ⟨rng.1.1.1.1, rng.1.1.2⟩
  have x4 : real a ≤ 4 := h2.trans (by exact_mod_cast b4.2)
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have ex := expLow_le b4.1
  obtain ⟨t0, t1⟩ := near_table (u := real a^2/8-1) (by rw [abs_le]; constructor <;> nlinarith)
  rw [show 2*(real a^2/8-1+1) = real a^2/4 by ring] at t0 t1
  have i0 : besselI 0 (real a) = F 0 (real a^2/4) := by rw [besselI_eq, pow_zero, one_mul]
  simp only [Span.ok0, Span.ok1, Bool.and_eq_true, decide_eq_true_eq] at c0 c1
  obtain ⟨⟨o0, m0⟩, r0⟩ := c0
  obtain ⟨⟨o1, m1⟩, r1⟩ := c1
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := span_near rng o0 m0 fa lo h1 h2 t0
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := span_near rng o1 m1 fa lo h1 h2 (t1.trans (by norm_num))
  have r0 := rat_le r0
  have r1 := rat_le r1
  push_cast at r0 r1
  rw [i0]
  exact ⟨⟨_, _, _, p1, p2, p3, p4, p5, p6, p7, r0.trans (mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg _))⟩,
    _, _, _, q1, q2, q3, q4, q5, q6, q7, r1.trans (mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg _))⟩

end AsIfReal.BesselI
