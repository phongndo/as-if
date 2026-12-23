import AsIfReal.LgammaModel
import AsIfReal.StirlingPairs
import AsIfReal.BesselITight
import AsIf.MathCore.LgammaTwo

/-! `asif_lgamma_2_div_t t`: its error, and `t` times its polynomial against `log |Gamma (2+t)|`. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Lgamma AsIf.Sweep AsIf.Packed AsIf.Stirling AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma (ratioF ratioF_eq)
open AsIf.Cell (forceInts_eq)
open AsIfReal.BesselI (size_cast word_cast prod_part sum_part rat_le fit_mono fit_ok)
open AsIf.BesselI (nearStep argMax prodErr size wordRat)
open AsIf.Erf (ints wordsOk)
open AsIfReal.Erf (mul_le_abs)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The exact value of the scheme. -/
noncomputable def onR (q x : ℝ) : List DF → ℝ
  | [] => q
  | c::l => dv c + x*onR q x l

/-- `BesselI.sum_part` with the product first. -/
theorem sum_swap {c p : DF} {B T M R L w e E : ℝ} (c1 : finite c.hi) (c2 : finite c.lo) (G : Erf.Fit B p)
    (hp : |dv p - T| ≤ e/2^48) (hm : |dv c + T - M| ≤ R) (hL : |real c.lo| + (1+1/2^9)/2^24*B ≤ L)
    (hw : w = R + L + e/2^48) (sm : L ≤ 1/2^12*(|M| - w)) (big : |real c.hi| + B ≤ 2^60)
    (hE : E = e + (1+1/2^10)*(2*(|M| + w) + L*2^24)) :
    Ok (asif_df_add p c) ∧ |dv (asif_df_add p c) - (dv c + T)| ≤ E/2^48 ∧
      |real (asif_df_add p c).hi| ≤ (|M| + w + E/2^48)*(1+1/2^22) := by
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
  obtain ⟨o, s⟩ := Asin.df_add_real (r := p) (s := c) G.hi G.lo c1 c2 ((add_comm _ _).trans_le lows) (by
    rw [add_comm (real p.hi), ← hh]; exact sm.trans (mul_le_mul_of_nonneg_left dn (by norm_num))) (by
    exact ((add_comm _ _).trans_le (add_le_add le_rfl G.big)).trans (big.trans (by norm_num)))
  rw [add_comm (real p.hi), ← hh, add_comm (dv p)] at s
  have s : |dv (asif_df_add p c) - (dv c + dv p)| ≤ (1+1/2^10)*(2*(|M| + w) + L*2^24)/2^48 := by
    refine s.trans ?_
    rw [show 1/2^24*(1+1/2^10)*(2/2^24 * |h| + L) = (1+1/2^10)*(2 * |h| + L*2^24)/2^48 by ring]
    gcongr
  have v : |dv (asif_df_add p c) - (dv c + T)| ≤ E/2^48 := by
    have t := abs_add_le (dv (asif_df_add p c) - (dv c + dv p)) (dv p - T)
    rw [show dv (asif_df_add p c) - (dv c + dv p) + (dv p - T) = dv (asif_df_add p c) - (dv c + T) by ring] at t
    rw [hE, add_div]; linarith
  refine ⟨o, v, ?_⟩
  have k := (Rsqrt1p.ok_parts o).1
  have e0 : 0 ≤ e/2^48 := (abs_nonneg _).trans hp
  have b : |dv (asif_df_add p c)| ≤ |M| + w + E/2^48 := by
    have a1 := abs_add_le (dv (asif_df_add p c) - (dv c + T)) (dv c + T - M)
    have a2 := abs_add_le (dv (asif_df_add p c) - (dv c + T) + (dv c + T - M)) M
    rw [show dv (asif_df_add p c) - (dv c + T) + (dv c + T - M) + M = dv (asif_df_add p c) by ring] at a2
    linarith
  have b0 := (abs_nonneg _).trans b
  calc _ ≤ (1+1/2^23) * |dv (asif_df_add p c)| := k
    _ ≤ (1+1/2^23)*(|M| + w + E/2^48) := by gcongr
    _ ≤ _ := by rw [mul_comm]; gcongr <;> norm_num

/-- **Horner's scheme after a value `r` near `q`.** -/
theorem on_sound {μ δ : ℚ} {n : AsIf.BesselI.Near} {r u : DF} {q : ℝ} (hu : Erf.Fit (argMax:ℝ) u) (hy : |dv u - μ| ≤ δ) (o : Ok r) (hA : |real r.hi| ≤ n.A)
    (hE : |dv r - q| ≤ (n.E:ℝ)/2^48) (hm : |q - n.m| ≤ n.r) {l : List DF} (ok : (nearOn μ δ n l).1 = true) :
    Ok (evalOn r u l) ∧ |real (evalOn r u l).hi| ≤ ((nearOn μ δ n l).2.A : ℝ) ∧
      |dv (evalOn r u l) - onR q (dv u) l| ≤ ((nearOn μ δ n l).2.E : ℝ)/2^48 ∧
      |onR q (dv u) l - ((nearOn μ δ n l).2.m : ℝ)| ≤ ((nearOn μ δ n l).2.r : ℝ) := by
  have word {c : DF} (h : wordsOk c = true) : Ok c := by
    simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, natAbs_real h.2⟩
  induction l with
  | nil => exact ⟨o, hA, hE, hm⟩
  | cons c l ih =>
    simp only [nearOn, Bool.and_eq_true] at ok ⊢
    obtain ⟨ok, st⟩ := ok
    obtain ⟨o, hA, hE, hm⟩ := ih ok
    simp only [evalOn, onR]
    generalize nearOn μ δ n l = n at *
    generalize evalOn r u l = r at *
    generalize onR q (dv u) l = P at *
    obtain ⟨_b, ⟨m, r0, d', s, A, E⟩⟩ := n
    simp only [nearStep, Bool.and_eq_true, decide_eq_true_eq] at st hA hE hm ⊢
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
    have Pb : |P| ≤ |(m:ℝ)| + r0 := by linarith [abs_sub_abs_le_abs_sub P (m:ℝ)]
    obtain ⟨G, g⟩ := prod_part (fit_mono (fit_ok o) hA) hu x0 x1 hE yb
    have mid : |dv c + dv u*P - (dv c + μ*m)| ≤ |(μ:ℝ)| * r0 + δ*(|(m:ℝ)| + r0) := by
      have t := abs_add_le (μ*(P-m)) ((dv u-μ)*P)
      rw [show (μ:ℝ)*(P-m) + (dv u-μ)*P = dv c + dv u*P - (dv c + μ*m) by ring] at t
      exact t.trans (add_le_add (mul_le_abs le_rfl hm) (mul_le_abs hy Pb))
    obtain ⟨o', v, a⟩ := sum_swap wo.hi wo.lo G g mid le_rfl rfl sm c1 rfl
    exact ⟨o', a, v, mid⟩

/-! ### The words -/

theorem word_step {p h c : W} {t V e w e' w' : ℝ} (fp : finite p) (fh : finite h) (fc : finite c) (hp : |real p - V| ≤ e) (hV : |V| ≤ w)
    (ht : |t| ≤ 51/100) (hh : |real h - t| ≤ 1/2^24) (w1 : w ≤ 1) (e1 : e ≤ 1/2^24) (hc : |real c| + 51/100*w ≤ w') (c1 : w' ≤ 1)
    (E : 52/100*e + w/2^24 + 101/100/2^24*w' + 1/2^43 ≤ e') :
    finite (fmaf p h c) ∧ |real (fmaf p h c) - (real c + t*V)| ≤ e' ∧ |real c + t*V| ≤ w' := by
  have e0 := (abs_nonneg _).trans hp
  have w0 := (abs_nonneg _).trans hV
  have h1 : |real h| ≤ 52/100 := by
    have := abs_add_le (real h - t) t
    rw [sub_add_cancel] at this; norm_num at hh ⊢; linarith
  have d : |real p*real h - t*V| ≤ 52/100*e + w/2^24 := by
    have a := abs_add_le ((real p - V)*real h) ((real h - t)*V)
    rw [show (real p - V)*real h + (real h - t)*V = real p*real h - t*V by ring] at a
    have b := mul_le_abs hp h1
    have c := mul_le_abs hh hV
    linarith
  have v : |real c + t*V| ≤ w' := by
    have a := abs_add_le (real c) (t*V)
    have b := mul_le_abs ht hV
    linarith
  have s : |real p*real h + real c| ≤ w' + 1/2^20 := by
    have a := abs_add_le (real p*real h - t*V) (real c + t*V)
    rw [show real p*real h - t*V + (real c + t*V) = real p*real h + real c by ring] at a
    norm_num at e1 d ⊢; linarith
  have w'0 := (abs_nonneg _).trans v
  obtain ⟨f, g⟩ := fma_real fp fh fc (s.trans (by norm_num; linarith))
  refine ⟨f, ?_, v⟩
  have a := abs_add_le (real (fmaf p h c) - (real p*real h + real c)) (real p*real h - t*V)
  rw [show real (fmaf p h c) - (real p*real h + real c) + (real p*real h - t*V) = real (fmaf p h c) - (real c + t*V) by ring] at a
  norm_num at s g d E ⊢; linarith

/-- The value of the six words. -/
noncomputable def headR (t : ℝ) : ℝ := real 0xb71ea673#32 + t*(real 0x3693106f#32 + t*(real 0xb6047e66#32 + t*(real 0x35781c66#32 +
  t*(real 0xb51bfecc#32 + t*real 0x349381e3#32))))

theorem head_near {h : W} {t : ℝ} (fh : finite h) (ht : |t| ≤ 51/100) (hh : |real h - t| ≤ 1/2^24) :
    finite (headAt h) ∧ |real (headAt h) - headR t| ≤ 1/2^38 ∧ |headR t - (-95/10^7)| ≤ 35/10^7 := by
  have a := words_two
  simp only [W2, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.zip_nil_left, List.all_nil] at a
  have get {w : W} {c : ℚ} (h : 10^9*size (wordRat w - c/10^9) ≤ 1) : |real w - c/10^9| ≤ 1/10^9 := by
    have := rat_le h
    push_cast [size_cast, word_cast] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨⟨f0, b0⟩, ⟨f1, b1⟩, ⟨f2, b2⟩, ⟨f3, b3⟩, ⟨f4, b4⟩, ⟨f5, b5⟩, -⟩ := a
  have b0 := abs_le.mp (get b0)
  have b1 := abs_le.mp (get b1)
  have b2 := abs_le.mp (get b2)
  have b3 := abs_le.mp (get b3)
  have b4 := abs_le.mp (get b4)
  have b5 := abs_le.mp (get b5)
  push_cast at b0 b1 b2 b3 b4 b5
  have n0 : |real 0xb71ea673#32| ≤ 946/10^8 := by rw [abs_le]; constructor <;> linarith [b0.1, b0.2]
  have n1 : |real 0x3693106f#32| ≤ 439/10^8 := by rw [abs_le]; constructor <;> linarith [b1.1, b1.2]
  have n2 : |real 0xb6047e66#32| ≤ 198/10^8 := by rw [abs_le]; constructor <;> linarith [b2.1, b2.2]
  have n3 : |real 0x35781c66#32| ≤ 93/10^8 := by rw [abs_le]; constructor <;> linarith [b3.1, b3.2]
  have n4 : |real 0xb51bfecc#32| ≤ 59/10^8 := by rw [abs_le]; constructor <;> linarith [b4.1, b4.2]
  have n5 : |real 0x349381e3#32| ≤ 28/10^8 := by rw [abs_le]; constructor <;> linarith [b5.1, b5.2]
  obtain ⟨g, e, v⟩ := word_step (e := 0) (e' := 1/2^42) (w' := 74/10^8) f5 fh f4 (by simp) n5 ht hh (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨g, e, v⟩ := word_step (e' := 1/2^41) (w' := 131/10^8) g fh f3 e v ht hh (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨g, e, v⟩ := word_step (e' := 1/2^40) (w' := 265/10^8) g fh f2 e v ht hh (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨g, e, v⟩ := word_step (e' := 1/2^39) (w' := 575/10^8) g fh f1 e v ht hh (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨g', e', v'⟩ := word_step (e' := 1/2^38) (w' := 1240/10^8) g fh f0 e v ht hh (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  refine ⟨g', e', ?_⟩
  have m := abs_le.mp (mul_le_abs ht v)
  unfold headR
  rw [abs_le]; constructor <;> linarith [b0.1, b0.2, m.1, m.2]

/-! ### The function -/

/-- The polynomial. -/
noncomputable def P2 (t : ℝ) : ℝ := onR (headR t) t T2

theorem two_on {t : DF} (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) {μ δ low high : ℚ} (s : steadyOn μ δ low high = true) (n : |dv t - μ| ≤ δ) :
    Is (asif_lgamma_2_div_t t) (P2 (dv t)) (44/10/2^48) ∧ low ≤ P2 (dv t) ∧ P2 (dv t) ≤ high := by
  have p := Rsqrt1p.ok_parts o
  have hi : |real t.hi| ≤ 51/100 := p.1.trans (by norm_num at b ⊢; linarith)
  have hh : |real t.hi - dv t| ≤ 1/2^24 := by
    rw [show real t.hi - dv t = -real t.lo by unfold dv; ring, abs_neg]
    refine o.small.trans ?_
    norm_num at hi ⊢; linarith
  obtain ⟨g, e, v⟩ := head_near o.hi (b.trans (by norm_num)) hh
  have u : Erf.Fit (argMax:ℝ) t := fit_mono (fit_ok o) (by unfold argMax; push_cast; linarith)
  have z : finite (0#32 : W) ∧ real (0#32 : W) = 0 := by
    have : finite (0#32 : W) ∧ val (0#32 : W) = 0 := by unfold finite; decide +kernel
    exact ⟨this.1, by unfold real; rw [this.2]; simp⟩
  have ok : Ok ⟨headAt t.hi, 0#32⟩ := ⟨g, z.1, by rw [show real (DF.mk (headAt t.hi) 0#32).lo = 0 from z.2, abs_zero]; positivity⟩
  have d : dv ⟨headAt t.hi, 0#32⟩ = real (headAt t.hi) := by unfold dv; rw [show real (DF.mk (headAt t.hi) 0#32).lo = 0 from z.2, add_zero]
  unfold steadyOn at s
  simp only [Bool.and_eq_true, decide_eq_true_eq] at s
  obtain ⟨⟨⟨s, l⟩, h⟩, r⟩ := s
  obtain ⟨a, -, c, m⟩ := on_sound (q := headR (dv t)) u n ok (by
      have x := abs_le.mp e
      have y := abs_le.mp v
      unfold headNear; push_cast
      change |real (headAt t.hi)| ≤ _
      rw [abs_le]; constructor <;> norm_num at x y ⊢ <;> linarith [x.1, x.2, y.1, y.2])
    (by rw [d]; unfold headNear; exact e.trans (by norm_num)) (by unfold headNear; push_cast; exact v) s
  have l := rat_le l
  have h := rat_le h
  have r := rat_le r
  push_cast at l h r
  have m := abs_le.mp m
  refine ⟨⟨a, c.trans (div_le_div_of_nonneg_right r (by positivity))⟩, ?_, ?_⟩ <;> unfold P2 <;> linarith [m.1, m.2]

theorem two_near {t : DF} (o : Ok t) (b : |dv t| ≤ 1/2+1/2^20) :
    Is (asif_lgamma_2_div_t t) (P2 (dv t)) (44/10/2^48) ∧ 241/1000 ≤ P2 (dv t) ∧ P2 (dv t) ≤ 578/1000 := by
  have use {μ : ℚ} (s : steadyOn μ (1/8+1/2^20) (241/1000) (578/1000) = true) (n : |dv t - μ| ≤ 1/8+1/2^20) :
      Is (asif_lgamma_2_div_t t) (P2 (dv t)) (44/10/2^48) ∧ 241/1000 ≤ P2 (dv t) ∧ P2 (dv t) ≤ 578/1000 := by
    have := two_on o b s (by push_cast; exact n)
    push_cast at this; exact this
  have s := steady_on
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at s
  obtain ⟨s1, s2, s3, s4⟩ := s
  have b := abs_le.mp b
  rcases le_total (dv t) 0 with n | n
  · rcases le_total (dv t) (-1/4) with k | k
    · exact use s1 (by push_cast; rw [abs_le]; constructor <;> linarith [b.1])
    · exact use s2 (by push_cast; rw [abs_le]; constructor <;> linarith)
  · rcases le_total (dv t) (1/4) with k | k
    · exact use s3 (by push_cast; rw [abs_le]; constructor <;> linarith)
    · exact use s4 (by push_cast; rw [abs_le]; constructor <;> linarith [b.2])

/-! ### The distance from the function -/

theorem polyR_append (Q : ℕ) (x : ℝ) (l r : List ℤ) (q : ℝ) : polyR Q x (l ++ r) q = polyR Q x r (polyR Q x l q) := by
  induction l generalizing q with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, polyR, ih]

theorem polyR_ints (x : ℝ) (l : List DF) (w : List W) (q : ℝ) :
    polyR 149 x (ints (l ++ w.map fun c => ⟨c, 0#32⟩)).reverse q = onR (polyR 149 x (ints (w.map fun c => ⟨c, 0#32⟩)).reverse q) x l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.cons_append, ints, List.reverse_cons, polyR_append, ih, onR, polyR]
    unfold dv real; push_cast; ring

theorem R2_eq (x : ℝ) : polyR 149 x R2 0 = x*P2 x := by
  unfold R2 P2
  rw [polyR_append, polyR_ints x T2 W2]
  have h : polyR 149 x (ints (W2.map fun c => ⟨c, 0#32⟩)).reverse 0 = headR x := by
    have v : val (0#32 : W) = 0 := by decide +kernel
    simp only [W2, List.map_cons, List.map_nil, ints, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, polyR, headR, v]
    unfold real; push_cast; ring
  rw [h]; simp only [polyR]; push_cast; ring

/-- The model of `t*P2 t - log |Gamma (2+t)|`. -/
theorem gap_sound {P K n N H A : ℕ} (hP : P ≤ 139) {f : Model → Bool} (h : gapF P K n N H A f = true) : 0 < N ∧ ∃ m, f m = true ∧
    ∀ v : ℝ, |v| ≤ 1 → Near P m v ((((A:ℝ) + H*v)/N - 2)*P2 (((A:ℝ) + H*v)/N - 2) - lgam (((A:ℝ) + H*v)/N)) := by
  unfold gapF at h
  rw [ratioF_eq] at h
  simp only [forceInts_eq, forceInt_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  have N0 : (0:ℝ) < N := by exact_mod_cast h3
  obtain ⟨p, h, hp⟩ := poly_sound (p := ⟨[], 0⟩) (q := fun _ => 0) h3 (fun v _ => by simp [Near, ev]) h
  obtain ⟨y, h, hy⟩ := lgamF_sound (AsIfReal.Digamma.log_two (P := P)) hP h3 h2 (by rw [abs_of_nonneg (by omega)]; omega) h
  refine ⟨h3, _, h, fun v hv => ?_⟩
  have a := (hp v hv).axpy (-1) (hy v hv)
  rw [R2_eq] at a
  convert a using 1
  have e : (((A - (2*N : ℕ) : ℤ) : ℝ) + ((H:ℤ):ℝ)*v)/N = ((A:ℝ) + H*v)/N - 2 := by push_cast; field_simp; ring
  rw [e]; push_cast; ring

theorem near_top {P : ℕ} {m : Model} {v y : ℝ} (hv : |v| ≤ 1) (h : Near P m v y) : |y| ≤ (m.hi:ℝ)/2^P := by
  have p0 : (0:ℝ) < 2^P := by positivity
  have e : |y| * 2^P = |y*2^P| := by rw [abs_mul, abs_of_pos p0]
  rw [le_div_iff₀ p0, e]
  have a := abs_sub_abs_le_abs_sub (y*2^P) (ev m.c v)
  have b := ev_abs hv m.c
  unfold Near at h
  unfold Model.hi; push_cast; linarith

theorem apart_sound {P K n N tol : ℕ} {r : ℕ × ℕ} (hP : P ≤ 139) (h : AsIf.Lgamma.apart P K n N tol r = true) {x : ℝ}
    (l : (r.2:ℝ) - r.1 ≤ x*N) (u : x*N ≤ r.2 + r.1) : |(x-2)*P2 (x-2) - lgam x| ≤ tol/2^60*|x-2| := by
  obtain ⟨H, A⟩ := r
  unfold AsIf.Lgamma.apart at h
  obtain ⟨hN, m, h, near⟩ := gap_sound hP h
  dsimp only at h l u
  simp only [forceNat_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have H0 : (0:ℝ) ≤ H := by positivity
  obtain ⟨v, hv, e⟩ : ∃ v : ℝ, |v| ≤ 1 ∧ x*N = A + H*v := by
    rcases H0.eq_or_lt with z | z
    · exact ⟨0, by simp, by linarith⟩
    · refine ⟨(x*N - A)/H, ?_, by field_simp; ring⟩
      rw [abs_le, le_div_iff₀ z, div_le_iff₀ z]; constructor <;> linarith
  have e' : ((A:ℝ) + H*v)/N = x := by rw [← e]; field_simp
  have b := near_top hv (near v hv)
  rw [e'] at b
  obtain ⟨a, ha⟩ : ∃ a, a = ((A - (2*N : ℕ) : ℤ)).natAbs := ⟨_, rfl⟩
  rw [← ha] at h1 h2
  have aR : (a:ℝ) = |(A:ℝ) - 2*N| := by rw [ha, Nat.cast_natAbs]; push_cast; rfl
  have far : (a:ℝ) - H ≤ |x-2| * N := by
    have t := abs_sub_abs_le_abs_sub ((A:ℝ) - 2*N) (-(H*v))
    have hvb : |-((H:ℝ)*v)| ≤ H := by rw [abs_neg, abs_mul, abs_of_nonneg H0]; exact mul_le_of_le_one_right H0 hv
    have q : |x-2| * N = |(A:ℝ) - 2*N - -(H*v)| := by
      rw [← abs_of_pos N0, ← abs_mul, abs_of_pos N0]; congr 1; linarith
    rw [aR, q]; linarith
  have h2 : (m.hi:ℝ)*2^60*N ≤ tol*(a - H)*2^P := by
    have : ((m.hi*2^60*N : ℕ) : ℝ) ≤ ((tol*(a-H)*2^P : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub h1.le] at this; norm_num at this ⊢; linarith
  refine b.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have t0 : (0:ℝ) ≤ tol := by positivity
  have c : (tol:ℝ)*(a - H)*2^P ≤ tol*(|x-2| * N)*2^P := by gcongr
  have d : (m.hi:ℝ)*2^60*N ≤ tol * |x-2| * 2^P*N := by linarith
  exact le_of_mul_le_mul_right d N0

theorem around_sound {P K n N H tol : ℕ} (hP : P ≤ 139) (h : around P K n N H tol = true) {x : ℝ}
    (b : |x-2| * N ≤ H) : |(x-2)*P2 (x-2) - lgam x| ≤ tol/2^60*|x-2| + 1/2^78 := by
  unfold around at h
  obtain ⟨hN, m, h, near⟩ := gap_sound hP h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have H0 : (0:ℝ) < H := by exact_mod_cast h1
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (x-2)*N/H := ⟨_, rfl⟩
  have av : |v| = |x-2| * N/H := by rw [hv, abs_div, abs_mul, abs_of_pos N0, abs_of_pos H0]
  have v1 : |v| ≤ 1 := by rw [av, div_le_one H0]; exact b
  have e' : (((2*N : ℕ):ℝ) + H*v)/N = x := by rw [hv]; push_cast; field_simp; ring
  have q := near v v1
  rw [e'] at q
  have t : |(x-2)*P2 (x-2) - lgam x| * 2^P ≤ ((m.c.headD 0).natAbs + m.e : ℕ) + norm m.c.tail * |v| := by
    have a := abs_add_le (((x-2)*P2 (x-2) - lgam x)*2^P - ev m.c v) (ev m.c v)
    rw [sub_add_cancel, abs_mul, abs_of_pos (show (0:ℝ) < 2^P by positivity)] at a
    have c : |ev m.c v| ≤ ((m.c.headD 0).natAbs : ℝ) + norm m.c.tail * |v| := by
      cases m.c with
      | nil => simp [ev, Stirling.norm]
      | cons c l =>
        simp only [ev, List.headD_cons, List.tail_cons]
        refine (abs_add_le _ _).trans (add_le_add (by rw [Nat.cast_natAbs, Int.cast_abs]) ?_)
        rw [abs_mul, mul_comm]; gcongr; exact ev_abs v1 l
    unfold Near at q
    push_cast; linarith
  have h2 : (((m.c.headD 0).natAbs + m.e : ℕ) : ℝ)*2^78 ≤ 2^P := by exact_mod_cast h2
  have h3 : (norm m.c.tail:ℝ)*2^60*N ≤ tol*H*2^P := by exact_mod_cast h3
  have p0 : (0:ℝ) < 2^P := by positivity
  have s : (norm m.c.tail:ℝ) * |v| ≤ tol/2^60*|x-2| * 2^P := by
    rw [av, ← mul_div_assoc, div_le_iff₀ H0]
    have := mul_le_mul_of_nonneg_right h3 (abs_nonneg (x-2))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have u : (((m.c.headD 0).natAbs + m.e : ℕ) : ℝ) ≤ 1/2^78*2^P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  refine le_of_mul_le_mul_right ?_ p0
  rw [add_mul]; linarith

/-- **`t*P2 t` is `log |Gamma (2+t)|`** up to a small part of `t`. -/
theorem two_gap {t : ℝ} (b : |t| ≤ 1/2+1/2^20) : |t*P2 t - lgam (2+t)| ≤ 1000/2^60*|t| + 1/2^78 := by
  have s := apart_two
  simp only [Bool.and_eq_true] at s
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := s
  have q : (0:ℝ) ≤ 1/2^78 := by positivity
  have b := abs_le.mp b
  have use {r : ℕ × ℕ} (s : AsIf.Lgamma.apart 120 24 24 1024 1000 r = true) (l : (r.2:ℝ) - r.1 ≤ (2+t)*1024) (u : (2+t)*1024 ≤ r.2 + r.1) :
      |t*P2 t - lgam (2+t)| ≤ 1000/2^60*|t| + 1/2^78 := by
    have := apart_sound (by norm_num) s (x := 2+t) (by exact_mod_cast l) (by exact_mod_cast u)
    rw [add_sub_cancel_left] at this
    push_cast at this; linarith
  by_cases c : |t| ≤ 1/8
  · have := around_sound (by norm_num) around_two (x := 2+t) (by rw [add_sub_cancel_left]; push_cast; linarith)
    rw [add_sub_cancel_left] at this
    exact_mod_cast this
  rw [abs_le, not_and_or, not_le, not_le] at c
  rcases c with c | c
  · rcases le_total (-5/16) t with d | d
    · exact use s4 (by push_cast; linarith) (by push_cast; linarith)
    rcases le_total (-3/8) t with d' | d'
    · exact use s5 (by push_cast; linarith) (by push_cast; linarith)
    · exact use s6 (by push_cast; linarith [b.1]) (by push_cast; linarith)
  · rcases le_total t (5/16) with d | d
    · exact use s1 (by push_cast; linarith) (by push_cast; linarith)
    rcases le_total t (3/8) with d' | d'
    · exact use s2 (by push_cast; linarith) (by push_cast; linarith)
    · exact use s3 (by push_cast; linarith) (by push_cast; linarith [b.2])

end AsIfReal.Lgamma
