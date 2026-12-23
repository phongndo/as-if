import AsIfReal.LgammaRange

/-! From a sweep over the fractions of a binade below `-1/2` to the results of the code. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma (Plane Marks word listed withLog)
open AsIf.Trigamma (slices)
open AsIfReal.Trigamma (slices_sound)
open AsIfReal.Digamma (Arg mag mag_pos mag_ge mag_lt mag_form spot word_nat word_mod word_fin word_neg word_form left_arg listed_cases rounds_sum)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {c i s k n o p r m f0 f1 g : ℕ} {hard : List ℕ} {cuts : Marks} {x : AsIf.MathCore.W} {y : DF} {X : ℝ}

/-- `(58*C + s*|S| + k)/2^48` covers the error in binade `c`. -/
def laneOk (c s k : ℕ) : Bool := Nat.ble s 64 &&
  ((Nat.beq c 63 && Nat.ble 30 s && Nat.ble 1 k) || (Nat.beq c 64 && Nat.ble 30 s && Nat.ble 30 k) || (Nat.beq c 65 && Nat.ble 18 s && Nat.ble 42 k) ||
  (Nat.beq c 66 && Nat.ble 18 s && Nat.ble 66 k) || (Nat.beq c 67 && Nat.ble 56 s && Nat.ble 72 k) ||
  (decide (68 ≤ c) && Nat.ble 32 s && Nat.ble 1 k && Nat.ble 300000 ((s-32)*(6931*(c-64)-10320))))

/-- The high word of an argument is next to it. -/
theorem Arg.word_low (h : Arg X y) {q : ℝ} (q0 : 0 < q) {n : ℤ} (e : q*2^149 = n) (l : q*(1+1/2^24) < X) : n < val y.hi := by
  by_contra g
  have a := (le_val (w := y.hi) e).mpr (not_lt.mp g)
  have b := abs_le.mp h.near
  have X0 : 0 < X := lt_trans (by positivity) l
  rcases le_total 0 (real y.hi) with s | s
  · rw [abs_of_nonneg s] at b
    have : real y.hi*(1+1/2^24) ≤ q*(1+1/2^24) := by gcongr
    linarith [b.2]
  · rw [abs_of_nonpos s] at b
    norm_num at *; linarith [b.2]

theorem Arg.word_high (h : Arg X y) {q : ℝ} (q0 : 0 < q) {n : ℤ} (e : q*2^149 = n) (l : X < q*(1-1/2^24)) : val y.hi < n := by
  by_contra g
  have a := (ge_val (w := y.hi) e).mpr (not_lt.mp g)
  have b := abs_le.mp h.near
  rw [abs_of_pos (lt_of_lt_of_le q0 a)] at b
  have : q*(1-1/2^24) ≤ real y.hi*(1-1/2^24) := mul_le_mul_of_nonneg_right a (by norm_num)
  linarith [b.1]

theorem lgam_top (h : 2 ≤ X) (u : X ≤ 2^23+1) : lgam X ≤ 2^40 := by
  have p : 0 < X := by linarith
  have a := abs_le.mp (ser_small (x := X) (by linarith))
  have b := root_size
  have t : 1/(11*X) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have l0 : 0 ≤ log X := Real.log_nonneg (by linarith)
  have l1 : log X ≤ 24 := by
    have e := Real.log_le_log p (show X ≤ 2^24 by lgam_lin)
    rw [Real.log_pow] at e
    have := Real.log_two_lt_d9
    push_cast at e; linarith
  have q : X*log X ≤ (2^23+1)*24 := by gcongr
  have e : (X - 1/2)*log X = X*log X - log X/2 := by ring
  rw [e] at a
  norm_num at *; linarith [a.2, b.2]

/-- **The error below `-1/2`.** -/
theorem cost_lane (w : laneOk c s k = true) (c1 : c < 87) (hi : i < 2^23) (ni : ∀ n : ℤ, mag c i ≠ n) (two : c = 63 → 2 ≤ i) :
    finite (AsIf.Lgamma.left (word true c i)).hi ∧ finite (AsIf.Lgamma.left (word true c i)).lo ∧
      |dv (AsIf.Lgamma.left (word true c i)) - lgam (-mag c i)| ≤ (58*gap (mag c i) + s*|lgam (1 + mag c i)| + k)/2^48 := by
  have w' : s ≤ 64 ∧ ((c = 63 ∧ 30 ≤ s ∧ 1 ≤ k) ∨ (c = 64 ∧ 30 ≤ s ∧ 30 ≤ k) ∨ (c = 65 ∧ 18 ≤ s ∧ 42 ≤ k) ∨ (c = 66 ∧ 18 ≤ s ∧ 66 ≤ k) ∨
      (c = 67 ∧ 56 ≤ s ∧ 72 ≤ k) ∨ (68 ≤ c ∧ 32 ≤ s ∧ 1 ≤ k ∧ 300000 ≤ (s-32)*(6931*(c-64)-10320))) := by
    simpa only [laneOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq, or_assoc, and_assoc] using w
  obtain ⟨s1, w⟩ := w'
  have c0 : 63 ≤ c := by omega
  have f := word_fin (neg := true) (b := c) (by omega) hi
  have v := word_neg (b := c) (by omega) hi
  have v' : -real (word true c i) = mag c i := by rw [v, neg_neg]
  have m0 : 1/2 ≤ mag c i := le_trans (by norm_num) (mag_ge (n := 63) c0)
  have m1 : mag c i < 2^23 := lt_of_lt_of_le (mag_lt (n := 87) hi c1) (by norm_num)
  obtain ⟨A, -⟩ := left_arg f (by rw [v']; linarith) (by rw [v']; exact m1)
  rw [v'] at A
  have fin {s' k' : ℕ} (h : Cost (asif_lgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg (word true c i)))) (1 + mag c i) s' k')
      (size : k' = 0 ∧ |lgam (1 + mag c i)| ≤ 1 ∨ k' ≤ 100 ∧ 2 ≤ 1 + mag c i ∧ 1/25 ≤ lgam (1 + mag c i)) (hs : s' + 4 ≤ s) (hk : k' + 1 ≤ k) :
      finite (AsIf.Lgamma.left (word true c i)).hi ∧ finite (AsIf.Lgamma.left (word true c i)).lo ∧
        |dv (AsIf.Lgamma.left (word true c i)) - lgam (-mag c i)| ≤ (58*gap (mag c i) + s*|lgam (1 + mag c i)| + k)/2^48 := by
    have q := abs_nonneg (lgam (1 + mag c i))
    have t := cost_left f (s := s') (k := k') (by rw [v']; exact m0) (by rw [v']; exact m1) (by rw [v']; exact ni) (by rw [v']; exact h) (by omega)
      (by
        rw [v']
        rcases size with ⟨rfl, -⟩ | ⟨k1, -, l⟩
        · rw [Nat.cast_zero]; positivity
        · have : (k':ℝ) ≤ 100 := by exact_mod_cast k1
          rw [abs_of_pos (by linarith)]; norm_num; linarith)
      (by
        rw [v']
        rcases size with ⟨-, l⟩ | ⟨-, l, l'⟩
        · exact l.trans (by norm_num)
        · rw [abs_of_pos (by linarith)]; exact lgam_top l (by linarith))
    rw [v'] at t
    rw [v] at t
    refine ⟨t.1, t.2.1, t.2.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    have hs : (s':ℝ) + 4 ≤ s := by exact_mod_cast hs
    have hk : (k':ℝ) + 1 ≤ k := by exact_mod_cast hk
    have : ((s':ℝ)+4)*|lgam (1 + mag c i)| ≤ s*|lgam (1 + mag c i)| := by gcongr
    linarith
  have hi' : (i:ℝ) + 1 ≤ 2^23 := by exact_mod_cast hi
  have n0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  -- Between 3 and 10.
  have up {n k' : ℕ} (l : 3 ≤ 1 + mag c i) (u : 1 + mag c i < (n + 5/2)*(1-1/2^24)) (u' : val (asif_df_2sum 0x3f800000#32 (fneg (word true c i))).hi < 10*2^149)
      (hk : 603*n + 2200 ≤ 100*k') (k1 : k' ≤ 100) (hs : 18 ≤ s) (hk' : k' + 1 ≤ k) := by
    obtain ⟨h, g⟩ := cost_upper (k := k') A (Arg.word_low A (q := 5/2) (by norm_num) (by push_cast; norm_num) (by lgam_lin)) u'
      (Arg.word_high A (q := n + 5/2) (n := (2*n+5)*2^148) (by positivity) (by push_cast; ring) u) (by
        have : ((603*n + 2200 : ℕ):ℝ) ≤ ((100*k' : ℕ):ℝ) := by exact_mod_cast hk
        push_cast at this; linarith)
    exact fin h (.inr ⟨k1, by linarith, g⟩) (by omega) hk'
  rcases w with ⟨rfl, hs, hk⟩ | ⟨rfl, hs, hk⟩ | ⟨rfl, hs, hk⟩ | ⟨rfl, hs, hk⟩ | ⟨rfl, hs, hk⟩ | ⟨c2, hs, hk, hq⟩
  · have m := mag63 i
    have i2 : (2:ℝ) ≤ i := by exact_mod_cast two rfl
    have ab : |1 + mag 63 i - 2| = 1/2 - i/2^24 := by rw [m, abs_of_nonpos (by lgam_lin)]; ring
    obtain ⟨h, g⟩ := cost_two A (Arg.word_low A (q := 3/2) (by norm_num) (by push_cast; norm_num) (by rw [m]; lgam_lin))
      (Arg.word_high A (q := 5/2) (by norm_num) (by push_cast; norm_num) (by rw [m]; lgam_lin)).le (by rw [ab]; lgam_lin)
    exact fin h (.inl ⟨rfl, g⟩) (by omega) (by omega)
  · have m := mag64 i
    have i1 : (1:ℝ) ≤ i := by
      have : i ≠ 0 := fun e => ni 1 (by rw [m, e]; norm_num)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    by_cases q : val (asif_df_2sum 0x3f800000#32 (fneg (word true 64 i))).hi ≤ 5*2^148
    · have ab : |1 + mag 64 i - 2| = i/2^23 := by rw [m, abs_of_nonneg (by linarith [show 0 ≤ (i:ℝ)/2^23 by positivity])]; ring
      obtain ⟨h, g⟩ := cost_two A (Arg.word_low A (q := 3/2) (by norm_num) (by push_cast; norm_num)
        (by rw [m]; have : 0 ≤ (i:ℝ)/2^23 := by positivity
            lgam_lin)) q (by rw [ab]; lgam_lin)
      exact fin h (.inl ⟨rfl, g⟩) (by omega) (by omega)
    · obtain ⟨h, g'⟩ := cost_upper (n := 1) (k := 29) A (not_le.mp q)
        (Arg.word_high A (q := 10) (by norm_num) (by push_cast; norm_num) (by rw [m]; lgam_lin))
        (Arg.word_high A (q := 7/2) (by norm_num) (by push_cast; norm_num) (by rw [m]; lgam_lin)) (by norm_num)
      exact fin h (.inr ⟨by norm_num, by linarith, g'⟩) (by omega) (by omega)
  · have m := mag65 i
    exact up (n := 3) (k' := 41) (by rw [m]; linarith [show 0 ≤ (i:ℝ)/2^22 by positivity]) (by rw [m]; lgam_lin)
      (Arg.word_high A (q := 10) (by norm_num) (by push_cast; norm_num) (by rw [m]; lgam_lin)) (by omega) (by omega) hs (by omega)
  · have m := mag66 i
    exact up (n := 7) (k' := 65) (by rw [m]; linarith [show 0 ≤ (i:ℝ)/2^21 by positivity]) (by rw [m]; lgam_lin)
      (Arg.word_high A (q := 10) (by norm_num) (by push_cast; norm_num) (by rw [m]; lgam_lin)) (by omega) (by omega) hs (by omega)
  · have m := mag67 i
    by_cases q : val (asif_df_2sum 0x3f800000#32 (fneg (word true 67 i))).hi < 10*2^149
    · obtain ⟨h, g⟩ := cost_upper (n := 8) (k := 71) A (Arg.word_low A (q := 5/2) (by norm_num) (by push_cast; norm_num)
        (by rw [m]; have : 0 ≤ (i:ℝ)/2^20 := by positivity
            lgam_lin)) q (q.trans (by norm_num)) (by norm_num)
      exact fin h (.inr ⟨by norm_num, by rw [m]; linarith [show 0 ≤ (i:ℝ)/2^20 by positivity], g⟩) (by omega) (by omega)
    · have u := Arg.word_high A (q := 2^70) (n := 2^70*2^149) (by positivity) (by push_cast; norm_num) (by lgam_lin)
      have X0 := (large_sum A (not_lt.mp q) u).2.1
      obtain ⟨h, g⟩ := cost_large (s := 52) A (not_lt.mp q) u (AsIfReal.Digamma.log_large (by linarith)) (by norm_num) (by norm_num)
      exact fin h (.inr ⟨by norm_num, by linarith, g⟩) (by omega) (by omega)
  · have big : 2^(c-64) ≤ 1 + mag c i := by
      have := mag_ge (i := i) (le_refl c)
      rw [show (2:ℝ)^c/2^64 = 2^(c-64) by rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega] at this
      linarith
    have m2 : 16 ≤ mag c i := le_trans (by norm_num) (mag_ge (n := 68) c2)
    have u := Arg.word_high A (q := 2^70) (n := 2^70*2^149) (by positivity) (by push_cast; norm_num) (by lgam_lin)
    have l := (Arg.word_low A (q := 10) (n := 10*2^149) (by norm_num) (by push_cast; norm_num) (by lgam_lin)).le
    obtain ⟨a, rfl⟩ : ∃ a, s = 32 + a := ⟨s-32, by omega⟩
    obtain ⟨h, g⟩ := cost_large (s := 28 + a) A l u (log_from big) (by push_cast; linarith [show (0:ℝ) ≤ a by positivity]) (by
      have big : 10320 ≤ 6931*(c-64) := by omega
      have : ((300000 : ℕ):ℝ) ≤ (((32+a-32)*(6931*(c-64)-10320) : ℕ):ℝ) := by exact_mod_cast hq
      rw [Nat.add_sub_cancel_left, Nat.cast_mul, Nat.cast_sub big] at this
      push_cast at this ⊢; linarith)
    exact fin h (.inr ⟨by norm_num, by linarith, g⟩) (by omega) (by omega)

theorem gap_nonneg (r : ℝ) : 0 ≤ gap r := by
  unfold gap
  have a := Real.log_nonpos (abs_nonneg _) (Real.abs_sin_le_one (Real.pi*r))
  have b := Real.log_nonneg (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
  linarith

noncomputable def slowL (a : ℝ) : ℝ := -lgam (1+a)

/-- **Fractions of a binade below `-1/2`.** The input is `-(m + y/2^g)` with `y = i + o`. -/
theorem lane_range {P K0 K1 K2 n0 s0 n1 s1 dX kt K Kt Y a L start stop : ℕ} {sizes cs : List (ℕ × ℕ)} (hP : P ≤ 139) (eP : z.P = P)
    (H : withLog P (fun T => slices z (poleG P K1 T) (ringG P K0 T n0 s0) (leftG P K2 T n1 s1) dX kt K Kt Y a m f0 L f1 sizes cs hard cuts start stop) = true)
    (mg : z.margin = byPair 58 s k) (w : laneOk c s k = true) (T : hardAll n true c o hard = true) (M : codes true c o cuts = true) (c1 : c < 87)
    (hi : i < 2^23) (two : c = 63 → i < 2 → i + o ∈ hard) (place : mag c i = m + spot z (i+o)) (cp : 0 < f0) (fr : f0 ≤ (i+o) % 2^z.g) (fr1 : (i+o) % 2^z.g < f1)
    (i0 : start*2^a*2^z.g ≤ i+o) (i1 : i+o < stop*2^a*2^z.g) : Right (word true c i) := by
  subst eP
  unfold withLog at H
  rw [AsIf.Digamma.ratioF_eq] at H
  have h1 : Models z.P (poleG z.P K1 _) pole := poleG_models two_log
  have h2 : Models z.P (ringG z.P K0 _ n0 s0) ring' := ringG_models two_log hP n0 s0
  have h3 : Models z.P (leftG z.P K2 _ n1 s1) slowL := leftG_models two_log hP n1 s1
  obtain ⟨S1, S2⟩ := slices_sound h1 h2 h3 (weighs_pair mg) H
  have c0 : 63 ≤ c := by
    unfold laneOk at w
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at w
    omega
  have v := word_neg (b := c) (by omega) hi
  have t := word_nat (neg := true) (b := c) (by omega) hi
  rw [Bool.cond_true] at t
  have G : (0:ℝ) < 2^z.g := by positivity
  -- The integer and the fraction.
  have r0 : 0 < frac z (i+o) := by
    unfold frac spot
    have : (0:ℝ) < ((i+o) % 2^z.g : ℕ) := Nat.cast_pos.mpr (lt_of_lt_of_le cp fr)
    positivity
  have r1 : frac z (i+o) < 1 := by
    unfold frac spot
    rw [div_lt_one G]
    exact_mod_cast Nat.mod_lt (i+o) (Nat.pow_pos (n := z.g) (by decide : 0 < 2))
  have e : (m:ℝ) + spot z (i+o) = (m + (i+o)/2^z.g : ℕ) + frac z (i+o) := by
    unfold frac spot
    have d := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod (i+o) (2^z.g))
    rw [Nat.cast_add (2^z.g*_), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at d
    rw [Nat.cast_add m, add_assoc]
    refine congrArg (fun t : ℝ => (m:ℝ) + t) ?_
    rw [div_eq_iff G.ne', add_mul, div_mul_cancel₀ _ G.ne', mul_comm]; exact d.symm
  have val : lgam (-mag c i) = pole (frac z (i+o)) + ring' (frac z (i+o)) + slowL (m + spot z (i+o)) := by
    rw [place]; exact left_parts _ r0 r1 e
  have one : pole (frac z (i+o)) + ring' (frac z (i+o)) = gap (mag c i) := by
    rw [place, e, gap_add, gap_eq r0 r1, Real.log_mul r0.ne' (by linarith)]
    unfold pole ring'; ring
  have ni : ∀ n : ℤ, mag c i ≠ n := by
    intro n h
    rw [place, e] at h
    generalize m + (i+o)/2^z.g = w at h
    have a : (w:ℝ) < n := by linarith
    have b : (n:ℝ) < w + 1 := by linarith
    have a : (w:ℤ) < n := by exact_mod_cast a
    have b : n < w + 1 := by exact_mod_cast b
    omega
  have run (h : word true c i ∉ hardWords) := next_neg (x := word true c i) (by omega) (by omega) (by omega) h fun n h => ni (-n) (by
    rw [v] at h; push_cast; linarith)
  by_cases h : word true c i ∈ hardWords
  · exact .inl h
  by_cases l : i + o ∈ listed hard cuts
  · refine listed_neg (run h) ?_
    rcases listed_cases l with l | ⟨ex, he, t, ht, e⟩
    · exact hardAll_neg T l (by rw [Nat.add_sub_cancel])
    · have a := S2 ex he t ht
      rw [e, ← val, ← v] at a
      exact .inr (.inr (codes_neg M he ht (by rw [e, Nat.add_sub_cancel]) a))
  refine .inr (.inr ?_)
  rw [run h]
  unfold down
  rw [show Nat.blt ((word true c i).toNat - 2^31) 0x3f000000 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false, v]
  have a := S1 (i+o) i0 i1 fr fr1 l
  rw [← val, one] at a
  obtain ⟨f1, f2, near⟩ := cost_lane w c1 hi ni fun g => not_lt.mp fun q => l (List.mem_append_left _ (two g q))
  have g0 : 0 ≤ gap (mag c i) := gap_nonneg _
  refine rounds_sum f1 f2 (near.trans ?_) a.1 (le_trans (by norm_num) a.2.2) a.2.1
  rw [abs_of_nonneg g0, slowL, ← place, abs_neg]
  push_cast; exact le_rfl

/-! ### Whole binades -/

/-- The significands from `p` to `r` of a binade below 0 give the right result, except for poles. -/
def On (c p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → (∀ n : ℤ, real (word true c i) ≠ n) → Right (word true c i)

theorem On.trans {r' : ℕ} (h : On c p r) (h' : On c r r') : On c p r' := fun i a b np =>
  (Nat.lt_or_ge i r).elim (fun l => h i a l np) fun l => h' i l b np

/-- The significands from `p` to `r` whose fraction is from `f0/2^g` to `f1/2^g`, for the input `-(m + y/2^g)` with `y = i + o`. -/
def Zone (c o g f0 f1 p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → f0 ≤ (i+o) % 2^g → (i+o) % 2^g < f1 → Right (word true c i)

theorem Zone.trans {r' : ℕ} (h : Zone c o g f0 f1 p r) (h' : Zone c o g f0 f1 r r') : Zone c o g f0 f1 p r' := fun i a b s t =>
  (Nat.lt_or_ge i r).elim (fun l => h i a l s t) fun l => h' i l b s t

theorem Zone.side {f2 : ℕ} (h : Zone c o g f0 f1 p r) (h' : Zone c o g f1 f2 p r) : Zone c o g f0 f2 p r := fun i a b s t =>
  (Nat.lt_or_ge ((i+o) % 2^g) f1).elim (fun l => h i a b s l) fun l => h' i a b l t

/-- The binade at `-1/2`. -/
theorem zone_half {P K0 K1 K2 n0 s0 n1 s1 dX kt K Kt Y a L start stop : ℕ} {sizes cs : List (ℕ × ℕ)} (hP : P ≤ 139) (eP : z.P = P)
    (H : withLog P (fun T => slices z (poleG P K1 T) (ringG P K0 T n0 s0) (leftG P K2 T n1 s1) dX kt K Kt Y a 0 f0 L f1 sizes cs hard cuts start stop) = true)
    (mg : z.margin = byPair 58 s k) (w : laneOk 63 s k = true) (g : z.g = 24) (T : hardAll n true 63 (2^23) hard = true)
    (M : codes true 63 (2^23) cuts = true) (f : 0 < f0) (two : 2^23+2 ≤ f0 ∨ (2^23 ∈ hard ∧ 2^23+1 ∈ hard)) (hp : start*2^a*2^24 ≤ p + 2^23)
    (hr : r + 2^23 = stop*2^a*2^24) (r1 : r ≤ 2^23) : Zone 63 (2^23) 24 f0 f1 p r := fun i i0 i1 s t => by
  refine lane_range hP eP H mg w T M (by omega) (by omega) (fun _ l => ?_) ?_ f (by rwa [g]) (by rwa [g]) ?_ ?_
  · rw [Nat.mod_eq_of_lt (by omega)] at s
    rcases two with h | ⟨h0, h1⟩
    · omega
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rwa [Nat.zero_add]
      · rwa [Nat.add_comm]
  · rw [mag_form]; unfold spot; rw [g]; push_cast; norm_num; ring
  · rw [g]; omega
  · rw [g]; omega

theorem Zone.half (h : Zone 63 (2^23) 24 (2^23) (2^24) 0 (2^23)) : On 63 0 (2^23) := fun i i0 i1 _ =>
  h i i0 i1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (Nat.mod_lt _ (by decide))

theorem mag_lane {m E : ℕ} (g : z.g + E = 23) (hm : m = 2^E) (i : ℕ) : mag (64+E) i = m + spot z (i+0) := by
  have s : (2:ℝ)^23 = 2^z.g*2^E := by rw [← pow_add, g]
  rw [mag_form, pow_add]
  unfold spot
  rw [hm, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, s]
  field_simp

/-- A binade from `-1` to `-2^23`. -/
theorem zone_lane {P K0 K1 K2 n0 s0 n1 s1 dX kt K Kt Y a L start stop E : ℕ} {sizes cs : List (ℕ × ℕ)} (hP : P ≤ 139) (eP : z.P = P)
    (H : withLog P (fun T => slices z (poleG P K1 T) (ringG P K0 T n0 s0) (leftG P K2 T n1 s1) dX kt K Kt Y a m f0 L f1 sizes cs hard cuts start stop) = true)
    (mg : z.margin = byPair 58 s k) (w : laneOk (64+E) s k = true) (e : z.g + E = 23) (e1 : E < 23) (hg : z.g = g) (hm : m = 2^E)
    (T : hardAll n true (64+E) 0 hard = true) (M : codes true (64+E) 0 cuts = true) (f : 0 < f0) (hp : start*2^a*2^z.g = p) (hr : stop*2^a*2^z.g = r)
    (r1 : r ≤ 2^23) : Zone (64+E) 0 g f0 f1 p r := fun i i0 i1 s t =>
  lane_range hP eP H mg w T M (by omega) (by omega) (fun h => by omega) (mag_lane e hm i) f (by rwa [hg]) (by rwa [hg]) (hp.le.trans i0)
    (lt_of_lt_of_eq i1 hr.symm)

/-- Inputs with the fraction 0 are poles. -/
theorem Zone.on {E : ℕ} (h : Zone (64+E) 0 g 1 (2^g) 0 (2^23)) (e : g + E = 23) : On (64+E) 0 (2^23) := fun i i0 hi np => by
  by_cases s : i % 2^g = 0
  · refine absurd ?_ (np (-((2^E + i/2^g : ℕ) : ℤ)))
    have d : (i:ℝ) = 2^g*(i/2^g : ℕ) := by
      have := Nat.div_add_mod i (2^g)
      rw [s, Nat.add_zero] at this
      exact_mod_cast this.symm
    have k : (2:ℝ)^23 = 2^g*2^E := by rw [← pow_add, e]
    rw [word_neg (by omega) hi, mag_form, pow_add, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, d, k]
    field_simp
  · exact h i i0 hi (by rw [Nat.add_zero]; omega) (by rw [Nat.add_zero]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))

/-- A whole binade in terms of a word. -/
theorem On.word (h : On c 0 (2^23)) (s : 2^31 ≤ x.toNat) (hc : x.toNat % 2^31/2^23 = c + 63) (c0 : 1 ≤ c)
    (np : ∀ n : ℤ, real x ≠ n) : Right x := by
  have w := word_form (x := x) (by omega)
  rw [decide_eq_true s, show x.toNat % 2^31/2^23 - 63 = c by omega] at w
  rw [w] at np ⊢
  exact h _ (Nat.zero_le _) (Nat.mod_lt _ (by decide)) np

end AsIfReal.Lgamma
