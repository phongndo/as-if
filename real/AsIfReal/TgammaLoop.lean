import AsIfReal.TgammaFactor

/-!
The products of `asif_tgamma_pos_df`, and its errors from 2 on.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg Softsign AsIfReal.Erf
open AsIfReal.Softplus (Rel)

set_option maxRecDepth 10000

/-! ### The loop -/

/-- The gamma function at `Y - n + 2`, in `[2, 3]`, times the first `j` factors. -/
noncomputable def partGamma (Y : ℝ) (n j : ℕ) : ℝ := Gamma (Y - n + 2) * ∏ i ∈ Finset.range j, (Y - (i + 1))

theorem gamma_product {z : ℝ} (h : 0 < z) (N : ℕ) : Gamma (z + N) = Gamma z * ∏ i ∈ Finset.range N, (z + i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity)]
    ring

theorem partGamma_last {Y : ℝ} {n : ℕ} (n2 : 2 ≤ n) (h : (n:ℝ) ≤ Y) : partGamma Y n (n-2) = Gamma Y := by
  have a := gamma_product (z := Y - n + 2) (by linarith) (n-2)
  rw [Nat.cast_sub n2] at a
  have e : Y - n + 2 + ((n:ℝ) - (2:ℕ)) = Y := by push_cast; ring
  rw [e] at a
  rw [a, partGamma, ← Finset.prod_range_reflect]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub n2]
  push_cast; ring

/-- A normalized pair with a positive value. -/
theorem own_word {x : ℤ} {r : DF} (p : Pair x r) (pos : 0 < dv r) : Exp.Pair r.hi r.lo := by
  have e := (ok_of_pair p).2
  have x0 : 0 < x := by
    have : 0 < (x:ℝ)/2^149 := e ▸ pos
    have := (div_pos_iff_of_pos_right (show (0:ℝ) < 2^149 by positivity)).mp this
    exact_mod_cast this
  have h0 : 0 < val r.hi := by
    have s := p.small
    have := p.sum
    omega
  exact ⟨p.hi, p.lo, Atanpi.normal_of_pair p x0 h0⟩

theorem Rel.positive {r : DF} {V δ : ℝ} (h : Rel r V δ) (d1 : δ ≤ 2^12) (V0 : 0 < V) : 0 < dv r := by
  have e := h.err
  rw [abs_of_pos V0] at e
  have : δ/2^48*V ≤ 1/2*V := by
    refine mul_le_mul_of_nonneg_right ?_ V0.le; rw [div_le_iff₀ (by positivity)]; norm_num at d1 ⊢; linarith
  linarith [(abs_le.mp e).1]

theorem gamma_two_three {z : ℝ} (lo : 2 ≤ z) (hi : z ≤ 3) : 1 ≤ Gamma z ∧ Gamma z ≤ 2 := by
  have m := Gamma_strictMonoOn_Ici.monotoneOn
  have a := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr lo) lo
  have b := m (Set.mem_Ici.mpr lo) (Set.mem_Ici.mpr (by norm_num)) hi
  rw [Gamma_two] at a
  rw [GammaRef.gamma_three] at b
  exact ⟨a, b⟩

/-- The state of the loop after `j` passes: `m` times it was scaled. -/
structure State (Y : ℝ) (n j m : ℕ) (p : DF × W) : Prop where
  shift : p.2 = BitVec.ofNat 32 (64*m)
  few : m ≤ j
  rel : Rel p.1 (partGamma Y n j/2^(64*m)) (7.87 + 2.002*j + 1.01*m)
  own : Exp.Pair p.1.hi p.1.lo
  lo : 3/4 ≤ partGamma Y n j/2^(64*m)
  hi : partGamma Y n j/2^(64*m) ≤ 2^64*(1 + 1/2^20)

theorem big_word : finite 0x5f800000#32 ∧ real 0x5f800000#32 = 2^64 := ⟨by unfold finite; decide, by
  unfold real; rw [show val 0x5f800000#32 = 2^213 by decide +kernel]; push_cast; norm_num⟩

theorem State.next {y : DF} {n j m : ℕ} {p : DF × W} (w : Whole y n) (n42 : n ≤ 42) (hj : j + 1 ≤ n - 2) (s : State (dv y) n j m p) :
    ∃ m', State (dv y) n (j+1) m' (posStep y j p) := by
  have k : (1#32 + BitVec.ofNat 32 j) = BitVec.ofNat 32 (j+1) := by rw [Nat.add_comm, BitVec.ofNat_add]
  obtain ⟨a, b, c, d⟩ := w.factor (by omega) (j := j+1) (by omega) (by omega) (neg_int (by omega)).1 (neg_int (by omega)).2
  unfold posStep
  rw [k]
  dsimp only
  generalize asif_df_add_f y (fneg (ofInt (BitVec.ofNat 32 (j+1)))) = f at *
  have jn : (j:ℝ) + 1 ≤ n - 2 := by
    have : ((j+1 : ℕ) : ℝ) ≤ ((n-2 : ℕ) : ℝ) := by exact_mod_cast hj
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this; exact this
  have n42' : (n:ℝ) ≤ 42 := by exact_mod_cast n42
  have m1 : (m:ℝ) ≤ j := by exact_mod_cast s.few
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  push_cast at d
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dv y - (j + 1) := ⟨_, rfl⟩
  rw [← hQ] at d
  have Q2 : 2 ≤ Q := by rw [hQ]; linarith [w.above]
  have Q43 : Q ≤ 43 := by rw [hQ]; linarith [w.below]
  have grow : partGamma (dv y) n (j+1) = partGamma (dv y) n j*Q := by
    unfold partGamma; rw [Finset.prod_range_succ, hQ]; ring
  have lo := s.lo
  have hi := s.hi
  have rel := s.rel
  have next : partGamma (dv y) n (j+1)/2^(64*m) = partGamma (dv y) n j/2^(64*m)*Q := by rw [grow]; ring
  generalize partGamma (dv y) n j/2^(64*m) = V at *
  have VQ1 : 3/2 ≤ V*Q := by nlinarith
  have VQ2 : V*Q ≤ 2^70 := by
    calc V*Q ≤ (2^64*(1 + 1/2^20))*43 := by gcongr
      _ ≤ _ := by norm_num
  have VQ : |V*Q| = V*Q := abs_of_pos (by linarith)
  obtain ⟨R, x, P⟩ := mul_word_rel rel a b c d (by norm_num; linarith) (by rw [VQ]; norm_num; linarith) (by rw [VQ]; norm_num at *; linarith) le_rfl
  have d1 : 7.87 + 2.002*(j:ℝ) + 1.01*m + 2.002 ≤ 2^12 := by norm_num; linarith
  have own := own_word P (Rel.positive R d1 (by linarith))
  obtain ⟨r1, r2⟩ := R.hi (d1.trans (by norm_num))
  rw [VQ] at r1 r2
  have pos : 0 < real (asif_df_mul p.1 f).hi := by
    have := R.lo (d1.trans (by norm_num))
    have q := Rel.positive R d1 (by linarith)
    rw [VQ] at this
    unfold dv at q
    by_contra h
    rw [abs_of_nonpos (not_lt.mp h)] at r1
    have := (abs_le.mp this).2
    norm_num at *; linarith
  rw [abs_of_pos pos] at r1 r2
  rw [← next] at R VQ1 VQ2 r1 r2
  cases t : flt 0x5f800000#32 (asif_df_mul p.1 f).hi with
  | true =>
    have t := (AsIf.MathCore.flt_iff big_word.1 R.ok.hi).mp t
    have t : (2:ℝ)^64 < real (asif_df_mul p.1 f).hi := by
      rw [← big_word.2]; unfold real; gcongr
    have V1 : 2^64*(1 - 1/2^20) ≤ partGamma (dv y) n (j+1)/2^(64*m) := by norm_num at *; linarith
    obtain ⟨R', own'⟩ := scale_down R own d1 (le_trans (by norm_num) V1)
    have e : partGamma (dv y) n (j+1)/2^(64*m)/2^64 = partGamma (dv y) n (j+1)/2^(64*(m+1)) := by
      rw [div_div, ← pow_add]; congr 2
    refine ⟨m+1, ?_, by have := s.few; omega, ?_, own', ?_, ?_⟩
    · rw [Bool.cond_true]; dsimp only; rw [s.shift, ← BitVec.ofNat_add]; congr 1
    · rw [Bool.cond_true, ← e]
      refine R'.mono ?_
      push_cast; linarith
    · rw [← e]; norm_num at *; linarith
    · rw [← e]; norm_num at *; linarith
  | false =>
    have t : ¬ ((2:ℝ)^64 < real (asif_df_mul p.1 f).hi) := by
      intro h
      have : flt 0x5f800000#32 (asif_df_mul p.1 f).hi = true := by
        refine (AsIf.MathCore.flt_iff big_word.1 R.ok.hi).mpr ?_
        rw [← big_word.2] at h
        unfold real at h
        have := (div_lt_div_iff_of_pos_right (show (0:ℝ) < 2^149 by positivity)).mp h
        exact_mod_cast this
      rw [this] at t; exact Bool.noConfusion t
    refine ⟨m, ?_, by have := s.few; omega, ?_, own, by linarith, ?_⟩
    · rw [Bool.cond_false]; exact s.shift
    · rw [Bool.cond_false]
      refine R.mono ?_
      push_cast; linarith
    · norm_num at *; linarith

/-- **`asif_tgamma_pos_df` from 2 on.** -/
theorem pos_high {y : DF} {n : ℕ} (w : Whole y n) (n2 : 2 ≤ n) (n42 : n ≤ 42) : ∃ m ≤ 3,
    (asif_tgamma_pos_df y).2 = BitVec.ofNat 32 (64*m) ∧
    Rel (asif_tgamma_pos_df y).1 (Gamma (dv y)/2^(64*m)) (10.9 + 2.002*((n:ℝ) - 2)) ∧
    Exp.Pair (asif_tgamma_pos_df y).1.hi (asif_tgamma_pos_df y).1.lo ∧
    3/4 ≤ Gamma (dv y)/2^(64*m) ∧ Gamma (dv y)/2^(64*m) ≤ 2^64*(1 + 1/2^20) := by
  obtain ⟨po, pe⟩ := w.place (by omega) (by omega)
  have ab := w.above
  have be := w.below
  obtain ⟨R, x, P⟩ := core_rel po (by rw [pe]; linarith) (by rw [pe]; linarith)
  have z : 5/2 + dv (place y n) = dv y - n + 2 := by rw [pe]; ring
  rw [z] at R
  obtain ⟨g1, g2⟩ := gamma_two_three (z := dv y - n + 2) (by linarith) (by linarith)
  have start : State (dv y) n 0 0 (asif_tgamma_25_df (place y n), 0#32) := by
    have e : partGamma (dv y) n 0/2^(64*0) = Gamma (dv y - n + 2) := by simp [partGamma]
    refine ⟨rfl, le_rfl, ?_, own_word P (Rel.positive R (by norm_num) (by linarith)), ?_, ?_⟩
    · rw [e]; exact R.mono (by norm_num)
    · rw [e]; linarith
    · rw [e]; refine g2.trans (by norm_num)
  have all : ∀ j ≤ n-2, ∃ m, State (dv y) n j m (loop (posStep y) j (asif_tgamma_25_df (place y n), 0#32)) := by
    intro j hj
    induction j with
    | zero => exact ⟨0, start⟩
    | succ j ih =>
      obtain ⟨m, s⟩ := ih (by omega)
      exact s.next w n42 hj
  obtain ⟨m, s⟩ := all (n-2) le_rfl
  rw [← pos_code n2 (by omega) (floor_small w.ok.hi (by omega) w.lo w.hi)] at s
  have last := partGamma_last n2 ab
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := s
  rw [last] at s3 s5 s6
  have m3 : m ≤ 3 := by
    by_contra h
    -- the product has at most 40 factors below 43
    have up : Gamma (dv y) ≤ 2*43^40 := by
      rw [← last, partGamma]
      have n42' : (n:ℝ) ≤ 42 := by exact_mod_cast n42
      have : ∏ i ∈ Finset.range (n-2), (dv y - (i+1)) ≤ ∏ _i ∈ Finset.range (n-2), (43:ℝ) := by
        refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
        · have := Finset.mem_range.mp hi
          have : (i:ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
          linarith
        · have : (0:ℝ) ≤ i := Nat.cast_nonneg i
          linarith
      rw [Finset.prod_const, Finset.card_range] at this
      have p : (43:ℝ)^(n-2) ≤ 43^40 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ 2*(43:ℝ)^40 := mul_le_mul g2 (this.trans p) (Finset.prod_nonneg fun i hi => by
              have := Finset.mem_range.mp hi
              have : (i:ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
              linarith) (by norm_num)
        _ = _ := rfl
    rw [le_div_iff₀ (by positivity)] at s5
    have : (2:ℝ)^256 ≤ 2^(64*m) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (3/4:ℝ)*2^256 ≤ 2*43^40 := by linarith
    norm_num at this
  refine ⟨m, m3, s1, s3.mono ?_, s4, s5, s6⟩
  have : (m:ℝ) ≤ 3 := by exact_mod_cast m3
  rw [Nat.cast_sub n2]; push_cast; linarith

end AsIfReal.Tgamma
