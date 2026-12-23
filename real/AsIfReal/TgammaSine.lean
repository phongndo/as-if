import AsIfReal.TgammaPairs
import AsIfReal.Pi
import AsIf.MathCore.TgammaSine

/-!
`asif_tgamma_sinpi_half_df` against `sin (π*r)`. The checks are in `AsIf/MathCore/TgammaSine.lean`.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg Softsign AsIfReal.Erf
open AsIfReal.BesselI (size_cast word_cast rat_le)
open AsIf.BesselI (wordRat size)
open AsIfReal.Softplus (Rel rel_word)
open AsIfReal.Sigmoid1 (one_word zero_word)

set_option maxRecDepth 10000

/-! ### The angle -/

theorem Rel.shift {r : DF} {V U δ s : ℝ} (h : Rel r V δ) (n : |V - U| ≤ s/2^48*|U|) (d0 : 0 ≤ δ) (d1 : δ ≤ 2^20) (s1 : s ≤ 2^20) :
    Rel r U (δ + s + 1/100) := by
  refine ⟨h.ok, ?_⟩
  have a := abs_add_le (dv r - V) (V - U)
  rw [sub_add_sub_cancel] at a
  have b := abs_add_le (V - U) U
  rw [sub_add_cancel] at b
  have U0 := abs_nonneg U
  have c : δ/2^48*|V| ≤ δ/2^48*(s/2^48*|U| + |U|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have d : δ*(s*|U|) ≤ 2^20*(2^20*|U|) := mul_le_mul d1 (mul_le_mul_of_nonneg_right s1 U0) (by
    have := (abs_nonneg _).trans n
    rw [div_mul_eq_mul_div] at this
    have := (div_nonneg_iff.mp this).resolve_right (by norm_num)
    exact this.1) (by positivity)
  have e := h.err
  rw [show δ/2^48*(s/2^48*|U| + |U|) = δ*(s*|U|)/2^96 + δ/2^48*|U| by ring] at c
  rw [show (δ + s + 1/100)/2^48*|U| = δ/2^48*|U| + s/2^48*|U| + 1/100/2^48*|U| by ring]
  have : δ*(s*|U|)/2^96 ≤ 1/100/2^48*|U| := by
    rw [div_le_iff₀ (by positivity)]
    refine d.trans ?_
    rw [show 1/100/2^48*|U| * 2^96 = (2^48/100)*|U| by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) U0
  linarith

/-- The pair for `π`. -/
theorem pi_rel : Rel ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ π (308/1000) := by
  have k : (finite 0x40490fdb#32 ∧ finite 0xb3bbbd2e#32) ∧ 2^24*(val 0xb3bbbd2e#32).natAbs ≤ (val 0x40490fdb#32).natAbs ∧
      1000*|(val 0x40490fdb#32 + val 0xb3bbbd2e#32) - AsIf.Sincos.pi100*2^49| ≤ 966*2^101 := by unfold finite; decide +kernel
  obtain ⟨⟨f1, f2⟩, s, n⟩ := k
  have T : (0:ℝ) < 2^149 := by positivity
  refine ⟨⟨f1, f2, ?_⟩, ?_⟩
  · unfold real
    rw [abs_div, abs_div, abs_int, abs_int, abs_of_pos T, ← mul_div_assoc, div_le_div_iff_of_pos_right T, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, mul_comm]
    exact_mod_cast s
  · have p := AsIfReal.pi_near
    rw [abs_sub_comm] at p
    have n : 1000 * |((val 0x40490fdb#32 + val 0xb3bbbd2e#32 : ℤ) : ℝ) - AsIf.Sincos.pi100*2^49| ≤ 966*2^101 := by exact_mod_cast n
    have q : |dv ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ - (AsIfReal.piQ : ℝ)| ≤ 966/1000/2^48 := by
      have e : dv ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ - (AsIfReal.piQ : ℝ) =
          (((val 0x40490fdb#32 + val 0xb3bbbd2e#32 : ℤ) : ℝ) - AsIf.Sincos.pi100*2^49)/2^149 := by
        unfold AsIfReal.piQ dv real; push_cast; field_simp
      rw [e, abs_div, abs_of_pos T, div_le_iff₀ T]
      norm_num [-abs_nonneg] at *; linarith
    have t := abs_sub_le (dv ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩) (AsIfReal.piQ : ℝ) π
    have g := Real.pi_gt_d4
    rw [abs_of_pos Real.pi_pos]
    refine (t.trans (add_le_add q p)).trans ?_
    calc (966/1000/2^48 + 1/2^100 : ℝ) ≤ 308/1000/2^48*3.1415 := by norm_num
      _ ≤ _ := by gcongr

/-- The angle and its square. -/
theorem angle_rel {w : W} (fw : finite w) (lo : 1/2^24 ≤ |real w|) (hi : |real w| ≤ 1/2) :
    Rel (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w) (π*real w) 2.31 ∧
      Rel (asif_df_mul (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w) (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w)) ((π*real w)^2) 10.63 := by
  have g := Real.pi_gt_three
  have n1 : (2:ℝ)^24 = 16777216 := by norm_num
  have n2 : (2:ℝ)^38 = 274877906944 := by norm_num
  have n3 : (2:ℝ)^89 = 618970019642690137449562112 := by norm_num
  have l := Real.pi_lt_four
  have a : |π*real w| = π*|real w| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have a1 : 3/2^24 ≤ |π*real w| := by
    rw [a]
    calc (3/2^24 : ℝ) = 3*(1/2^24) := by ring
      _ ≤ _ := mul_le_mul g.le lo (by positivity) (by positivity)
  have a2 : |π*real w| ≤ 2 := by
    rw [a]
    calc π*|real w| ≤ 4*(1/2) := mul_le_mul l.le hi (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have z := pi_rel.mulf fw (Q := real w) (ε := 0) (by rw [_root_.sub_self, abs_zero, zero_div, zero_mul]) (by norm_num) (by norm_num) (by norm_num)
    ((by norm_num : (1/2^59 : ℝ) ≤ 3/2^24).trans a1) (a2.trans (by norm_num)) (τ := 2.31) (by norm_num)
  refine ⟨z, ?_⟩
  rw [pow_two]
  refine z.mul z (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · rw [abs_mul]
    calc (1/2^59 : ℝ) ≤ 3/2^24*(3/2^24) := by norm_num
      _ ≤ _ := mul_le_mul a1 a1 (by positivity) (abs_nonneg _)
  · rw [abs_mul]
    calc |π*real w| * |π*real w| ≤ 2*2 := mul_le_mul a2 a2 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num

/-! ### The polynomials -/

/-- The value of a Horner scheme with exact arithmetic. -/
noncomputable def folded (w : W) (high : List W) (low : List DF) (τ : ℝ) : ℝ :=
  low.foldl (fun P c => dv c + τ*P) (high.foldl (fun P c => real c + τ*P) (real w))

theorem run_rel {neg : Bool} {w : W} {high : List W} {low : List DF} {T e v : ℚ} (ok : runOk neg w high low T e v = true) (T0 : 0 < T) (e0 : 0 ≤ e)
    (fw : finite w) (small : |real w| ≤ 1/2^20)
    (plain : (wordRun (T/2) (T/2) (1063/100*T) high (true, ⟨wordRat w, 0, 1/2^20, 0, false⟩)).2.norm = false)
    {t : DF} {τ : ℝ} (h : Rel t τ 10.63) (τ0 : 0 ≤ τ) (τT : τ ≤ T) :
    Rel (pairs t low ⟨words t.hi high w, 0#32⟩) (folded w high low τ) e ∧ |folded w high low τ| * T ≤ v ∧
      1/2^10 ≤ (cond neg (-folded w high low τ) (folded w high low τ)) := by
  simp only [runOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ok, norm⟩, rel⟩, top⟩, low1⟩ := ok
  have T0' : (0:ℝ) < T := by exact_mod_cast T0
  have a : Arg (T/2) (T/2) (1063/100*T) t τ := by
    refine ⟨h.ok, h.err.trans ?_, ?_, by positivity, by positivity⟩
    · rw [abs_of_nonneg τ0]; push_cast
      rw [div_mul_eq_mul_div]; gcongr; norm_num
    · push_cast; rw [abs_le]; constructor <;> linarith
  have p0 : Partial (⟨wordRat w, 0, 1/2^20, 0, false⟩ : Sums) (real w) := ⟨by simp [word_cast]⟩
  have mono (l : List DF) (n : Bool × Sums) (ok : (pairRun (T/2) (T/2) (1063/100*T) l n).1 = true) : n.1 = true := by
    induction l generalizing n with
    | nil => exact ok
    | cons c l ih => have := ih _ ok; exact (Bool.and_eq_true _ _ ▸ this : _ ∧ _).1
  obtain ⟨-, w1, w2, w3, w4⟩ := wordRun_near a high (n := (true, ⟨wordRat w, 0, 1/2^20, 0, false⟩)) p0 fw (by simp) (by push_cast; exact small) (mono _ _ ok)
  have z := real_zero zero_word.2
  obtain ⟨-, r1, r2, r3, r4⟩ := pairRun_near a low (x := ⟨words t.hi high w, 0#32⟩) w1
    ⟨w2, zero_word.1, w4, by dsimp only; rw [z, abs_zero]; exact mul_nonneg (by positivity) ((abs_nonneg _).trans w4)⟩ (by unfold dv; dsimp only; rw [z, _root_.add_zero]; exact w3)
    (fun h => by rw [plain] at h; exact absurd h (by decide)) ok
  have r4 := r4 norm
  have mid := r1.mid
  change |folded w high low τ - _| ≤ _ at mid
  change |dv _ - folded w high low τ| ≤ _ at r3
  generalize folded w high low τ = P at *
  change _ ≤ (((runFrom w high low T).2.E : ℚ) : ℝ)/2^48 at r3
  change |P - (((runFrom w high low T).2.m : ℚ) : ℝ)| ≤ (((runFrom w high low T).2.r : ℚ) : ℝ) at mid
  generalize (runFrom w high low T).2 = n at *
  have rel := rat_le rel
  have top := rat_le top
  have low1 := rat_le low1
  have mid := abs_le.mp mid
  have e0' : (0:ℝ) ≤ e := by exact_mod_cast e0
  cases neg
  · simp only [Bool.cond_false] at rel top low1 ⊢
    push_cast at rel top low1
    have P0 : 1/2^10 ≤ P := by linarith
    have aP : |P| = P := abs_of_pos (lt_of_lt_of_le (by positivity) P0)
    refine ⟨⟨r4, r3.trans ?_⟩, ?_, P0⟩
    · rw [aP, div_mul_eq_mul_div]; gcongr
      exact rel.trans (mul_le_mul_of_nonneg_left (by linarith) e0')
    · rw [aP, mul_comm]
      exact (mul_le_mul_of_nonneg_left (by linarith) T0'.le).trans top
  · simp only [Bool.cond_true] at rel top low1 ⊢
    push_cast at rel top low1
    have P0 : 1/2^10 ≤ -P := by linarith
    have aP : |P| = -P := abs_of_neg (by have : (0:ℝ) < 1/2^10 := by positivity
                                         linarith)
    refine ⟨⟨r4, r3.trans ?_⟩, ?_, P0⟩
    · rw [aP, div_mul_eq_mul_div]; gcongr
      exact rel.trans (mul_le_mul_of_nonneg_left (by linarith) e0')
    · rw [aP, mul_comm]
      exact (mul_le_mul_of_nonneg_left (by linarith) T0'.le).trans top

/-- A sum with a word of the other sign that is larger. -/
theorem addf_down {r : DF} {V δ τ c v : ℝ} {q : W} (hr : Rel r V δ) (fq : finite q) (hq : |real q| = c) (opp : |V + real q| = c - |V|)
    (hv : |V| ≤ v) (vc : v ≤ c/2) (c1 : c ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 2^24) (t0 : 0 ≤ τ) (h : δ*v + 1.01*c ≤ τ*(c - v)) :
    Rel (asif_df_add_f r q) (V + real q) τ := by
  have V0 := abs_nonneg V
  refine hr.addf fq d1 (by rw [opp]; linarith) (by rw [hq]; norm_num; linarith) ?_
  rw [opp, sub_add_cancel]
  have a := mul_le_mul_of_nonneg_left hv d0
  have b : τ*(c - v) ≤ τ*(c - |V|) := mul_le_mul_of_nonneg_left (by linarith) t0
  linarith

/-! ### The series -/

/-- A polynomial with ascending coefficients. -/
noncomputable def rise (τ : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: l => c + τ*rise τ l

theorem gap_near {T : ℚ} {τ : ℝ} (τ0 : 0 ≤ τ) (τT : τ ≤ T) (l : List (ℚ × ℚ)) {p : ℚ} {x : ℝ} (x0 : 0 ≤ x) (xp : x ≤ p) :
    |x*rise τ (l.map Prod.fst) - x*rise τ (l.map Prod.snd)| ≤ (gapOf T p l : ℝ) := by
  induction l generalizing p x with
  | nil => simp [rise, gapOf]
  | cons c l ih =>
    have h := ih (p := p*T) (x := x*τ) (mul_nonneg x0 τ0) (by push_cast; exact mul_le_mul xp τT τ0 (x0.trans xp))
    simp only [List.map_cons, rise, gapOf]
    push_cast
    rw [size_cast]
    push_cast
    have k := abs_add_le (x*((c.1:ℝ) - c.2)) (x*τ*rise τ (l.map Prod.fst) - x*τ*rise τ (l.map Prod.snd))
    rw [show x*((c.1:ℝ) + τ*rise τ (l.map Prod.fst)) - x*((c.2:ℝ) + τ*rise τ (l.map Prod.snd)) =
      x*((c.1:ℝ) - c.2) + (x*τ*rise τ (l.map Prod.fst) - x*τ*rise τ (l.map Prod.snd)) by ring]
    have m : |x*((c.1:ℝ) - c.2)| ≤ |(c.1:ℝ) - c.2| * p := by
      rw [abs_mul, abs_of_nonneg x0, mul_comm]; gcongr
    linarith

theorem sin_series17 (x : ℝ) : series false 17 x = x + x*(x^2*rise (x^2) (sinCoeffs.map Prod.snd)) - x*(x^2)^7/1307674368000 := by
  have c : ∀ i < 17, coeff false i = [0, 1, 0, -1/6, 0, 1/120, 0, -1/5040, 0, 1/362880, 0, -1/39916800, 0, 1/6227020800, 0, -1/1307674368000, 0].getD i 0 := by
    decide +kernel
  have e : series false 17 x = ∑ i ∈ Finset.range 17,
      (([0, 1, 0, -1/6, 0, 1/120, 0, -1/5040, 0, 1/362880, 0, -1/39916800, 0, 1/6227020800, 0, -1/1307674368000, 0].getD i 0 : ℚ) : ℝ)*x^i :=
    Finset.sum_congr rfl fun i hi => by rw [c i (Finset.mem_range.mp hi)]
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, sinCoeffs, List.map_cons, List.map_nil, rise]
  push_cast; ring

theorem cos_series16 (x : ℝ) : series true 16 x = 1 - x^2/2 + (x^2)^2*rise (x^2) (cosCoeffs.map Prod.snd) - (x^2)^7/87178291200 := by
  have c : ∀ i < 16, coeff true i = [1, 0, -1/2, 0, 1/24, 0, -1/720, 0, 1/40320, 0, -1/3628800, 0, 1/479001600, 0, -1/87178291200, 0].getD i 0 := by
    decide +kernel
  have e : series true 16 x = ∑ i ∈ Finset.range 16,
      (([1, 0, -1/2, 0, 1/24, 0, -1/720, 0, 1/40320, 0, -1/3628800, 0, 1/479001600, 0, -1/87178291200, 0].getD i 0 : ℚ) : ℝ)*x^i :=
    Finset.sum_congr rfl fun i hi => by rw [c i (Finset.mem_range.mp hi)]
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, cosCoeffs, List.map_cons, List.map_nil, rise]
  push_cast; ring

theorem sin_folded (τ : ℝ) : folded 0x2f309231#32 sinHigh sinLow τ = rise τ (sinCoeffs.map Prod.fst) := by
  simp only [folded, sinHigh, sinLow, sinCoeffs, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, rise, dv]
  push_cast
  simp only [word_cast]
  ring

theorem cos_folded (τ : ℝ) : folded 0x310f76c7#32 cosHigh cosLow τ = rise τ (cosCoeffs.map Prod.fst) := by
  simp only [folded, cosHigh, cosLow, cosCoeffs, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, rise, dv]
  push_cast
  simp only [word_cast]
  ring

theorem sin_gap {T : ℚ} {θ : ℝ} (θT : θ^2 ≤ T) (T1 : T ≤ 1) :
    |θ*(1 + θ^2*folded 0x2f309231#32 sinHigh sinLow (θ^2)) - Real.sin θ| ≤ |θ| * (sinGap T : ℝ) := by
  have s0 := sq_nonneg θ
  have T1' : (T:ℝ) ≤ 1 := by exact_mod_cast T1
  have θ1 : |θ| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
  have g := gap_near s0 θT sinCoeffs s0 θT
  have b : |Real.sin θ - series false 17 θ| ≤ _ := trig_near false (x := θ) (n := 17) (by push_cast; linarith)
  rw [sin_series17, show ((Nat.factorial 17 : ℕ) : ℝ) = 355687428096000 by norm_num [Nat.factorial], show |θ|^17 = |θ| * (θ^2)^8 by
    rw [← sq_abs]; ring] at b
  rw [sin_folded]
  generalize rise (θ^2) (sinCoeffs.map Prod.fst) = P at *
  generalize rise (θ^2) (sinCoeffs.map Prod.snd) = D at *
  have t7 : (θ^2)^7 ≤ (T:ℝ)^7 := by gcongr
  have t8 : (θ^2)^8 ≤ (T:ℝ)^8 := by gcongr
  have A := abs_nonneg θ
  have k1 := abs_add_le (θ*(θ^2*P - θ^2*D)) (θ*(θ^2)^7/1307674368000)
  have k2 := abs_sub (θ*(θ^2*P - θ^2*D) + θ*(θ^2)^7/1307674368000) (Real.sin θ - (θ + θ*(θ^2*D) - θ*(θ^2)^7/1307674368000))
  rw [show θ*(θ^2*P - θ^2*D) + θ*(θ^2)^7/1307674368000 - (Real.sin θ - (θ + θ*(θ^2*D) - θ*(θ^2)^7/1307674368000)) =
    θ*(1 + θ^2*P) - Real.sin θ by ring] at k2
  have m1 : |θ*(θ^2*P - θ^2*D)| ≤ |θ| * (gapOf T T sinCoeffs : ℝ) := by rw [abs_mul]; gcongr
  have m2 : |θ*(θ^2)^7/1307674368000| ≤ |θ| * ((T:ℝ)^7/1307674368000) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (θ^2)^7), mul_div_assoc, abs_of_pos (by norm_num : (0:ℝ) < 1307674368000)]; gcongr
  have m3 : |θ| * (θ^2)^8/355687428096000*2 ≤ |θ| * (2*(T:ℝ)^8/355687428096000) := by
    rw [show |θ| * (θ^2)^8/355687428096000*2 = |θ| * (2*(θ^2)^8/355687428096000) by ring]; gcongr
  unfold sinGap
  push_cast
  rw [mul_add |θ|, mul_add |θ|]
  linarith

theorem cos_gap {T : ℚ} {θ : ℝ} (θT : θ^2 ≤ T) (T1 : T ≤ 1) :
    |1 + θ^2*(-1/2 + θ^2*folded 0x310f76c7#32 cosHigh cosLow (θ^2)) - Real.cos θ| ≤ (cosGap T : ℝ) := by
  have s0 := sq_nonneg θ
  have T1' : (T:ℝ) ≤ 1 := by exact_mod_cast T1
  have θ1 : |θ| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
  have g := gap_near s0 θT cosCoeffs (p := T^2) (x := (θ^2)^2) (by positivity) (by push_cast; gcongr)
  have b : |Real.cos θ - series true 16 θ| ≤ _ := trig_near true (x := θ) (n := 16) (by push_cast; linarith)
  rw [cos_series16, show ((Nat.factorial 16 : ℕ) : ℝ) = 20922789888000 by norm_num [Nat.factorial], show |θ|^16 = (θ^2)^8 by
    rw [← sq_abs]; ring] at b
  rw [cos_folded]
  generalize rise (θ^2) (cosCoeffs.map Prod.fst) = P at *
  generalize rise (θ^2) (cosCoeffs.map Prod.snd) = D at *
  have t7 : (θ^2)^7 ≤ (T:ℝ)^7 := by gcongr
  have t8 : (θ^2)^8 ≤ (T:ℝ)^8 := by gcongr
  have p7 : 0 ≤ (θ^2)^7 := by positivity
  rw [abs_le] at g b ⊢
  unfold cosGap
  push_cast
  constructor <;> nlinarith [g.1, g.2, b.1, b.2]

/-! ### Both branches -/

theorem half_neg : finite (fneg 0x3f000000#32) ∧ real (fneg 0x3f000000#32) = -1/2 := by
  refine ⟨by unfold finite; decide, ?_⟩
  unfold real
  rw [show val (fneg 0x3f000000#32) = -2^148 by decide +kernel]
  push_cast; norm_num

/-- The branch with the sine. -/
theorem sin_branch {T e v f s : ℚ} (ok : sinOk T e v f s = true) {r : W} (fr : finite r) (small : fle (fabsf r) 0x3e800000#32 = true)
    (lo : 1/2^24 ≤ |real r|) (hi : |real r| ≤ 1/2) (top : (π*real r)^2 ≤ T) :
    Rel (asif_tgamma_sinpi_half_df r) (Real.sin (π*real r)) (f + 8.312 + s + 1/100) := by
  simp only [sinOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok, T0⟩, T1⟩, e0⟩, e1⟩, v1⟩, f0⟩, f1⟩, s0⟩, s1⟩, step⟩, gap⟩ := ok
  obtain ⟨z, z2⟩ := angle_rel fr lo hi
  rw [sin_code r small _ _ rfl rfl]
  have G := sin_gap top T1
  have small0 : |real 0x2f309231#32| ≤ 1/2^20 := by
    rw [← word_cast, ← size_cast]
    have : size (wordRat 0x2f309231#32) ≤ 1/2^20 := by decide +kernel
    have := rat_le this
    push_cast at this
    exact this
  have τ0 := sq_nonneg (π*real r)
  obtain ⟨R, Pv, P0⟩ := run_rel ok T0 e0 (by unfold finite; decide) small0 (by simp [wordRun, sinHigh, wordStep]) z2 τ0 top
  generalize folded 0x2f309231#32 sinHigh sinLow ((π*real r)^2) = P at *
  rw [Bool.cond_true] at P0
  have e0 : (0:ℝ) ≤ e := by exact_mod_cast e0
  have e1 := rat_le e1
  have T1 : (T:ℝ) ≤ 1 := by exact_mod_cast T1
  have v1 := rat_le v1
  have f0 : (0:ℝ) ≤ f := by exact_mod_cast f0
  have f1 := rat_le f1
  have s0 : (0:ℝ) ≤ s := by exact_mod_cast s0
  have s1 := rat_le s1
  have step := rat_le step
  have gap := rat_le gap
  push_cast at e1 v1 f1 s1 step gap
  norm_num at e1 v1 f1 s1
  have g := Real.pi_gt_three
  have n1 : (2:ℝ)^24 = 16777216 := by norm_num
  have n2 : (2:ℝ)^38 = 274877906944 := by norm_num
  have n3 : (2:ℝ)^89 = 618970019642690137449562112 := by norm_num
  have low : 9/2^48 ≤ (π*real r)^2 := by
    rw [mul_pow, ← sq_abs (real r)]
    calc (9/2^48 : ℝ) = 3^2*(1/2^24)^2 := by norm_num
      _ ≤ _ := by gcongr
  have θ0 : 0 < |π*real r| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_pos Real.pi_pos (lt_of_lt_of_le (by positivity) lo)
  have θ2 : |π*real r| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
  have aP : |P| = -P := abs_of_neg (by have : (0:ℝ) < 1/2^10 := by positivity
                                       linarith)
  have V0 : |P*(π*real r)^2| = -P*(π*real r)^2 := by rw [abs_mul, aP, abs_of_nonneg τ0]
  have Vv : |P*(π*real r)^2| ≤ v := by
    rw [abs_mul, abs_of_nonneg τ0]
    exact (mul_le_mul_of_nonneg_left top (abs_nonneg _)).trans Pv
  have M := R.mul z2 (by linarith) (by norm_num) (by linarith) (τ := e + 16.632) (by
    rw [V0]
    calc (1/2^59 : ℝ) ≤ 1/2^10*(9/2^48) := by norm_num
      _ ≤ _ := mul_le_mul P0 low (by positivity) (by linarith [aP ▸ abs_nonneg P])) (Vv.trans (by linarith)) (by linarith)
  have one : |real 0x3f800000#32| = 1 := by rw [one_word.2]; norm_num
  have opp : |P*(π*real r)^2 + real 0x3f800000#32| = 1 - |P*(π*real r)^2| := by
    rw [one_word.2, V0, abs_of_pos (by linarith [V0 ▸ Vv])]; ring
  have A := addf_down M one_word.1 one opp Vv (by linarith) le_rfl (by linarith) (by linarith) f0 (by linarith)
  rw [one_word.2] at A opp
  have low1 : 1 - (v:ℝ) ≤ |P*(π*real r)^2 + 1| := by rw [opp]; linarith
  have up1 : |P*(π*real r)^2 + 1| ≤ 1 := by rw [opp]; linarith [abs_nonneg (P*(π*real r)^2)]
  have r24 : 3/2^24 ≤ |π*real r| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc (3/2^24 : ℝ) = 3*(1/2^24) := by ring
      _ ≤ _ := mul_le_mul g.le lo (by positivity) (by positivity)
  have F := z.mul A (by norm_num) (by linarith) (by linarith) (τ := f + 8.312) (by
    rw [abs_mul]
    calc (1/2^59 : ℝ) ≤ 3/2^24*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul r24 (by linarith) (by norm_num) (abs_nonneg _)) (by
    rw [abs_mul]
    calc |π*real r| * |P*(π*real r)^2 + 1| ≤ 1*1 := mul_le_mul θ2 up1 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num) (by linarith)
  rw [show P*(π*real r)^2 + 1 = 1 + (π*real r)^2*P by ring] at F low1
  refine Rel.shift F ?_ (by linarith) (by linarith) (by linarith)
  -- the series
  have big : |π*real r| * (1 - v - (sinGap T : ℝ)) ≤ |Real.sin (π*real r)| := by
    have k := abs_sub_abs_le_abs_sub (π*real r*(1 + (π*real r)^2*P)) (Real.sin (π*real r))
    have : |π*real r| * (1 - v) ≤ |π*real r*(1 + (π*real r)^2*P)| := by rw [abs_mul (π*real r)]; exact mul_le_mul_of_nonneg_left low1 (abs_nonneg _)
    rw [mul_sub]; linarith
  refine G.trans ?_
  calc |π*real r| * (sinGap T : ℝ) ≤ |π*real r| * ((s:ℝ)/2^48*(1 - v - (sinGap T : ℝ))) := by gcongr
    _ = (s:ℝ)/2^48*(|π*real r| * (1 - v - (sinGap T : ℝ))) := by ring
    _ ≤ _ := by gcongr

/-- The branch with the cosine, before the sign. -/
theorem cos_branch {T e v f u g s : ℚ} (ok : cosOk T e v f u g s = true) {w : W} (fw : finite w)
    (lo : 1/2^24 ≤ |real w|) (hi : |real w| ≤ 1/2) (top : (π*real w)^2 ≤ T) {z z2 : DF} (hz : asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w = z)
    (hz2 : asif_df_mul z z = z2) :
    Rel (asif_df_add_f (asif_df_mul (asif_df_add_f (asif_df_mul (pairs z2 cosLow ⟨words z2.hi cosHigh 0x310f76c7#32, 0#32⟩) z2) (fneg 0x3f000000#32)) z2)
      0x3f800000#32) (Real.cos (π*real w)) (g + s + 1/100) := by
  simp only [cosOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok, T0⟩, T1⟩, e0⟩, e1⟩, v1⟩, f0⟩, f1⟩, u0⟩, u1⟩, g0⟩, g1⟩, s0⟩, s1⟩, step1⟩, step2⟩, gap⟩ := ok
  obtain ⟨-, r2⟩ := angle_rel fw lo hi
  rw [hz, hz2] at r2
  have G := cos_gap top T1
  have small0 : |real 0x310f76c7#32| ≤ 1/2^20 := by
    rw [← word_cast, ← size_cast]
    have : size (wordRat 0x310f76c7#32) ≤ 1/2^20 := by decide +kernel
    have := rat_le this
    push_cast at this
    exact this
  have τ0 := sq_nonneg (π*real w)
  obtain ⟨R, Pv, P0⟩ := run_rel ok T0 e0 (by unfold finite; decide) small0 (by simp [wordRun, cosHigh, wordStep]) r2 τ0 top
  generalize folded 0x310f76c7#32 cosHigh cosLow ((π*real w)^2) = P at *
  rw [Bool.cond_false] at P0
  have e0 : (0:ℝ) ≤ e := by exact_mod_cast e0
  have e1 := rat_le e1
  have T1 : (T:ℝ) ≤ 1 := by exact_mod_cast T1
  have v1 := rat_le v1
  have f0 : (0:ℝ) ≤ f := by exact_mod_cast f0
  have f1 := rat_le f1
  have g0 : (0:ℝ) ≤ g := by exact_mod_cast g0
  have g1 := rat_le g1
  have u0 := rat_le u0
  have u1 := rat_le u1
  have s0 : (0:ℝ) ≤ s := by exact_mod_cast s0
  have s1 := rat_le s1
  have step1 := rat_le step1
  have step2 := rat_le step2
  have gap := rat_le gap
  push_cast at e1 v1 f1 g1 u0 u1 s1 step1 step2 gap
  norm_num at e1 v1 f1 g1 s1
  have gt := Real.pi_gt_three
  have n1 : (2:ℝ)^24 = 16777216 := by norm_num
  have n2 : (2:ℝ)^38 = 274877906944 := by norm_num
  have n3 : (2:ℝ)^89 = 618970019642690137449562112 := by norm_num
  have low : 9/2^48 ≤ (π*real w)^2 := by
    rw [mul_pow, ← sq_abs (real w)]
    calc (9/2^48 : ℝ) = 3^2*(1/2^24)^2 := by norm_num
      _ ≤ _ := by gcongr
  generalize (π*real w)^2 = τ at *
  have P1 : 0 < P := lt_of_lt_of_le (by positivity) P0
  rw [abs_of_pos P1] at Pv
  have V0 : |P*τ| = P*τ := abs_of_nonneg (by positivity)
  have Vv : P*τ ≤ v := (mul_le_mul_of_nonneg_left top P1.le).trans Pv
  have V1 : 0 ≤ P*τ := by positivity
  have M := R.mul r2 (by linarith) (by norm_num) (by linarith) (τ := e + 16.632) (by
    rw [V0]
    calc (1/2^59 : ℝ) ≤ 1/2^10*(9/2^48) := by norm_num
      _ ≤ _ := mul_le_mul P0 low (by positivity) P1.le) (by rw [V0]; linarith) (by linarith)
  obtain ⟨h1, h2⟩ := half_neg
  have A := addf_down M h1 (c := 1/2) (by rw [h2]; norm_num) (by rw [h2, V0, abs_of_neg (by linarith)]; ring) (V0.le.trans Vv) (by linarith) (by norm_num)
    (by linarith) (by linarith) f0 (by linarith)
  rw [h2] at A
  have U0 : |(P*τ + -1/2)*τ| = (1/2 - P*τ)*τ := by rw [abs_mul, abs_of_neg (by linarith), abs_of_nonneg τ0]; ring
  have U1 : |(P*τ + -1/2)*τ| ≤ u := by
    rw [U0]
    have := mul_nonneg V1 τ0
    rw [sub_mul]; linarith
  have B := A.mul r2 (by linarith) (by norm_num) (by linarith) (τ := f + 16.632) (by
    rw [U0]
    calc (1/2^59 : ℝ) ≤ 1/4*(9/2^48) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) low (by positivity) (by linarith)) (U1.trans (by linarith)) (by linarith)
  have one : |real 0x3f800000#32| = 1 := by rw [one_word.2]; norm_num
  have opp : |(P*τ + -1/2)*τ + real 0x3f800000#32| = 1 - |(P*τ + -1/2)*τ| := by
    rw [U0] at U1
    rw [one_word.2, U0, abs_of_pos (by linarith)]; ring
  have C := addf_down B one_word.1 one opp U1 (by linarith) le_rfl (by linarith) (by linarith) g0 (by linarith)
  rw [one_word.2] at C opp
  rw [show (P*τ + -1/2)*τ + 1 = 1 + τ*(-1/2 + τ*P) by ring] at C opp
  refine Rel.shift C ?_ g0 (by linarith) (by linarith)
  have k := abs_sub_abs_le_abs_sub (1 + τ*(-1/2 + τ*P)) (Real.cos (π*real w))
  refine G.trans (gap.trans ?_)
  gcongr
  linarith


/-- The bounds for `|r|` up to `(j+8)/64`, and for `1/2 - |r|` up to `(j+1)/32`, in units of `2^-48`. -/
def sinBound : List ℝ := [9.922, 10.122, 10.422, 10.882, 11.652, 13.012, 15.512, 20.282, 29.482]
def cosBound : List ℝ := [1.13, 1.4, 1.91, 2.94, 5.84, 16.8, 64.58, 284.77]

theorem top_near {b : ℕ} {x : ℝ} (h : |x| ≤ b/64) : (π*x)^2 ≤ (topOf b : ℝ) := by
  unfold topOf
  push_cast
  rw [← sq_abs, abs_mul, abs_of_pos Real.pi_pos]
  have l := Real.pi_lt_d4
  have : π*|x| ≤ 31416/640000*b := by
    calc π*|x| ≤ 3.1416*(b/64) := mul_le_mul l.le h (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  gcongr

theorem sin_near {r : W} (fr : finite r) (small : fle (fabsf r) 0x3e800000#32 = true) (lo : 1/2^24 ≤ |real r|) {j : ℕ} (hj : j < 9)
    (hi : |real r| ≤ (j+8 : ℕ)/64) : Rel (asif_tgamma_sinpi_half_df r) (Real.sin (π*real r)) (sinBound.getD j 0) := by
  have h : |real r| ≤ 1/2 := hi.trans (by
    have : ((j+8 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (by omega : j+8 ≤ 16)
    linarith)
  refine Rel.mono (sin_branch (sin_rows j hj) fr small lo h (top_near hi)) ?_
  interval_cases j <;> simp only [sinRows, sinBound, List.getD_cons_zero, List.getD_cons_succ] <;> norm_num

theorem cos_near {w : W} (fw : finite w) (lo : 1/2^24 ≤ |real w|) {j : ℕ} (hj : j < 8) (hi : |real w| ≤ (2*j+2 : ℕ)/64)
    {z z2 : DF} (hz : asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w = z) (hz2 : asif_df_mul z z = z2) :
    Rel (asif_df_add_f (asif_df_mul (asif_df_add_f (asif_df_mul (pairs z2 cosLow ⟨words z2.hi cosHigh 0x310f76c7#32, 0#32⟩) z2) (fneg 0x3f000000#32)) z2)
      0x3f800000#32) (Real.cos (π*real w)) (cosBound.getD j 0) := by
  have h : |real w| ≤ 1/2 := hi.trans (by
    have : ((2*j+2 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (by omega : 2*j+2 ≤ 16)
    linarith)
  refine Rel.mono (cos_branch (cos_rows j hj) fw lo h (top_near hi) hz hz2) ?_
  interval_cases j <;> simp only [cosRows, cosBound, List.getD_cons_zero, List.getD_cons_succ] <;> norm_num

/-- Adding a multiple of `2^j` that makes the number smaller is exact. -/
theorem fits_step {x : W} (f : finite x) {c : ℤ} {j : ℕ} (j1 : j ≤ 200) (div : (2:ℤ)^j ∣ c) (A : (val x + c).natAbs ≤ (val x).natAbs)
    (B : (val x + c).natAbs ≤ 2^(24+j)) : Fits F (val x + c) := by
  obtain ⟨m, s, e, hm, -, hs⟩ := mantissa f
  obtain ⟨u, rfl⟩ := div
  have dx : (2:ℤ)^s ∣ val x := by
    rw [← Int.dvd_natAbs, e]; push_cast; exact Dvd.intro_left _ rfl
  obtain ⟨y, hy⟩ := dx
  rcases Nat.le_total s j with le | le
  · have k : (2:ℤ)^j = 2^s*2^(j-s) := by rw [← pow_add]; congr 1; omega
    have d : val x + 2^j*u = (y + 2^(j-s)*u)*2^s := by rw [hy, k]; ring
    have n : (val x + 2^j*u).natAbs = (y + 2^(j-s)*u).natAbs*2^s := by rw [d, Int.natAbs_mul, Int.natAbs_pow]; rfl
    refine fits_of _ s n ?_ (by omega)
    rw [n, e] at A
    exact (Nat.le_of_mul_le_mul_right A (by positivity)).trans hm.le
  · have k : (2:ℤ)^s = 2^j*2^(s-j) := by rw [← pow_add]; congr 1; omega
    have d : val x + 2^j*u = (2^(s-j)*y + u)*2^j := by rw [hy, k]; ring
    have n : (val x + 2^j*u).natAbs = (2^(s-j)*y + u).natAbs*2^j := by rw [d, Int.natAbs_mul, Int.natAbs_pow]; rfl
    refine fits_of _ j n ?_ (by omega)
    rw [n, pow_add] at B
    exact Nat.le_of_mul_le_mul_right B (by positivity)

theorem mag_word {x : W} (fx : finite x) : finite (fabsf x) ∧ val (fabsf x) = |val x| := by
  unfold fabsf
  have a := (val_code x).1
  have b := (val_code (x &&& 0x7fffffff#32)).2.1 (by rw [mag_eq]; omega)
  have c := (val_code (x &&& 0x7fffffff#32)).1
  rw [mag_eq, Nat.mod_mod, ← a] at c
  refine ⟨?_, by rw [Int.abs_eq_natAbs]; omega⟩
  unfold finite at *
  rw [mag_eq]
  change x.toNat % 2^31 % 2^31 < F.inf
  rw [Nat.mod_mod]; exact fx

/-- The branch with the cosine, for `|r|` above 1/4. -/
theorem sin_near_half {r : W} (fr : finite r) (big : fle (fabsf r) 0x3e800000#32 = false) (lo : 1/4 ≤ |real r|) (hi : |real r| ≤ 1/2 - 1/2^24) {j : ℕ} (hj : j < 8)
    (hu : 1/2 - |real r| ≤ (2*j+2 : ℕ)/64) : Rel (asif_tgamma_sinpi_half_df r) (Real.sin (π*real r)) (cosBound.getD j 0) := by
  obtain ⟨fu, vu⟩ : finite (fsub 0x3f000000#32 (fabsf r)) ∧ real (fsub 0x3f000000#32 (fabsf r)) = 1/2 - |real r| := by
    obtain ⟨fa, va⟩ := mag_word fr
    have T : (0:ℝ) < 2^149 := by positivity
    have cast : |real r| = ((|val r| : ℤ) : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T]; push_cast; rfl
    have b1 : 2^147 ≤ |val r| := by
      have := lo; rw [cast, le_div_iff₀ T] at this
      have : (2:ℝ)^147 ≤ ((|val r| : ℤ) : ℝ) := by refine le_trans (le_of_eq ?_) this; norm_num
      exact_mod_cast this
    have b2 : |val r| ≤ 2^148 := by
      have : |real r| ≤ 1/2 := hi.trans (by norm_num)
      rw [cast, div_le_iff₀ T] at this
      have : ((|val r| : ℤ) : ℝ) ≤ 2^148 := by refine this.trans (le_of_eq ?_); norm_num
      exact_mod_cast this
    have h : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 := ⟨by unfold finite; decide, by decide +kernel⟩
    have n : val (neg (fabsf r)) = -|val r| := by rw [← va]; exact neg_val _
    have fit := fits_step (finite_neg fa) (c := 2^148) (j := 148) (by norm_num) dvd_rfl (by rw [n]; norm_num at *; omega) (by rw [n]; norm_num at *; omega)
    rw [n, show -|val r| + 2^148 = val 0x3f000000#32 - val (fabsf r) by rw [h.2, va]; ring] at fit
    obtain ⟨a, b⟩ := fsub_exact h.1 fa fit
    refine ⟨a, ?_⟩
    rw [cast]; unfold real; rw [b, h.2, va]; push_cast; norm_num; ring
  have C := cos_near fu (by rw [vu, abs_of_nonneg (by linarith [(by positivity : (0:ℝ) ≤ 1/2^24)])]; linarith) hj
    (by rw [vu, abs_of_nonneg (by linarith [(by positivity : (0:ℝ) ≤ 1/2^24)])]; exact hu) rfl rfl
  rw [vu, show π*(1/2 - |real r|) = π/2 - π*|real r| by ring, Real.cos_pi_div_two_sub] at C
  rw [cos_code r big _ _ _ rfl rfl rfl]
  generalize asif_df_add_f _ _ = q at C ⊢
  have z := zero_word
  by_cases s : val r < 0
  · rw [(AsIf.MathCore.flt_iff fr z.1).mpr (by rw [z.2]; exact s), Bool.cond_true]
    have a : |real r| = -real r := by
      refine abs_of_nonpos ?_
      unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast s.le) (by positivity)
    rw [a, mul_neg, Real.sin_neg] at C
    have := Rel.neg C
    rwa [neg_neg] at this
  · have no : flt r 0#32 = false := Bool.eq_false_iff.mpr (fun h => s (by rw [← z.2]; exact (AsIf.MathCore.flt_iff fr z.1).mp h))
    rw [no, Bool.cond_false]
    have a : |real r| = real r := by
      refine abs_of_nonneg ?_
      unfold real; exact div_nonneg (by exact_mod_cast not_lt.mp s) (by positivity)
    rwa [a] at C

end AsIfReal.Tgamma
