import AsIfReal.LgammaSweep
import AsIfReal.ErfcxNear
import AsIf.MathCore.LgammaEnd

/-! `log (Gamma x)` from `2^70` to the overflow, and above. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Stirling
open AsIf.Sweep
open AsIf.Digamma (Plane Marks word withLog ratio)
open AsIfReal.Digamma (mag mag_pos mag_lt mag_ge Lands word_pos word_nat word_fin)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {c s k n p r Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks} {S : Model → Gen}
  {F : ℝ → ℝ} {x w : AsIf.MathCore.W}

/-- `log Γ` increases from 2 on. -/
theorem lgam_mono {a b : ℝ} (ha : 2 ≤ a) (h : a ≤ b) : lgam a ≤ lgam b := by
  rw [lgam_eq, lgam_eq]
  exact Real.log_le_log (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans h)) h)

/-! ### The last inputs -/

/-- The result of a run is the listed word. -/
theorem lands_word {y : ℝ} {t : ℕ} (l : Lands y t) (h32 : t < 2^32) (e : w = BitVec.ofNat 32 t) : Rounds y w := by
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := l
  have ew : w.toNat = t := by rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h32
  have key {v : ℝ} {q : AsIf.MathCore.W} (hq : q.toNat = t % 2147483648) (a : cut (t % 2147483648 - 1) < v) (b : v < cut (t % 2147483648)) :
      0 < v ∧ Nearest v q :=
    ⟨lt_of_le_of_lt (by unfold cut; positivity) a, AsIfReal.LogNormPdf.nearest_of_cuts (by omega) (by omega) (by rwa [hq]) (by rwa [hq])⟩
  by_cases g : t < 2147483648
  · obtain ⟨a, b⟩ := l3 g
    exact .inl (key (by omega) a b)
  · obtain ⟨a, b⟩ := l4 (by omega)
    obtain ⟨y0, N⟩ := key (q := w &&& 0x7fffffff#32) (by rw [AsIf.MathCore.mag_eq, ew]) a b
    exact .inr ⟨by linarith, by omega, N⟩

theorem ends_right (h0 : 0x7c44af4e ≤ x.toNat) (h1 : x.toNat < 0x7c44af8e) : Right x := by
  obtain ⟨i, hi, e⟩ : ∃ i < 64, x.toNat = 0x7c44af4e+i := ⟨x.toNat - 0x7c44af4e, by omega, by omega⟩
  have ex : at1 (ends.getD i []) 0#32 = x := by
    rw [ends_all i hi]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have size : ends.length = 64 := by decide +kernel
  have li : i < ends.length := by rw [size]; exact hi
  have g : ends.getD i [] = ends[i] := List.getD_eq_getElem _ _ li
  rw [g] at ex
  have m : ends[i] ∈ (ends.drop (8*(i/8))).take 8 := by
    refine List.mem_iff_getElem.mpr ⟨i%8, ?_, ?_⟩
    · rw [List.length_take, List.length_drop, size]; omega
    · rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  have run := end_runs (i/8) (by omega)
  unfold endRuns at run
  rw [List.all_eq_true] at run
  have run := run _ m
  rw [forceWord_eq, ex] at run
  have v := ends_value
  unfold withLog at v
  rw [AsIf.Digamma.ratioF_eq, List.all_eq_true] at v
  have v := v _ (List.getElem_mem li)
  rw [forceWord_eq, forceInt_eq, ex] at v
  refine .inr (.inr ?_)
  rw [eq_of_beq run]
  exact posTest_sound two_log (by decide) v rfl

/-- The value at the first input with the result `+∞`. -/
theorem over_value : (2^25-1)*2^103 < lgam (real 0x7c44af8e#32) := by
  have t := over_test
  unfold withLog at t
  rw [AsIf.Digamma.ratioF_eq] at t
  obtain ⟨m, t, q⟩ := farG_models two_log (by decide) (Nat.pow_pos (by decide)) (by decide +kernel) t
  have q := q 0 (by norm_num)
  have v : (((val 0x7c44af8e#32).natAbs : ℕ) : ℤ) = val 0x7c44af8e#32 := by decide +kernel
  have e : (((val 0x7c44af8e#32).natAbs : ℕ) : ℝ)/2^149 = real 0x7c44af8e#32 := by unfold real; rw [← Int.cast_natCast, v]
  rw [mul_zero, add_zero, Nat.cast_pow, Nat.cast_ofNat, e] at q
  have l := q.lower (by norm_num)
  have t : (((2^25-1)*2^103*2^120 : ℕ) : ℤ) < m.lo := of_decide_eq_true t
  have t := (Int.cast_lt (R := ℝ)).mpr t
  have T : (0:ℝ) < 2^120 := by positivity
  refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ l) T.le
  refine lt_of_le_of_lt (le_of_eq ?_) t
  push_cast; norm_num

theorem over_mono (h0 : 0x7c44af8e ≤ x.toNat) (h1 : x.toNat < 0x7f800000) : lgam (real 0x7c44af8e#32) ≤ lgam (real x) := by
  refine lgam_mono ?_ ?_
  · have : val 0x7c44af8e#32 = 12889998*2^247 := by decide +kernel
    unfold real; rw [this]; norm_num
  · have e1 : val 0x7c44af8e#32 = (value AsIf.EFT.Lane.F.n 0x7c44af8e : ℕ) := by decide +kernel
    have e2 : val x = (value AsIf.EFT.Lane.F.n x.toNat : ℕ) := by
      have a := (val_code x).1
      have b := (val_code x).2.1 (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at a
      omega
    have l : val 0x7c44af8e#32 ≤ val x := by rw [e1, e2]; exact Int.ofNat_le.mpr (value_le.mpr h0)
    unfold real
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr l) (by positivity)

/-- Finite inputs from `0x7c44af8e` on have the result `+∞`. -/
theorem over_right (h0 : 0x7c44af8e ≤ x.toNat) (h1 : x.toNat < 0x7f800000) :
    as_if_lgammaf_cr x = 0x7f800000#32 ∧ Nearest (lgam (real x)) 0x7f800000#32 := by
  have soft : x ∉ hardWords := by
    intro h
    have t : (hardWords.all fun y => !(Nat.ble 0x7c44af8e y.toNat && Nat.blt y.toNat 0x7f800000)) = true := by decide +kernel
    have a : (!(Nat.ble 0x7c44af8e x.toNat && Nat.blt x.toNat 0x7f800000)) = true := List.all_eq_true.mp t x h
    rw [Nat.ble_eq.mpr h0, Nat.blt_eq.mpr h1] at a
    exact absurd a (by decide)
  constructor
  · rw [next_eq (by omega) (by omega) soft]
    unfold next
    have n : (0x7c44af8e#32 : W).toNat = 0x7c44af8e := by decide +kernel
    have a : BitVec.ule 0x7c44af8e#32 x = true := by rw [BitVec.ule, decide_eq_true_eq, n]; exact h0
    have q : decide (x.toNat < 2^31) = true := decide_eq_true (by omega)
    rw [q, Bool.cond_true, a, Bool.cond_true]
  · have v := over_value.trans_le (over_mono h0 h1)
    generalize lgam (real x) = y at v ⊢
    exact AsIfReal.Erfcx.nearest_over v

/-! ### From `2^70` on -/

/-- The bound for `cost_top`. -/
theorem top_value {X : ℝ} (h : 2 ≤ X) (h1 : X ≤ 12889933*2^98) : lgam X ≤ (1 - 1/2^19)*2^128 := by
  refine (lgam_mono h h1).trans ?_
  have s := (abs_le.mp (ser_small (x := 12889933*2^98) (by norm_num))).2
  have a : log (12889933*2^98) ≤ 843004/10000 := by
    have e : (12889933:ℝ)*2^98 = 12889933/2^23*2^121 := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have l : log (12889933/2^23) ≤ 42958/100000 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have b : log (2*Real.pi)/2 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2*Real.pi by positivity)
    have := Real.pi_lt_d2
    have : log (2*Real.pi) ≤ 4 := by
      have : log (2*Real.pi) ≤ log (2^3) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      push_cast at *; linarith
    linarith
  have m : ((12889933:ℝ)*2^98 - 1/2)*log (12889933*2^98) ≤ (12889933*2^98 - 1/2)*(843004/10000) :=
    mul_le_mul_of_nonneg_left a (by norm_num)
  have c : (1:ℝ)/(11*(12889933*2^98)) ≤ 1 := by norm_num
  have d : ((12889933:ℝ)*2^98 - 1/2)*(843004/10000) - 12889933*2^98 + 3 ≤ (1 - 1/2^19)*2^128 := by norm_num
  linarith

/-- The positive inputs of the binade `c` with significands from `p` to `r`, below `0x7c44af4e`. -/
def Top (c p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → (c+63)*2^23 + i < 0x7c44af4e → Right (word false c i)

theorem Top.trans {r' : ℕ} (h : Top c p r) (h' : Top c r r') : Top c p r' := fun i a b => (Nat.lt_or_ge i r).elim (h i a) fun l => h' i l b

/-- **A part of a binade from `2^70` on.** Inputs from `0x7c44af4e` on are left out. -/
theorem top_part (hS : ∀ L, Two z.P L → Models z.P (S L) lgam) (mg : z.margin = byPair 0 s 0)
    (w : (Nat.ble 134 c && Nat.ble c 185 && Nat.ble (stop*2^u) (2^23) && Nat.ble 28 s) = true)
    (H : partOk S z Kt c u b top sizes hard cuts start stop = true)
    (T : hardAll n false c 0 (hard.filter fun y => Nat.blt ((c+63)*2^23+y) 0x7c44af4e) = true)
    (M : codes false c 0 cuts = true ∨ plain c cuts = true ∧ ∀ ex ∈ cuts, ∀ t ∈ ex.2, t.2.1 < 2^32) :
    Top c (start*2^u) (stop*2^u) := by
  intro i i0 i1 lim
  unfold partOk withLog at H
  rw [AsIf.Digamma.ratioF_eq] at H
  simp only [Bool.and_eq_true, Nat.ble_eq] at w
  obtain ⟨⟨⟨c0, c1⟩, e⟩, hs⟩ := w
  have hi : i < 2^23 := by omega
  refine pos_core (hS _ two_log) H mg rfl (by omega) hi (by omega) i0 i1 (fun l => ?_) (fun ex he t ht g a => ?_) fun _ => ?_
  · exact listed_pos (by omega) hi (by omega) (fun g => hardAll_pos T (List.mem_filter.mpr ⟨l, Nat.blt_eq.mpr lim⟩) g) rfl
  · rcases M with M | ⟨M, small⟩
    · exact listed_pos (by omega) hi (by omega) (fun _ => .inr (.inr (codes_pos M he ht (by rw [g, Nat.sub_zero]) a))) rfl
    · unfold plain at M
      simp only [List.all_eq_true, forceWord_eq] at M
      have r := M ex he t ht
      rw [g] at r
      exact .inr (.inr (lands_word a (small ex he t ht) (eq_of_beq r)))
  · have v := word_pos (b := c) (by omega) hi
    have x0 : (2:ℝ)^70 ≤ mag c i := le_trans (by norm_num) (mag_ge (n := 134) c0)
    have t := word_nat (neg := false) (b := c) (by omega) hi
    rw [Bool.cond_false, Nat.zero_add] at t
    have x1 : mag c i ≤ 12889933*2^98 := by
      rw [← v]
      have a := (val_code (word false c i)).1
      have b := (val_code (word false c i)).2.1 (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at a
      have l := value_le.mpr (show (word false c i).toNat ≤ 0x7c44af4d by omega)
      have e : value AsIf.EFT.Lane.F.n 0x7c44af4d = 12889933*2^247 := by decide +kernel
      rw [e, ← a] at l
      have : val (word false c i) ≤ 12889933*2^247 := by omega
      have := (Int.cast_le (R := ℝ)).mpr this
      unfold real; rw [div_le_iff₀ (by positivity)]
      refine this.trans_eq ?_
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat, mul_assoc, ← pow_add]
    have k := cost_top (x := word false c i) (word_fin (by omega) hi) (by rwa [v]) (by rw [v]; exact x1.trans (by norm_num))
      (by rw [v]; exact top_value (le_trans (by norm_num) x0) x1)
    rw [v] at k
    refine Cost.of k ?_
    have : (28:ℝ) ≤ s := by exact_mod_cast hs
    have := mul_le_mul_of_nonneg_right this (abs_nonneg (lgam (mag c i)))
    push_cast; linarith

end AsIfReal.Lgamma
