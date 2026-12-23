import AsIfReal.DigammaNeg
import AsIfReal.TrigammaWord
import AsIfReal.TrigammaPoint
import AsIfReal.TrigammaSlices

/-! From a sweep over a binade below 0 to the results of the code. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Trigamma AsIfReal.Stirling
open AsIf.Digamma (Plane Marks Tree word listed unitS unitN byValue)
open AsIf.Lgamma (strip)
open AsIfReal.Lgamma (strip_sound frac spotOf)
open AsIfReal.Digamma (mag mag_pos spot weighs_value)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {c i q o : ℕ} {hard : List ℕ} {cuts : Marks} {x : W} {y δ : ℝ}

/-- The code is correct. -/
def Right (x : W) : Prop := Nearest (trigamma (real x)) (as_if_trigammaf_cr x)

theorem positive {w : W} (h : Rounds y w) (y0 : 0 < y) : Nearest y w := by
  rcases h with h | h
  · exact h.2
  · exact absurd h.1 (not_lt.mpr y0.le)

theorem regular_neg (c0 : 42 ≤ c) (c1 : c < 87) (hi : i < 2^23) (np : ∀ n : ℤ, real (word true c i) ≠ n) (h : word true c i ∉ hardWords) :
    as_if_trigammaf_cr (word true c i) = fadd (AsIf.Trigamma.left (word true c i)).hi (AsIf.Trigamma.left (word true c i)).lo := by
  have f := word_fin (neg := true) (b := c) (by omega) hi
  have v := word_neg (b := c) (by omega) hi
  have m := word_mod (neg := true) (b := c) (by omega) hi
  have t := word_nat (neg := true) (b := c) (by omega) hi
  rw [Bool.cond_true] at t
  obtain ⟨fr, -, r0, -⟩ := rest_word f (by rw [v, neg_neg]; exact le_trans (by norm_num) (mag_ge (n := 42) c0))
    (by rw [v, neg_neg]; exact lt_of_lt_of_le (mag_lt (n := 87) hi c1) (by norm_num)) np
  rw [left_eq (by omega) (by omega) (by omega) h, feq_eq fr (by unfold finite; decide +kernel), show val 0#32 = 0 by decide +kernel, decide_eq_false,
    Bool.cond_false]
  intro z
  unfold real at r0; rw [z, Int.cast_zero, zero_div, abs_zero] at r0
  exact absurd r0 (by norm_num)

/-- What a sweep must show for one input: the value is away from the midpoints or the input is listed. -/
theorem right_of (c0 : 42 ≤ c) (c1 : c < 87) (hi : i < 2^23) (np : ∀ n : ℤ, real (word true c i) ≠ n)
    (T : hardAll true c o hard = true) (M : codes true c o cuts = true)
    (free : i + o ∉ listed hard cuts → Digamma.Clear δ (trigamma (real (word true c i))))
    (land : ∀ ex ∈ cuts, ∀ h ∈ ex.2, h.1 = i + o → Digamma.Lands (trigamma (real (word true c i))) h.2.1)
    (cost : ∀ d : ℝ, 0 < d → 1/d^2 ≤ trigamma (real (word true c i)) + 1645/1000 → (c < 63 → d = mag c i) →
      loss d (mag c i)/2^48*trigamma (real (word true c i)) ≤ δ) : Right (word true c i) := by
  have f := word_fin (neg := true) (b := c) (by omega) hi
  have v := word_neg (b := c) (by omega) hi
  obtain ⟨n, hn, low⟩ : ∃ n : ℤ, |real (word true c i) + n| ≤ 1/2 ∧ (c < 63 → n = 0) := by
    by_cases s : c < 63
    · have := mag_lt (n := 63) hi s
      refine ⟨0, ?_, fun _ => rfl⟩
      rw [Int.cast_zero, add_zero, v, abs_neg, abs_of_pos (mag_pos c i)]; norm_num at *; linarith
    · refine ⟨-round (real (word true c i)), ?_, fun h => absurd h s⟩
      have := abs_sub_round (real (word true c i))
      rwa [Int.cast_neg, ← sub_eq_add_neg]
  obtain ⟨p0, p1, near⟩ := left_word f (by rw [v, neg_neg]; exact le_trans (by norm_num) (mag_ge (n := 42) c0))
    (by rw [v, neg_neg]; exact lt_of_lt_of_le (mag_lt (n := 87) hi c1) (by norm_num)) np hn
  have pos : 0 < trigamma (real (word true c i)) := by linarith
  unfold Right
  by_cases h : word true c i ∈ hardWords
  · exact positive (hard_right h) pos
  rw [regular_neg c0 c1 hi np h]
  by_cases l : i + o ∈ listed hard cuts
  · refine positive ?_ pos
    rcases listed_cases l with l | ⟨ex, he, t, ht, e⟩
    · exact (hardAll_sound T l (by rw [Nat.add_sub_cancel])).resolve_left h
    · exact codes_sound M he ht (by rw [e, Nat.add_sub_cancel]) (land ex he t ht e)
  · have a := free l
    have d0 : 0 < |real (word true c i) + n| := by
      rw [abs_pos]; intro z
      exact np (-n) (by push_cast; linarith)
    have e := cost _ d0 p1 fun s => by rw [low s, Int.cast_zero, add_zero, v, abs_neg, abs_of_pos (mag_pos c i)]
    rw [v, neg_neg, ← v] at near
    exact positive (Digamma.rounds_pair near a.1 e (le_trans (by norm_num) a.2.2) a.2.1) pos

/-! ### Between -1/2 and -2^-22 -/

theorem no_integer (c0 : 1 ≤ c) (c1 : c < 64) (hi : i < 2^23) (n : ℤ) : real (word true c i) ≠ n := by
  intro e
  rw [word_neg (by omega) hi] at e
  have a := mag_pos c i
  have b := mag_lt (n := 64) hi c1
  rw [div_self (by positivity)] at b
  have a : (n:ℝ) < 0 := by linarith
  have b : (-1:ℝ) < n := by linarith
  have a : n < 0 := by exact_mod_cast a
  have b : -1 < n := by exact_mod_cast b
  omega

/-! The functions of the models as constants: with the terms themselves the elaborator unfolds them. -/

noncomputable def belowOf (a : ℝ) : ℝ := trigamma (-a)
noncomputable def slowOf (a : ℝ) : ℝ := -trigamma (1+a)
noncomputable def valueAt (q : ℕ) (C ψ : ℝ) : ℝ := q/2^48 * |C+ψ|
noncomputable def lossAt (q : ℕ) (C ψ : ℝ) : ℝ := lossOf q |C+ψ| * |C+ψ| / 2^48

/-- **A binade between `-1/2` and `-2^-22`.** -/
theorem strip_range {K n Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)}
    (H : strip z (below z.P K n) Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop = true) (mg : z.margin = byValue q)
    (hq : (c < 56 ∧ 190 ≤ q) ∨ 362 ≤ q ∨ (59 ≤ c ∧ 160 ≤ q) ∨ (61 ≤ c ∧ 142 ≤ q))
    (T : hardAll true c 0 hard = true) (M : codes true c 0 cuts = true) (c0 : 42 ≤ c) (c1 : c < 63) (hi : i < 2^23) (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) :
    Right (word true c i) := by
  have h1 : AsIfReal.Lgamma.Models z.P (below z.P K n) belowOf := below_models
  have h2 : AsIfReal.Digamma.Weighs z (valueAt q) := weighs_value mg
  obtain ⟨S1, S2⟩ := strip_sound h1 h2 H
  have v := word_neg (b := c) (by omega) hi
  have p : 0 < trigamma (real (word true c i)) := by
    rw [v, trigamma_low (by have := mag_lt (n := 63) hi c1; norm_num at *; linarith) (by linarith [mag_pos c i])]
    have := mag_pos c i
    have l := mag_lt (n := 63) hi c1
    have := trigamma_pos (x := 1 + -mag c i) (by norm_num at *; linarith)
    have x0 : 0 < 1 + -mag c i := by norm_num at *; linarith
    have := lt_of_lt_of_le (by positivity) this
    positivity
  refine right_of c0 (by omega) hi (no_integer (by omega) (by omega) hi) T M (δ := q/2^48*trigamma (real (word true c i))) (fun l => ?_)
    (fun ex he h hh e => ?_) fun d d0 _ e => ?_
  · have a := S1 i i0 i1 (by rwa [Nat.add_zero] at l)
    unfold valueAt belowOf at a
    rw [zero_add, show spotOf (unitN c) (unitS c) (2^23) i = mag c i from rfl, ← v, abs_of_pos p] at a
    exact a
  · have a := S2 ex he h hh
    unfold belowOf at a
    rw [e, Nat.add_zero, show spotOf (unitN c) (unitS c) (2^23) i = mag c i from rfl, ← v] at a
    exact a
  · have e := e c1
    subst e
    have : loss (mag c i) (mag c i) ≤ q := by
      have q1 {k : ℕ} (h : k ≤ q) : (k:ℝ) ≤ q := by exact_mod_cast h
      unfold loss
      rcases hq with ⟨a, b⟩ | b | ⟨a, b⟩ | ⟨a, b⟩
      · have := mag_lt (n := 56) hi a
        rw [ite_eq_left (by norm_num at *; linarith)]; exact_mod_cast q1 b
      · have := q1 b
        split_ifs <;> norm_num at * <;> linarith
      · have := q1 b
        have := mag_ge (n := 59) (i := i) a
        rw [ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith)]
        split_ifs <;> norm_num at * <;> linarith
      · have := q1 b
        have := mag_ge (n := 61) (i := i) a
        rw [ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith)]
        split_ifs <;> norm_num at * <;> linarith
    gcongr

/-! ### From -2^23 to -1/2 -/

/-- The error in terms of the value. -/
theorem loss_of {d a v : ℝ} (d0 : 0 < d) (h : 1/d^2 ≤ v + 1645/1000) (hq : (142:ℝ) ≤ q ∨ (8 ≤ a ∧ (113:ℝ) ≤ q)) : loss d a ≤ lossOf q v := by
  have key {D V : ℝ} (hv : v ≤ V) (D0 : 0 < D) (k : V + 1645/1000 < 1/D^2) : D < d := by
    by_contra n
    have n := not_lt.mp n
    have : 1/D^2 ≤ 1/d^2 := by gcongr
    linarith
  unfold lossOf
  split_ifs with v1 v2
  · have g := key (D := 1/8) v1 (by norm_num) (by norm_num)
    unfold loss
    rw [ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith)]
    rcases hq with h | ⟨h1, h⟩
    · split_ifs <;> linarith
    · rw [ite_eq_right (by linarith)]; exact h
  · have g := key (D := 1/32) v2 (by norm_num) (by norm_num)
    refine le_trans ?_ (le_max_right _ _)
    unfold loss
    rw [ite_eq_right (by norm_num at *; linarith), ite_eq_right (by norm_num at *; linarith)]
    split_ifs <;> norm_num
  · unfold loss; split_ifs <;> norm_num

/-- **A binade below `-1/2`.** The input is `-(m + y/2^g)` with `y = i + o`. -/
theorem lane_range {dX k K K0 K1 K2 n0 n Kt Y a m f0 L f1 start stop : ℕ} {sizes cs : List (ℕ × ℕ)}
    (H : slices z (poles z.P K1) (bulk z.P K0 n0) (slow z.P K2 n) dX k K Kt Y a m f0 L f1 sizes cs hard cuts start stop = true) (mg : z.margin = byLoss q)
    (hq : q ≤ 160) (hq' : 142 ≤ q ∨ (67 ≤ c ∧ 113 ≤ q)) (T : hardAll true c o hard = true) (M : codes true c o cuts = true) (c0 : 63 ≤ c) (c1 : c < 87)
    (hi : i < 2^23) (place : mag c i = m + spot z (i+o)) (cp : 0 < f0) (fr : f0 ≤ (i+o) % 2^z.g) (fr1 : (i+o) % 2^z.g < f1)
    (i0 : start*2^a*2^z.g ≤ i+o) (i1 : i+o < stop*2^a*2^z.g) : Right (word true c i) := by
  have h1 : AsIfReal.Lgamma.Models z.P (poles z.P K1) polesOf := poles_models
  have h2 : AsIfReal.Lgamma.Models z.P (bulk z.P K0 n0) bulkOf := bulk_models
  have h3 : AsIfReal.Lgamma.Models z.P (slow z.P K2 n) slowOf := slow_models
  have h4 : AsIfReal.Digamma.Weighs z (lossAt q) := weighs_loss hq mg
  obtain ⟨S1, S2⟩ := slices_sound h1 h2 h3 h4 H
  have v := word_neg (b := c) (by omega) hi
  have G : (0:ℝ) < 2^z.g := by positivity
  -- The integer and the fraction.
  have r0 : 0 < frac z (i+o) := by
    unfold frac spot
    have : (0:ℝ) < ((i+o) % 2^z.g : ℕ) := by exact_mod_cast (by omega : 0 < (i+o) % 2^z.g)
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
    congr 1
    rw [div_eq_iff G.ne', add_mul, div_mul_cancel₀ _ G.ne', mul_comm]; exact d.symm
  generalize m + (i+o)/2^z.g = w at e
  have val : trigamma (real (word true c i)) = polesOf (frac z (i+o)) + bulkOf (frac z (i+o)) + -trigamma (1 + (m + spot z (i+o))) := by
    rw [v, place, e, trigamma_split _ r0 r1]
  have np : ∀ n : ℤ, real (word true c i) ≠ n := by
    intro n h
    rw [v, place, e] at h
    have a : ((n + (w : ℤ) : ℤ):ℝ) < 0 := by push_cast at h ⊢; linarith
    have b : (-1:ℝ) < ((n + (w : ℤ) : ℤ):ℝ) := by push_cast at h ⊢; linarith
    have a : n + (w : ℤ) < 0 := by exact_mod_cast a
    have b : -1 < n + (w : ℤ) := by exact_mod_cast b
    omega
  refine right_of (by omega) c1 hi np T M (δ := lossOf q |trigamma (real (word true c i))| * |trigamma (real (word true c i))|/2^48) (fun l => ?_)
    (fun ex he h hh e => ?_) fun d d0 h _ => ?_
  · have a := S1 (i+o) i0 i1 fr fr1 l
    unfold lossAt slowOf at a
    rw [val]; exact a
  · have a := S2 ex he h hh
    unfold slowOf at a
    rw [e] at a
    rw [val]; exact a
  · have p : 0 < trigamma (real (word true c i)) := by
      have f := word_fin (neg := true) (b := c) (by omega) hi
      obtain ⟨n, hn⟩ : ∃ n : ℤ, |real (word true c i) + n| ≤ 1/2 :=
        ⟨-round (real (word true c i)), by rw [Int.cast_neg, ← sub_eq_add_neg]; exact abs_sub_round _⟩
      have := (left_word f (by rw [v, neg_neg]; exact le_trans (by norm_num) (mag_ge (n := 42) (by omega)))
        (by rw [v, neg_neg]; exact lt_of_lt_of_le (mag_lt (n := 87) hi c1) (by norm_num)) np hn).1
      linarith
    rw [abs_of_pos p, div_mul_eq_mul_div]
    have := loss_of (q := q) (a := mag c i) d0 h (by
      rcases hq' with h | ⟨h1, h⟩
      · exact .inl (by exact_mod_cast h)
      · exact .inr ⟨le_trans (by norm_num) (mag_ge (n := 67) h1), by exact_mod_cast h⟩)
    gcongr

end AsIfReal.Trigamma
