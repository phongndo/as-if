import AsIfReal.TrigammaRange
import AsIfReal.TrigammaRight

/-! From a sweep over a positive binade from `2^-22` to `2^33` to the results of the code. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Stirling AsIf.Trigamma AsIfReal.Stirling
open AsIf.Digamma (Plane Marks word listed unitS unitN byValue)
open AsIf.Lgamma (strip)
open AsIfReal.Lgamma (strip_sound spotOf)
open AsIfReal.Digamma (mag mag_pos weighs_value)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {c i q p r : ℕ} {hard : List ℕ} {cuts : Marks}

/-- **A positive binade.** -/
theorem above_range {K n Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)}
    (H : strip z (above z.P K n) Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop = true) (mg : z.margin = byValue q)
    (hq : need c ≤ 4096*q) (T : hardAll false c 0 hard = true) (M : codes false c 0 cuts = true) (c0 : 42 ≤ c) (c1 : c < 97) (hi : i < 2^23)
    (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) : Right (word false c i) := by
  have h1 : AsIfReal.Lgamma.Models z.P (above z.P K n) trigamma := above_models
  have h2 : AsIfReal.Digamma.Weighs z (valueAt q) := weighs_value mg
  obtain ⟨S1, S2⟩ := strip_sound h1 h2 H
  have f := word_fin (neg := false) (b := c) (by omega) hi
  have v := word_pos (b := c) (by omega) hi
  have m := word_nat (neg := false) (b := c) (by omega) hi
  rw [Bool.cond_false, Nat.zero_add] at m
  have pos : 0 < trigamma (real (word false c i)) := by
    rw [v]
    have := mag_pos c i
    exact lt_of_lt_of_le (by positivity) (trigamma_pos this)
  unfold Right
  by_cases h : word false c i ∈ hardWords
  · exact positive (hard_right h) pos
  rw [right_eq (by omega) (by omega) h]
  by_cases l : i ∈ listed hard cuts
  · refine positive ?_ pos
    rcases listed_cases l with l | ⟨ex, he, t, ht, e⟩
    · exact (hardAll_sound T l (by rw [Nat.sub_zero])).resolve_left h
    · refine codes_sound M he ht (by rw [e, Nat.sub_zero]) ?_
      have a := S2 ex he t ht
      rw [e, show spotOf (unitN c) (unitS c) (2^23) i = mag c i from rfl, ← v] at a
      exact a
  · have a := S1 i i0 i1 l
    unfold valueAt at a
    rw [zero_add, show spotOf (unitN c) (unitS c) (2^23) i = mag c i from rfl, ← v, abs_of_pos pos] at a
    have two : (0:ℝ) < 2^64 := by positivity
    have near := pos_near f c0 (by omega)
      (by rw [v, ← div_le_iff₀ two]; exact mag_ge (le_refl c)) (by rw [v, ← lt_div_iff₀ two]; exact mag_lt hi (Nat.lt_succ_self c))
    have le : ((need c : ℕ):ℝ)/2^60*trigamma (real (word false c i)) ≤ q/2^48*trigamma (real (word false c i)) := by
      have k : ((need c : ℕ):ℝ) ≤ 4096*q := by exact_mod_cast hq
      have k : ((need c : ℕ):ℝ)/2^60 ≤ q/2^48 := by
        calc ((need c : ℕ):ℝ)/2^60 ≤ 4096*q/2^60 := by gcongr
          _ = _ := by ring
      gcongr
    exact positive (Digamma.rounds_pair near a.1 le (le_trans (by norm_num) a.2.2) a.2.1) pos

/-- The significands from `p` to `r` of a positive binade give the right result. -/
def OnR (c p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → Right (word false c i)

theorem OnR.trans {r' : ℕ} (h : OnR c p r) (h' : OnR c r r') : OnR c p r' := fun i a b =>
  (Nat.lt_or_ge i r).elim (fun l => h i a l) fun l => h' i l b

theorem on_above {K n Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)}
    (H : strip z (above z.P K n) Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop = true) (mg : z.margin = byValue q)
    (hq : need c ≤ 4096*q) (T : hardAll false c 0 hard = true) (M : codes false c 0 cuts = true) (c0 : 42 ≤ c) (c1 : c < 97)
    (hp : start*2^u = p) (hr : stop*2^u = r) (r1 : r ≤ 2^23) : OnR c p r := fun _ i0 i1 =>
  above_range H mg hq T M c0 c1 (lt_of_lt_of_le i1 r1) (hp.le.trans i0) (lt_of_lt_of_eq i1 hr.symm)

theorem OnR.word {x : W} (h : OnR c 0 (2^23)) (s : x.toNat < 2^31) (hc : x.toNat/2^23 = c + 63) (c0 : 1 ≤ c) : Right x := by
  have w := word_form (x := x) (by omega)
  rw [decide_eq_false (by omega), show x.toNat % 2^31/2^23 - 63 = c by omega] at w
  rw [w]
  exact h _ (Nat.zero_le _) (Nat.mod_lt _ (by decide))

end AsIfReal.Trigamma
