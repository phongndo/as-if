import AsIfReal.LgammaLeft
import AsIfReal.LgammaFar
import AsIf.MathCore.LgammaSweep

/-! What the sweeps say about the inputs of a binade. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Stirling
open AsIf.Digamma (Plane Marks word withLog)
open AsIfReal.Digamma (mag mag_pos mag_lt)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {c s k n p r Kt u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks} {S : Model → Gen}
  {F : ℝ → ℝ}

/-- The positive inputs of the binade `c` with significands from `p` to `r` have the correct result. -/
def Up (c p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → Right (word false c i)

/-- The same for negative inputs above `-1`. -/
def Down (c p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → Right (word true c i)

theorem Up.trans {r' : ℕ} (h : Up c p r) (h' : Up c r r') : Up c p r' := fun i a b => (Nat.lt_or_ge i r).elim (h i a) fun l => h' i l b
theorem Down.trans {r' : ℕ} (h : Down c p r) (h' : Down c r r') : Down c p r' := fun i a b => (Nat.lt_or_ge i r).elim (h i a) fun l => h' i l b

/-- `log |Gamma X|` next to 0. -/
theorem lgam_near {X : ℝ} (h : -1 < X) (h0 : X ≠ 0) : lgam X = -log |X| + lgam (1+X) := by
  rw [lgam_small h h0, lgam_middle h]; ring

theorem posG_all {P K n s : ℕ} (hP : P ≤ 139) : ∀ L, Two P L → Models P (posG P K L n s) lgam := fun _ h => posG_models h hP n s
theorem farG_all {P K : ℕ} (hP : P ≤ 139) : ∀ L, Two P L → Models P (farG P K L) lgam := fun _ h => farG_models h hP
theorem negG_all {P K n s : ℕ} (hP : P ≤ 139) : ∀ L, Two P L → Models P (negG P K L n s) left := fun _ h => negG_models h hP n s

/-- The function of `smallG`. -/
noncomputable def nearF (neg : Bool) (x : ℝ) : ℝ := -log x + lgam (1 + (if neg then -x else x))

theorem smallG_all {P K : ℕ} {neg : Bool} : ∀ L, Two P L → Models P (smallG P K L neg 110 nearOne) (nearF neg) := fun _ h =>
  smallG_models h fun _ hx => nearOne_near hx

/-- **A part of a binade above 0.** -/
theorem up_part (hS : ∀ L, Two z.P L → Models z.P (S L) F) (hF : ∀ x : ℝ, 0 < x → F x = lgam x) (mg : z.margin = byPair 0 s k)
    (w : (Nat.ble 1 c && Nat.ble (stop*2^u) (2^23) && fit c s k (start*2^u) (stop*2^u)) = true)
    (e : (edge c).all (fun y => Nat.blt y (start*2^u) || Nat.ble (stop*2^u) y || hard.contains y) = true)
    (H : partOk S z Kt c u b top sizes hard cuts start stop = true) (T : hardAll n false c 0 hard = true) (M : codes false c 0 cuts = true) :
    Up c (start*2^u) (stop*2^u) := by
  intro i i0 i1
  unfold partOk withLog at H
  rw [AsIf.Digamma.ratioF_eq] at H
  simp only [Bool.and_eq_true, Nat.ble_eq] at w
  refine pos_range (hS _ two_log) H mg (hF _ (mag_pos c i)) T M w.1.1 w.2 (fun y hy => ?_) (by omega) i0 i1
  have := List.all_eq_true.mp e y hy
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, List.contains_iff_mem] at this
  tauto

/-- **A part of a binade between `-1/2` and 0.** -/
theorem down_part (hS : ∀ L, Two z.P L → Models z.P (S L) F) (hF : ∀ x : ℝ, 0 < x → x < 1 → F x = lgam (-x)) (mg : z.margin = byPair 0 14 k)
    (w : (Nat.ble 1 c && Nat.blt c 63 && Nat.ble (stop*2^u) (2^23) && fitN c k (stop*2^u)) = true)
    (H : partOk S z Kt c u b top sizes hard cuts start stop = true) (T : hardAll n true c 0 hard = true) (M : codes true c 0 cuts = true) :
    Down c (start*2^u) (stop*2^u) := by
  intro i i0 i1
  unfold partOk withLog at H
  rw [AsIf.Digamma.ratioF_eq] at H
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at w
  have hi : i < 2^23 := by omega
  have l : mag c i < 1 := by
    exact lt_of_lt_of_le (mag_lt (n := 63) hi (by omega)) (by norm_num)
  exact neg_range (hS _ two_log) H mg (hF _ (mag_pos c i) l) T M w.1.1.1 w.1.1.2 w.2 hi i0 i1

theorem up_lgam : ∀ x : ℝ, 0 < x → lgam x = lgam x := fun _ _ => rfl
theorem up_near : ∀ x : ℝ, 0 < x → nearF false x = lgam x := fun x hx => by
  unfold nearF; rw [lgam_near (by linarith) hx.ne', abs_of_pos hx]; simp
theorem down_near : ∀ x : ℝ, 0 < x → x < 1 → nearF true x = lgam (-x) := fun x hx h => by
  unfold nearF; rw [lgam_near (X := -x) (by linarith) (by linarith), abs_neg, abs_of_pos hx]; simp
theorem down_left : ∀ x : ℝ, 0 < x → x < 1 → left x = lgam (-x) := fun x hx h => by
  unfold left; rw [lgam_near (X := -x) (by linarith) (by linarith), abs_neg, abs_of_pos hx]; ring_nf


/-! ### Below `-1/2` -/

variable {K1 K0 n0 s0 K2 n1 s1 dX kt K Y a m f0 L f1 E : ℕ} {cs : List (ℕ × ℕ)}

/-- **A part of a binade below `-1`**: some integers, and a range of fractions. -/
theorem lane_part (H : rowsOk z K1 K0 n0 s0 K2 n1 s1 dX kt K Kt Y a m f0 L f1 sizes cs hard cuts start stop = true)
    (T : hardAll n true (64+E) 0 hard = true) (M : codes true (64+E) 0 cuts = true) (mg : z.margin = byPair 58 s k)
    (w : (Nat.ble z.P 139 && laneOk (64+E) s k && Nat.beq (z.g+E) 23 && Nat.blt E 23 && Nat.beq m (2^E) && Nat.blt 0 f0 &&
      Nat.ble (stop*2^a*2^z.g) (2^23)) = true) : Zone (64+E) 0 z.g f0 f1 (start*2^a*2^z.g) (stop*2^a*2^z.g) := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at w
  obtain ⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩ := w
  exact zone_lane w1 rfl H mg w2 w3 w4 rfl w5 T M w6 rfl rfl w7

/-- A range of numbers in `(-1, -1/2]`. -/
theorem half_part (H : rowsOk z K1 K0 n0 s0 K2 n1 s1 dX kt K Kt Y 0 0 f0 L f1 sizes cs hard cuts 0 1 = true)
    (T : hardAll n true 63 (2^23) hard = true) (M : codes true 63 (2^23) cuts = true) (mg : z.margin = byPair 58 s k)
    (w : (Nat.ble z.P 139 && laneOk 63 s k && Nat.beq z.g 24 && Nat.blt 0 f0 &&
      (Nat.ble (2^23+2) f0 || (hard.contains (2^23) && hard.contains (2^23+1)))) = true) : Zone 63 (2^23) 24 f0 f1 0 (2^23) := by
  simp only [-Nat.reducePow, -Nat.reduceAdd, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, List.contains_iff_mem] at w
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := w
  exact zone_half w1 rfl H mg w2 w3 T M w4 w5 (by norm_num) (by norm_num) le_rfl

end AsIfReal.Lgamma
