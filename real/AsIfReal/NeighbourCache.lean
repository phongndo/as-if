import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import AsIf.Optimizations.LaneSearch

/-!
**The margin of the neighbour cache in llama.cpp's IQ2 types is wide enough.**

`iq2_find_best_neighbour` compares the distances `Σ w*(s*q - x)²` of 8 weights in binary32. `iq2_find_best_neighbour_cached`
compares `s*Σ w*q² - Σ 2*w*x*q` in binary64, and takes its winner without the exact search only if every other score is above
the best one by more than `(2^-18*size + 2^-100*size_subnormal)/s`. The patch `benchmarks/gguf_quant/iq/lanes.patch` drops
the cache, so its bytes are those of stock only if such a winner is also the winner of the exact search. `exact_winner` says so.

* `dist_near`: 23 rounding errors of the size bound the distance that the exact search computes.
* `order_kept`: a gap of 46 of them keeps the order. The margin of the cache is 64.
* `score_near`: the same for the score in binary64.
* `exact_winner`: the exact search ends at the winner of the cache.
* `skip_same`: stock also skips a scale that gives the same levels as the scale before it. The patch takes such a scale again,
  and by rounding it can win against itself. The state is the same.

Rounding is any function with a relative error up to `2^-24` and an absolute one up to `2^-150` (`2^-53` and `2^-1075`), which holds
for rounding to nearest. Not in the model: overflow, which the bounds `size < 2^100` and `size_subnormal < 2^100` of the C exclude;
that the terms `2*w*x*q` and `w*q*q` are exact in binary64, because they have at most 52 bits; and the rounding of the
tolerance, a sum of positive numbers, for which `exact_winner` allows a relative error of `2^-30`. The link to the C is by reading.
-/

namespace AsIfReal.NeighbourCache
open Finset

set_option maxRecDepth 10000

/-- Rounding with the relative error `u` and the absolute error `η` for small results -/
def Rounds (u η : ℝ) (rnd : ℝ → ℝ) : Prop := ∀ x, |rnd x - x| ≤ u * |x| + η

/-- One term of the exact search, `weight*diff*diff` with `diff = scale*q - x` -/
noncomputable def term (rnd : ℝ → ℝ) (s x w q : ℝ) : ℝ :=
  rnd (rnd (w * rnd (rnd (s * q) - x)) * rnd (rnd (s * q) - x))

/-- The distance to a neighbour with the levels `q`, summed in the order of the C -/
noncomputable def dist (rnd : ℝ → ℝ) (s : ℝ) (x w q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => rnd (dist rnd s x w q n + term rnd s (x n) (w n) (q n))

/-- A sum of terms, rounded after each addition -/
noncomputable def total (rnd : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => rnd (total rnd t n + t n)

/-- `size` of the C -/
noncomputable def size (s : ℝ) (x w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, w i * (7 * s + |x i|) ^ 2

/-- `size_subnormal` of the C -/
noncomputable def small (s : ℝ) (x w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, (1 + w i) * (1 + 7 * s + |x i|) ^ 2

/-- The distance without rounding -/
noncomputable def true_dist (s : ℝ) (x w q : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, w i * (s * q i - x i) ^ 2

/-- One term has at most 7 rounding errors. -/
theorem term_near {rnd : ℝ → ℝ} {u η : ℝ} (r : Rounds u η rnd) (u0 : 0 ≤ u) (u1 : u ≤ 1/1000) (h0 : 0 ≤ η) (h1 : η ≤ 1/1000)
    {s x w q : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (q0 : 0 ≤ q) (q7 : q ≤ 7) :
    |term rnd s x w q - w * (s * q - x) ^ 2| ≤
      7 * u * (w * (7 * s + |x|) ^ 2) + 100 * η * ((1 + w) * (1 + 7 * s + |x|) ^ 2) := by
  unfold term
  set A := 7 * s + |x| with hA
  set p := rnd (s * q)
  set e := rnd (p - x)
  set m := rnd (w * e)
  have A0 : 0 ≤ A := by positivity
  have sq : |s * q| ≤ 7 * s := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have hp : |p - s * q| ≤ u * A + η := (r _).trans (by gcongr; linarith [abs_nonneg x])
  have hr : |s * q - x| ≤ A := (abs_sub _ _).trans (by linarith)
  have hpx : |p - x| ≤ A + (u * A + η) := by
    have := abs_add_le (p - s * q) (s * q - x)
    rw [show p - s * q + (s * q - x) = p - x by ring] at this
    linarith
  have uA : u * A ≤ 1/1000 * A := by gcongr
  have uh : u * η ≤ 1/1000 * η := by gcongr
  have he : |e - (s * q - x)| ≤ 2.002 * (u * A) + 3 * η := by
    have a := r (p - x)
    have b := abs_add_le (e - (p - x)) (p - s * q)
    rw [show e - (p - x) + (p - s * q) = e - (s * q - x) by ring] at b
    have c : u * |p - x| ≤ u * (A + (u * A + η)) := by gcongr
    have d : u * (u * A) ≤ 1/1000 * (u * A) := by gcongr
    have : u * (A + (u * A + η)) = u * A + u * (u * A) + u * η := by ring
    linarith [mul_nonneg u0 A0]
  have ha : |e| ≤ 1.003 * A + 3 * η := by
    have b := abs_add_le (e - (s * q - x)) (s * q - x)
    rw [sub_add_cancel] at b
    linarith
  have hm : |m - w * e| ≤ u * (w * |e|) + η := by
    have := r (w * e); rwa [abs_mul, abs_of_nonneg hw] at this
  have hm' : |m| ≤ 1.001 * (w * |e|) + η := by
    have b := abs_add_le (m - w * e) (w * e)
    rw [sub_add_cancel, abs_mul w, abs_of_nonneg hw] at b
    have : u * (w * |e|) ≤ 1/1000 * (w * |e|) := by gcongr
    linarith
  have ht : |rnd (m * e) - m * e| ≤ u * (|m| * |e|) + η := by have := r (m * e); rwa [abs_mul] at this
  -- three parts of the error
  have split : |rnd (m * e) - w * (s * q - x) ^ 2| ≤
      |rnd (m * e) - m * e| + |m - w * e| * |e| + w * (|e - (s * q - x)| * (|e| + |s * q - x|)) := by
    have : rnd (m * e) - w * (s * q - x) ^ 2 =
      (rnd (m * e) - m * e) + (m - w * e) * e + w * ((e - (s * q - x)) * (e + (s * q - x))) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_mul (m - w * e)])) ?_)
    rw [abs_mul w, abs_of_nonneg hw, abs_mul (e - (s * q - x))]
    gcongr
    exact abs_add_le _ _
  set S := (1 + w) * (1 + 7 * s + |x|) ^ 2 with hS
  have S' : S = (1 + w) * (1 + A) ^ 2 := by rw [hS, hA]; ring
  have wA : 0 ≤ w * A := by positivity
  have wAA : 0 ≤ w * A ^ 2 := by positivity
  have s1 : w * A + w + A + 1 ≤ S := by rw [S']; nlinarith [sq_nonneg A]
  have s0 : 0 ≤ S := by linarith
  have a0 := abs_nonneg e
  have hh : η * η ≤ 1/1000 * η := by gcongr
  have aa : w * |e| ^ 2 ≤ 1.007 * (w * A ^ 2) + 7 * (η * S) := by
    have h : w * |e| ^ 2 ≤ w * (1.003 * A + 3 * η) ^ 2 := by gcongr
    have k : w * (1.003 * A + 3 * η) ^ 2 = 1.006009 * (w * A ^ 2) + 6.018 * (η * (w * A)) + 9 * (η * η * w) := by ring
    have k1 : η * (w * A) + η * w ≤ η * S := by rw [← mul_add]; gcongr; linarith
    have k2 : η * η * w ≤ 1/1000 * η * w := by gcongr
    linarith [mul_nonneg h0 hw, mul_nonneg h0 wA]
  have e1 : η * |e| ≤ 2 * (η * S) := by
    have h : η * |e| ≤ η * (1.003 * A + 3 * η) := by gcongr
    have k : η * (1.003 * A + 3 * η) = 1.003 * (η * A) + 3 * (η * η) := by ring
    have k1 : η * A + η * 1 ≤ η * S := by rw [← mul_add]; gcongr; linarith
    linarith [mul_nonneg h0 A0]
  have one : η ≤ η * S := le_mul_of_one_le_right h0 (by linarith)
  have hS0 : 0 ≤ η * S := by positivity
  have p1 : u * (|m| * |e|) ≤ 1.009 * (u * (w * A ^ 2)) + η * S := by
    have h : u * (|m| * |e|) ≤ u * ((1.001 * (w * |e|) + η) * |e|) := by gcongr
    have k : u * ((1.001 * (w * |e|) + η) * |e|) = 1.001 * (u * (w * |e| ^ 2)) + u * (η * |e|) := by ring
    have k1 : u * (w * |e| ^ 2) ≤ u * (1.007 * (w * A ^ 2) + 7 * (η * S)) := by gcongr
    have k2 : u * (η * S) ≤ 1/1000 * (η * S) := by gcongr
    have k3 : u * (η * |e|) ≤ 1/1000 * (η * |e|) := by gcongr
    linarith [mul_nonneg u0 wAA]
  have p2 : |m - w * e| * |e| ≤ 1.007 * (u * (w * A ^ 2)) + 3 * (η * S) := by
    have h : |m - w * e| * |e| ≤ (u * (w * |e|) + η) * |e| := by gcongr
    have k : (u * (w * |e|) + η) * |e| = u * (w * |e| ^ 2) + η * |e| := by ring
    have k1 : u * (w * |e| ^ 2) ≤ u * (1.007 * (w * A ^ 2) + 7 * (η * S)) := by gcongr
    have k2 : u * (η * S) ≤ 1/1000 * (η * S) := by gcongr
    linarith
  have p3 : w * (|e - (s * q - x)| * (|e| + |s * q - x|)) ≤ 4.02 * (u * (w * A ^ 2)) + 20 * (η * S) := by
    have h : w * (|e - (s * q - x)| * (|e| + |s * q - x|)) ≤
        w * ((2.002 * (u * A) + 3 * η) * ((1.003 * A + 3 * η) + A)) := by gcongr
    have k : w * ((2.002 * (u * A) + 3 * η) * ((1.003 * A + 3 * η) + A)) =
      4.010006 * (u * (w * A ^ 2)) + 6.006 * (u * (η * (w * A))) + 6.009 * (η * (w * A)) + 9 * (η * η * w) := by ring
    have k1 : η * (w * A) + η * w ≤ η * S := by rw [← mul_add]; gcongr; linarith
    have k2 : η * η * w ≤ 1/1000 * η * w := by gcongr
    have k3 : u * (η * (w * A)) ≤ 1/1000 * (η * (w * A)) := by gcongr
    linarith [mul_nonneg h0 hw, mul_nonneg h0 wA, mul_nonneg u0 wAA]
  linarith [mul_nonneg u0 wAA]

variable {rnd : ℝ → ℝ} {u η : ℝ} {s : ℝ} {x w q q' : ℕ → ℝ}

theorem size_nonneg (hw : ∀ i, 0 ≤ w i) (n : ℕ) : 0 ≤ size s x w n :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem small_ge (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (n : ℕ) : (1 + 7 * s) ^ 2 ≤ small s x w (n + 1) := by
  have h : ∀ i, (1 + 7 * s) ^ 2 ≤ (1 + w i) * (1 + 7 * s + |x i|) ^ 2 := fun i => by
    have a : (1 + 7 * s) ^ 2 ≤ (1 + 7 * s + |x i|) ^ 2 := by
      have := abs_nonneg (x i)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [hw i, sq_nonneg (1 + 7 * s + |x i|)]
  unfold small
  rw [sum_range_succ]
  linarith [h n, sum_nonneg fun i (_ : i ∈ range n) => (sq_nonneg _).trans (h i)]

theorem true_le (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (q0 : ∀ i, 0 ≤ q i) (q7 : ∀ i, q i ≤ 7) (n : ℕ) :
    |true_dist s x w q n| ≤ size s x w n := by
  unfold true_dist size
  rw [abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [← sq_abs (s * q i - x i)]
  have : |s * q i| ≤ 7 * s := by rw [abs_of_nonneg (mul_nonneg hs (q0 i))]; nlinarith [q7 i]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2

/-- **The distance of the exact search has at most 23 rounding errors of its size.** -/
theorem dist_near (r : Rounds u η rnd) (u0 : 0 ≤ u) (u1 : u ≤ 1/1000) (h0 : 0 ≤ η) (h1 : η ≤ 1/1000)
    (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (q0 : ∀ i, 0 ≤ q i) (q7 : ∀ i, q i ≤ 7) (n : ℕ) (n8 : n ≤ 8) :
    |dist rnd s x w q n - true_dist s x w q n| ≤ (7 + 2 * n) * u * size s x w n + (100 + 2 * n) * η * small s x w n := by
  induction n with
  | zero => simp [dist, true_dist, size, small]
  | succ n ih =>
    have ih := ih (by omega)
    have n7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have t := term_near r u0 u1 h0 h1 (x := x n) hs (hw n) (q0 n) (q7 n)
    have big := small_ge (x := x) hs hw n
    have Z0 := size_nonneg (s := s) (x := x) hw n
    have z0 : 0 ≤ w n * (7 * s + |x n|) ^ 2 := mul_nonneg (hw n) (sq_nonneg _)
    have S0 : 0 ≤ small s x w n := sum_nonneg fun i _ => mul_nonneg (by linarith [hw i]) (sq_nonneg _)
    have s0 : 0 ≤ (1 + w n) * (1 + 7 * s + |x n|) ^ 2 := mul_nonneg (by linarith [hw n]) (sq_nonneg _)
    have eZ : size s x w (n + 1) = size s x w n + w n * (7 * s + |x n|) ^ 2 := sum_range_succ _ _
    have eS : small s x w (n + 1) = small s x w n + (1 + w n) * (1 + 7 * s + |x n|) ^ 2 := sum_range_succ _ _
    have eD : true_dist s x w q (n + 1) = true_dist s x w q n + w n * (s * q n - x n) ^ 2 := sum_range_succ _ _
    have D1 := true_le (x := x) hs hw q0 q7 (n + 1)
    set d := dist rnd s x w q n
    set τ := term rnd s (x n) (w n) (q n)
    set Z := size s x w n
    set z := w n * (7 * s + |x n|) ^ 2
    set S := small s x w n
    set σ := (1 + w n) * (1 + 7 * s + |x n|) ^ 2
    have last := r (d + τ)
    have near : |d + τ - true_dist s x w q (n + 1)| ≤ (7 + 2 * n) * u * (Z + z) + (100 + 2 * n) * η * (S + σ) := by
      have a := abs_add_le (d - true_dist s x w q n) (τ - w n * (s * q n - x n) ^ 2)
      rw [show d - true_dist s x w q n + (τ - w n * (s * q n - x n) ^ 2) = d + τ - true_dist s x w q (n + 1) by
        rw [eD]; ring] at a
      have b : 0 ≤ 2 * n * (u * z) + 2 * n * (η * σ) := by positivity
      linarith
    have e : |d + τ| ≤ (Z + z) + ((7 + 2 * n) * u * (Z + z) + (100 + 2 * n) * η * (S + σ)) := by
      have a := abs_add_le (d + τ - true_dist s x w q (n + 1)) (true_dist s x w q (n + 1))
      rw [sub_add_cancel] at a
      rw [eZ] at D1
      linarith
    have Zz : 0 ≤ u * (Z + z) := by positivity
    have Ss : 0 ≤ η * (S + σ) := by positivity
    have f : u * |d + τ| ≤ 1.1 * (u * (Z + z)) + 0.2 * (η * (S + σ)) := by
      have a : u * |d + τ| ≤ u * ((Z + z) + ((7 + 2 * n) * u * (Z + z) + (100 + 2 * n) * η * (S + σ))) := by gcongr
      have b : u * ((Z + z) + ((7 + 2 * n) * u * (Z + z) + (100 + 2 * n) * η * (S + σ))) =
        u * (Z + z) + (7 + 2 * n) * (u * (u * (Z + z))) + (100 + 2 * n) * (u * (η * (S + σ))) := by ring
      have c : u * (u * (Z + z)) ≤ 1/1000 * (u * (Z + z)) := by gcongr
      have c' : u * (η * (S + σ)) ≤ 1/1000 * (η * (S + σ)) := by gcongr
      have g : (7 + 2 * (n : ℝ)) * (u * (u * (Z + z))) ≤ 21 * (1/1000 * (u * (Z + z))) := by gcongr; linarith
      have g' : (100 + 2 * (n : ℝ)) * (u * (η * (S + σ))) ≤ 114 * (1/1000 * (η * (S + σ))) := by gcongr; linarith
      linarith
    have one : η ≤ η * (S + σ) := by
      refine le_mul_of_one_le_right h0 ?_
      rw [← eS]
      nlinarith
    have g := abs_add_le (rnd (d + τ) - (d + τ)) (d + τ - true_dist s x w q (n + 1))
    rw [sub_add_sub_cancel] at g
    change |rnd (d + τ) - _| ≤ _
    rw [eZ, eS]
    push_cast
    linarith

/-- **A gap of 46 rounding errors keeps the order of two neighbours.** The margin of the cache is `2^-18 = 64 * 2^-24`. -/
theorem order_kept (r : Rounds u η rnd) (u0 : 0 ≤ u) (u1 : u ≤ 1/1000) (h0 : 0 ≤ η) (h1 : η ≤ 1/1000) (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i) (q0 : ∀ i, 0 ≤ q i) (q7 : ∀ i, q i ≤ 7) (p0 : ∀ i, 0 ≤ q' i) (p7 : ∀ i, q' i ≤ 7)
    (gap : 46 * u * size s x w 8 + 232 * η * small s x w 8 < true_dist s x w q' 8 - true_dist s x w q 8) :
    dist rnd s x w q 8 < dist rnd s x w q' 8 := by
  have a := abs_le.mp (dist_near (x := x) r u0 u1 h0 h1 hs hw q0 q7 8 le_rfl)
  have b := abs_le.mp (dist_near (x := x) r u0 u1 h0 h1 hs hw p0 p7 8 le_rfl)
  norm_num at a b
  linarith [a.1, a.2, b.1, b.2]

/-- A sum of at most 8 rounded additions has at most 2 rounding errors for each. -/
theorem total_near {rd : ℝ → ℝ} {v ν : ℝ} (r : Rounds v ν rd) (v0 : 0 ≤ v) (v1 : v ≤ 1/1000) (h0 : 0 ≤ ν)
    (t : ℕ → ℝ) (n : ℕ) (n8 : n ≤ 8) :
    |total rd t n - ∑ i ∈ range n, t i| ≤ 2 * n * v * (∑ i ∈ range n, |t i|) + 2 * n * ν := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have ih := ih (by omega)
    have n7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have T1 : |∑ i ∈ range (n + 1), t i| ≤ ∑ i ∈ range (n + 1), |t i| := abs_sum_le_sum_abs _ _
    have T0 : 0 ≤ ∑ i ∈ range n, |t i| := sum_nonneg fun i _ => abs_nonneg _
    have t0 := abs_nonneg (t n)
    rw [sum_range_succ, sum_range_succ] at T1 ⊢
    set d := total rd t n
    set T := ∑ i ∈ range n, |t i|
    set E := ∑ i ∈ range n, t i
    have last := r (d + t n)
    have e : |d + t n| ≤ (T + |t n|) + (2 * n * v * T + 2 * n * ν) := by
      have a := abs_add_le (d - E) (E + t n)
      rw [show d - E + (E + t n) = d + t n by ring] at a
      linarith
    have f : v * |d + t n| ≤ 1.1 * (v * (T + |t n|)) + 0.1 * ν := by
      have a : v * |d + t n| ≤ v * ((T + |t n|) + (2 * n * v * T + 2 * n * ν)) := by gcongr
      have b : v * ((T + |t n|) + (2 * n * v * T + 2 * n * ν)) =
        v * (T + |t n|) + 2 * n * (v * (v * T)) + 2 * n * (v * ν) := by ring
      have c : v * (v * T) ≤ 1/1000 * (v * T) := by gcongr
      have c' : v * ν ≤ 1/1000 * ν := by gcongr
      have g : 2 * (n : ℝ) * (v * (v * T)) ≤ 14 * (1/1000 * (v * T)) := by gcongr; linarith
      have g' : 2 * (n : ℝ) * (v * ν) ≤ 14 * (1/1000 * ν) := by gcongr; linarith
      have : v * T ≤ v * (T + |t n|) := by gcongr; linarith
      have : 0 ≤ v * (T + |t n|) := by positivity
      linarith
    have g := abs_add_le (rd (d + t n) - (d + t n)) (d - E)
    rw [show rd (d + t n) - (d + t n) + (d - E) = rd (d + t n) - (E + t n) by ring] at g
    change |rd (d + t n) - _| ≤ _
    have p : 0 ≤ 2 * n * (v * |t n|) := by positivity
    have p' : 0 ≤ v * (T + |t n|) := by positivity
    push_cast
    linarith

/-- The score of a neighbour in binary64, `scale*quad_coef - lin_coef` -/
noncomputable def score (rd : ℝ → ℝ) (s : ℝ) (x w q : ℕ → ℝ) : ℝ :=
  rd (rd (s * total rd (fun i => w i * q i ^ 2) 8) - total rd (fun i => 2 * w i * x i * q i) 8)

/-- **The score times the scale is the distance without the part that all neighbours share**, up to 19 rounding errors of
binary64. -/
theorem score_near {rd : ℝ → ℝ} {v ν : ℝ} (r : Rounds v ν rd) (v0 : 0 ≤ v) (v1 : v ≤ 1/1000) (h0 : 0 ≤ ν)
    (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (q0 : ∀ i, 0 ≤ q i) (q7 : ∀ i, q i ≤ 7) :
    |s * score rd s x w q - (true_dist s x w q 8 - ∑ i ∈ range 8, w i * x i ^ 2)| ≤
        19 * v * size s x w 8 + 19 * ν * small s x w 8 ∧
      |s * score rd s x w q| ≤ 2 * size s x w 8 + 19 * ν * small s x w 8 := by
  have a := total_near r v0 v1 h0 (fun i => w i * q i ^ 2) 8 le_rfl
  have b := total_near r v0 v1 h0 (fun i => 2 * w i * x i * q i) 8 le_rfl
  set Q := ∑ i ∈ range 8, w i * q i ^ 2 with hQ
  set L := ∑ i ∈ range 8, 2 * w i * x i * q i with hL
  set W := ∑ i ∈ range 8, 49 * w i with hW
  set X := ∑ i ∈ range 8, 14 * (w i * |x i|) with hX
  set C := ∑ i ∈ range 8, w i * x i ^ 2 with hC
  have dist_eq : true_dist s x w q 8 - C = s * (s * Q - L) := by
    simp only [true_dist, hQ, hL, hC, mul_sum, ← sum_sub_distrib, mul_sub]
    exact sum_congr rfl fun i _ => by ring
  have size_eq : size s x w 8 = s * (s * W + X) + C := by
    simp only [size, hW, hX, hC, mul_sum, ← sum_add_distrib, mul_add]
    exact sum_congr rfl fun i _ => by rw [← sq_abs (x i)]; ring
  have C0 : 0 ≤ C := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have W0 : 0 ≤ W := sum_nonneg fun i _ => mul_nonneg (by norm_num) (hw i)
  have X0 : 0 ≤ X := sum_nonneg fun i _ => mul_nonneg (by norm_num) (mul_nonneg (hw i) (abs_nonneg _))
  have qW : ∑ i ∈ range 8, |w i * q i ^ 2| ≤ W := sum_le_sum fun i _ => by
    rw [abs_of_nonneg (mul_nonneg (hw i) (sq_nonneg _)), mul_comm 49]
    exact mul_le_mul_of_nonneg_left (by nlinarith [q0 i, q7 i]) (hw i)
  have lX : ∑ i ∈ range 8, |2 * w i * x i * q i| ≤ X := sum_le_sum fun i _ => by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw i), abs_of_nonneg (q0 i), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_nonneg (hw i) (abs_nonneg (x i)), q7 i]
  have Q1 : |Q| ≤ W := (abs_sum_le_sum_abs _ _).trans qW
  have L1 : |L| ≤ X := (abs_sum_le_sum_abs _ _).trans lX
  have big := small_ge (x := x) hs hw 7
  norm_num at big
  set S := small s x w 8
  unfold score
  set tq := total rd (fun i => w i * q i ^ 2) 8
  set tl := total rd (fun i => 2 * w i * x i * q i) 8
  set p := rd (s * tq)
  have a : |tq - Q| ≤ 16 * (v * W) + 16 * ν := a.trans (by
    push_cast
    have := mul_le_mul_of_nonneg_left qW v0
    linarith)
  have b : |tl - L| ≤ 16 * (v * X) + 16 * ν := b.trans (by
    push_cast
    have := mul_le_mul_of_nonneg_left lX v0
    linarith)
  have vW : v * W ≤ 1/1000 * W := by gcongr
  have vX : v * X ≤ 1/1000 * X := by gcongr
  have tq1 : |tq| ≤ 1.02 * W + 16 * ν := by
    have := abs_add_le (tq - Q) Q
    rw [sub_add_cancel] at this
    linarith
  have hp : |p - s * tq| ≤ v * (s * |tq|) + ν := by have := r (s * tq); rwa [abs_mul, abs_of_nonneg hs] at this
  have hp : |p - s * Q| ≤ 17.1 * (v * (s * W)) + 17 * (s * ν) + ν := by
    have g := abs_add_le (p - s * tq) (s * (tq - Q))
    rw [show p - s * tq + s * (tq - Q) = p - s * Q by ring, abs_mul s, abs_of_nonneg hs] at g
    have e1 : s * |tq - Q| ≤ s * (16 * (v * W) + 16 * ν) := by gcongr
    have e2 : v * (s * |tq|) ≤ v * (s * (1.02 * W + 16 * ν)) := by gcongr
    have e3 : v * (s * ν) ≤ 1/1000 * (s * ν) := by gcongr
    have e4 : 0 ≤ v * (s * W) := by positivity
    linarith [mul_nonneg hs h0]
  have sW : 0 ≤ s * W := by positivity
  have sν : 0 ≤ s * ν := by positivity
  have err : |rd (p - tl) - (s * Q - L)| ≤ 18.5 * (v * (s * W + X)) + 19 * (s * ν) + 19 * ν := by
    have g := abs_add_le (rd (p - tl) - (p - tl)) ((p - s * Q) - (tl - L))
    rw [show rd (p - tl) - (p - tl) + ((p - s * Q) - (tl - L)) = rd (p - tl) - (s * Q - L) by ring] at g
    have g1 := abs_sub (p - s * Q) (tl - L)
    have g2 := r (p - tl)
    have g3 : |p - tl| ≤ 1.1 * (s * W + X) + 17 * (s * ν) + 17 * ν := by
      have h1 := abs_add_le (p - s * Q - (tl - L)) (s * Q - L)
      rw [show p - s * Q - (tl - L) + (s * Q - L) = p - tl by ring] at h1
      have h2 := abs_sub (s * Q) L
      rw [abs_mul s, abs_of_nonneg hs] at h2
      have h3 : s * |Q| ≤ s * W := by gcongr
      have h4 : v * (s * W) ≤ 1/1000 * (s * W) := by gcongr
      linarith
    have g4 : v * |p - tl| ≤ v * (1.1 * (s * W + X) + 17 * (s * ν) + 17 * ν) := by gcongr
    have e3 : v * (s * ν) ≤ 1/1000 * (s * ν) := by gcongr
    have e4 : v * ν ≤ 1/1000 * ν := by gcongr
    have e5 : 0 ≤ v * (s * W) := by positivity
    have e6 : 0 ≤ v * X := by positivity
    linarith
  have sS : ν * (s * s + s) ≤ ν * S := by gcongr; nlinarith
  have S0 : 0 ≤ ν * S := mul_nonneg h0 (by nlinarith)
  have err' : |s * rd (p - tl) - s * (s * Q - L)| ≤ 18.5 * (v * (s * (s * W + X))) + 19 * (ν * S) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hs]
    have := mul_le_mul_of_nonneg_left err hs
    linarith
  have M0 : 0 ≤ s * (s * W + X) := by positivity
  have vM : v * (s * (s * W + X)) ≤ 1/1000 * (s * (s * W + X)) := by gcongr
  have vM0 : 0 ≤ v * (s * (s * W + X)) := by positivity
  rw [dist_eq, size_eq]
  constructor
  · refine err'.trans ?_
    have := mul_nonneg v0 C0
    linarith
  · have h1 := abs_add_le (s * rd (p - tl) - s * (s * Q - L)) (s * (s * Q - L))
    rw [sub_add_cancel] at h1
    have h2 : |s * (s * Q - L)| ≤ s * (s * W + X) := by
      rw [abs_mul, abs_of_nonneg hs]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hs
      rw [abs_mul, abs_of_nonneg hs]
      gcongr
    linarith

/-- **What the cache accepts is farther from every other neighbour than the exact search can err.** `T` is the tolerance as
the C computes it, and `rd (score + T)` the limit that every other score must exceed. -/
theorem accepted {rd : ℝ → ℝ} {ν : ℝ} (r : Rounds (1/2^24) (1/2^150) rnd) (r' : Rounds (1/2^53) ν rd) (h0 : 0 ≤ ν)
    (h1 : ν ≤ 1/2^150) (hs : 0 < s) (hw : ∀ i, 0 ≤ w i) (q0 : ∀ i, 0 ≤ q i) (q7 : ∀ i, q i ≤ 7) (p0 : ∀ i, 0 ≤ q' i)
    (p7 : ∀ i, q' i ≤ 7) {T : ℝ} (tol : (1 - 1/2^30) * (1/2^18 * size s x w 8 + 1/2^100 * small s x w 8) ≤ s * T)
    (far : rd (score rd s x w q + T) < score rd s x w q') : dist rnd s x w q 8 < dist rnd s x w q' 8 := by
  have Z0 := size_nonneg (s := s) (x := x) hw 8
  have big := small_ge (x := x) hs.le hw 7
  norm_num at big
  have S0 : s + 1 ≤ small s x w 8 := by nlinarith
  have a := score_near (x := x) r' (by positivity) (by norm_num) h0 hs.le hw q0 q7
  have b := (score_near (x := x) r' (by positivity) (by norm_num) h0 hs.le hw p0 p7).1
  have l := (abs_le.mp (r' (score rd s x w q + T))).1
  refine order_kept (x := x) r (by positivity) (by norm_num) (by positivity) (by norm_num) hs.le hw q0 q7 p0 p7 ?_
  set Z := size s x w 8
  set S := small s x w 8
  set f := score rd s x w q
  set g := score rd s x w q'
  have S1 : 0 ≤ S := by linarith
  have sT : 0 ≤ s * T := le_trans (mul_nonneg (by norm_num) (by positivity)) tol
  have T0 : 0 ≤ T := nonneg_of_mul_nonneg_right sT hs
  have m : s * (f + T - (1/2^53 * (|f| + T) + ν)) < s * g := by
    refine mul_lt_mul_of_pos_left ?_ hs
    have := abs_add_le f T
    rw [abs_of_nonneg T0] at this
    linarith
  have sf : s * |f| = |s * f| := by rw [abs_mul, abs_of_pos hs]
  have nS : ν * S ≤ 1/2^150 * S := by gcongr
  have ns : s * ν ≤ 1/2^150 * S := by
    rw [mul_comm]; exact mul_le_mul h1 (by linarith) hs.le (by positivity)
  have a1 := (abs_le.mp a.1).1
  have b1 := (abs_le.mp b).2
  have a2 := a.2
  rw [← sf] at a2
  have e : s * (f + T - (1/2^53 * (|f| + T) + ν)) = s * f + (1 - 1/2^53) * (s * T) - 1/2^53 * (s * |f|) - s * ν := by ring
  rw [e] at m
  norm_num at *
  linarith

open AsIf.Optimizations.LaneSearch in
/-- **The exact search ends at the winner of the cache.** `q j` are the levels of neighbour `j` of `N`. The exact search is
`choose` on their distances, from `start = FLT_MAX`. The C asks for `2^100` of its rounded `size` and `size_subnormal`. -/
theorem exact_winner {rd : ℝ → ℝ} {ν : ℝ} (r : Rounds (1/2^24) (1/2^150) rnd) (r' : Rounds (1/2^53) ν rd) (h0 : 0 ≤ ν)
    (h1 : ν ≤ 1/2^150) (hs : 0 < s) (hw : ∀ i, 0 ≤ w i) (q : ℕ → ℕ → ℝ) (q0 : ∀ j i, 0 ≤ q j i) (q7 : ∀ j i, q j i ≤ 7)
    {T : ℝ} (tol : (1 - 1/2^30) * (1/2^18 * size s x w 8 + 1/2^100 * small s x w 8) ≤ s * T)
    (N best : ℕ) (inside : best < N) (alone : ∀ j < N, j ≠ best → rd (score rd s x w (q best) + T) < score rd s x w (q j))
    {start : ℝ} (top : 2^102 ≤ start) (Z1 : size s x w 8 < 2^101) (S1 : small s x w 8 < 2^101) :
    (choose (fun a b : ℝ => decide (a < b)) ((List.range N).map fun j => some (dist rnd s x w (q j) 8)) start none 0).2 =
      some best := by
  set d := fun j => dist rnd s x w (q j) 8 with hd
  have near : ∀ j < N, j ≠ best → d best < d j := fun j hj ne =>
    accepted r r' h0 h1 hs hw (q0 best) (q7 best) (q0 j) (q7 j) tol (alone j hj ne)
  have low : d best < start := by
    have a := (abs_le.mp (dist_near (x := x) r (by positivity) (by norm_num) (by positivity) (by norm_num) hs.le hw
      (q0 best) (q7 best) 8 le_rfl)).2
    have b := (abs_le.mp (true_le (x := x) hs.le hw (q0 best) (q7 best) 8)).2
    have : d best = dist rnd s x w (q best) 8 := rfl
    norm_num at *
    linarith
  have irrefl : ∀ a : ℝ, decide (a < a) = false := fun a => by simp
  have trans : ∀ a b c : ℝ, decide (a < b) = true → decide (b < c) = true → decide (a < c) = true := fun a b c h h' => by
    simp only [decide_eq_true_eq] at *; exact h.trans h'
  have least := (none_better (fun a b : ℝ => decide (a < b)) irrefl trans
    ((List.range N).map fun j => some (d j)) start none 0).2 (d best) (List.mem_map.mpr ⟨best, List.mem_range.mpr inside, rfl⟩)
  simp only [decide_eq_false_iff_not, not_lt] at least
  rcases first_wins (fun a b : ℝ => decide (a < b)) irrefl trans ((List.range N).map fun j => some (d j)) start none 0 with
    h | ⟨m, e, h, at_m, -⟩
  · rw [h] at least
    exact absurd low (not_lt.mpr least)
  · rw [h] at least ⊢
    have lt : m < N := by
      by_contra ge
      rw [List.getElem?_eq_none (by simpa using ge)] at at_m
      cases at_m
    have e_eq : d m = e := by simpa [lt] using at_m
    by_cases same : m = best
    · simp [same]
    · exact absurd (near m lt same) (not_lt.mpr (e_eq ▸ least))

open AsIf.Optimizations.LaneSearch in
/-- **A candidate that repeats the one before it changes nothing**, also if the comparison lets it win against itself. What a
candidate writes must not depend on the state, as in the search over the scales of a block. -/
theorem skip_same {β γ σ : Type} {trial : β → γ → σ → σ} {better : β → γ → σ → Bool} {x : β} {c c' : γ}
    (same : trial x c' = trial x c) (same' : better x c' = better x c) (fresh : ∀ t t', trial x c t = trial x c t')
    (cs : List γ) (t : σ) :
    search trial better x (c :: c' :: cs) t = search trial better x (c :: cs) t := by
  simp only [search, same, same']
  congr 1
  cases h : better x c t with
  | false => simp [h]
  | true => simp only [ite_true]; split; exacts [fresh _ _, rfl]

end AsIfReal.NeighbourCache
