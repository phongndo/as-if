import AsIf.Float.Grid
import AsIf.Float.Search

/-!
Comparing a rounded square root on a binary grid. In units of `2⁻ᵠ`, a
nonnegative input has code `x` and magnitude `X = value n x`. Its exact
square root in these units is √(X·2^q). We represent a nonnegative radical
by its square and compare it to midpoints by squaring both sides.

The key fact is stronger than the impossibility of halfway square roots.
The half-open interval from a product of neighbors (excluded) through their
squared midpoint (included) contains no input in the same format.
-/

namespace AsIf.Grid

def radicand (n q x : Nat) := value n x * 2^q
def product (n i : Nat) := value n i * value n (i+1)
def midpoint4 (n i : Nat) := (value n i + value n (i+1)) ^ 2

/-- Nearest-even square root defined by the *arithmetic* midpoint cuts.
The factor of four clears the denominator after squaring. -/
def RootRNE (n q x k : Nat) : Prop :=
  ∀ i, i < k ↔ midpoint4 n i < 4 * radicand n q x ∨
    (midpoint4 n i = 4 * radicand n q x ∧ i % 2 = 1)

private theorem above_binade {n : Nat} (hn : 0 < n) (i : Nat) :
    value n i < 2 * n * spacing n i := by
  have hm := Nat.mod_lt i hn
  apply (Nat.mul_lt_mul_right (spacing_pos n i)).mpr
  split <;> omega

private theorem below_product {n i : Nat} (hn : 2 ≤ n) (he : i / n ≠ 0) :
    2 * n * (spacing n i * spacing n i) ≤ product n i := by
  have a : n * spacing n i ≤ value n i := by
    unfold value
    rw [ite_eq_right he]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have b := Nat.le_trans a (Nat.le_of_lt (increasing (n := n) (by omega)
    (Nat.lt_succ_self i)))
  have := Nat.mul_le_mul a b
  rw [Nat.mul_mul_mul_comm] at this
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hn)) this

private theorem spacing_dvd (n i : Nat) : spacing n i ∣ value n i :=
  Nat.dvd_mul_left _ _

private theorem divides_radicand {n q x i : Nat} (hn : 2 ≤ n)
    (large : product n i < radicand n q x) :
    spacing n i * spacing n i ∣ radicand n q x := by
  by_cases he : i / n = 0
  · simp [spacing, he]
  have left := below_product hn he
  have right := Nat.mul_lt_mul_of_pos_right (above_binade (n := n) (by omega) x)
    (Nat.pow_pos (by decide : 0 < 2) (n := q))
  rw [Nat.mul_assoc (2*n)] at right
  have bound := Nat.le_of_mul_le_mul_left (Nat.le_trans left
    (Nat.le_trans (Nat.le_of_lt large) (Nat.le_of_lt right))) (by omega)
  have divides : spacing n i * spacing n i ∣ spacing n x * 2^q := by
    unfold spacing at *
    rw [← Nat.pow_add, ← Nat.pow_add] at bound ⊢
    exact (Nat.pow_dvd_pow_iff_pow_le_pow (by decide : 0 < 2)).mpr bound
  exact Nat.dvd_trans divides (Nat.mul_dvd_mul_right (spacing_dvd n x) _)

private theorem gap {a b s : Nat} (positive : 0 < s) (left : s ∣ a)
    (right : s ∣ b) (lt : a < b) : a + s ≤ b := by
  obtain ⟨j, rfl⟩ := left
  obtain ⟨k, rfl⟩ := right
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ ((Nat.mul_lt_mul_left positive).mp lt)

private theorem product_gap {n q x i : Nat} (hn : 2 ≤ n)
    (h : product n i < radicand n q x) :
    product n i + spacing n i * spacing n i ≤ radicand n q x := by
  apply gap (Nat.mul_pos (spacing_pos n i) (spacing_pos n i)) _
    (divides_radicand hn h) h
  rw [product, step (by omega)]
  have := spacing_dvd n i
  exact Nat.mul_dvd_mul this (Nat.dvd_add this (Nat.dvd_refl _))

private theorem square (a s : Nat) : (a + (a + s))^2 = 4 * (a * (a + s)) + s*s := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm s a]
  omega

/-- The arithmetic/geometric midpoint gap contains no admissible input.
The proof is uniform in the precision and the subnormal unit. -/
theorem root_gap {n : Nat} (hn : 2 ≤ n) (q x i : Nat) :
    (radicand n q x ≤ product n i ∧ 4 * radicand n q x < midpoint4 n i) ∨
    (product n i < radicand n q x ∧ midpoint4 n i < 4 * radicand n q x) := by
  have id : midpoint4 n i = 4 * product n i + spacing n i * spacing n i := by
    rw [midpoint4, product, step (by omega), square]
  have pos := Nat.mul_pos (spacing_pos n i) (spacing_pos n i)
  by_cases h : product n i < radicand n q x
  · have := product_gap hn h
    omega
  · omega

theorem root_iff {n q x k : Nat} (hn : 2 ≤ n) :
    RootRNE n q x k ↔ ∀ i, i < k ↔ product n i < radicand n q x := by
  constructor <;> intro h i <;> have := h i <;> have := root_gap hn q x i <;> omega

theorem root_lt {n q x k : Nat} (hn : 2 ≤ n) (hr : RootRNE n q x k) (i : Nat) :
    k < i + 1 ↔ radicand n q x ≤ product n i := by
  have := (root_iff hn).mp hr i
  omega

/-- Strict nearestness against *every* other point. Compare the radical
with the arithmetic midpoint between `k` and `j` by squaring nonnegative
quantities. There are no halfway cases, even away from the normal range. -/
theorem root_optimal {n q x k : Nat} (hn : 2 ≤ n) (hr : RootRNE n q x k)
    (j : Nat) (diff : j ≠ k) :
    (j < k ∧ (value n j + value n k)^2 < 4 * radicand n q x) ∨
    (k < j ∧ 4 * radicand n q x < (value n k + value n j)^2) := by
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · have mid : midpoint4 n (k-1) < 4 * radicand n q x := by
      have := root_gap hn q x (k-1)
      have := (root_iff hn).mp hr (k-1)
      omega
    rw [midpoint4, Nat.sub_add_cancel (by omega)] at mid
    refine Or.inl ⟨lt, Nat.lt_of_le_of_lt (Nat.pow_le_pow_left
      (Nat.add_le_add_right ?_ _) _) mid⟩
    rcases Nat.eq_or_lt_of_le (show j ≤ k-1 by omega) with eq | h
    · exact Nat.le_of_eq (congrArg _ eq)
    · exact Nat.le_of_lt (increasing (by omega) h)
  · have mid : 4 * radicand n q x < midpoint4 n k := by
      have := root_gap hn q x k
      have := (root_iff hn).mp hr k
      omega
    refine Or.inr ⟨gt, Nat.lt_of_lt_of_le mid (Nat.pow_le_pow_left
      (Nat.add_le_add_left ?_ _) _)⟩
    rcases Nat.eq_or_lt_of_le gt with eq | h
    · exact Nat.le_of_eq (congrArg _ eq)
    · exact Nat.le_of_lt (increasing (by omega) h)

theorem product_le {n i j : Nat} (hn : 0 < n) (h : i ≤ j) :
    product n i ≤ product n j := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.mul_le_mul (Nat.le_of_lt (increasing hn lt))
      (Nat.le_of_lt (increasing hn (Nat.succ_lt_succ lt)))

/-- A total reference algorithm, using only comparisons to the squared
midpoints. `last` bounds the magnitude code of the result. -/
def root (n q x last : Nat) : Nat :=
  bisect (fun i => decide (midpoint4 n i < 4 * radicand n q x ∨
    (midpoint4 n i = 4 * radicand n q x ∧ i % 2 = 1))) 0 last

theorem root_correct {n q x last : Nat} (hn : 2 ≤ n) (hx : x ≤ last)
    (one : 2^q ≤ value n (last+1)) :
    root n q x last ≤ last ∧ RootRNE n q x (root n q x last) := by
  let p i := decide (midpoint4 n i < 4 * radicand n q x ∨
    (midpoint4 n i = 4 * radicand n q x ∧ i % 2 = 1))
  have cut (i) : p i = true ↔ product n i < radicand n q x := by
    have := root_gap hn q x i
    simp only [p, decide_eq_true_eq]
    omega
  have initial : Initial p := by
    intro i j lt yes
    exact (cut i).mpr (Nat.lt_of_le_of_lt (product_le (by omega) (by omega)) ((cut j).mp yes))
  have ⟨_, le, edge⟩ := bisect_correct initial 0 last (Nat.zero_le _)
  refine ⟨le, (root_iff hn).mpr ?_⟩
  intro i
  by_cases h : i < last
  · exact (edge i (Nat.zero_le _) h).trans (cut i)
  · have small : value n x ≤ value n last := by
      rcases Nat.eq_or_lt_of_le hx with eq | lt
      · exact Nat.le_of_eq (congrArg _ eq)
      · exact Nat.le_of_lt (increasing (by omega) lt)
    have a : radicand n q x ≤ product n last := Nat.mul_le_mul small one
    have b := product_le (n := n) (i := last) (j := i) (by omega) (by omega)
    exact iff_of_false (Nat.not_lt.mpr (Nat.le_trans le (by omega)))
      (Nat.not_lt.mpr (Nat.le_trans a b))

end AsIf.Grid
