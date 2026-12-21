import AsIf.Optimizations.WideIEEE

/-!
A binary64 square root and reciprocal of the same exactly widened
binary32 input, followed by one binary64 product and one binary32
conversion. All operations use nearest-even with gradual underflow.
Only the proof splits on the distance to the nearest midpoint.
The operation graph has no correction branch or exception table.
-/

namespace AsIf.WideParallel

open Grid Format IEEE754 RootReduction WideIEEE

set_option exponentiation.threshold 4608

local notation "F" => (0x800000 : Nat)
local notation "N" => (2^52 : Nat)
local notation "P" => (2^53 : Nat)
local notation "V" => Grid.value F
local notation "W" => Grid.value N
local notation "one64" => (0x3ff0000000000000 : Nat)
local notation "nan64" => (0x7ff8000000000000 : Nat)

def reciprocal (x : Nat) : Nat :=
  fdiv binary64 .rn nan64 one64 (widened x)

def multiplied (x : Nat) : Nat :=
  fmul binary64 .rn nan64 (rooted x) (reciprocal x)

/-- The root and reciprocal depend only on the widened input. -/
def lane (x : Nat) : Nat := f64ToF32Mode .rn (multiplied x)

/- Normal binary64 intervals with endpoints 2^±128, 2^±256 and
2^±384 bound the root, reciprocal and product respectively. -/
local notation "SL" => (0x37f0000000000000 : Nat)
local notation "SH" => (0x47f0000000000000 : Nat)
local notation "RL" => (0x2ff0000000000000 : Nat)
local notation "RH" => (0x4ff0000000000000 : Nat)
local notation "YL" => (0x27f0000000000000 : Nat)
local notation "YH" => (0x57f0000000000000 : Nat)

private theorem reciprocal_stage {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    RL ≤ reciprocal x ∧ reciprocal x ≤ RH ∧
    Fits ((2^2148)^2) ((V x * 2^925 * W (reciprocal x))^2) := by
  obtain ⟨wp, wf, v⟩ := widened_exact pos fin
  have vx : 0 < V x := Division.positive (by decide) pos
  have low : V x * 2^925 * W RL ≤ 2^2148 := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (monotone (by decide) (Nat.le_of_lt fin)))) (by decide +kernel)
  have high : 2^2148 ≤ V x * 2^925 * W RH := Nat.le_trans (by decide +kernel)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ vx))
  rw [reciprocal, fdiv_nonneg_rn binary64 nan64 (by decide) wf (by decide) wp,
    show value binary64.n one64 * 2^binary64.q = 2^2148 by decide +kernel,
    show binary64.n = N from rfl, v]
  exact round_stage (Nat.mul_pos vx (Nat.pow_pos (by decide))) (by decide) (by decide) low high

private theorem product_stage {s r : Nat} (sl : SL ≤ s) (sh : s ≤ SH)
    (rl : RL ≤ r) (rh : r ≤ RH) :
    let y := fmul binary64 .rn nan64 s r
    YL ≤ y ∧ y ≤ YH ∧ Fits ((W s * W r)^2) ((2^1074 * W y)^2) := by
  have low : 2^1074 * W YL ≤ W s * W r := Nat.le_trans (by decide +kernel)
    (Nat.mul_le_mul (monotone (by decide) sl) (monotone (by decide) rl))
  have high : W s * W r ≤ 2^1074 * W YH := Nat.le_trans
    (Nat.mul_le_mul (monotone (by decide) sh) (monotone (by decide) rh)) (by decide +kernel)
  dsimp only
  rw [fmul_nonneg_rn binary64 nan64 (Nat.lt_of_le_of_lt sh (by decide))
    (Nat.lt_of_le_of_lt rh (by decide))]
  exact round_stage (by decide) (by decide) (by decide) low high

/- The exact square at the unique close reduced input, expressed
in units of the squared binary64 spacing at its root. -/
local notation "A" => (24392134 * 2^81 : Nat)
local notation "B" => (0x1b4892d5b222de : Nat)

private theorem close_radicand {x : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (close : reduce x = 0x403a18e3) :
    V x * 2^1999 = A * (2^(1022 + scale x).toNat)^2 := by
  obtain ⟨norm, _, val⟩ := normalize_spec pos fin
  obtain ⟨emin, _⟩ := scale_bounds pos fin
  have mant : F + normalize x % F = 12196067 := by
    unfold reduce at close
    omega
  have shift : normalize x / F - 1 + 1999 =
      82 + (1022 + scale x).toNat*2 + 2*lift x := by
    unfold reduce at close
    unfold scale exponent at close emin ⊢
    omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := 2*lift x) (by decide : 0 < 2))
  rw [Nat.mul_right_comm (V x), ← val, value, spacing,
    ite_eq_right (show normalize x / F ≠ 0 by omega), mant, Nat.mul_assoc, ← Nat.pow_add,
    shift, ← Nat.pow_mul, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]

private theorem cell {q : Nat} (t : Nat) (lo : N ≤ q) (hi : q < 2*N) :
    W (t*N+q) = q * 2^t := by
  rw [value, spacing, ite_eq_right (show (t*N+q) / N ≠ 0 by omega),
    show N + (t*N+q)%N = q by omega, show (t*N+q)/N-1 = t by omega]

/- The existing root bound excludes both neighbors of B in every
scaled copy. This pins down the root without evaluating a search. -/
private theorem close_root {s t : Nat} (root : Fits (A * (2^t)^2) ((W s)^2)) :
    W s = B * 2^t := by
  have pos : 0 < (2^t)^2 := Nat.pow_pos (Nat.pow_pos (by decide))
  have lo : t*N+B ≤ s := by
    apply Nat.le_of_not_gt
    intro lt
    have h := Nat.le_trans root.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (monotone (n := N) (by decide) (show s ≤ t*N+(B-1) by omega)) 2))
    rw [cell t (by decide) (by decide), Nat.mul_pow (B-1), ← Nat.mul_assoc _ _ ((2^t)^2),
      ← Nat.mul_assoc _ _ ((2^t)^2)] at h
    exact (by decide +kernel : ¬ P^2 * A ≤ (P+1)^2 * (B-1)^2)
      (Nat.le_of_mul_le_mul_right h pos)
  have hi : s ≤ t*N+B := by
    apply Nat.le_of_not_gt
    intro lt
    have next : t*N+(B+1) ≤ s := by
      rw [← Nat.add_assoc]
      exact lt
    have h := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (monotone (n := N) (by decide) next) 2)) root.1
    rw [cell t (by decide) (by decide), Nat.mul_pow (B+1), ← Nat.mul_assoc _ _ ((2^t)^2),
      ← Nat.mul_assoc _ _ ((2^t)^2)] at h
    exact (by decide +kernel : ¬ (P-1)^2 * (B+1)^2 ≤ P^2 * A)
      (Nat.le_of_mul_le_mul_right h pos)
  rw [Nat.le_antisymm hi lo, cell t (by decide) (by decide)]

private theorem chain {a b c d e f g : Nat} (h : d*a ≤ e*b) (k : f*b ≤ g*c) :
    f*d*a ≤ e*g*c := by
  rw [Nat.mul_assoc, Nat.mul_assoc e]
  apply Nat.le_trans (Nat.mul_le_mul_left f h)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left e k

private theorem squeeze {l h a b c d y : Nat}
    (lo : a ≤ b*y) (hi : c*y ≤ d) (left : b*l < a) (right : d < c*h) :
    l < y ∧ y < h :=
  ⟨Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le left lo),
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hi right)⟩

/- Multiplying all three error bounds by positive scale factors
leaves only three unknowns. In order they are (x·r)², x·(s·r)² and
x·y² in integer units, where s, r and y are the stored results.
The generic upper factor is (P/(P−1))⁶. At the close input it
improves to (B²/A)·(P/(P−1))⁴. The constants below round the
corresponding residuals up in units of 2⁻⁷³. -/
private theorem ordinary {a b c : Nat} (root : Fits (2^1999*a) b)
    (div : Fits ((2^2148)^2) ((2^925)^2*a))
    (mul : Fits b ((2^1074)^2*c)) :
    (2^73-6291457)*2^2224 < c ∧ c < (2^73+6291457)*2^2224 := by
  simp only [Fits, ← Nat.mul_assoc] at root div mul
  exact squeeze (chain (chain div.2 root.2) mul.2) (chain (chain mul.1 root.1) div.1)
    (by decide +kernel) (by decide +kernel)

private theorem close_case {a b c : Nat} (root : A*b = B^2*(2^1999*a))
    (div : Fits ((2^2148)^2) ((2^925)^2*a))
    (mul : Fits b ((2^1074)^2*c)) :
    (2^73-4309671)*2^2224 < c ∧ c < (2^73+4309671)*2^2224 := by
  simp only [Fits, ← Nat.mul_assoc] at root div mul
  exact squeeze (chain (chain div.2 (Nat.le_of_eq root.symm)) mul.2)
    (chain (chain mul.1 (Nat.le_of_eq root)) div.1) (by decide +kernel) (by decide +kernel)

/-- The squared relative residual |x·y²−1| is strictly below m·2⁻⁷³.
Input and product have units 2⁻¹⁴⁹ and 2⁻¹⁰⁷⁴ respectively. -/
def Within (x y m : Nat) : Prop :=
  (2^73-m)*2^2224 < V x * (W y)^2 ∧ V x * (W y)^2 < (2^73+m)*2^2224

private theorem combine {x s r y : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (root : Fits (V x * 2^1999) ((W s)^2))
    (div : Fits ((2^2148)^2) ((V x * 2^925 * W r)^2))
    (mul : Fits ((W s * W r)^2) ((2^1074 * W y)^2)) :
    Within x y 6291457 ∧ (reduce x = 0x403a18e3 → Within x y 4309671) := by
  have lhs : V x * 2^1999 * (V x * (W r)^2) = 2^1999 * (V x * W r)^2 := by
    rw [Nat.mul_pow, Nat.pow_two (V x)]
    ac_rfl
  have rhs : (W s)^2 * (V x * (W r)^2) = (W s * W r)^2 * V x := by
    rw [Nat.mul_pow]
    ac_rfl
  have h := root.mul (V x * (W r)^2)
  rw [lhs, rhs] at h
  rw [Nat.mul_comm (V x) (2^925), Nat.mul_assoc, Nat.mul_pow] at div
  have m := mul.mul (V x)
  rw [Nat.mul_pow (2^1074), Nat.mul_assoc, Nat.mul_comm ((W y)^2)] at m
  refine ⟨ordinary h div m, fun close => ?_⟩
  apply close_case _ div m
  rw [← lhs, ← rhs, ← Nat.mul_assoc, ← Nat.mul_assoc (B^2)]
  have eq := close_radicand pos fin close
  rw [eq] at root ⊢
  rw [close_root root, Nat.mul_pow B, ← Nat.mul_assoc A, ← Nat.mul_assoc (B^2),
    Nat.mul_comm A (B^2)]

/-- All three intermediates are normal binary64 values. At the
closest reduced input the stronger residual bound also holds. -/
theorem bounds {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    SL ≤ rooted x ∧ rooted x ≤ SH ∧ RL ≤ reciprocal x ∧ reciprocal x ≤ RH ∧
    YL ≤ multiplied x ∧ multiplied x ≤ YH ∧ Within x (multiplied x) 6291457 ∧
    (reduce x = 0x403a18e3 → Within x (multiplied x) 4309671) := by
  obtain ⟨wp, wf, v⟩ := widened_exact pos fin
  obtain ⟨sl, sh, root⟩ := root_stage pos fin wp wf v nan64
  obtain ⟨rl, rh, div⟩ := reciprocal_stage pos fin
  obtain ⟨yl, yh, mul⟩ := product_stage sl sh rl rh
  exact ⟨sl, sh, rl, rh, yl, yh, combine pos fin root div mul⟩

/-- Every positive finite binary32 input, including each subnormal,
gives the direct nearest-even reciprocal square root. The observation
is the result word only, excluding flags and traps. -/
theorem positive {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    lane x = direct x := by
  obtain ⟨_, _, _, _, lo, hi, all, tight⟩ := bounds pos fin
  have yp := Nat.lt_of_lt_of_le (by decide : 0 < YL) lo
  have yf := Nat.lt_of_le_of_lt hi (by decide : YH < binary64.inf)
  by_cases close : reduce x = 0x403a18e3
  · exact narrow_at (m := 4309671) pos fin yp yf (by decide) (fun _ => by decide) (tight close)
  · exact narrow_at (m := 6291457) pos fin yp yf (by decide) (fun h => (close h).elim) all

end AsIf.WideParallel
