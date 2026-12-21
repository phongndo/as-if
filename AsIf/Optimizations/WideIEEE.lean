import AsIf.Optimizations.WideRoot
import AsIf.Optimizations.DivideWide

/-!
The value of (float)(1.0 / sqrt((double)x)) at every positive finite
binary32 input, with gradual underflow and nearest-even rounding at
each operation. Both wide operations are performed at the original
exponent. All bounds are on exact integers in subnormal units. The
claim concerns the result bits, excluding flags, errno and machine code.
-/

namespace AsIf.WideIEEE

open Grid Format IEEE754 RootReduction

set_option exponentiation.threshold 4608

local notation "N" => (2^52 : Nat)
local notation "P" => (2^53 : Nat)
local notation "V" => Grid.value (0x800000 : Nat)
local notation "W" => Grid.value N
local notation "one64" => (0x3ff0000000000000 : Nat)

def widened (x : Nat) : Nat :=
  Odd.widen Division.single.toExtension 0x7ff8000000000000 x

def rooted (x : Nat) : Nat :=
  fsqrt binary64 .rn 0x7ff8000000000000 (widened x)

def quotient (x : Nat) : Nat :=
  fdiv binary64 .rn 0x7ff8000000000000 one64 (rooted x)

/-- Widen, take a rounded square root, divide one by the stored root,
then cast the rounded quotient to binary32. -/
def lane (x : Nat) : Nat := f64ToF32Mode .rn (quotient x)

/-- Compare the exact square a to the square u of the stored
value. The half-spacing is bounded relative to the stored value,
so the factors 1 ± 2⁻⁵³ multiply u after squaring. -/
def Fits (a u : Nat) : Prop :=
  (P-1)^2 * u ≤ P^2 * a ∧ P^2 * a ≤ (P+1)^2 * u

private theorem spacing_le {i : Nat} (normal : N ≤ i) :
    N * spacing N i ≤ W i := by
  unfold value
  rw [ite_eq_right (show i/N ≠ 0 by omega)]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private theorem adjacent {i : Nat} (normal : N < i) :
    (P-1)*W i ≤ N*(W (i-1)+W i) ∧ N*(W i+W (i+1)) ≤ (P+1)*W i := by
  have low := step (n := N) (by decide) (i-1)
  rw [Nat.sub_add_cancel (by omega)] at low
  have := spacing_le (show N ≤ i-1 by omega)
  have := spacing_le (Nat.le_of_lt normal)
  rw [step (n := N) (by decide) i]
  omega

private theorem root_error {w s : Nat} (normal : N < s)
    (h : RootRNE N 1074 w s) :
    Fits (radicand N 1074 w) ((W s)^2) := by
  have prev := (h (s-1)).mp (by omega)
  have next := (not_congr (h s)).mp (Nat.lt_irrefl s)
  unfold midpoint4 at prev next
  rw [Nat.sub_add_cancel (by omega)] at prev
  have low := Nat.pow_le_pow_left (adjacent normal).1 2
  have high := Nat.pow_le_pow_left (adjacent normal).2 2
  rw [Nat.mul_pow, Nat.mul_pow] at low high
  unfold Fits
  omega

private theorem div_error {d z y : Nat} (hd : 0 < d) (normal : N < y)
    (fin : y < binary64.inf) (rounding : round binary64 d z = y) :
    Fits (z^2) ((d*W y)^2) := by
  have cut := (round_correct binary64 hd z).2
  rw [rounding] at cut
  have prev := (cut (y-1) (by omega)).mp (by omega)
  have next := (not_congr (cut y fin)).mp (Nat.lt_irrefl y)
  unfold Above at prev next
  rw [Nat.sub_add_cancel (by omega), ← Nat.mul_add] at prev
  rw [← Nat.mul_add] at next
  have lo := Nat.mul_le_mul_left d (adjacent normal).1
  have hi := Nat.mul_le_mul_left d (adjacent normal).2
  rw [Nat.mul_left_comm, Nat.mul_left_comm d N] at lo
  rw [Nat.mul_left_comm, Nat.mul_left_comm d (P+1)] at hi
  rw [show binary64.n = N from rfl] at prev next
  have l : (P-1)*(d*W y) ≤ P*z := by omega
  have r : P*z ≤ (P+1)*(d*W y) := by omega
  unfold Fits
  simp only [← Nat.mul_pow]
  exact ⟨Nat.pow_le_pow_left l 2, Nat.pow_le_pow_left r 2⟩

/-- Exact bounds by normal grid points ensure that rounding a ratio
stays in range and that its squared relative error is bounded. -/
theorem round_stage {d z l h : Nat} (hd : 0 < d) (normal : N < l)
    (fin : h < binary64.inf) (low : d * W l ≤ z) (high : z ≤ d * W h) :
    let y := round binary64 d z
    l ≤ y ∧ y ≤ h ∧ Fits (z^2) ((d*W y)^2) := by
  have le : l ≤ h := Nat.le_of_not_gt fun lt =>
    Nat.not_le.mpr (scaled_increasing binary64 hd lt) (Nat.le_trans low high)
  have left : l ≤ round binary64 d z := by
    rw [← round_exact binary64 hd (Nat.le_trans le (Nat.le_of_lt fin))]
    exact round_mono binary64 hd hd (Nat.mul_le_mul_left _ low)
  have right : round binary64 d z ≤ h := by
    rw [← round_exact binary64 hd (Nat.le_of_lt fin)]
    exact round_mono binary64 hd hd (Nat.mul_le_mul_left _ high)
  exact ⟨left, right, div_error hd (Nat.lt_of_lt_of_le normal left)
    (Nat.lt_of_le_of_lt right fin) rfl⟩

/- The interval [2⁻¹²⁸,2¹²⁸] contains all square roots in this
domain, has normal binary64 endpoints and is closed under reciprocation. -/
local notation "L" => (0x37f0000000000000 : Nat)
local notation "H" => (0x47f0000000000000 : Nat)

theorem widened_exact {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    0 < widened x ∧ widened x < binary64.inf ∧ W (widened x) = V x * 2^925 := by
  obtain ⟨w, wide, v, e⟩ := Division.wide_pack Division.single fin false 0x7ff8000000000000
  change widened x = w at e
  change W w = 2^925 * V x at v
  rw [Nat.mul_comm] at v
  have vx : 0 < V x := Division.positive (by decide) pos
  have wp : 0 < w := by
    apply Nat.pos_of_ne_zero
    intro zero
    have nz := Nat.mul_pos vx (Nat.pow_pos (n := 925) (by decide : 0 < 2))
    rw [← v, zero] at nz
    exact (by decide : ¬ 0 < W 0) nz
  rw [e]
  exact ⟨wp, wide, v⟩

theorem root_stage {x w : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (wp : 0 < w) (wide : w < binary64.inf) (v : W w = V x * 2^925) (nan : Nat) :
    let s := fsqrt binary64 .rn nan w
    L ≤ s ∧ s ≤ H ∧ Fits (V x * 2^1999) ((W s)^2) := by
  have vx : 0 < V x := Division.positive (by decide) pos
  have sign := Nat.lt_trans wide binary64.room
  have e : fsqrt binary64 .rn nan w = root N 1074 w binary64.last := by
    simp [fsqrt, Nat.mod_eq_of_lt sign, Nat.not_lt.mpr (Nat.le_of_lt wide),
      Nat.ne_of_gt wp, Nat.not_le.mpr sign, Nat.ne_of_lt wide]
    rfl
  have rad : radicand N 1074 w = V x * 2^1999 := by
    rw [radicand, v, Nat.mul_assoc, ← Nat.pow_add]
  have ok := (root_correct (n := N) (q := 1074) (x := w) (last := binary64.last)
    (by decide) (by unfold Format.last; omega) (by decide +kernel)).2
  have cut := (root_iff (by decide)).mp ok
  rw [rad] at cut
  have lower := (cut L).mpr (Nat.lt_of_lt_of_le
    (by decide +kernel : product N L < 1 * 2^1999) (Nat.mul_le_mul_right _ vx))
  have upper := (not_congr (cut H)).mpr (Nat.not_lt.mpr (Nat.le_trans
    (Nat.mul_le_mul_right _ (monotone (n := 0x800000) (by decide) (Nat.le_of_lt fin)))
    (by decide +kernel : V binary32.inf * 2^1999 ≤ product N H)))
  dsimp only
  rw [e, ← rad]
  exact ⟨Nat.le_of_lt lower, Nat.le_of_not_gt upper, root_error (by omega) ok⟩

private theorem div_stage {s : Nat} (lo : L ≤ s) (hi : s ≤ H) (nan : Nat) :
    let y := fdiv binary64 .rn nan one64 s
    L ≤ y ∧ y ≤ H ∧ Fits ((2^2148)^2) ((W s * W y)^2) := by
  have sp : 0 < s := by omega
  have fin := Nat.lt_of_le_of_lt hi (by decide : H < binary64.inf)
  have d : 0 < W s := Division.positive (by decide) sp
  have low : W s * W L ≤ 2^2148 := Nat.le_trans
    (Nat.mul_le_mul_right _ (monotone (by decide) hi)) (by decide +kernel)
  have high : 2^2148 ≤ W s * W H := Nat.le_trans (by decide +kernel)
    (Nat.mul_le_mul_right _ (monotone (by decide) lo))
  dsimp only
  rw [fdiv_nonneg_rn binary64 nan (by decide) fin (by decide) sp,
    show value binary64.n one64 * 2^binary64.q = 2^2148 by decide +kernel]
  exact round_stage d (by decide) (by decide) low high

theorem Fits.mul {a u : Nat} (h : Fits a u) (k : Nat) :
    Fits (a*k) (u*k) := by
  unfold Fits
  simp only [← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right k h.1, Nat.mul_le_mul_right k h.2⟩

private theorem Fits.ratio {a b u : Nat} (h : Fits a u) (g : Fits b u) :
    (P-1)^2 * a ≤ (P+1)^2 * b := by
  have lo := Nat.mul_le_mul_left ((P-1)^2) h.2
  have hi := Nat.mul_le_mul_left ((P+1)^2) g.1
  rw [Nat.mul_left_comm _ _ u] at lo
  omega

/- The relative squared residual |x·y²−1| has denominator 2²²⁹⁷
because x and y use units 2⁻¹⁴⁹ and 2⁻¹⁰⁷⁴ respectively. -/
def Accurate (x y : Nat) : Prop :=
  (2^73-4194305)*2^2224 < V x * (W y)^2 ∧
  V x * (W y)^2 < (2^73+4194305)*2^2224

private theorem combine {x s y : Nat} (r : Fits (V x * 2^1999) ((W s)^2))
    (d : Fits ((2^2148)^2) ((W s * W y)^2)) : Accurate x y := by
  have h := r.mul ((W y)^2)
  rw [← Nat.mul_pow, Nat.mul_right_comm (V x)] at h
  change Fits (2^2297 * 2^1999) ((W s * W y)^2) at d
  have upper := h.ratio d
  have lower := d.ratio h
  rw [← Nat.mul_assoc, ← Nat.mul_assoc ((P+1)^2)] at upper lower
  have := Nat.le_of_mul_le_mul_right upper (by decide : 0 < 2^1999)
  have := Nat.le_of_mul_le_mul_right lower (by decide : 0 < 2^1999)
  unfold Accurate
  omega

/-- Normal range and error of the actual wide results. The error
bound includes both roundings, even if they reinforce each other. -/
theorem bounds {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    L ≤ rooted x ∧ rooted x ≤ H ∧ L ≤ quotient x ∧ quotient x ≤ H ∧
    Accurate x (quotient x) := by
  obtain ⟨wp, wide, v⟩ := widened_exact pos fin
  obtain ⟨sl, sh, r⟩ := root_stage pos fin wp wide v 0x7ff8000000000000
  obtain ⟨yl, yh, d⟩ := div_stage sl sh 0x7ff8000000000000
  exact ⟨sl, sh, yl, yh, combine r d⟩

private theorem ordered {v a b : Nat} (h : v * a^2 < v * b^2) : a < b :=
  Nat.lt_of_not_ge fun wrong =>
    Nat.not_lt.mpr (Nat.mul_le_mul_left v (Nat.pow_le_pow_left wrong 2)) h

/-- A strict squared-residual bound inside the available midpoint
margin suffices for the final nearest-even conversion. -/
theorem narrow_at {x y m : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (yp : 0 < y) (yf : y < binary64.inf)
    (small : m ≤ 2^25) (close : reduce x = 0x403a18e3 → m ≤ 5034742)
    (h : (2^73-m)*2^2224 < V x * (W y)^2 ∧ V x * (W y)^2 < (2^73+m)*2^2224) :
    f64ToF32Mode .rn y = direct x := by
  have sign := Nat.lt_trans yf binary64.room
  have eval : f64ToF32Mode .rn y = round binary32 (2^925) (W y) := by
    simp [f64ToF32Mode, Nat.mod_eq_of_lt sign, Nat.not_lt.mpr (Nat.le_of_lt yf),
      Nat.ne_of_gt yp, Nat.not_le.mpr sign, Nat.ne_of_lt yf, roundMag, Format.pack]
    rfl
  have mid (i : Nat) :
      V x * (2^925 * V i + 2^925 * V (i+1))^2 = side x i * 2^1850 := by
    rw [← Nat.mul_add, Nat.mul_pow, Nat.mul_comm ((2^925)^2), ← Nat.mul_assoc]
    rfl
  have twice : V x * (2 * W y)^2 = 4 * (V x * (W y)^2) := by
    rw [Nat.mul_pow, Nat.mul_left_comm]
  have ref := direct_correct pos fin
  obtain ⟨lo,hi⟩ := WideRoot.bracket_at pos fin small close
  have prev : direct x - 1 + 1 = direct x := Nat.sub_add_cancel
    (Nat.le_trans (by decide) ref.1)
  rw [eval]
  apply round_eq_of_bracket binary32 (by decide) ref.2.1
  · right
    left
    apply ordered (v := V x)
    have e := mid (direct x-1)
    rw [prev] at e
    change V x * (2^925 * V (direct x-1) + 2^925 * V (direct x))^2 < _
    rw [e, twice]
    omega
  · have lt : 2*W y < 2^925 * V (direct x) + 2^925 * V (direct x+1) := by
      apply ordered (v := V x)
      rw [twice, mid]
      omega
    exact fun above => Nat.not_le.mpr lt
      (above.elim Nat.le_of_lt (fun t => Nat.le_of_eq t.1))

/-- Any positive finite binary64 candidate inside the error bound
rounds strictly between the two cuts of the direct binary32 result. -/
theorem narrow {x y : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (yp : 0 < y) (yf : y < binary64.inf) (h : Accurate x y) :
    f64ToF32Mode .rn y = direct x :=
  narrow_at (m := 4194305) pos fin yp yf (by decide) (fun _ => by decide) h

/-- For every positive finite binary32 word, including subnormals,
the rounded binary64 square root, binary64 reciprocal and binary32
conversion give exactly the direct nearest-even reciprocal root. -/
theorem positive {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    lane x = direct x := by
  obtain ⟨_, _, lo, hi, h⟩ := bounds pos fin
  exact narrow pos fin (Nat.lt_of_lt_of_le (by decide) lo)
    (Nat.lt_of_le_of_lt hi (by decide)) h

end AsIf.WideIEEE
