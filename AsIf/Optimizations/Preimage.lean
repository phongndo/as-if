import AsIf.Float.Round
import AsIf.Optimizations.RootCompare

/-!
Inverse images of comparisons through *separately rounded* computations
on nonnegative numbers. Codes 0..inf include +∞ and identify both zeros.
The multiplier is an exact positive rational; the rounding happens after
scaling. For division by a positive finite floating-point word `d`, use
the ratio `2^q / value n d`. In particular there is no rounded reciprocal.
-/

namespace AsIf.Preimage
open Grid

structure Ratio where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

def scale (f : Format) (r : Ratio) (x : Nat) :=
  if x = f.inf then f.inf else round f r.den (value f.n x * r.num)

/-- In units of the smallest subnormal, the largest admissible integer
input to a rounded scaling. An odd threshold loses the midpoint tie.
Subtract *before* dividing, even when the midpoint is extremely small. -/
def bound (f : Format) (r : Ratio) (i : Nat) :=
  (r.den * (value f.n i + value f.n (i+1)) - i%2) / (2*r.num)

def cut (f : Format) (r : Ratio) (i : Nat) :=
  if f.inf ≤ i then f.inf else down f.n 0 f.last (bound f r i)

theorem round_le (f : Format) (r : Ratio) {i : Nat} (hi : i < f.inf) (v : Nat) :
    round f r.den (v * r.num) ≤ i ↔ v ≤ bound f r i := by
  have h := (round_correct f r.den_pos (v * r.num)).2 i hi
  unfold Above at h
  have pos : 0 < r.den * value f.n (i+1) := Nat.mul_pos r.den_pos (Nat.lt_of_le_of_lt
    (Nat.zero_le (value f.n i)) (increasing f.nt (Nat.lt_succ_self i)))
  rw [bound, Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) r.num_pos),
    Nat.mul_left_comm v 2, Nat.mul_add]
  omega

theorem scale_bound (f : Format) (r : Ratio) (x : Nat) :
    scale f r x ≤ f.inf := by
  unfold scale
  split
  · exact Nat.le_refl _
  · exact (round_correct f r.den_pos _).1

theorem cut_bound (f : Format) (r : Ratio) (i : Nat) : cut f r i ≤ f.inf := by
  have := (down_correct f.nt 0 f.last (bound f r i)).1
  have := f.endpoint
  unfold cut
  split <;> omega

theorem scale_iff (f : Format) (r : Ratio) {x : Nat} (hx : x ≤ f.inf) (i : Nat) :
    scale f r x ≤ i ↔ x ≤ cut f r i := by
  rw [cut]
  split
  · exact iff_of_true (Nat.le_trans (scale_bound ..) (by assumption)) hx
  rename_i small
  have := f.endpoint
  have ⟨b, edge⟩ := down_correct f.nt 0 f.last (bound f r i)
  rw [scale]
  split
  · omega
  · rw [round_le f r (by omega), edge _ (by omega)]
    simp

inductive Op where
  | root
  | times (r : Ratio)

def run (f : Format) : List Op → Nat → Nat
  | [], x => x
  | .root :: ops, x => run f ops (RootCompare.sqrt f x)
  | .times r :: ops, x => run f ops (scale f r x)

/-- Pull a closed upper bound back through all operations in reverse. -/
def pull (f : Format) : List Op → Nat → Nat
  | [], y => y
  | .root :: ops, y => RootCompare.cut f (pull f ops y)
  | .times r :: ops, y => cut f r (pull f ops y)

theorem root_bound (f : Format) {x : Nat} (hx : x ≤ f.inf) :
    RootCompare.sqrt f x ≤ f.inf := by
  rw [RootCompare.cut_iff f hx, RootCompare.cut, ite_eq_left (Nat.le_refl _)]
  exact hx

theorem root_cut_bound (f : Format) (y : Nat) : RootCompare.cut f y ≤ f.inf := by
  have := f.endpoint
  have := (down_correct f.nt f.q f.last (product f.n y)).1
  unfold RootCompare.cut
  split
  · exact Nat.le_refl _
  split <;> omega

theorem pull_bound (f : Format) (ops : List Op) {y : Nat} (hy : y ≤ f.inf) :
    pull f ops y ≤ f.inf := by
  cases ops with
  | nil => exact hy
  | cons op ops =>
    cases op
    · exact root_cut_bound ..
    · exact cut_bound ..

theorem run_iff (f : Format) (ops : List Op) (y : Nat) {x : Nat} (hx : x ≤ f.inf) :
    run f ops x ≤ y ↔ x ≤ pull f ops y := by
  induction ops generalizing x with
  | nil => exact Iff.rfl
  | cons op ops ih =>
    cases op with
    | root => rw [run, pull, ih (root_bound f hx), RootCompare.cut_iff f hx]
    | times r => rw [run, pull, ih (scale_bound ..), scale_iff f r hx]

/-- A reference implementation can also use the original computation
itself as a monotone oracle. Testing `i+1` returns the last accepted code,
including when the accepted set is just zero or the entire domain. -/
def trial (f : Format) (ops : List Op) (y i : Nat) : Bool :=
  decide (i < f.inf ∧ run f ops (i+1) ≤ y)

def search (f : Format) (ops : List Op) (y : Nat) :=
  bisect (trial f ops y) 0 f.inf

theorem trial_iff (f : Format) (ops : List Op) {y : Nat} (hy : y ≤ f.inf) (i : Nat) :
    trial f ops y i = true ↔ i < pull f ops y := by
  simp only [trial, decide_eq_true_eq]
  have := pull_bound f ops hy
  by_cases hi : i < f.inf
  · rw [run_iff f ops y (by omega)]; omega
  · omega

theorem search_eq (f : Format) (ops : List Op) {y : Nat} (hy : y ≤ f.inf) :
    search f ops y = pull f ops y := by
  have init : Initial (trial f ops y) := by
    intro i j lt
    rw [trial_iff f ops hy, trial_iff f ops hy]
    exact Nat.lt_trans lt
  have ⟨_, b, h⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  have left := pull_bound f ops hy
  unfold search
  rcases Nat.lt_trichotomy (bisect (trial f ops y) 0 f.inf) (pull f ops y) with lt | eq | gt
  · have := (h _ (Nat.zero_le _) (Nat.lt_of_lt_of_le lt left)).mpr
      ((trial_iff f ops hy _).mpr lt)
    omega
  · exact eq
  · have := (trial_iff f ops hy _).mp
      ((h _ (Nat.zero_le _) (Nat.lt_of_lt_of_le gt b)).mp gt)
    omega

/-- Checking two neighbors suffices to validate any independently
computed threshold, even for a chain of rounded operations. -/
def certificate (f : Format) (ops : List Op) (y k : Nat) : Bool :=
  decide (k ≤ f.inf ∧ run f ops k ≤ y ∧ (k = f.inf ∨ y < run f ops (k+1)))

theorem certificate_iff (f : Format) (ops : List Op) {y : Nat} (hy : y ≤ f.inf) (k : Nat) :
    certificate f ops y k = true ↔ pull f ops y = k := by
  simp only [certificate, decide_eq_true_eq]
  have := pull_bound f ops hy
  by_cases hk : k < f.inf
  · rw [run_iff f ops y (by omega)]
    have := run_iff f ops y (x := k+1) (by omega)
    omega
  by_cases eq : k = f.inf
  · rw [run_iff f ops y (by omega)]; omega
  · omega

/-- `d` is the positive finite encoding *after* conversion to the
working precision. A large integral window can lose low bits in binary32. -/
def divisor (f : Format) (d : Nat) (hd : 0 < d) : Ratio :=
  ⟨2^f.q, value f.n d, Nat.pow_pos (by decide), by
    simpa [value] using increasing f.nt hd⟩

def rms (f : Format) (d : Nat) (hd : 0 < d) : List Op :=
  [.times (divisor f d hd), .root]

theorem rms_correct (f : Format) {x d y : Nat} (hx : x ≤ f.inf)
    (hd : 0 < d ∧ d < f.inf) (hy : y ≤ f.inf) :
    let q := if x = f.inf then f.inf else round f (value f.n d) (value f.n x * 2^f.q)
    let k := search f (rms f d hd.1) y
    (RootCompare.sqrt f q ≤ y ↔ x ≤ k) ∧ (y < RootCompare.sqrt f q ↔ k < x) := by
  dsimp only
  rw [search_eq f _ hy]
  have edge := run_iff f (rms f d hd.1) y hx
  refine ⟨edge, ?_⟩
  rw [← Nat.not_le, ← Nat.not_le]
  exact not_congr edge

end AsIf.Preimage
