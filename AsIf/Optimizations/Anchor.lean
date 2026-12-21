import AsIf.Float.Round

/-!
Independent probes for a left fold of nonnegative, nearest-even additions.
The accumulator is a magnitude code. Each increment is an exact numerator
in units of the least subnormal divided by a common positive denominator.
The claims concern only the rounded codes, excluding signs and flags.

For an exponent field `e` the binade starts at `B = f.n * e`. We include
`e = 0` and the last full binade. The grid point at `B + f.n` supplies
the upper midpoint of the last cell, even if it encodes infinity.
-/
namespace AsIf.Optimizations.Anchor

open Grid (value spacing round Above round_correct round_mono round_exact)

/-- One rounded addition, with the accumulator before the increment. -/
def step (f : Format) (D i z : Nat) : Nat :=
  round f D (D * value f.n i + z)

/-- Displacement in codes measured by a probe at `i`. -/
def delta (f : Format) (D i z : Nat) : Nat :=
  step f D i z - i

variable {f : Format} {D e i a j t z r : Nat}

theorem step_ge (hD : 0 < D) (hi : i ≤ f.inf) : i ≤ step f D i z := by
  have h := round_mono f hD hD
    (Nat.mul_le_mul_left D (Nat.le_add_right (D * value f.n i) z))
  rwa [round_exact f hD hi] at h

theorem step_eq_add_delta (hD : 0 < D) (hi : i ≤ f.inf) :
    step f D i z = i + delta f D i z :=
  (Nat.add_sub_of_le (step_ge hD hi)).symm

theorem binade_value (hj : j < f.n) :
    value f.n (f.n * e + j) = ((if e = 0 then 0 else f.n) + j) * 2 ^ (e - 1) := by
  simp only [value, spacing, Nat.mul_add_div f.nt, Nat.mul_add_mod,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]

/-- The upper midpoint `t` steps from the input, translated to the origin.
The parity of the lower endpoint is retained for the tie test. -/
theorem step_cut (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (ht : j + t < f.n) :
    f.n * e + j + t < step f D (f.n * e + j) z ↔
      Above (t * (D * 2 ^ (e - 1))) ((t + 1) * (D * 2 ^ (e - 1))) (f.n * e + j + t) z := by
  have hs : spacing f.n (f.n * e + j + t) = 2 ^ (e - 1) := by
    rw [Nat.add_assoc, spacing, Nat.mul_add_div f.nt, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hv : value f.n (f.n * e + j + t) = value f.n (f.n * e + j) + t * 2 ^ (e - 1) := by
    rw [Nat.add_assoc, binade_value ht, binade_value (show j < f.n by omega),
      ← Nat.add_assoc, Nat.add_mul]
  rw [step, (round_correct f hD _).2 _ (by omega), Grid.step f.nt, hs, hv]
  simp only [Above, Nat.mul_add D, Nat.mul_left_comm D t, Nat.add_mul t 1, Nat.one_mul]
  omega

/-- Moving between inputs of the same parity preserves the displacement
whenever both results have offsets in the half-open binade. -/
theorem step_of_parity (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf)
    (ha : a + r < f.n) (hj : j + r < f.n) (hp : a % 2 = j % 2)
    (probe : step f D (f.n * e + a) z = f.n * e + a + r) :
    step f D (f.n * e + j) z = f.n * e + j + r := by
  have transfer (t : Nat) (ht : t ≤ r) :
      f.n * e + j + t < step f D (f.n * e + j) z ↔ t < r := by
    have eq : f.n * e + j + t < step f D (f.n * e + j) z ↔
        f.n * e + a + t < step f D (f.n * e + a) z := by
      rw [step_cut hD hf (by omega), step_cut hD hf (by omega)]
      unfold Above
      omega
    rw [eq, probe, Nat.add_lt_add_iff_left]
  have hi := transfer r (Nat.le_refl r)
  have lo := step_ge (z := z) hD (show f.n * e + j ≤ f.inf by omega)
  have prev := transfer (r - 1) (by omega)
  omega

/-- Agreeing displacements at the first two codes allow either parity.
The second probe may reach the next binade when `r = f.n - 1`. -/
theorem step_of_probes (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hj : j + r < f.n)
    (first : step f D (f.n * e) z = f.n * e + r)
    (second : step f D (f.n * e + 1) z = f.n * e + 1 + r) :
    step f D (f.n * e + j) z = f.n * e + j + r := by
  by_cases even : j % 2 = 0
  · exact step_of_parity (a := 0) hD hf (by omega) hj (by omega) first
  · exact step_of_parity (a := 1) hD hf (by omega) hj (by omega) second

/-- Code displacements indexed by the parity of the starting offset from
the binade base. The base itself need not be even. -/
structure Offsets where
  even : Nat
  odd : Nat
  deriving DecidableEq, Repr

namespace Offsets

def select (p : Offsets) (j : Nat) : Nat :=
  if j % 2 = 0 then p.even else p.odd

def advance (p : Offsets) (j : Nat) : Nat := j + p.select j

theorem le_advance (p : Offsets) (j : Nat) : j ≤ p.advance j := Nat.le_add_right _ _

/-- Apply `p` first, then `q`. The second lookup uses the parity left by
the first block. -/
def append (p q : Offsets) : Offsets :=
  ⟨p.even + q.select p.even, p.odd + q.select (1 + p.odd)⟩

theorem advance_append (p q : Offsets) (j : Nat) :
    (p.append q).advance j = q.advance (p.advance j) := by
  by_cases even : j % 2 = 0
  · have eq : (j + p.even) % 2 = p.even % 2 := by omega
    simp [advance, select, append, even, eq, Nat.add_assoc]
  · have eq : (j + p.odd) % 2 = (1 + p.odd) % 2 := by omega
    simp [advance, select, append, even, eq, Nat.add_assoc]

theorem eq_of_advance {p q : Offsets} (h : ∀ j, p.advance j = q.advance j) : p = q := by
  have even := h 0
  have odd := h 1
  cases p
  cases q
  simp [advance, select] at even odd
  simp [even, odd]

theorem append_assoc (p q s : Offsets) : (p.append q).append s = p.append (q.append s) := by
  apply eq_of_advance
  intro j
  simp only [advance_append]

theorem advance_same (r j : Nat) : (Offsets.mk r r).advance j = j + r := by
  simp [advance, select]

theorem zero_append (p : Offsets) : (Offsets.mk 0 0).append p = p := by
  apply eq_of_advance
  intro j
  rw [advance_append, advance_same, Nat.add_zero]

theorem append_zero (p : Offsets) : p.append ⟨0, 0⟩ = p := by
  apply eq_of_advance
  intro j
  rw [advance_append, advance_same, Nat.add_zero]

end Offsets

/-- Two independent additions per increment. -/
def probe (f : Format) (D B z : Nat) : Offsets :=
  ⟨delta f D B z, delta f D (B + 1) z⟩

theorem probe_select (B : Nat) :
    (probe f D B z).select j = delta f D (B + j % 2) z := by
  by_cases even : j % 2 = 0
  · simp [probe, Offsets.select, even]
  · simp [probe, Offsets.select, show j % 2 = 1 by omega]

theorem probe_correct (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf)
    (hj : (probe f D (f.n * e) z).advance j < f.n) :
    step f D (f.n * e + j) z = f.n * e + (probe f D (f.n * e) z).advance j := by
  rw [Offsets.advance, probe_select] at hj ⊢
  rw [← Nat.add_assoc]
  exact step_of_parity (a := j % 2) hD hf (by omega) hj (Nat.mod_mod ..)
    (step_eq_add_delta hD (by omega))

/-- Conversely, a result in the binade forces the selected probe to fit.
Use the actual result as a probe for the earlier code of the same parity. -/
theorem probe_fits_of_step (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hj : j < f.n)
    (result : step f D (f.n * e + j) z < f.n * e + f.n) :
    (probe f D (f.n * e) z).advance j < f.n := by
  have eq := step_eq_add_delta (f := f) (i := f.n * e + j) (z := z) hD (by omega)
  have fit : j + delta f D (f.n * e + j) z < f.n := by omega
  have anchor := step_of_parity (j := j % 2) hD hf fit (by omega) (Nat.mod_mod ..).symm eq
  rw [Offsets.advance, probe_select, delta, anchor, Nat.add_sub_cancel_left]
  exact fit

/-- All probes can be computed before the starting offset is known. -/
def summary (f : Format) (D B : Nat) (zs : List Nat) : Offsets :=
  (zs.map (probe f D B)).foldr Offsets.append ⟨0, 0⟩

variable {B : Nat} {zs : List Nat}

theorem summary_cons : summary f D B (z :: zs) =
    (probe f D B z).append (summary f D B zs) := rfl

/-- Any order-preserving binary partition computes the same summary. -/
theorem summary_append (f : Format) (D B : Nat) (xs ys : List Nat) :
    summary f D B (xs ++ ys) = (summary f D B xs).append (summary f D B ys) := by
  induction xs with
  | nil => exact (Offsets.zero_append _).symm
  | cons z zs ih => rw [List.cons_append, summary_cons, ih, summary_cons, Offsets.append_assoc]

/-- A single check on the selected final offset suffices. Intermediate
offsets cannot decrease, including when the two probes disagree. -/
theorem fold_of_summary (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf)
    (hj : (summary f D (f.n * e) zs).advance j < f.n) :
    zs.foldl (step f D) (f.n * e + j) = f.n * e + (summary f D (f.n * e) zs).advance j := by
  induction zs generalizing j with
  | nil => simp [summary, Offsets.advance, Offsets.select]
  | cons z zs ih =>
    rw [summary_cons, Offsets.advance_append] at hj ⊢
    have h := Nat.lt_of_le_of_lt (Offsets.le_advance _ _) hj
    rw [List.foldl_cons, probe_correct hD hf h, ih hj]

theorem fold_ge (hD : 0 < D) (hi : i ≤ f.inf) :
    i ≤ zs.foldl (step f D) i := by
  induction zs generalizing i with
  | nil => exact Nat.le_refl _
  | cons z zs ih => exact Nat.le_trans (step_ge (z := z) hD hi) (ih (round_correct f hD _).1)

/-- The guard recognizes exactly the folds whose final code stays in the
binade, including folds with unequal displacements at the two probes. -/
theorem summary_fits_iff (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hj : j < f.n) :
    (summary f D (f.n * e) zs).advance j < f.n ↔
      zs.foldl (step f D) (f.n * e + j) < f.n * e + f.n := by
  constructor
  · intro fit
    rw [fold_of_summary hD hf fit]
    omega
  · induction zs generalizing j with
    | nil => simp [summary, Offsets.advance, Offsets.select]
    | cons z zs ih =>
      intro result
      rw [List.foldl_cons] at result
      have first : step f D (f.n * e + j) z < f.n * e + f.n :=
        Nat.lt_of_le_of_lt (fold_ge hD (round_correct f hD _).1) result
      have fit := probe_fits_of_step hD hf hj first
      rw [probe_correct hD hf fit] at result
      rw [summary_cons, Offsets.advance_append]
      exact ih fit result

/-- If both probes give the same displacement on every increment,
composition reduces to an ordinary sum of independent displacements. -/
theorem summary_of_probes
    (agree : ∀ z ∈ zs, step f D (B + 1) z = B + 1 + delta f D B z) :
    summary f D B zs = ⟨(zs.map (delta f D B)).sum, (zs.map (delta f D B)).sum⟩ := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp agree
    have odd : delta f D (B + 1) z = delta f D B z := by
      rw [delta, head, Nat.add_sub_cancel_left]
    rw [summary_cons, ih tail, List.map_cons, List.sum_cons]
    simp [Offsets.append, Offsets.select, probe, odd]

theorem fold_of_probes (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf)
    (agree : ∀ z ∈ zs, step f D (f.n * e + 1) z = f.n * e + 1 + delta f D (f.n * e) z)
    (hj : j + (zs.map (delta f D (f.n * e))).sum < f.n) :
    zs.foldl (step f D) (f.n * e + j) = f.n * e + j + (zs.map (delta f D (f.n * e))).sum := by
  have eq : (summary f D (f.n * e) zs).advance j =
      j + (zs.map (delta f D (f.n * e))).sum := by
    rw [summary_of_probes agree, Offsets.advance_same]
  rw [fold_of_summary hD hf (by rw [eq]; exact hj), eq, Nat.add_assoc]

/-- The half-subnormal increment from +0 rounds down. Swapping it with
one full subnormal changes the final code, so order matters. -/
theorem tie_order :
    probe .binary16 2 0 1 = ⟨0, 1⟩ ∧
    [1, 2].foldl (step .binary16 2) 0 = 1 ∧
    [2, 1].foldl (step .binary16 2) 0 = 2 := by decide +kernel

/-- Even when the probes agree, extrapolation past the binade can fail.
The prediction is 0x801. The true sum lies halfway between 0x800 and 0x801. -/
theorem past_binade :
    probe .binary16 1 0x400 2 = ⟨2, 2⟩ ∧
    step .binary16 1 0x7ff 2 = 0x800 := by decide +kernel

/-- The second probe can overflow while the first probe remains usable. -/
theorem last_binade :
    step .binary16 1 0x7800 (1023 * 2 ^ 29) = 0x7bff ∧
    step .binary16 1 0x7801 (1023 * 2 ^ 29) = 0x7c00 := by decide +kernel

end AsIf.Optimizations.Anchor
