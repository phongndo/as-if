import AsIf.Optimizations.Anchor

/-!
Nearest-even probe displacements in one full binade with an even number
of fraction patterns. As in `Anchor`, the observable is a magnitude code
and the increment is an exact nonnegative numerator. The first probe must
stay in the binade. The second may reach its endpoint, including infinity.
-/
namespace AsIf.Optimizations.AnchorTie

open Anchor
open Grid (Above spacing value round_correct)

variable {f : Format} {D e z j : Nat} {p q : Offsets}

private theorem base_even (hn : f.n % 2 = 0) : (f.n * e) % 2 = 0 := by
  rw [Nat.mul_mod, hn, Nat.zero_mul, Nat.zero_mod]

/-- Moving the input up one code cannot pass the binade endpoint.
The last lower endpoint is odd, so fitting the first probe means a strict
inequality at its upper midpoint. Beyond it, spacing can only increase. -/
theorem odd_le (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f D (f.n * e) z < f.n * e + f.n) :
    step f D (f.n * e + 1) z ≤ f.n * e + f.n := by
  let B := f.n * e
  change step f D B z < B + f.n at fit
  let k := B + f.n - 1
  have hB : B % 2 = 0 := base_even hn
  have hpos := f.nt
  have hk : k + 1 = B + f.n := by omega
  have first := (round_correct f hD (D * value f.n B + z)).2 k (by omega)
  have no := (not_congr first).mp (show ¬ k < step f D B z by omega)
  rw [Above, Grid.step f.nt k, Nat.mul_add] at no
  apply Nat.le_of_not_gt
  intro gt
  rw [← hk] at gt
  obtain ⟨bound, cut⟩ := round_correct f hD (D * value f.n (B + 1) + z)
  have yes := (cut (k + 1) (Nat.lt_of_lt_of_le gt bound)).mp gt
  rw [Grid.step f.nt (k + 1), Grid.step f.nt k, Grid.step f.nt B] at yes
  simp only [Above, Nat.mul_add] at yes
  have mono {i l : Nat} (h : i ≤ l) : D * spacing f.n i ≤ D * spacing f.n l :=
    Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le_sub_right (Nat.div_le_div_right h) 1))
  have := mono (show B ≤ k by omega)
  have := mono (show k ≤ k + 1 by omega)
  omega

/-- Extend the two probes' cuts to a uniform grid. Every extra cut lies
at or beyond the last midpoint, strictly above the increment. -/
private theorem delta_cut (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f D (f.n * e) z < f.n * e + f.n) (hj : j ≤ 1) (t : Nat) :
    t < delta f D (f.n * e + j) z ↔
      Above (t * (D * 2 ^ (e - 1))) ((t + 1) * (D * 2 ^ (e - 1))) (j + t) z := by
  have hB := base_even (e := e) hn
  rw [delta, Nat.lt_sub_iff_add_lt, Nat.add_comm t]
  by_cases ht : j + t < f.n
  · rw [step_cut hD hf ht]
    unfold Above
    omega
  have bound : step f D (f.n * e + j) z ≤ f.n * e + f.n := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact Nat.le_of_lt fit
    · exact odd_le hD hf hn fit
  have hpos := f.nt
  have last := step_cut (z := z) (j := 0) (t := f.n - 1) hD hf (by omega)
  simp only [Nat.add_zero, Nat.sub_add_cancel hpos, Above] at last
  have := Nat.mul_le_mul_right (D * 2 ^ (e - 1)) (show f.n - 1 ≤ t by omega)
  have := Nat.mul_le_mul_right (D * 2 ^ (e - 1)) (show f.n ≤ t + 1 by omega)
  unfold Above
  omega

/-- Round `z / u` to an integer, resolving ties with the parity of the
starting offset `j` plus the lower candidate. -/
def displacement (u z j : Nat) : Nat :=
  let k := z / u
  if u < 2 * (z % u) ∨ (u = 2 * (z % u) ∧ (j + k) % 2 = 1) then k + 1 else k

private theorem displacement_cut {u : Nat} (hu : 0 < u) (t : Nat) :
    t < displacement u z j ↔ Above (t * u) ((t + 1) * u) (j + t) z := by
  have decomp := Nat.div_add_mod' z u
  have rem := Nat.mod_lt z hu
  rw [Above, Nat.succ_mul]
  unfold displacement
  dsimp only
  rcases Nat.lt_trichotomy t (z / u) with lt | rfl | gt
  · have h := Nat.mul_le_mul_right u (show t + 1 ≤ z / u from lt)
    rw [Nat.succ_mul] at h
    split <;> omega
  · split <;> omega
  · have h := Nat.mul_le_mul_right u (show z / u + 1 ≤ t from gt)
    rw [Nat.succ_mul] at h
    split <;> omega

/-- The first probe's fit can itself be tested on the uniform grid. -/
theorem fits_iff (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0) :
    step f D (f.n * e) z < f.n * e + f.n ↔ displacement (D * 2 ^ (e - 1)) z 0 < f.n := by
  have hB := base_even (e := e) hn
  have hpos := f.nt
  have last := step_cut (z := z) (j := 0) (t := f.n - 1) hD hf (by omega)
  have hu : 0 < D * 2 ^ (e - 1) := Nat.mul_pos hD (Nat.two_pow_pos _)
  have cmp := displacement_cut (z := z) (j := 0) hu (f.n - 1)
  simp only [Nat.add_zero, Above] at last cmp
  omega

private theorem displacement_of_cuts {u r : Nat} (hu : 0 < u)
    (cut : ∀ t, t < r ↔ Above (t * u) ((t + 1) * u) (j + t) z) :
    r = displacement u z j := by
  have same (t : Nat) := (cut t).trans (displacement_cut hu t).symm
  have := same r
  have := same (displacement u z j)
  omega

/-- Both independent additions reduce to quotient, remainder and parity. -/
theorem probe_formula (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f D (f.n * e) z < f.n * e + f.n) :
    probe f D (f.n * e) z =
      ⟨displacement (D * 2 ^ (e - 1)) z 0, displacement (D * 2 ^ (e - 1)) z 1⟩ := by
  have hu : 0 < D * 2 ^ (e - 1) := Nat.mul_pos hD (Nat.two_pow_pos _)
  unfold probe
  congr 1
  · exact displacement_of_cuts hu (delta_cut (j := 0) hD hf hn fit (by decide))
  · exact displacement_of_cuts hu (delta_cut (j := 1) hD hf hn fit (by decide))

/-- The only possible disagreement at a single probe is a pair of
adjacent displacements, both of which leave an even output offset. -/
def Shape (p : Offsets) : Prop :=
  p.even ≠ p.odd → (p.even + 1 = p.odd ∨ p.odd + 1 = p.even) ∧
    p.even % 2 = 0 ∧ p.odd % 2 = 1

theorem probe_shape (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f D (f.n * e) z < f.n * e + f.n) :
    Shape (probe f D (f.n * e) z) := by
  rw [probe_formula hD hf hn fit]
  simp only [Shape, displacement]
  split <;> split <;> omega

/-- Disagreement detects exactly the half-unit remainder, without a
special case for the last cell or for subnormals. -/
theorem probe_ne_iff (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f D (f.n * e) z < f.n * e + f.n) :
    (probe f D (f.n * e) z).even ≠ (probe f D (f.n * e) z).odd ↔
      2 * (z % (D * 2 ^ (e - 1))) = D * 2 ^ (e - 1) := by
  rw [probe_formula hD hf hn fit]
  simp only [displacement]
  split <;> split <;> omega

theorem Shape.advance_ne (hp : Shape p) (hne : p.even ≠ p.odd) (j : Nat) :
    p.advance j % 2 = 0 := by
  obtain ⟨_, he, ho⟩ := hp hne
  unfold Offsets.advance Offsets.select
  split <;> omega

theorem advance_eq (h : p.even = p.odd) (j : Nat) :
    p.advance j % 2 = (j % 2) ^^^ (p.even % 2) := by
  have eq : p.advance j = j + p.even := by simp [Offsets.advance, Offsets.select, h]
  rw [eq, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    rcases Nat.mod_two_eq_zero_or_one p.even with he | he <;>
    rw [hj, he] <;> decide

/-- Whole blocks retain adjacency, though a later translation can flip
the even output of a tie to odd. -/
def Adjacent (p : Offsets) : Prop :=
  p.even ≤ p.odd + 1 ∧ p.odd ≤ p.even + 1

theorem Shape.adjacent (hp : Shape p) : Adjacent p := by
  unfold Adjacent
  by_cases h : p.even = p.odd
  · omega
  · have := (hp h).1
    omega

theorem Adjacent.append (hp : Adjacent p) (hq : Adjacent q) : Adjacent (p.append q) := by
  simp only [Adjacent, Offsets.append, Offsets.select] at *
  split <;> split <;> omega

/-- Once the two paths have the same parity, all remaining offsets
selected on the two paths coincide. Thus a disagreement persists. -/
theorem Adjacent.append_ne_iff (hp : Adjacent p) (q : Offsets) :
    (p.append q).even ≠ (p.append q).odd ↔ p.even ≠ p.odd ∨ q.even ≠ q.odd := by
  simp only [Adjacent, Offsets.append, Offsets.select] at *
  split <;> split <;> omega

theorem block_parity :
    Shape ⟨0, 1⟩ ∧ Shape ⟨1, 1⟩ ∧ ¬ Shape ((Offsets.mk 0 1).append ⟨1, 1⟩) := by
  simp [Shape, Offsets.append, Offsets.select]

variable {zs : List Nat}

/-- The selected final guard suffices for the numerical assumptions of
every individual probe, including the probes on the unselected path. -/
theorem fit_of_summary (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf)
    (fit : (summary f D (f.n * e) zs).advance j < f.n) :
    ∀ z ∈ zs, step f D (f.n * e) z < f.n * e + f.n := by
  induction zs generalizing j with
  | nil => simp
  | cons z zs ih =>
    rw [summary_cons, Offsets.advance_append] at fit
    refine List.forall_mem_cons.mpr ⟨?_, ih fit⟩
    have head := Nat.lt_of_le_of_lt (Offsets.le_advance _ _) fit
    have mono : step f D (f.n * e) z ≤ step f D (f.n * e + j) z :=
      Grid.round_mono f hD hD (Nat.mul_le_mul_left D
        (Nat.add_le_add_right (Nat.mul_le_mul_left D (Grid.monotone f.nt (Nat.le_add_right _ _))) z))
    rw [probe_correct hD hf head] at mono
    omega

private theorem block (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : ∀ z ∈ zs, step f D (f.n * e) z < f.n * e + f.n) :
    Adjacent (summary f D (f.n * e) zs) ∧
    ((summary f D (f.n * e) zs).even ≠ (summary f D (f.n * e) zs).odd ↔
      ∃ z ∈ zs, 2 * (z % (D * 2 ^ (e - 1))) = D * 2 ^ (e - 1)) := by
  induction zs with
  | nil => simp [summary, Adjacent]
  | cons z zs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp fit
    obtain ⟨adj, ne⟩ := ih tail
    have hp := (probe_shape hD hf hn head).adjacent
    rw [summary_cons]
    refine ⟨hp.append adj, ?_⟩
    rw [hp.append_ne_iff, probe_ne_iff hD hf hn head, ne]
    simp

theorem summary_adjacent (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : (summary f D (f.n * e) zs).advance j < f.n) :
    Adjacent (summary f D (f.n * e) zs) :=
  (block hD hf hn (fit_of_summary hD hf fit)).1

/-- The two displacements of a fitting block disagree exactly when at
least one increment is halfway in binade units. -/
theorem summary_ne_iff (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : (summary f D (f.n * e) zs).advance j < f.n) :
    (summary f D (f.n * e) zs).even ≠ (summary f D (f.n * e) zs).odd ↔
      ∃ z ∈ zs, 2 * (z % (D * 2 ^ (e - 1))) = D * 2 ^ (e - 1) :=
  (block hD hf hn (fit_of_summary hD hf fit)).2

end AsIf.Optimizations.AnchorTie
