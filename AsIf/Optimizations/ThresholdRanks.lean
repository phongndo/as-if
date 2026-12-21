import Std

/-!
The heap in `kernels/x86_64/shifted_rank.h` counts strict comparisons on
unsigned keys. Model a key by its natural number value. No assumptions
about gaps or distinct keys are needed. The results concern one query
lane, after key formation. They do not establish floating-point semantics,
the implementation of the sort, or instruction decoding.
-/

namespace AsIf.ThresholdRanks

/-- Every occurrence counts, in the original order of the input. -/
def hits (cuts : List Nat) (k : Nat) : Nat :=
  cuts.countP fun c => decide (c < k)

/-- Totalize reads. The layout and traversal bounds below exclude the default. -/
def read (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- In sorted order the successful tests form exactly the first `hits` entries. -/
theorem hit_iff {xs : List Nat} (ordered : xs.Pairwise (· ≤ ·)) (k : Nat)
    {i : Nat} (hi : i < xs.length) : read xs i < k ↔ i < hits xs k := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨front, rest⟩ := List.pairwise_cons.mp ordered
    by_cases ha : a < k
    · cases i with
      | zero => simp [read, hits, ha]
      | succ i =>
        simpa [read, hits, List.countP_cons, ha] using ih rest (i := i) (by simpa using hi)
    · have zero : hits (a :: xs) k = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ha
        · exact fun h => ha (Nat.lt_of_le_of_lt (front y hy) h)
      have mem : read (a :: xs) i ∈ a :: xs := by
        rw [read, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      have miss := List.countP_eq_zero.mp zero _ mem
      simpa [zero] using miss

/-- For a nonzero heap index the leading bit gives the level width.
The remaining bits give the lane within that level. -/
def slot (n i : Nat) : Nat :=
  if i = 0 then 0 else
    let width := 2 ^ i.log2
    (2 * (i - width) + 1) * (n / 2 / width)

/-- `asif_heap128` generalized to any power-of-two length. -/
def heap (sorted : List Nat) : List Nat :=
  (List.range sorted.length).map fun i => read sorted (slot sorted.length i)

@[simp] theorem heap_length (xs : List Nat) : (heap xs).length = xs.length := by
  simp [heap]

private theorem heap_read {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    read (heap xs) i = read xs (slot xs.length i) := by
  simp [heap, read, List.getElem?_range hi]

/-- The minimum key is stored outside the binary search tree. -/
theorem heap_zero {xs : List Nat} (h : 0 < xs.length) : read (heap xs) 0 = read xs 0 := by
  rw [heap_read h]
  rfl

/-- For level `d` with `t` more levels after the probe, the source
stride is `2^t`. Both the heap write and the sorted read are in range. -/
theorem heap_level {xs : List Nat} {d t lane : Nat}
    (size : xs.length = 2 ^ (d + t + 1)) (hl : lane < 2 ^ d) :
    2 ^ d + lane < (heap xs).length ∧ (2 * lane + 1) * 2 ^ t < xs.length ∧
    read (heap xs) (2 ^ d + lane) = read xs ((2 * lane + 1) * 2 ^ t) := by
  have len : xs.length = 2 ^ d * 2 ^ t * 2 := by rw [size, Nat.pow_succ, Nat.pow_add]
  have pos := Nat.two_pow_pos t
  have high : 2 ^ d + lane < xs.length := by
    have := Nat.mul_le_mul_left (2 ^ d) pos
    rw [Nat.mul_one] at this
    omega
  refine ⟨by simpa using high, ?_, ?_⟩
  · rw [len, Nat.mul_comm _ 2, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) pos
  · have ne : 2 ^ d + lane ≠ 0 := by omega
    have level : (2 ^ d + lane).log2 = d := by
      rw [Nat.log2_eq_iff ne, Nat.pow_succ]
      omega
    rw [heap_read high, slot, ite_eq_right ne, level]
    simp only [Nat.add_sub_cancel_left, len, Nat.mul_div_cancel _ Nat.zero_lt_two,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos d)]

/-- A table selector must recover every index in the probed levels. -/
def Addresses (addr : Nat → Nat → Nat) (height : Nat) : Prop :=
  ∀ d i, d < height → 2 ^ d ≤ i → i < 2 ^ (d + 1) → addr d i = i

/-- Heap indices after `d` iterations of `asif_child16`, starting at 1. -/
def walk (addr : Nat → Nat → Nat) (table : List Nat) (k : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 =>
    let i := walk addr table k d
    2 * i + if read table (addr d i) < k then 1 else 0

/-- Each child is on the next level, independently of all table values. -/
theorem walk_level (addr : Nat → Nat → Nat) (table : List Nat) (k d : Nat) :
    2 ^ d ≤ walk addr table k d ∧ walk addr table k d < 2 ^ (d + 1) := by
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    rw [walk]
    dsimp only
    rw [Nat.pow_succ] at ih
    rw [Nat.pow_succ _ (d + 1), Nat.pow_succ]
    split <;> omega

/-- The level lane identifies the block of size `2^t` containing the
last successful index, with index zero used also for an empty prefix. -/
theorem walk_interval {addr : Nat → Nat → Nat} {xs : List Nat}
    (ordered : xs.Pairwise (· ≤ ·)) (k : Nat) {d t : Nat}
    (size : xs.length = 2 ^ (d + t)) (address : Addresses addr d) :
    let lane := walk addr (heap xs) k d - 2 ^ d
    lane * 2 ^ t ≤ hits xs k - 1 ∧ hits xs k - 1 < (lane + 1) * 2 ^ t := by
  induction d generalizing t with
  | zero =>
    have bound : hits xs k ≤ xs.length := List.countP_le_length
    have := Nat.two_pow_pos t
    rw [Nat.zero_add] at size
    simp [walk]
    omega
  | succ d ih =>
    have len : xs.length = 2 ^ (d + t + 1) := by rw [size, show d + 1 + t = d + t + 1 by omega]
    have prior := ih (t := t + 1) (by rw [Nat.add_assoc] at len; exact len)
      (fun e i he => address e i (by omega))
    let i := walk addr (heap xs) k d
    let lane := i - 2 ^ d
    have range : 2 ^ d ≤ i ∧ i < 2 ^ (d + 1) := walk_level ..
    have select := address d i (Nat.lt_succ_self d) range.1 range.2
    have low : i = 2 ^ d + lane := by unfold lane; omega
    have hl : lane < 2 ^ d := by rw [Nat.pow_succ] at range; omega
    obtain ⟨_, inRange, pivot⟩ := heap_level len hl
    have test : read (heap xs) (addr d i) < k ↔ (2 * lane + 1) * 2 ^ t < hits xs k := by
      rw [select, low, pivot, hit_iff ordered k inRange]
    have child (b : Nat) : 2 * i + b - 2 ^ (d + 1) = 2 * lane + b := by
      rw [Nat.pow_succ]; omega
    rw [walk]
    dsimp only
    rw [child]
    change lane * 2 ^ (t + 1) ≤ hits xs k - 1 ∧ hits xs k - 1 < (lane + 1) * 2 ^ (t + 1) at prior
    have := Nat.two_pow_pos t
    simp only [Nat.pow_add_one', Nat.add_mul, Nat.one_mul, Nat.mul_left_comm lane 2] at prior
    unfold i at test
    simp only [test, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    split <;> simp only [Nat.one_mul, Nat.zero_mul] <;> omega

/-- The exit index is one past the table plus the last successful
subscript, saturating that subscript at zero. It is never read. -/
theorem exit_index {addr : Nat → Nat → Nat} {height : Nat} {xs : List Nat}
    (ordered : xs.Pairwise (· ≤ ·)) (k : Nat) (size : xs.length = 2 ^ height)
    (address : Addresses addr height) :
    walk addr (heap xs) k height = 2 ^ height + (hits xs k - 1) := by
  have last := walk_interval ordered k (t := 0) size address
  simp only [Nat.pow_zero, Nat.mul_one] at last
  have := walk_level addr (heap xs) k height
  omega

/-- Subtract the exit level's base, then add the result of the comparison
with the minimum. This disambiguates counts 0 and 1. -/
def rank (addr : Nat → Nat → Nat) (table : List Nat) (k height : Nat) : Nat :=
  walk addr table k height - 2 ^ height + if read table 0 < k then 1 else 0

/-- The caller may use any sort that gives a nondecreasing permutation.
For ordinary heap addressing use `addr := fun _ i => i`. -/
theorem rank_exact {addr : Nat → Nat → Nat} {height : Nat} {original sorted : List Nat}
    (perm : sorted.Perm original) (ordered : sorted.Pairwise (· ≤ ·)) (k : Nat)
    (size : original.length = 2 ^ height) (address : Addresses addr height) :
    rank addr (heap sorted) k height = hits original k := by
  have len := perm.length_eq.trans size
  have pos : 0 < sorted.length := by rw [len]; exact Nat.two_pow_pos _
  have same : hits sorted k = hits original k := perm.countP_eq _
  rw [rank, exit_index ordered k len address, heap_zero pos, ← same]
  have := hit_iff ordered k pos
  split <;> omega

/-- The first pivot is broadcast. Single-table lookups use the low four
bits. Two-table lookups use the low five. Level six blends the tables
starting at 64 and 96 according to the full index. -/
def register (d i : Nat) : Nat :=
  if d = 0 then 1
  else if d < 4 then i % 16
  else if d = 4 then 16 + i % 16
  else if d = 5 then 32 + i % 32
  else if 96 ≤ i then 96 + i % 32 else 64 + i % 32

theorem register_addresses : Addresses register 7 := by
  intro d i hd lo hi
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [register] at lo hi ⊢ <;> (try split) <;> omega

/-- All seven dynamic probes are in bounds. In particular the signed
comparison against 96 is on a nonnegative index less than 128. -/
theorem register_bounds (table : List Nat) (k d : Nat) (hd : d < 7) :
    let i := walk register table k d
    register d i = i ∧ 1 ≤ i ∧ i < 128 := by
  have range := walk_level register table k d
  have top : 2 ^ (d + 1) ≤ 128 := Nat.pow_le_pow_right Nat.zero_lt_two hd
  have := Nat.two_pow_pos d
  exact ⟨register_addresses d _ hd range.1 range.2, by omega, by omega⟩

/-- One lane of `asif_heap_lookup` on 128 cut keys. -/
theorem register_rank {original sorted : List Nat} (perm : sorted.Perm original)
    (ordered : sorted.Pairwise (· ≤ ·)) (k : Nat) (size : original.length = 128) :
    rank register (heap sorted) k 7 = hits original k :=
  rank_exact perm ordered k size register_addresses

/-- An executable instance on arbitrary unsorted input. -/
theorem mergeSort_rank (original : List Nat) (k : Nat) (size : original.length = 128) :
    rank register (heap (original.mergeSort fun a b => decide (a ≤ b))) k 7 = hits original k := by
  apply register_rank (List.mergeSort_perm _ _) _ k size
  have ord := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) original
  exact ord.imp fun h => of_decide_eq_true h

/-- The two blocks of 64 keys before sorting in `asif_directed_prepare`. -/
def pairKeys {α : Type} (cuts : α → Nat × Nat) (ys : List α) : List Nat :=
  ys.map (fun y => (cuts y).1) ++ ys.map (fun y => (cuts y).2)

/-- Transfer an independently established pair of strict comparisons
(e.g. `AsIf.ShiftedCuts.shifted`) to the sum for all 64 offsets. -/
theorem register_pair_counts {α : Type} {ys : List α} {sorted : List Nat}
    (size : ys.length = 64) (cuts : α → Nat × Nat) (tests : α → Bool × Bool) (k : Nat)
    (agree : ∀ y, tests y = (decide ((cuts y).1 < k), decide ((cuts y).2 < k)))
    (perm : sorted.Perm (pairKeys cuts ys)) (ordered : sorted.Pairwise (· ≤ ·)) :
    rank register (heap sorted) k 7 =
      ys.countP (fun y => (tests y).1) + ys.countP (fun y => (tests y).2) := by
  rw [register_rank perm ordered k (by simp [pairKeys, size])]
  simp [hits, pairKeys, Function.comp_def, agree]

end AsIf.ThresholdRanks
