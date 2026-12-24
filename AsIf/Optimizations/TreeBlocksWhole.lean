import AsIf.Optimizations.TreeBlocks

/-!
What `TreeBlocks.lean` leaves open about LightGBM's blocks of rows
(`benchmarks/lightgbm/blocks.patch`, `src/application/block_predictor.cpp`).

* `compact_eq_level`: the loop of `Descend` that writes the list of live rows in its own place
  gives the nodes and the list of `level`. `forward_order_matters` shows a wrong variant.
* `serial_ends`: children with larger numbers than their parent, as `Tree::Split` numbers them,
  end every walk in a leaf after as many steps as there are nodes.
* `block_from_root`, `predict_block`: from the first line of `GetLeaves` to the sum of `PredictBlock`,
  every row of a block has the sum that it gets alone, also with trees of a single leaf.
* `num_blocks_fits`, `num_blocks_lost`: `num_blocks` of `BlockPredictor::Predict` is computed in `int`.
  It is right up to 2^31 - m rows in a share of a thread, for blocks of m rows. Above that it is not
  positive, and the loop over the blocks does not run at all.

Not covered: the compiled code, floating-point numbers, nodes that call `Tree::Decision`, threads, and that a
compiler may do anything when an `int` overflows. `wrap32` is what x86-64 does.
-/

namespace AsIf.Optimizations.TreeBlocksWhole
open TreeBlocks

section Walk
variable {ρ ν : Type} (leaf : ν → Bool) (step : ρ → ν → ν)

/-- `m` entries of an array from the place `j` on. -/
def seg (a : Nat → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => a j :: seg a (j + 1) m

/-- The inner loop of `Descend` from `j` on, with `m` turns left:
`row = active[j]; nodes[row] = next; active[num_left] = row; num_left += next >= 0`. -/
def compact (rows : Nat → ρ) : Nat → Nat → (Nat → Nat) → (Nat → ν) → Nat → (Nat → Nat) × (Nat → ν) × Nat
  | 0, _, active, nodes, left => (active, nodes, left)
  | m + 1, j, active, nodes, left =>
    let row := active j
    let next := step (rows row) (nodes row)
    compact rows m (j + 1) (write active left row) (write nodes row next) (if leaf next then left else left + 1)

theorem seg_write (a : Nat → Nat) (at' v j m : Nat) (h : at' < j ∨ j + m ≤ at') : seg (write a at' v) j m = seg a j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have e : j ≠ at' := by omega
    simp only [seg, write, ite_eq_right e]
    exact congrArg _ (ih (j + 1) (by omega))

theorem seg_snoc (a : Nat → Nat) (j m : Nat) : seg a j (m + 1) = seg a j m ++ [a (j + m)] := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have e : j + 1 + m = j + (m + 1) := by omega
    rw [seg, ih (j + 1), e]; rfl

/-- Writing the list in its own place loses nothing: the write never gets ahead of the read. -/
theorem compact_eq_level (rows : Nat → ρ) (m j left : Nat) (active : Nat → Nat) (nodes : Nat → ν) (h : left ≤ j) :
    (compact leaf step rows m j active nodes left).2.1 = (level leaf step rows (seg active j m) nodes).1 ∧
    seg (compact leaf step rows m j active nodes left).1 0 (compact leaf step rows m j active nodes left).2.2 =
      seg active 0 left ++ (level leaf step rows (seg active j m) nodes).2 := by
  induction m generalizing j left active nodes with
  | zero => simp [compact, seg, level]
  | succ m ih =>
    have after : seg (write active left (active j)) (j + 1) m = seg active (j + 1) m := seg_write _ _ _ _ _ (by omega)
    have before : seg (write active left (active j)) 0 left = seg active 0 left := seg_write _ _ _ _ _ (by omega)
    simp only [compact, seg, level]
    cases l : leaf (step (rows (active j)) (nodes (active j))) with
    | true =>
      have := ih (j + 1) left (write active left (active j)) (write nodes (active j) (step (rows (active j)) (nodes (active j)))) (by omega)
      rw [after, before] at this
      simpa [l] using this
    | false =>
      have := ih (j + 1) (left + 1) (write active left (active j)) (write nodes (active j) (step (rows (active j)) (nodes (active j)))) (by omega)
      rw [after, seg_snoc, before] at this
      simpa [l, write] using this

/-- If each step makes a number smaller, a walk with that many steps ends in a leaf. -/
theorem serial_ends (rank : ν → Nat) (down : ∀ x n, leaf n = false → rank (step x n) < rank n) (x : ρ) (k : Nat) (n : ν)
    (h : rank n ≤ k) : leaf (serial leaf step x k n) = true := by
  induction k generalizing n with
  | zero =>
    cases l : leaf n with
    | true => exact l
    | false => have := down x n l; omega
  | succ k ih =>
    cases l : leaf n with
    | true => simp [serial, l]
    | false => simp only [serial, l]; exact ih _ (by have := down x n l; omega)

/-- All `n` rows start at the root. Entries outside the block do not exist in C++. Here they hold some leaf. -/
def start (n : Nat) (root out : ν) : Nat → ν := fun i => if i < n then root else out

theorem block_from_root (rows : Nat → ρ) (n k : Nat) (root out : ν) (hr : leaf root = false) (ho : leaf out = true)
    (i : Nat) (hi : i < n) :
    block leaf step rows k (List.range n) (start n root out) i = serial leaf step (rows i) k root := by
  rw [block_eq_serial leaf step rows k _ _ List.nodup_range]
  · simp [start, hi]
  · intro j; by_cases c : j < n <;> simp [start, c, hr, ho]
end Walk

/-- A tree of a model: its nodes are numbers, and those below zero are leaves. -/
structure Tree (ρ α : Type) where
  numNodes : Nat
  child : ρ → Int → Int
  value : Int → α
  /-- `Tree::Split` gives a new node a larger number than its parent has. -/
  larger : ∀ (x : ρ) (n : Int), 0 ≤ n → n < numNodes → n < child x n ∨ child x n < 0
  inside : ∀ (x : ρ) (n : Int), 0 ≤ n → n < numNodes → child x n < numNodes

variable {ρ α : Type}
def isLeaf (n : Int) : Bool := decide (n < 0)
/-- Nodes without a number of the tree do not exist. The model sends them to a leaf. -/
def Tree.step (t : Tree ρ α) (x : ρ) (n : Int) : Int := if n < t.numNodes then t.child x n else -1

/-- `Tree::Predict`: a tree without nodes has the value of its only leaf. -/
def Tree.alone (t : Tree ρ α) (x : ρ) : α := if t.numNodes = 0 then t.value (-1) else t.value (serial isLeaf t.step x t.numNodes 0)

/-- `GetLeaves` and `LeafOutput` for row `i` of a block of `n`. -/
def Tree.together (t : Tree ρ α) (rows : Nat → ρ) (n i : Nat) : α :=
  if t.numNodes = 0 then t.value (-1) else t.value (block isLeaf t.step rows t.numNodes (List.range n) (start n 0 (-1)) i)

/-- The walk of `Tree.alone` has ended: `numNodes` steps are enough for any row. -/
theorem Tree.ends (t : Tree ρ α) (x : ρ) (h : t.numNodes ≠ 0) : isLeaf (serial isLeaf t.step x t.numNodes 0) = true := by
  apply serial_ends isLeaf t.step fun n => if n < 0 then 0 else if n < t.numNodes then (t.numNodes - n).toNat else 1
  · intro x n l
    have l : 0 ≤ n := by simpa [isLeaf] using l
    unfold Tree.step
    by_cases c : n < t.numNodes
    · have a := t.larger x n l c
      have b := t.inside x n l c
      simp only [ite_eq_left c]
      generalize t.child x n = d at a b
      have n0 : ¬n < 0 := by omega
      simp only [ite_eq_right n0]
      by_cases d0 : d < 0
      · simp only [ite_eq_left d0]; omega
      · simp only [ite_eq_right d0, ite_eq_left b]; omega
    · have n0 : ¬n < 0 := by omega
      simp [c, n0]
  · simp; split <;> omega

/-- `PredictBlock`: every row of a block has the sum that `GBDT::PredictRaw` gives it alone, for any addition. -/
theorem predict_block (add : α → α → α) (zero : α) (trees : List (Tree ρ α)) (rows : Nat → ρ) (n i : Nat) (hi : i < n) :
    (trees.foldl (fun o t => fun j => add (o j) (t.together rows n j)) fun _ => zero) i =
      trees.foldl (fun s t => add s (t.alone (rows i))) zero := by
  rw [sums_in_order add (fun t j => t.together rows n j) trees (fun _ => zero) i]
  have e : ∀ t : Tree ρ α, t.together rows n i = t.alone (rows i) := by
    intro t; unfold Tree.together Tree.alone
    rw [block_from_root isLeaf t.step rows n t.numNodes 0 (-1) rfl rfl i hi]
  simp only [e]

/-- A value of `int` after an operation, as x86-64 leaves it. -/
def wrap32 (z : Int) : Int := (z + 2147483648) % 4294967296 - 2147483648

/-- `const int num_blocks = (end - begin + max_rows_ - 1) / max_rows_;` -/
def numBlocks (share m : Int) : Int := (wrap32 (wrap32 (share + m) - 1)).tdiv m

/-- Up to `2^31 - m` rows for a thread the count is the one of `no_small_block`. -/
theorem num_blocks_fits (share m : Int) (h : 0 ≤ share) (hm : 0 < m) (fits : share + m ≤ 2147483648) :
    numBlocks share m = (share + m - 1) / m := by
  have e : wrap32 (wrap32 (share + m) - 1) = share + m - 1 := by unfold wrap32; omega
  rw [numBlocks, e, Int.tdiv_eq_ediv_of_nonneg (by omega)]

/-- With this count the hypothesis of `cut_size` holds: no block has more rows than the buffer. -/
theorem enough_blocks (n m : Nat) (hm : 0 < m) : n ≤ m * ((n + m - 1) / m) := by
  have a := Nat.div_add_mod (n + m - 1) m
  have b := Nat.mod_lt (n + m - 1) hm
  omega

theorem block_fits (n m b : Nat) (hn : 0 < n) (hm : 0 < m) :
    cut n ((n + m - 1) / m) (b + 1) ≤ cut n ((n + m - 1) / m) b + m :=
  cut_size n _ b m (Nat.div_pos (by omega) hm) (enough_blocks n m hm)

/-- With more rows the count is not positive: `for (int block = 0; block < num_blocks; ++block)` does nothing. -/
theorem num_blocks_lost (share m : Int) (hm : 0 < m) (int : share ≤ 2147483647) (small : m ≤ 1024) (more : 2147483648 < share + m) :
    numBlocks share m ≤ 0 := by
  have e : wrap32 (wrap32 (share + m) - 1) = share + m - 1 - 4294967296 := by unfold wrap32; omega
  rw [numBlocks, e]
  have q : share + m - 1 - 4294967296 = -(4294967296 - (share + m - 1)) := by omega
  rw [q, Int.neg_tdiv]
  have := Int.tdiv_nonneg (a := 4294967296 - (share + m - 1)) (b := m) (by omega) (by omega)
  omega

/-- 2^31 - 1 rows with one thread, the size of the pieces that `Booster.predict` makes of a longer table. -/
example : numBlocks 2147483647 128 = -16777215 := by decide
example : numBlocks 2147483520 128 = 16777215 := by decide

/-- A list that is written from its end overwrites rows that it has not read, so the order of `compact` counts. -/
theorem forward_order_matters : ∃ active : Nat → Nat, seg (write active 1 (active 0)) 1 1 ≠ seg active 1 1 :=
  ⟨id, by decide⟩

end AsIf.Optimizations.TreeBlocksWhole
