import AsIf.Float.IEEE754
import AsIf.Optimizations.RowTile

/-!
One order of additions for every batch size, as in `benchmarks/llama_batch/attention.h`.

A kernel is modelled as the list of its updates. Each names one accumulator and the
operand that this accumulator takes. A step is any function of a state and an operand,
so the results hold for fused sums in every rounding mode. An accumulator ends with the
fold over its own operands in program order (`run_eq`). So two kernels agree if they hand
the operands to each accumulator in the same order, whatever they do in between: other
queries, other cells, other lanes, tiles or threads.

A `Plan` is a way to compute a batch: two choices of kernels, and splits of the rows, cells
and elements. Every plan gives an element the value of `Ops.row`, a formula without the other
rows and without the plan (`plan_eq`). This formula ignores cells that the row may not see
(`visible_only`). Together: `one_order`.

The model covers the loop nests, the shuffles, the lane sums, the maximum and the integer
sum as they are written. It does not cover the C++ around them: loads, pointers, masks,
conversions, the choice of a plan, and that each accumulator has one thread. The exponential
is any function that gives a hidden cell the weight zero.
-/

namespace AsIf.Optimizations.BatchOrder
open RowTile (shuffle IsTranspose)
open Format

variable {ι κ α β σ : Type}

/-! ### Updates and the order that one accumulator sees -/

def update [DecidableEq ι] (step : σ → α → σ) (s : ι → σ) (u : ι × α) (i : ι) : σ :=
  if i = u.1 then step (s i) u.2 else s i

def run [DecidableEq ι] (step : σ → α → σ) (s : ι → σ) (p : List (ι × α)) : ι → σ :=
  p.foldl (update step) s

/-- The operands of accumulator `i`, in program order -/
def trace [DecidableEq ι] (i : ι) (p : List (ι × α)) : List α :=
  p.flatMap fun u => if i = u.1 then [u.2] else []

theorem run_eq [DecidableEq ι] (step : σ → α → σ) (s : ι → σ) (p : List (ι × α)) (i : ι) :
    run step s p i = (trace i p).foldl step (s i) := by
  induction p generalizing s with
  | nil => rfl
  | cons u p ih =>
    rw [run, List.foldl_cons, ← run, ih]
    by_cases h : i = u.1 <;> simp [update, trace, h]

theorem trace_flatMap [DecidableEq ι] (i : ι) (l : List κ) (g : κ → List (ι × α)) :
    trace i (l.flatMap g) = l.flatMap fun x => trace i (g x) := by
  rw [trace, List.flatMap_assoc]; rfl

/-- A loop that reaches what it looks for exactly once contributes that one pass. -/
theorem once {l : List κ} {p : κ → Bool} {g : κ → List α} {v : List α} (h : l.countP p = 1)
    (hit : ∀ x ∈ l, p x = true → g x = v) (miss : ∀ x ∈ l, p x = false → g x = []) :
    l.flatMap g = v := by
  have none : ∀ l : List κ, l.countP p = 0 → (∀ x ∈ l, p x = false → g x = []) → l.flatMap g = [] := by
    intro l h miss
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    exact miss x hx (by simpa using (List.countP_eq_zero.mp h) x hx)
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases hx : p x with
    | true =>
      rw [List.countP_cons_of_pos hx] at h
      rw [hit x (List.mem_cons_self ..) hx,
        none l (by omega) fun y hy => miss y (List.mem_cons_of_mem _ hy), List.append_nil]
    | false =>
      rw [List.countP_cons_of_neg (by simp [hx])] at h
      rw [miss x (List.mem_cons_self ..) hx, List.nil_append]
      exact ih h (fun y hy => hit y (List.mem_cons_of_mem _ hy))
        (fun y hy => miss y (List.mem_cons_of_mem _ hy))

/-- `blocks` splits a range of indices. `i` lies in one block, once. -/
def Splits (blocks : List (List Nat)) (i : Nat) : Prop :=
  blocks.countP (·.contains i) = 1 ∧ ∀ b ∈ blocks, i ∈ b → b.countP (· == i) = 1

/-- The loops over blocks and over the members of a block, for one index -/
theorem blocks_once {blocks : List (List Nat)} {i : Nat} (h : Splits blocks i)
    {g : List Nat → List α} {v : List α} (hit : ∀ b ∈ blocks, i ∈ b → g b = v)
    (miss : ∀ b ∈ blocks, i ∉ b → g b = []) : blocks.flatMap g = v :=
  once h.1 (fun b hb hi => hit b hb (by simpa using hi)) fun b hb hi => miss b hb (by simpa using hi)

theorem member_once {b : List Nat} {i : Nat} (h : b.countP (· == i) = 1) {g : Nat → List α}
    {v : List α} (hit : g i = v) (miss : ∀ x, x ≠ i → g x = []) : b.flatMap g = v :=
  once h (fun x _ hx => by simp at hx; rw [hx, hit]) fun x _ hx => miss x (by simpa using hx)

theorem member_none {b : List Nat} {i : Nat} (h : i ∉ b) {g : Nat → List α}
    (miss : ∀ x, x ≠ i → g x = []) : b.flatMap g = [] := by
  rw [List.flatMap_eq_nil_iff]
  exact fun x hx => miss x fun e => h (e ▸ hx)

/-! ### Scores: the dot-product kernel and the outer-product kernel

Accumulator `(r, c, j)` is lane `j` of the score of query `r` and cell `c`. Its operand
number `b` is the pair of elements `16 b + j`. `f r c j b` stands for that pair. -/

/-- `score_dot`: blocks of queries, blocks of cells, then the elements. One vector holds the lanes. -/
def dotLoop (rows cells : List (List Nat)) (n : Nat) (f : Nat → Nat → Nat → Nat → α) :
    List ((Nat × Nat × Nat) × α) :=
  rows.flatMap fun R => cells.flatMap fun C => (List.range n).flatMap fun b =>
    C.flatMap fun c => R.flatMap fun r => (List.range 16).flatMap fun j => [((r, c, j), f r c j b)]

/-- The pairs of lanes that `score_outer` treats together -/
def pairs : List (List Nat) := [[0, 2], [1, 3], [4, 6], [5, 7], [8, 10], [9, 11], [12, 14], [13, 15]]

/-- `score_outer`: blocks of queries, pairs of lanes, then the elements. One vector holds the cells. -/
def outerLoop (rows : List (List Nat)) (cells : List Nat) (n : Nat) (f : Nat → Nat → Nat → Nat → α) :
    List ((Nat × Nat × Nat) × α) :=
  rows.flatMap fun R => pairs.flatMap fun P => (List.range n).flatMap fun b =>
    P.flatMap fun j => R.flatMap fun r => cells.flatMap fun c => [((r, c, j), f r c j b)]

theorem trace_one [DecidableEq ι] (i k : ι) (x : α) : trace i [(k, x)] = if i = k then [x] else [] := by
  simp [trace]

theorem dot_trace {rows cells : List (List Nat)} (n : Nat) (f : Nat → Nat → Nat → Nat → α)
    {r c j : Nat} (hr : Splits rows r) (hc : Splits cells c) (hj : j < 16) :
    trace (r, c, j) (dotLoop rows cells n f) = (List.range n).flatMap fun b => [f r c j b] := by
  have lane : (List.range 16).countP (· == j) = 1 := by
    have : ∀ j < 16, (List.range 16).countP (· == j) = 1 := by decide
    exact this j hj
  simp only [dotLoop, trace_flatMap, trace_one, Prod.mk.injEq]
  refine blocks_once hr (fun R hR hin => blocks_once hc (fun C hC hin' => ?_) fun C _ hout => ?_)
    fun R _ hout => ?_
  · congr 1; funext b
    refine member_once (hc.2 C hC hin') (member_once (hr.2 R hR hin) (member_once lane (by simp) ?_) ?_) ?_
    all_goals intro x hx; simp [Ne.symm hx]
  · rw [List.flatMap_eq_nil_iff]
    exact fun b _ => member_none hout fun x hx => by simp [Ne.symm hx]
  · simp only [List.flatMap_eq_nil_iff]
    intro C _ b _ c' _ r' hr' j' _
    have : r ≠ r' := fun e => hout (e ▸ hr')
    simp [this]

theorem outer_trace {rows : List (List Nat)} {cells : List Nat} (n : Nat)
    (f : Nat → Nat → Nat → Nat → α) {r c j : Nat} (hr : Splits rows r)
    (hc : cells.countP (· == c) = 1) (hj : j < 16) :
    trace (r, c, j) (outerLoop rows cells n f) = (List.range n).flatMap fun b => [f r c j b] := by
  have lane : Splits pairs j := by
    have : ∀ j < 16, pairs.countP (·.contains j) = 1 ∧ ∀ b ∈ pairs, j ∈ b → b.countP (· == j) = 1 := by
      decide
    exact this j hj
  simp only [outerLoop, trace_flatMap, trace_one, Prod.mk.injEq]
  refine blocks_once hr (fun R hR hin => blocks_once lane (fun P hP hin' => ?_) fun P _ hout => ?_)
    fun R _ hout => ?_
  · congr 1; funext b
    refine member_once (lane.2 P hP hin') (member_once (hr.2 R hR hin) (member_once hc (by simp) ?_) ?_) ?_
    all_goals intro x hx; simp [Ne.symm hx]
  · rw [List.flatMap_eq_nil_iff]
    exact fun b _ => member_none hout fun x hx => by simp [Ne.symm hx]
  · simp only [List.flatMap_eq_nil_iff]
    intro P _ b _ j' _ r' hr' c' _
    have : r ≠ r' := fun e => hout (e ▸ hr')
    simp [this]

/-- **Both kernels give every lane of every score the same fold**, for any split of the
queries and cells into blocks and any step. -/
theorem lanes_eq (step : σ → α → σ) (s : Nat × Nat × Nat → σ) (n : Nat)
    (f : Nat → Nat → Nat → Nat → α) {rows rows' cells : List (List Nat)} {cells' : List Nat}
    {r c j : Nat} (hr : Splits rows r) (hr' : Splits rows' r) (hc : Splits cells c)
    (hc' : cells'.countP (· == c) = 1) (hj : j < 16) :
    run step s (dotLoop rows cells n f) (r, c, j) = run step s (outerLoop rows' cells' n f) (r, c, j) := by
  rw [run_eq, run_eq, dot_trace n f hr hc hj, outer_trace n f hr' hc' hj]

/-! ### The sum of the 16 lanes -/

/-- `(l0 + l2) + (l1 + l3)` within each four lanes, then `(P0 + P1) + (P2 + P3)` -/
def tree (add : β → β → β) (l : Nat → β) : β :=
  let part := fun j => add (add (l (4 * j)) (l (4 * j + 2))) (add (l (4 * j + 1)) (l (4 * j + 3)))
  add (add (part 0) (part 1)) (add (part 2) (part 3))

-- `_mm512_unpacklo_ps`, `_mm512_unpackhi_ps`, the same for `pd`, `_mm512_shuffle_f32x4` with 0x88 and 0xdd
def lo32 (a b : Nat → α) := shuffle 16 a b [0, 16, 1, 17, 4, 20, 5, 21, 8, 24, 9, 25, 12, 28, 13, 29]
def hi32 (a b : Nat → α) := shuffle 16 a b [2, 18, 3, 19, 6, 22, 7, 23, 10, 26, 11, 27, 14, 30, 15, 31]
def lo64 (a b : Nat → α) := shuffle 16 a b [0, 1, 16, 17, 4, 5, 20, 21, 8, 9, 24, 25, 12, 13, 28, 29]
def hi64 (a b : Nat → α) := shuffle 16 a b [2, 3, 18, 19, 6, 7, 22, 23, 10, 11, 26, 27, 14, 15, 30, 31]
def even (a b : Nat → α) := shuffle 16 a b [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]
def odd (a b : Nat → α) := shuffle 16 a b [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]

/-- `sum_lanes`: the 16 lanes of 16 cells in vectors. Lane `c` of the result belongs to cell `c`. -/
def sumLanes (add : β → β → β) (a : Nat → Nat → β) : Nat → β :=
  let plus := fun (x y : Nat → β) i => add (x i) (y i)
  let t := fun i => plus (lo32 (a (2 * i)) (a (2 * i + 1))) (hi32 (a (2 * i)) (a (2 * i + 1)))
  let u := fun i => plus (lo64 (t (2 * i)) (t (2 * i + 1))) (hi64 (t (2 * i)) (t (2 * i + 1)))
  let v := fun i => plus (even (u (2 * i)) (u (2 * i + 1))) (odd (u (2 * i)) (u (2 * i + 1)))
  plus (even (v 0) (v 1)) (odd (v 0) (v 1))

/-- `score_outer` adds a finished subtree to the stored one of the same height, for as long
as the count is odd. -/
def carry (add : β → β → β) (st : Nat → β) : Nat → Nat → Nat → β → Nat × β
  | 0, _, h, x => (h, x)
  | fuel + 1, m, h, x => if m % 2 = 1 then carry add st fuel (m / 2) (h + 1) (add (st h) x) else (h, x)

def counter (add : β → β → β) (leaf : Nat → β) : Nat → (Nat → β) × β
  | 0 => (fun _ => leaf 0, leaf 0)
  | p + 1 =>
    let st := (counter add leaf p).1
    let (h, x) := carry add st 4 p 0 (leaf p)
    (fun i => if i = h then x else st i, x)

theorem cases16 {p : Nat → Prop} (h : ∀ i : Fin 16, p i) : ∀ c < 16, p c := fun c hc => h ⟨c, hc⟩

/-- **The final sum of the lanes is one function**, in the vector form for 16 cells and in the
form of the outer product, for any addition. -/
theorem sum_eq (add : β → β → β) :
    (∀ (a : Nat → Nat → β), ∀ c < 16, sumLanes add a c = tree add (a c)) ∧
    ∀ l : Nat → β, (counter add (fun p => add (l ((pairs.getD p []).getD 0 0))
      (l ((pairs.getD p []).getD 1 0))) 8).2 = tree add l := by
  refine ⟨fun a c hc => ?_, fun l => rfl⟩
  obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h : c = 0 ∨ c = 1 ∨ c = 2 ∨
    c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨
    c = 14 ∨ c = 15 := by omega
  all_goals subst h; rfl

/-- `transpose16`, which turns 16 keys into the columns that the outer product reads -/
def transpose (v : Nat → Nat → α) : Nat → Nat → α :=
  let t := fun i => if i % 2 = 0 then lo32 (v i) (v (i + 1)) else hi32 (v (i - 1)) (v i)
  let u := fun i =>
    let k := i / 4 * 4
    match i % 4 with
    | 0 => lo64 (t k) (t (k + 2))
    | 1 => hi64 (t k) (t (k + 2))
    | 2 => lo64 (t (k + 1)) (t (k + 3))
    | _ => hi64 (t (k + 1)) (t (k + 3))
  let w := fun i =>
    let k := i / 8 * 8 + i % 4
    if i % 8 < 4 then even (u k) (u (k + 4)) else odd (u k) (u (k + 4))
  fun i => if i < 8 then even (w i) (w (i + 8)) else odd (w (i - 8)) (w i)

theorem transpose_eq : IsTranspose (α := α) 16 transpose := by
  intro v c hc r hr
  obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h : c = 0 ∨ c = 1 ∨ c = 2 ∨
    c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨
    c = 14 ∨ c = 15 := by omega
  all_goals
    subst h
    obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h : r = 0 ∨ r = 1 ∨ r = 2 ∨
      r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨
      r = 14 ∨ r = 15 := by omega
  all_goals subst h; rfl

/-! ### Values: cells in tiles, rows and elements in blocks

Accumulator `(r, d)` is element `d` of row `r`. It takes the cells in list order. -/

/-- One call of `add_values`: the cells `T` for the rows `R` and the elements `D` -/
def valuesLoop (T R D : List Nat) (f : Nat → Nat → Nat → α) : List ((Nat × Nat) × α) :=
  T.flatMap fun c => D.flatMap fun d => R.flatMap fun r => [((r, d), f r d c)]

/-- Many queries: tiles outside -/
def tilesOut (tiles rows elements : List (List Nat)) (f : Nat → Nat → Nat → α) :=
  tiles.flatMap fun T => rows.flatMap fun R => elements.flatMap fun D => valuesLoop T R D f

/-- Few queries: tiles inside -/
def tilesIn (tiles rows elements : List (List Nat)) (f : Nat → Nat → Nat → α) :=
  rows.flatMap fun R => elements.flatMap fun D => tiles.flatMap fun T => valuesLoop T R D f

theorem values_hit {T R D : List Nat} {r d : Nat} (hr : R.countP (· == r) = 1)
    (hd : D.countP (· == d) = 1) (f : Nat → Nat → Nat → α) :
    trace (r, d) (valuesLoop T R D f) = T.flatMap fun c => [f r d c] := by
  simp only [valuesLoop, trace_flatMap, trace_one, Prod.mk.injEq]
  congr 1; funext c
  refine member_once hd (member_once hr (by simp) ?_) ?_
  all_goals intro x hx; simp [Ne.symm hx]

theorem values_miss {T R D : List Nat} {r d : Nat} (h : r ∉ R ∨ d ∉ D) (f : Nat → Nat → Nat → α) :
    trace (r, d) (valuesLoop T R D f) = [] := by
  simp only [valuesLoop, trace_flatMap, trace_one, Prod.mk.injEq, List.flatMap_eq_nil_iff]
  intro c _ d' hd' r' hr'
  rcases h with h | h
  · simp [show r ≠ r' from fun e => h (e ▸ hr')]
  · simp [show d ≠ d' from fun e => h (e ▸ hd')]

theorem flatten_flatMap (tiles : List (List Nat)) (g : Nat → List α) :
    (tiles.flatMap fun T => T.flatMap g) = tiles.flatten.flatMap g := by
  induction tiles with
  | nil => rfl
  | cons T l ih => rw [List.flatMap_cons, ih, List.flatten_cons, List.flatMap_append]

/-- **Every element is the fold over the cells in list order**, however rows, elements and
cells are split and whichever loop is outside. -/
theorem values_eq (step : σ → α → σ) (s : Nat × Nat → σ) (f : Nat → Nat → Nat → α)
    {tiles rows elements : List (List Nat)} {r d : Nat} (hr : Splits rows r) (hd : Splits elements d) :
    run step s (tilesOut tiles rows elements f) (r, d)
        = (tiles.flatten.map (f r d)).foldl step (s (r, d)) ∧
      run step s (tilesIn tiles rows elements f) (r, d)
        = (tiles.flatten.map (f r d)).foldl step (s (r, d)) := by
  have flat : ∀ l : List Nat, l.map (f r d) = l.flatMap fun c => [f r d c] := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, ih, List.flatMap_cons]; rfl
  rw [run_eq, run_eq, flat, ← flatten_flatMap]
  constructor <;> congr 1
  · simp only [tilesOut, trace_flatMap]
    congr 1; funext T
    refine blocks_once hr (fun R hR hin => blocks_once hd
      (fun D hD hin' => values_hit (hr.2 R hR hin) (hd.2 D hD hin') f)
      fun D _ hout => values_miss (.inr hout) f) fun R _ hout => ?_
    rw [List.flatMap_eq_nil_iff]
    exact fun D _ => values_miss (.inl hout) f
  · simp only [tilesIn, trace_flatMap]
    refine blocks_once hr (fun R hR hin => blocks_once hd (fun D hD hin' => ?_) fun D _ hout => ?_)
      fun R _ hout => ?_
    · congr 1; funext T
      exact values_hit (hr.2 R hR hin) (hd.2 D hD hin') f
    · rw [List.flatMap_eq_nil_iff]
      exact fun T _ => values_miss (.inr hout) f
    · simp only [List.flatMap_eq_nil_iff]
      exact fun D _ T _ => values_miss (.inl hout) f

/-! ### Threads -/

/-- `r` interleaves the programs `ps`, each in its own order. -/
inductive Merge : List (List α) → List α → Prop
  | nil {ps : List (List α)} : (∀ p ∈ ps, p = []) → Merge ps []
  | step {ps : List (List α)} {r : List α} (k : Nat) (x : α) (p : List α) :
      ps[k]? = some (x :: p) → Merge (ps.set k p) r → Merge ps (x :: r)

/-- An accumulator that only thread `k` touches ends as if this thread ran alone. -/
theorem threads [DecidableEq ι] (step : σ → α → σ) (s : ι → σ) {ps : List (List (ι × α))}
    {r p : List (ι × α)} (h : Merge ps r) (i : ι) {k : Nat} (own : ps[k]? = some p)
    (alone : ∀ j q, j ≠ k → ps[j]? = some q → trace i q = []) : run step s r i = run step s p i := by
  rw [run_eq, run_eq]
  congr 1
  induction h generalizing p with
  | nil none => rw [none p (List.mem_of_getElem? own)]
  | step k' x p' here _ ih =>
    have split : ∀ l : List (ι × α), trace i (x :: l) = trace i [x] ++ trace i l := by
      intro l; simp [trace]
    have len := (List.getElem?_eq_some_iff.mp here).1
    by_cases e : k' = k
    · subst e
      rw [here] at own
      cases own
      rw [split, split p', ih (p := p') (by simp [len]) fun j q hj hq =>
        alone j q hj (by rwa [List.getElem?_set_ne (Ne.symm hj)] at hq)]
    · have gone := alone k' _ e here
      rw [split, List.append_eq_nil_iff] at gone
      rw [split, gone.1, List.nil_append]
      refine ih (by rwa [List.getElem?_set_ne e]) fun j q hj hq => ?_
      by_cases e' : j = k'
      · subst e'
        simp [len] at hq
        rw [← hq]; exact gone.2
      · exact alone j q hj (by rwa [List.getElem?_set_ne (Ne.symm e')] at hq)

/-! ### The sum of the softmax in units of 2^-40 -/

/-- Partial sums over lanes, tiles or threads add up to the same integer in any order. -/
theorem units {parts : List (List Int)} {l : List Int} (h : parts.flatten.Perm l) :
    (parts.map List.sum).sum = l.sum := by
  have perm : ∀ {a b : List Int}, a.Perm b → a.sum = b.sum := by
    intro a b h
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp only [List.sum_cons]; omega
    | trans _ _ h h' => exact h.trans h'
  rw [← perm h]
  clear h
  induction parts with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Fewer than 2^23 cells, each weight at most one: the 64-bit sum does not wrap. -/
theorem units_bound {l : List Int} (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 2 ^ 40) (n : l.length < 2 ^ 23) :
    0 ≤ l.sum ∧ l.sum < 2 ^ 63 := by
  have : 0 ≤ l.sum ∧ l.sum ≤ l.length * 2 ^ 40 := by
    clear n
    induction l with
    | nil => simp
    | cons x l ih =>
      have := h x (List.mem_cons_self ..)
      have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.sum_cons, List.length_cons]
      omega
  omega

/-! ### The largest score -/

/-- The maximum over lanes and tiles in any order. `rank` orders the words and gives the two
zeros one rank, since the instruction may return either. -/
theorem top_order {rank : α → Nat} {max : α → α → α}
    (h : ∀ a b, rank (max a b) = Nat.max (rank a) (rank b)) {lanes : List (List α)} {l : List α}
    (perm : lanes.flatten.Perm l) (m : α) :
    rank ((lanes.map fun x => x.foldl max m).foldl max m) = rank (l.foldl max m) := by
  have bound : ∀ (l : List α) (m : α) (b : Nat),
      rank (l.foldl max m) ≤ b ↔ rank m ≤ b ∧ ∀ x ∈ l, rank x ≤ b := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro m b
      rw [List.foldl_cons, ih, h]
      simp only [List.mem_cons, forall_eq_or_imp]
      have : Nat.max (rank m) (rank x) ≤ b ↔ rank m ≤ b ∧ rank x ≤ b := Nat.max_le
      rw [this, and_assoc]
  have both : ∀ b,
      rank ((lanes.map fun x => x.foldl max m).foldl max m) ≤ b ↔ rank (l.foldl max m) ≤ b := by
    intro b
    rw [bound, bound]
    refine and_congr_right fun hm => ?_
    simp only [List.forall_mem_map, bound, hm, true_and]
    constructor
    · intro g x hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatten.mp (perm.mem_iff.mpr hx)
      exact g y hy x hxy
    · exact fun g y hy x hx => g x (perm.mem_iff.mp (List.mem_flatten.mpr ⟨y, hy, hx⟩))
  exact Nat.le_antisymm ((both _).mpr (Nat.le_refl _)) ((both _).mp (Nat.le_refl _))

/-! ### One row

`γ` holds the words and `μ` the entries of the mask. -/

/-- What one row sees of one cell -/
structure Cell (γ μ : Type) where
  key : Nat → γ
  value : Nat → γ
  mask : μ

/-- `mask` scales a score and adds its mask, or hides the cell. `weight s m` is `exp (s - m)`.
`finish` adds zero and divides by the sum of the units. -/
structure Ops (γ μ : Type) where
  fma : γ → γ → γ → γ
  add : γ → γ → γ
  zero : γ
  mask : γ → μ → γ
  max : γ → γ → γ
  bottom : γ
  weight : γ → γ → γ
  unit : γ → Int
  finish : γ → Int → γ

variable {γ μ : Type}

def Ops.step (o : Ops γ μ) (s : γ) (x : γ × γ) : γ := o.fma x.1 x.2 s

/-- The score of the query `q` for one cell, over `16 n` elements -/
def Ops.score (o : Ops γ μ) (n : Nat) (q : Nat → γ) (c : Cell γ μ) : γ :=
  o.mask (tree o.add fun j => (List.range n).foldl
    (fun s b => o.fma (q (16 * b + j)) (c.key (16 * b + j)) s) o.zero) c.mask

def Ops.top (o : Ops γ μ) (n : Nat) (q : Nat → γ) (cells : List (Cell γ μ)) : γ :=
  (cells.map (o.score n q)).foldl o.max o.bottom

/-- Element `d` of the row with the query `q`. It reads no other row, and no plan. -/
def Ops.row (o : Ops γ μ) (n : Nat) (q : Nat → γ) (cells : List (Cell γ μ)) (d : Nat) : γ :=
  let w := fun c => o.weight (o.score n q c) (o.top n q cells)
  o.finish (cells.foldl (fun s c => o.fma (w c) (c.value d) s) o.zero)
    (cells.map fun c => o.unit (w c)).sum

/-! ### A batch -/

/-- How an implementation computes a batch: which kernels, and how it splits the rows, cells
and elements. A list of cells holds positions. -/
structure Plan where
  outer : Bool               -- `score_outer`, or else `score_dot`
  inside : Bool              -- the loop over tiles is the inner one
  scoreRows : List (List Nat)
  valueRows : List (List Nat)
  blocks : List (List Nat)   -- cells of the scores
  tiles : List (List Nat)    -- cells of the values
  elements : List (List Nat)
  lanes : List (List Nat)    -- cells of the maximum
  parts : List (List Nat)    -- cells of the integer sum

section
variable (p : Plan) (o : Ops γ μ) (n : Nat) (q : Nat → Nat → γ) (cell : Nat → Nat → Cell γ μ)

/-- The batch has the queries `q r`, and row `r` sees the cells `cell r c`. -/
def Plan.score (r c : Nat) : γ :=
  let f := fun r c j b => (q r (16 * b + j), (cell r c).key (16 * b + j))
  o.mask (tree o.add fun j => run o.step (fun _ => o.zero)
    (cond p.outer (outerLoop p.scoreRows p.blocks.flatten n f) (dotLoop p.scoreRows p.blocks n f))
    (r, c, j)) (cell r c).mask

def Plan.weight (r c : Nat) : γ :=
  o.weight (p.score o n q cell r c) ((p.lanes.map fun l =>
    (l.map (p.score o n q cell r)).foldl o.max o.bottom).foldl o.max o.bottom)

/-- Element `d` of row `r` -/
def Plan.out (r d : Nat) : γ :=
  let g := fun r d c => (p.weight o n q cell r c, (cell r c).value d)
  o.finish (run o.step (fun _ => o.zero) (cond p.inside (tilesIn p.tiles p.valueRows p.elements g)
      (tilesOut p.tiles p.valueRows p.elements g)) (r, d))
    (p.parts.map fun l => (l.map fun c => o.unit (p.weight o n q cell r c)).sum).sum
end

/-- The plan has the row `r` and the element `d` once, among any others. It takes the cells at
the positions `L`, the values in this order and the rest in any order. -/
structure Plan.Covers (p : Plan) (L : List Nat) (r d : Nat) : Prop where
  scoreRows : Splits p.scoreRows r
  valueRows : Splits p.valueRows r
  elements : Splits p.elements d
  blocks : ∀ c ∈ L, Splits p.blocks c
  tiles : p.tiles.flatten = L
  lanes : p.lanes.flatten.Perm L
  parts : p.parts.flatten.Perm L

theorem splits_flatten {blocks : List (List Nat)} {c : Nat} (h : Splits blocks c) :
    blocks.flatten.countP (· == c) = 1 := by
  obtain ⟨one, each⟩ := h
  have none : ∀ l : List (List Nat), l.countP (·.contains c) = 0 → l.flatten.countP (· == c) = 0 := by
    intro l h
    rw [List.countP_eq_zero] at h ⊢
    intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
    have := h b hb
    simp only [List.contains_iff_mem] at this
    simp only [beq_iff_eq]
    exact fun e => this (e ▸ hxb)
  induction blocks with
  | nil => simp at one
  | cons b l ih =>
    rw [List.flatten_cons, List.countP_append]
    by_cases hb : c ∈ b
    · rw [List.countP_cons_of_pos (by simpa using hb)] at one
      rw [each b (List.mem_cons_self ..) hb, none l (by omega)]
    · rw [List.countP_cons_of_neg (by simpa using hb)] at one
      rw [ih one fun b' h' => each b' (List.mem_cons_of_mem _ h')]
      have : b.countP (· == c) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [beq_iff_eq]
        exact fun e => hb (e ▸ hx)
      omega

theorem tree_congr (add : β → β → β) {l l' : Nat → β} (h : ∀ j < 16, l j = l' j) :
    tree add l = tree add l' := by
  simp [tree, h]

/-- **Every plan gives each element the value of `Ops.row`**: a function of its own query and of
the cells in list order. The other rows of the batch, the kernels, tiles, slices and chunks do not
occur in it. `rank` is the order of the maximum, see `top_order`. -/
theorem plan_eq (o : Ops γ μ) (rank : γ → Nat)
    (max : ∀ a b, rank (o.max a b) = Nat.max (rank a) (rank b))
    (sees : ∀ s m m', rank m = rank m' → o.weight s m = o.weight s m') (p : Plan) (n : Nat)
    (q : Nat → Nat → γ) (cell : Nat → Nat → Cell γ μ) {L : List Nat} {r d : Nat} (h : p.Covers L r d) :
    p.out o n q cell r d = o.row n (q r) (L.map (cell r)) d := by
  have single : ∀ {κ : Type} (l : List κ) (g : κ → γ × γ) (s : γ),
      (l.flatMap fun b => [g b]).foldl o.step s = l.foldl (fun s b => o.step s (g b)) s := by
    intro κ l g
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih => exact fun s => ih _
  let f := fun r c j b => (q r (16 * b + j), (cell r c).key (16 * b + j))
  have lane : ∀ c ∈ L, ∀ j < 16, run o.step (fun _ => o.zero)
        (cond p.outer (outerLoop p.scoreRows p.blocks.flatten n f) (dotLoop p.scoreRows p.blocks n f))
        (r, c, j)
      = (List.range n).foldl (fun s b => o.fma (q r (16 * b + j)) ((cell r c).key (16 * b + j)) s)
        o.zero := by
    intro c hc j hj
    have hb := h.blocks c hc
    cases p.outer
    · rw [Bool.cond_false, run_eq, dot_trace n f h.scoreRows hb hj, single]; rfl
    · rw [Bool.cond_true, run_eq, outer_trace n f h.scoreRows (splits_flatten hb) hj, single]; rfl
  have score : ∀ c ∈ L, p.score o n q cell r c = o.score n (q r) (cell r c) := by
    intro c hc
    simp only [Plan.score, Ops.score]
    rw [tree_congr o.add (lane c hc)]
  have weight : ∀ c ∈ L, p.weight o n q cell r c
      = o.weight (o.score n (q r) (cell r c)) (o.top n (q r) (L.map (cell r))) := by
    intro c hc
    rw [Plan.weight, score c hc]
    refine sees _ _ _ ?_
    have e : L.map (p.score o n q cell r) = (L.map (cell r)).map (o.score n (q r)) := by
      rw [List.map_map]; exact List.map_congr_left score
    have := top_order max (lanes := p.lanes.map (List.map (p.score o n q cell r)))
      (l := L.map (p.score o n q cell r)) (by rw [← List.map_flatten]; exact h.lanes.map _) o.bottom
    rw [List.map_map] at this
    rw [Ops.top, ← e, ← this]; rfl
  have v := values_eq o.step (fun _ => o.zero)
    (fun r d c => (p.weight o n q cell r c, (cell r c).value d))
    (tiles := p.tiles) h.valueRows h.elements
  rw [h.tiles, List.map_congr_left (g := fun c => (o.weight (o.score n (q r) (cell r c))
    (o.top n (q r) (L.map (cell r))), (cell r c).value d)) fun c hc => by rw [weight c hc]] at v
  have u := units (parts := p.parts.map (List.map fun c => o.unit (p.weight o n q cell r c)))
    (l := L.map fun c => o.unit (p.weight o n q cell r c))
    (by rw [← List.map_flatten]; exact h.parts.map _)
  rw [List.map_map, List.map_congr_left (l := L) fun c hc => by rw [weight c hc]] at u
  simp only [Plan.out, Ops.row]
  congr 1
  · cases p.inside
    · rw [Bool.cond_false, v.1, List.foldl_map, List.foldl_map]; rfl
    · rw [Bool.cond_true, v.2, List.foldl_map, List.foldl_map]; rfl
  · rw [List.map_map]; exact u

/-! ### Hidden cells -/

/-- Leaving out operands that change a state only up to `same` changes a fold only up to `same`.
Every state after the start is `good`. -/
theorem skip {step : σ → α → σ} {same : σ → σ → Prop} {good : σ → Prop} (refl : ∀ s, same s s)
    (trans : ∀ {a b c}, same a b → same b c → same a c)
    (congr : ∀ {a b} x, same a b → same (step a x) (step b x)) (stays : ∀ s x, good (step s x))
    (keep : α → Bool) (neutral : ∀ s x, good s → keep x = false → same (step s x) s) (l : List α)
    (s : σ) (start : good s) : same (l.foldl step s) ((l.filter keep).foldl step s) := by
  have two : ∀ (l : List α) {a b}, same a b → same (l.foldl step a) (l.foldl step b) := by
    intro l
    induction l with
    | nil => exact fun h => h
    | cons x l ih => exact fun h => ih (congr x h)
  induction l generalizing s with
  | nil => exact refl s
  | cons x l ih =>
    cases h : keep x with
    | true => rw [List.filter_cons_of_pos h]; exact ih _ (stays s x)
    | false =>
      rw [List.filter_cons_of_neg (by simp [h])]
      exact trans (two l (neutral s x start h)) (ih s start)

/-- What the arithmetic has to satisfy. `binary` shows the part about sums for IEEE formats. -/
structure Lawful (o : Ops γ μ) (visible : Cell γ μ → Bool) where
  same : γ → γ → Prop
  good : γ → Prop
  refl : ∀ s, same s s
  trans : ∀ {a b c}, same a b → same b c → same a c
  congr : ∀ {a b} w v, same a b → same (o.fma w v a) (o.fma w v b)
  stays : ∀ w v s, good (o.fma w v s)
  start : good o.zero
  last : ∀ {a b} n, same a b → o.finish a n = o.finish b n
  neutral : ∀ c d s, visible c = false → good s → same (o.fma o.zero (c.value d) s) s
  hidden : ∀ c s, visible c = false → o.mask s c.mask = o.bottom
  ignores : ∀ m, o.max m o.bottom = m
  gone : ∀ m, o.weight o.bottom m = o.zero
  none : o.unit o.zero = 0

/-- **The result depends only on the visible cells in list order.** A hidden cell has the
score `bottom` (minus infinity), which the maximum ignores. Its weight is zero, with zero
units. A product with this weight changes a sum at most by `same`: the sign of a zero. The
last step does not see it. -/
theorem visible_only {o : Ops γ μ} {visible : Cell γ μ → Bool} (law : Lawful o visible) (n : Nat)
    (q : Nat → γ) (cells : List (Cell γ μ)) (d : Nat) :
    o.row n q cells d = o.row n q (cells.filter visible) d := by
  have score : ∀ c, visible c = false → o.score n q c = o.bottom := fun c h => law.hidden c _ h
  have top : o.top n q cells = o.top n q (cells.filter visible) := by
    simp only [Ops.top, List.foldl_map]
    exact skip (same := (· = ·)) (good := fun _ => True) (fun _ => rfl) Eq.trans
      (fun x h => by rw [h]) (fun _ _ => trivial) visible
      (fun s x _ h => by rw [score x h, law.ignores]) cells o.bottom trivial
  have zero : ∀ c m, visible c = false → o.weight (o.score n q c) m = o.zero := fun c m h => by
    rw [score c h, law.gone]
  have sum : ∀ (m : γ) (l : List (Cell γ μ)), (l.map fun c => o.unit (o.weight (o.score n q c) m)).sum
      = ((l.filter visible).map fun c => o.unit (o.weight (o.score n q c) m)).sum := by
    intro m l
    induction l with
    | nil => rfl
    | cons c l ih =>
      cases h : visible c with
      | true =>
        rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      | false =>
        rw [List.filter_cons_of_neg (by simp [h]), List.map_cons, List.sum_cons, ih, zero c m h,
          law.none, Int.zero_add]
  simp only [Ops.row, top, sum _ cells]
  exact law.last _ (skip (step := fun s c =>
      o.fma (o.weight (o.score n q c) (o.top n q (cells.filter visible))) (c.value d) s) law.refl law.trans
    (fun c h => law.congr _ _ h) (fun s c => law.stays _ _ s) visible
    (fun s c g h => by rw [zero c _ h]; exact law.neutral c d s h g) cells o.zero law.start)

/-- **The contract.** The same query with the same visible cells in the same order gives the same
word in any two batches, at any place in them, with any plans: other rows, another number of
queries, sequences, slices or threads, more hidden cells, holes and padding. -/
theorem one_order {o : Ops γ μ} {visible : Cell γ μ → Bool} (law : Lawful o visible) (rank : γ → Nat)
    (max : ∀ a b, rank (o.max a b) = Nat.max (rank a) (rank b))
    (sees : ∀ s m m', rank m = rank m' → o.weight s m = o.weight s m') (n : Nat)
    {p p' : Plan} {q q' : Nat → Nat → γ} {cell cell' : Nat → Nat → Cell γ μ} {L L' : List Nat}
    {r r' d : Nat} (h : p.Covers L r d) (h' : p'.Covers L' r' d) (query : q r = q' r')
    (cells : (L.map (cell r)).filter visible = (L'.map (cell' r')).filter visible) :
    p.out o n q cell r d = p'.out o n q' cell' r' d := by
  rw [plan_eq o rank max sees p n q cell h, plan_eq o rank max sees p' n q' cell' h',
    visible_only law, visible_only law n (q' r'), query, cells]

/-! ### Sums in IEEE formats

`same` lets the two zeros differ. A result of the model is a number, an infinity or the one word `nan`. -/

open Grid (round round_exact)
open Fused (Exact read negative read_pack)
open IEEE754 (fma fadd writeMode addExact roundMag)

def Zero (f : Format) (a : Nat) : Prop := a = 0 ∨ a = f.sign
def Same (f : Format) (a b : Nat) : Prop := a = b ∨ Zero f a ∧ Zero f b
def Good (f : Format) (nan s : Nat) : Prop := s = nan ∨ ∃ t m, m ≤ f.inf ∧ s = f.pack t m

theorem read_zero {f : Format} {a : Nat} (h : Zero f a) : ∃ t, read f a = .finite 0 t := by
  have room := f.room
  have : ∃ t, a = f.pack t 0 := by
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, by simp [Format.pack, h]⟩
  obtain ⟨t, rfl⟩ := this
  refine ⟨t, ?_⟩
  rw [read_pack t (by omega), ite_eq_right (by omega), ite_eq_right (by have := f.pos; omega)]
  simp [Grid.value]

theorem round_zero (f : Format) : round f (2 ^ f.q) 0 = 0 := by
  have := round_exact f (d := 2 ^ f.q) (i := 0) (Nat.pow_pos (by decide)) (Nat.zero_le _)
  simpa [Grid.value] using this

theorem write_zero (f : Format) (nan : Nat) (z : Bool) : Zero f (writeMode f .rn nan (.finite 0 z)) := by
  simp only [writeMode, roundMag, Int.natAbs_zero, round_zero]
  cases negative 0 z
  · exact .inl rfl
  · exact .inr (by simp [Format.pack])

theorem write_good (f : Format) (nan : Nat) (x : Exact) : Good f nan (writeMode f .rn nan x) := by
  cases x with
  | nan => exact .inl rfl
  | infinity s => exact .inr ⟨s, f.inf, Nat.le_refl _, rfl⟩
  | finite v z =>
    exact .inr ⟨_, _, IEEE754.roundMag_bound f .rn _ (Nat.pow_pos (by decide)) _, rfl⟩

/-- A product with the weight +0 and a finite value changes a sum at most by the sign of a zero. -/
theorem add_nothing {f : Format} {nan v s : Nat} (hn : f.inf < nan % f.sign) (hv : v % f.sign < f.inf)
    (hs : Good f nan s) : Same f (fma f .rn nan 0 v s) s := by
  have room := f.room
  have pos := f.pos
  obtain ⟨t0, h0⟩ := read_zero (f := f) (.inl rfl)
  obtain ⟨x, tx, hx⟩ : ∃ x tx, read f v = .finite x tx := by
    simp only [Fused.read]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨_, _, rfl⟩
  have product : ∃ z, (read f 0).mul (read f v) = .finite 0 z := by
    exact ⟨negative 0 t0 ^^ negative x tx, by rw [h0, hx]; simp only [Exact.mul, Int.zero_mul]⟩
  obtain ⟨z, hz⟩ := product
  simp only [fma, Bool.false_eq_true, ite_false, hz]
  rcases hs with rfl | ⟨t, m, hm, rfl⟩
  · left
    have : read f s = .nan := by simp only [Fused.read]; rw [ite_eq_left hn]
    simp [this, Exact.scale, addExact, writeMode]
  rw [read_pack t (by omega), ite_eq_right (by omega)]
  by_cases top : m = f.inf
  · left
    simp [top, Exact.scale, addExact, writeMode]
  rw [ite_eq_right top]
  by_cases zero : Grid.value f.n m = 0
  · right
    have : m = 0 := by
      by_cases h : m = 0
      · exact h
      · have := Grid.increasing f.nt (Nat.pos_of_ne_zero h)
        omega
    subst this
    refine ⟨?_, ?_⟩
    · simp only [Exact.scale, addExact, zero]
      have := write_zero f nan (negative 0 z && negative
        ((if t = true then -((0 : Nat) : Int) else ((0 : Nat) : Int)) * ((2 ^ f.q : Nat) : Int)) t)
      cases t <;> simpa using this
    · cases t
      · exact .inl rfl
      · exact .inr (by simp [Format.pack])
  · left
    have two : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
    have large : 0 < Grid.value f.n m * 2 ^ f.q := Nat.mul_pos (Nat.pos_of_ne_zero zero) two
    have exact := round_exact f two hm
    simp only [Exact.scale, addExact, writeMode, roundMag, Int.zero_add]
    have abs : ((if t = true then -((Grid.value f.n m : Nat) : Int) else (Grid.value f.n m : Int))
          * ((2 ^ f.q : Nat) : Int)).natAbs
        = 2 ^ f.q * Grid.value f.n m := by
      cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.natAbs_mul, Int.natAbs_neg,
        Int.natAbs_natCast, Nat.mul_comm]
    have sign : ∀ y, negative
        ((if t = true then -((Grid.value f.n m : Nat) : Int) else (Grid.value f.n m : Int))
          * ((2 ^ f.q : Nat) : Int)) y = t := by
      intro y
      generalize hk : Grid.value f.n m * 2 ^ f.q = k at large
      have cast : ((Grid.value f.n m : Nat) : Int) * ((2 ^ f.q : Nat) : Int) = (k : Int) := by
        rw [← hk, Int.natCast_mul]
      cases t
      · simp only [Bool.false_eq_true, ite_false, cast, negative]
        have a : ¬((k : Int) < 0) := by omega
        have b : ¬((k : Int) = 0) := by omega
        rw [decide_eq_false a, decide_eq_false b]; rfl
      · simp only [ite_true, Int.neg_mul, cast, negative]
        have a : (-(k : Int) < 0) := by omega
        rw [decide_eq_true a]; rfl
    rw [abs, sign, exact]

/-- The sign of a zero in a sum can only reach the sign of a zero in the next sum. -/
theorem next_same {f : Format} {nan : Nat} {a b : Nat} (w v : Nat) (h : Same f a b) :
    Same f (fma f .rn nan w v a) (fma f .rn nan w v b) := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact .inl rfl
  obtain ⟨ta, ea⟩ := read_zero ha
  obtain ⟨tb, eb⟩ := read_zero hb
  simp only [fma, Bool.false_eq_true, ite_false, ea, eb, Exact.scale, Int.zero_mul]
  cases (read f w).mul (read f v) with
  | nan => exact .inl rfl
  | infinity s => exact .inl rfl
  | finite p z =>
    simp only [addExact, Int.add_zero]
    by_cases hp : p = 0
    · subst hp; exact .inr ⟨write_zero .., write_zero ..⟩
    · left; simp [writeMode, negative, hp]

/-- Adding +0 removes the sign of a zero. -/
theorem add_zero {f : Format} {nan a b : Nat} (h : Same f a b) :
    fadd f .rn nan a 0 = fadd f .rn nan b 0 := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  obtain ⟨ta, ea⟩ := read_zero ha
  obtain ⟨tb, eb⟩ := read_zero hb
  have e0 : read f 0 = .finite 0 false := by
    have := read_pack (f := f) (m := 0) false (by have := f.room; omega)
    rw [ite_eq_right (by omega), ite_eq_right (by have := f.pos; omega)] at this
    simpa [Format.pack, Grid.value] using this
  simp [fadd, ea, eb, e0, addExact, Exact.scale, negative]

/-- `Lawful` for fused sums in an IEEE format, rounded to nearest. The rest is left to the scores,
the exponential and the units: how they treat a hidden cell. Its value has to be finite. -/
def binary (f : Format) (nan : Nat) (hn : f.inf < nan % f.sign) {o : Ops Nat μ}
    (visible : Cell Nat μ → Bool) (divide : Nat → Int → Nat) (fma_eq : o.fma = fma f .rn nan)
    (zero : o.zero = 0) (finish : ∀ s n, o.finish s n = divide (fadd f .rn nan s 0) n)
    (finite : ∀ c d, visible c = false → c.value d % f.sign < f.inf)
    (hidden : ∀ c s, visible c = false → o.mask s c.mask = o.bottom)
    (ignores : ∀ m, o.max m o.bottom = m) (gone : ∀ m, o.weight o.bottom m = o.zero)
    (none : o.unit o.zero = 0) : Lawful o visible where
  same := Same f
  good := Good f nan
  refl := fun _ => .inl rfl
  trans := by
    rintro a b c (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
    · exact .inl rfl
    · exact .inr ⟨hb', hc⟩
    · exact .inr ⟨ha, hb⟩
    · exact .inr ⟨ha, hc⟩
  congr := fun w v h => by rw [fma_eq]; exact next_same w v h
  stays := fun w v s => by rw [fma_eq]; exact write_good f nan _
  start := by rw [zero]; exact .inr ⟨false, 0, Nat.zero_le _, rfl⟩
  last := fun n h => by rw [finish, finish, add_zero h]
  neutral := fun c d s h g => by rw [fma_eq, zero]; exact add_nothing hn (finite c d h) g
  hidden := hidden
  ignores := ignores
  gone := gone
  none := none

/-! ### The defect -/

/-- A binary32 step, fused and rounded to nearest -/
def step32 (s : Nat) (x : Nat × Nat) : Nat := IEEE754.fma .binary32 .rn 0x7fc00000 x.1 x.2 s

/-- Three equal scores have the weight 1. The values are 1 in the first tile and 2^-24 twice
in the second. In list order the sum is 1, and with the tiles in reverse order it is 1 + 2^-23.
`tests/kernels/llama_batch.py` plants this order as a defect. -/
theorem reversed :
    let one := 0x3f800000
    let tiles := [[(one, one)], [(one, 0x33800000), (one, 0x33800000)]]
    tiles.flatten.foldl step32 0 = 0x3f800000 ∧ tiles.reverse.flatten.foldl step32 0 = 0x3f800001 := by
  decide +kernel

end AsIf.Optimizations.BatchOrder
