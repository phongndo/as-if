/-!
`ufunc.accumulate` over blocks of neighbouring lanes, as in the change to
`PyUFunc_Accumulate`. A cell `(i, j)` is element `i` of lane `j`. The loops
write one cell after the other. The output may be the input itself (`inPlace`),
otherwise the two share no element. The operation is any function, so the
result holds for floating-point sums in every rounding mode. It holds only if
the inner loop computes the same function of two elements for every length and
stride, which the C code requires with `lanes_keep_bits` and tests compare.
-/

namespace AsIf.Optimizations.AccumulateLanes

variable {α : Type}

abbrev Cell := Nat × Nat

/-- Element `i` of a scan -/
def scan (op : α → α → α) (x : Nat → α) : Nat → α
  | 0 => x 0
  | i + 1 => op (scan op x i) (x (i + 1))

/-- One store: `out[0, j] = arr[0, j]` or `out[i, j] = op(out[i-1, j], arr[i, j])` -/
def write (op : α → α → α) (inPlace : Bool) (arr out : Cell → α) (c : Cell) : Cell → α :=
  let x := if inPlace then out c else arr c
  let v := if c.1 = 0 then x else op (out (c.1 - 1, c.2)) x
  fun d => if d = c then v else out d

def run (op : α → α → α) (inPlace : Bool) (arr out : Cell → α) (order : List Cell) : Cell → α :=
  order.foldl (write op inPlace arr) out

/-- No cell is written twice, and each one after the cell before it in its lane. -/
def Ordered (done : Cell → Prop) : List Cell → Prop
  | [] => True
  | c :: rest => ¬ done c ∧ (c.1 = 0 ∨ done (c.1 - 1, c.2)) ∧ Ordered (fun d => d = c ∨ done d) rest

theorem run_ordered (op : α → α → α) (inPlace : Bool) (arr : Cell → α) (order : List Cell) :
    ∀ (done : Cell → Prop) (out : Cell → α), Ordered done order →
      (∀ c, done c → out c = scan op (fun i => arr (i, c.2)) c.1) →
      (∀ c, ¬ done c → inPlace = true → out c = arr c) →
      (∀ c, (done c ∨ c ∈ order) →
        run op inPlace arr out order c = scan op (fun i => arr (i, c.2)) c.1) ∧
      (∀ c, ¬ done c → c ∉ order → run op inPlace arr out order c = out c) := by
  induction order with
  | nil => intro done out _ h _; exact ⟨fun c hc => h c (by simpa using hc), fun _ _ _ => rfl⟩
  | cons c rest ih =>
    intro done out ⟨new, before, tail⟩ h fresh
    have value : write op inPlace arr out c c = scan op (fun i => arr (i, c.2)) c.1 := by
      have hx : (if inPlace then out c else arr c) = arr c := by
        cases inPlace
        · rfl
        · exact fresh c new rfl
      obtain ⟨i, j⟩ := c
      cases i with
      | zero => simp [write, hx, scan]
      | succ i =>
        have hb : done (i, j) := by simpa using before
        have := h _ hb
        simp only [write, hx, scan, Nat.add_sub_cancel, this]
        simp
    have other : ∀ d, d ≠ c → write op inPlace arr out c d = out d := fun d hd => by
      simp [write, hd]
    have next := ih (fun d => d = c ∨ done d) (write op inPlace arr out c) tail
      (fun d hd => by
        by_cases e : d = c
        · subst e; exact value
        · rw [other d e]; exact h d (hd.resolve_left e))
      (fun d hd p => by
        have : d ≠ c := fun e => hd (Or.inl e)
        rw [other d this]; exact fresh d (fun q => hd (Or.inr q)) p)
    refine ⟨fun d hd => next.1 d ?_, fun d hd hm => ?_⟩
    · rcases hd with hd | hd
      · exact Or.inl (Or.inr hd)
      · rcases List.mem_cons.mp hd with e | hd
        · exact Or.inl (Or.inl e)
        · exact Or.inr hd
    · have hne : d ≠ c := fun e => hm (e ▸ List.mem_cons_self)
      rw [← other d hne]
      exact next.2 d (fun q => q.elim hne hd) (fun q => hm (List.mem_cons_of_mem _ q))

/-- Row `i` of the lanes `s`, …, `s + w - 1` -/
def row (i s w : Nat) : List Cell := (List.range w).map fun j => (i, s + j)

/-- The rows `0`, …, `n - 1` of these lanes -/
def block (s w : Nat) : Nat → List Cell
  | 0 => []
  | n + 1 => block s w n ++ row n s w

/-- Blocks of lanes side by side, with the given widths -/
def blocks (n : Nat) : Nat → List Nat → List Cell
  | _, [] => []
  | s, w :: ws => block s w n ++ blocks n (s + w) ws

theorem mem_row {c : Cell} {i s w : Nat} : c ∈ row i s w ↔ c.1 = i ∧ s ≤ c.2 ∧ c.2 < s + w := by
  obtain ⟨a, b⟩ := c
  simp only [row, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; omega
  · rintro ⟨rfl, h⟩; exact ⟨b - s, by omega, rfl, by omega⟩

theorem mem_block {c : Cell} {s w n : Nat} : c ∈ block s w n ↔ c.1 < n ∧ s ≤ c.2 ∧ c.2 < s + w := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block, List.mem_append, ih, mem_row]; omega

theorem mem_blocks {c : Cell} {n : Nat} (ws : List Nat) :
    ∀ s, c ∈ blocks n s ws ↔ c.1 < n ∧ s ≤ c.2 ∧ c.2 < s + ws.sum := by
  induction ws with
  | nil => intro s; simp [blocks]
  | cons w ws ih => intro s; rw [blocks, List.mem_append, mem_block, ih, List.sum_cons]; omega

theorem ordered_append {xs ys : List Cell} : ∀ {done : Cell → Prop}, Ordered done xs →
    Ordered (fun d => d ∈ xs ∨ done d) ys → Ordered done (xs ++ ys) := by
  induction xs with
  | nil => intro done _ h; simpa using h
  | cons x xs ih =>
    intro done ⟨a, b, c⟩ h
    refine ⟨a, b, ih c ?_⟩
    have : (fun d => d ∈ x :: xs ∨ done d) = fun d => d ∈ xs ∨ d = x ∨ done d := by
      funext d
      simp only [List.mem_cons]
      exact propext ⟨
        fun q => q.elim (fun q => q.elim (fun e => .inr (.inl e)) .inl) fun q => .inr (.inr q),
        fun q => q.elim (fun q => .inl (.inr q)) fun q => q.elim (fun e => .inl (.inl e)) .inr⟩
    exact this ▸ h

theorem ordered_row {done : Cell → Prop} {i s : Nat} (w : Nat)
    (new : ∀ j, ¬ done (i, s + j)) (before : i = 0 ∨ ∀ j < w, done (i - 1, s + j)) :
    Ordered done (row i s w) := by
  induction w with
  | zero => exact trivial
  | succ w ih =>
    have e : row i s (w + 1) = row i s w ++ [(i, s + w)] := by simp [row, List.range_succ]
    rw [e]
    refine ordered_append (ih (before.imp_right fun h j hj => h j (by omega))) ⟨?_, ?_, trivial⟩
    · rintro (h | h)
      · have := mem_row.mp h; simp only at this; omega
      · exact new w h
    · exact before.imp_right fun h => Or.inr (h w (by omega))

theorem ordered_block {done : Cell → Prop} (s w n : Nat) (new : ∀ i j, s ≤ j → ¬ done (i, j)) :
    Ordered done (block s w n) := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    refine ordered_append ih (ordered_row w ?_ ?_)
    · rintro j (h | h)
      · have := mem_block.mp h; simp only at this; omega
      · exact new _ _ (by omega) h
    · rcases Nat.eq_zero_or_pos n with h | h
      · exact Or.inl h
      · refine Or.inr fun j hj => Or.inl (mem_block.mpr ⟨?_, ?_, ?_⟩) <;> simp only <;> omega

theorem ordered_blocks (n : Nat) (ws : List Nat) : ∀ (done : Cell → Prop) (s : Nat),
    (∀ i j, s ≤ j → ¬ done (i, j)) → Ordered done (blocks n s ws) := by
  induction ws with
  | nil => intros; exact trivial
  | cons w ws ih =>
    intro done s new
    refine ordered_append (ordered_block s w n new) (ih _ _ ?_)
    rintro i j h (q | q)
    · have := mem_block.mp q; simp only at this; omega
    · exact new i j (by omega) q

/-- **Blocks of any widths leave the scan of each lane in the output and touch nothing else**,
in place or not. -/
theorem blocks_eq (op : α → α → α) (inPlace : Bool) (arr out : Cell → α)
    (h : inPlace = true → out = arr) (n : Nat) (ws : List Nat) (c : Cell) :
    run op inPlace arr out (blocks n 0 ws) c =
      if c.1 < n ∧ c.2 < ws.sum then scan op (fun i => arr (i, c.2)) c.1 else out c := by
  have r := run_ordered op inPlace arr (blocks n 0 ws) (fun _ => False) out
    (ordered_blocks n ws _ 0 fun _ _ _ q => q) (fun _ q => q.elim) (fun c _ p => by rw [h p])
  have m := mem_blocks (c := c) (n := n) ws 0
  split
  · exact r.1 c (Or.inr (m.mpr (by omega)))
  · exact r.2 c id fun q => by have := m.mp q; omega

/-- The widths of `accumulate_lanes`: the last block takes the rest. -/
def widths (width : Nat) : Nat → Nat → List Nat
  | 0, lanes => [lanes]
  | fuel + 1, lanes =>
    if lanes < 2 * width then [lanes] else width :: widths width fuel (lanes - width)

theorem widths_sum (width fuel : Nat) : ∀ lanes, (widths width fuel lanes).sum = lanes := by
  induction fuel with
  | zero => intro; simp [widths]
  | succ fuel ih =>
    intro lanes
    rw [widths]
    split
    · simp
    · rw [List.sum_cons, ih]; omega

/-- **One lane after the other, as before, and many lanes at once, as in the change, leave the
same memory.** -/
theorem lanes_eq (op : α → α → α) (inPlace : Bool) (arr out : Cell → α)
    (h : inPlace = true → out = arr) (n lanes width fuel : Nat) :
    run op inPlace arr out (blocks n 0 (widths width fuel lanes)) =
      run op inPlace arr out (blocks n 0 (List.replicate lanes 1)) := by
  funext c
  rw [blocks_eq op inPlace arr out h, blocks_eq op inPlace arr out h, widths_sum]
  simp

/-- A thin last block that is left out changes the output. -/
theorem dropped : run (· + ·) false (fun _ => 1) (fun _ => 0) (blocks 2 0 [2]) (1, 2) ≠
    run (· + ·) false (fun _ => 1) (fun _ => (0 : Nat)) (blocks 2 0 [2, 1]) (1, 2) := by decide

end AsIf.Optimizations.AccumulateLanes
