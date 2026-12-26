import AsIf.Machine.Lines.ContiguousLayout

/-!
Line counts in `capacity.h`, followed by `NI_AllocateLineBuffer` (which clips the
proposal twice to the same number of lines), `_uniform_count` and the row loop of
`_uniform_copy`. Dimensions have already passed the sign tests. Assume 64-bit signed
`npy_intp`, four bytes per pixel, eight bytes per double and successful allocations.
-/

namespace AsIf.Machine.Lines.Contiguous

open AsIf.Optimizations.LineBatch

/-! ## Capacity -/

/-- Each dimension passes the division check before the running byte count is enlarged. -/
def checked : Nat → List Nat → Prop
  | _, [] => True
  | b, n :: ns => 0 < n ∧ n ≤ (2^63 - 1) / b ∧ checked (b * n) ns

private theorem checked_lt {b : Nat} {ns : List Nat} (pos : 0 < b) (lim : b < 2^63)
    (ok : checked b ns) : b * ns.prod < 2^63 := by
  induction ns generalizing b with
  | nil => simpa using lim
  | cons n ns ih =>
    obtain ⟨hn, small, rest⟩ := ok
    rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm] at small
    rw [List.prod_cons, ← Nat.mul_assoc]
    exact ih (Nat.mul_pos pos hn) (by omega) rest

namespace Shape

variable {d : Shape} {size : Nat}

/-- The numerical conditions on an eligible contiguous call. The caller has selected
reflect mode with origin zero. No assumption about alignment of a chunk to an image slice. -/
structure Eligible (d : Shape) (size : Nat) : Prop where
  filter : size = 3 ∨ size = 5 ∨ size = 7
  minimum : size ≤ d.length
  maximum : d.length ≤ 256000 / 8 - size + 1
  extent : 4 * d.pixels < 2^63

theorem extent_of_checked {before after : List Nat} (outer : d.outer = before.prod)
    (inner : d.inner = after.prod) (ok : checked 4 (before ++ d.length :: after)) :
    4 * d.pixels < 2^63 := by
  have h := checked_lt (by decide) (by decide) ok
  rwa [List.prod_append, List.prod_cons, ← Nat.mul_assoc before.prod, ← outer, ← inner] at h

theorem Eligible.pads (h : d.Eligible size) :
    size = size / 2 + size / 2 + 1 ∧ size - size / 2 - 1 = size / 2 ∧ size / 2 < d.length := by
  have := h.filter
  have := h.minimum
  omega

/-- On the assumed C-order layout both the byte stride and the number of lines fit
in the signed fields of `NI_LineBuffer`. Dividing the stride recovers `inner`. -/
theorem Eligible.stride (h : d.Eligible size) :
    4 * d.inner < 2^63 ∧ 4 * d.inner / 4 = d.inner ∧ d.lines < 2^63 := by
  have a : d.inner ≤ d.lines := Nat.le_mul_of_pos_left _ d.outer_pos
  have b : d.lines ≤ d.pixels := by
    rw [pixels, Nat.mul_right_comm]
    exact Nat.le_mul_of_pos_right _ d.length_pos
  have := h.extent
  omega

theorem Eligible.width (h : d.Eligible size) : 0 < d.length + size - 1 ∧ d.length + size - 1 ≤ 32000 := by
  have := h.filter
  have := h.minimum
  have := h.maximum
  omega

/-- Byte bounds for both image branches. In particular all partial sums and products of
the nonnegative index expression fit. The tiled loop may still form `lo + 16`. -/
theorem Eligible.pixel (h : d.Eligible size) {first lanes i k : Nat}
    (fit : first + lanes ≤ d.lines) (w : lanes = 16 ∨ lanes = 1)
    (step : (i, k) ∈ d.order first lanes) :
    4 * d.copyIndex first lanes i k + 4 < 2^63 ∧ i + 16 < 2^63 := by
  have := h.extent
  have := d.move_bounds fit w step
  have hi : i < d.length := (((d.order_once first w).mem (i, k)).mp step).1
  have := h.width
  omega

def slots (d : Shape) (size : Nat) : Nat := 256000 / (8 * (d.length + size - 1))
def proposal (d : Shape) (size : Nat) : Nat := (d.slots size + 16 - 1) / 16 * 16
def capacity (d : Shape) (size : Nat) : Nat := min (d.proposal size) d.lines

theorem Eligible.slots_pos (h : d.Eligible size) : 0 < d.slots size := by
  have := h.width
  exact Nat.div_pos (by omega) (by omega)

theorem Eligible.capacity_pos (h : d.Eligible size) : 0 < d.capacity size := by
  have := h.slots_pos
  have := d.lines_pos
  unfold capacity proposal
  omega

/-- Rounding up can exceed the nominal 256000 bytes. At width 32000 a single slot
becomes sixteen. The output has no padding and can only be smaller. -/
theorem Eligible.allocation (h : d.Eligible size) :
    d.capacity size ≤ 32000 ∧
    8 * (d.capacity size * d.length) ≤ 8 * (d.capacity size * (d.length + size - 1)) ∧
    8 * (d.capacity size * (d.length + size - 1)) ≤ 4096000 := by
  let w := d.length + size - 1
  have hw : 0 < w ∧ w ≤ 32000 := h.width
  have full : d.slots size * (8 * w) ≤ 256000 := Nat.div_mul_le_self ..
  have low := Nat.mul_le_mul_left (d.slots size) (show 8 ≤ 8 * w by omega)
  have bound : d.capacity size ≤ d.slots size + 15 := by unfold capacity proposal; omega
  have extra := Nat.mul_le_mul_right (8 * w) bound
  rw [Nat.add_mul] at extra
  refine ⟨by unfold capacity proposal; omega, Nat.mul_le_mul_left 8
    (Nat.mul_le_mul_left _ (by have := h.filter; omega)), ?_⟩
  rw [Nat.mul_left_comm]
  change d.capacity size * (8 * w) ≤ 4096000
  omega

/-- `lines` and `more` are computed from the same advancing cursor on both buffers. -/
theorem Eligible.count (h : d.Eligible size) {next : Nat} (ne : next < d.lines) :
    let n := min (d.capacity size) (d.lines - next)
    0 < n ∧ n ≤ d.capacity size ∧ next + n ≤ d.lines ∧
      (next + n < d.lines → n = d.proposal size ∧ n % 16 = 0) := by
  have := h.capacity_pos
  simp only [capacity, proposal] at *
  omega

private theorem visit_at {room : Nat} (pos : 0 < room) (fuel left q : Nat) (enough : left ≤ fuel) :
    let visits := sizes room fuel left
    (visits.take q).sum = min (q * room) left ∧
      visits[q]? = if q * room < left then some (min room (left - q * room)) else none := by
  induction fuel generalizing left q with
  | zero => simp [sizes, show left = 0 by omega]
  | succ fuel ih =>
    simp only [sizes]
    split
    · subst left; simp
    · cases q with
      | zero => simp [show 0 < left by omega]
      | succ q =>
        obtain ⟨offset, count⟩ := ih (left - min room left) q (by omega)
        rw [List.take_succ_cons, List.sum_cons, List.getElem?_cons_succ, offset, count, Nat.succ_mul]
        exact ⟨by omega, ite_congr (propext (by omega)) (fun _ => congrArg some (by omega))
          (fun _ => rfl)⟩

/-- Exact caller trace. There is one helper call per visit, even if the final
visit has fewer than sixteen lines. Its starting line is the sum of previous counts. -/
theorem Eligible.visits (h : d.Eligible size) :
    let room := d.capacity size
    let visits := sizes room d.lines d.lines
    visits.length = (d.lines + room - 1) / room ∧
      ∀ q, (visits.take q).sum = min (q * room) d.lines ∧
        visits[q]? = if q * room < d.lines then some (min room (d.lines - q * room)) else none := by
  intro room visits
  have all (q : Nat) := visit_at h.capacity_pos d.lines d.lines q (Nat.le_refl _)
  refine ⟨?_, all⟩
  have stop (q : Nat) : visits.length ≤ q ↔ (d.lines + room - 1) / room ≤ q := by
    have := h.capacity_pos
    have ceiling := Nat.div_lt_iff_lt_mul (x := d.lines + room - 1) (y := q + 1) h.capacity_pos
    rw [Nat.succ_mul] at ceiling
    rw [← List.getElem?_eq_none_iff, (all q).2]
    unfold room at *
    split <;> simp <;> omega
  exact Nat.le_antisymm ((stop _).2 (Nat.le_refl _)) ((stop _).1 (Nat.le_refl _))

private theorem split_sizes {room : Nat} (pos : 0 < room) (fuel left : Nat) (enough : left ≤ fuel)
    (aligned : room % 16 = 0 ∨ left ≤ room) :
    let visits := sizes room fuel left
    (visits.map (· / 16)).sum = left / 16 ∧ (visits.map (· % 16)).sum = left % 16 := by
  induction fuel generalizing left with
  | zero => simp [sizes]; omega
  | succ fuel ih =>
    simp only [sizes]
    split
    · simp; omega
    · have rest := ih (left - min room left) (by omega) (by omega)
      simp only [List.map_cons, List.sum_cons]
      omega

/-- All nonfinal chunks contain complete groups. Across the entire call the helper covers
exactly the quotient of the total line count by 16, with only the remainder scalar. -/
theorem Eligible.split (h : d.Eligible size) :
    let visits := sizes (d.capacity size) d.lines d.lines
    visits.sum = d.lines ∧ (visits.map (· / 16)).sum = d.lines / 16 ∧
      (visits.map (· % 16)).sum = d.lines % 16 :=
  ⟨sizes_sum h.capacity_pos _ _ (Nat.le_refl _),
    split_sizes h.capacity_pos _ _ (Nat.le_refl _) (by unfold capacity proposal; omega)⟩

/-- The allocation bound is attained. -/
example :
    let d : Shape := ⟨1, 31998, 16, by decide, by decide, by decide⟩
    d.Eligible 3 ∧ 8 * (d.capacity 3 * (d.length + 3 - 1)) = 4096000 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

/-- Two full visits and one with no group. -/
example :
    let d : Shape := ⟨1, 1024, 65, by decide, by decide, by decide⟩
    d.slots 3 = 31 ∧ sizes (d.capacity 3) d.lines d.lines = [32, 32, 1] := by decide

end Shape

/-! ## One visit with `n` lines -/

/-- At step `t` the pointer starts at line `row n t` of the buffer. -/
def steps (n : Nat) := n / 16 + n % 16
def row (n t : Nat) := 16 * min t (n / 16) + (t - n / 16)
def lanes (n t : Nat) := if 16 ≤ n - row n t then 16 else 1

theorem row_zero (n : Nat) : row n 0 = 0 := by simp [row]

theorem row_end (n : Nat) : row n (steps n) = n := by unfold row steps; omega

theorem row_lt {n t : Nat} : row n t < n ↔ t < steps n := by unfold row steps; omega

theorem lanes_eq (n t : Nat) : lanes n t = if t < n / 16 then 16 else 1 := by
  unfold lanes row
  split <;> split <;> omega

theorem lanes_width (n t : Nat) : lanes n t = 16 ∨ lanes n t = 1 := by
  unfold lanes; split <;> omega

/-- The loop guard and cursor increment in `_uniform_copy`. -/
theorem row_next (n t : Nat) : row n (t+1) = row n t + lanes n t := by
  rw [lanes_eq]; unfold row; split <;> omega

theorem row_fit {n t : Nat} (ht : t < steps n) : row n t + lanes n t ≤ n := by
  rw [← row_next]; unfold row steps at *; omega

theorem row_before {t u : Nat} (n : Nat) (h : t < u) :
    row n t + lanes n t ≤ row n u := by
  rw [← row_next]; unfold row; omega

theorem row_cover {n j : Nat} (hj : j < n) :
    ∃ t < steps n, row n t ≤ j ∧ j < row n t + lanes n t := by
  by_cases h : j < 16 * (n / 16)
  · refine ⟨j / 16, by unfold steps; omega, ?_⟩
    rw [lanes_eq, ite_eq_left (by omega)]; unfold row; omega
  · refine ⟨n / 16 + (j - 16 * (n / 16)), by unfold steps; omega, ?_⟩
    rw [lanes_eq, ite_eq_right (by omega)]; unfold row; omega

/-- Recover the visit, block and lane of any line by first dividing by the actual
clipped capacity. This uses the same cursor as the sequential visit trace. -/
theorem Shape.Eligible.cover {d : Shape} {size j : Nat} (h : d.Eligible size) (hj : j < d.lines) :
    let room := d.capacity size
    let q := j / room
    let visits := sizes room d.lines d.lines
    ∃ n, visits[q]? = some n ∧ ∃ t < steps n, ∃ k < lanes n t, (visits.take q).sum + row n t + k = j := by
  intro room q visits
  have part : q * room + j % room = j := Nat.div_add_mod' j room
  have rem := Nat.mod_lt j h.capacity_pos
  obtain ⟨offset, count⟩ := h.visits.2 q
  change visits[q]? = if q * room < d.lines then some (min room (d.lines - q * room)) else none at count
  rw [ite_eq_left (by omega)] at count
  have inside : j % room < min room (d.lines - q * room) := by unfold room at *; omega
  obtain ⟨t, ht, lo, hi⟩ := row_cover inside
  refine ⟨_, count, t, ht, j % room - row (min room (d.lines - q * room)) t, by omega, ?_⟩
  rw [offset]
  unfold room at *; omega

/-- Number of doubles from the start of the entire buffer, with any padding already in
`width` and `i`. This is shared by `NI_GET_LINE`, both copy directions and the helper. -/
def slot (width n t i k : Nat) := row n t * width + (i * lanes n t + k)

theorem slot_group {n g : Nat} (hg : g < n / 16) (width i k : Nat) :
    slot width n g i k = 16 * (g * width) + (16 * i + k) := by
  rw [slot, lanes_eq, ite_eq_left hg, show row n g = 16 * g by unfold row; omega,
    Nat.mul_assoc, Nat.mul_comm i]

theorem slot_tail {n t : Nat} (ht : n / 16 ≤ t) (width i : Nat) :
    slot width n t i 0 = row n t * width + i := by
  rw [slot, lanes_eq, ite_eq_right (by omega), Nat.mul_one, Nat.add_zero]

theorem slot_bounds {w n t i k : Nat} (hi : i < w) (hk : k < lanes n t) :
    row n t * w ≤ slot w n t i k ∧ slot w n t i k < (row n t + lanes n t) * w :=
  ⟨Nat.le_add_right _ _, place hi hk⟩

theorem slot_lt {w n t i k room : Nat} (ht : t < steps n) (hi : i < w) (hk : k < lanes n t)
    (hn : n ≤ room) : slot w n t i k < room * w :=
  Nat.lt_of_lt_of_le (slot_bounds hi hk).2 (Nat.mul_le_mul_right w (Nat.le_trans (row_fit ht) hn))

/-- Two groups, or a group and a tail line, occupy disjoint intervals. -/
theorem slot_before {w n t u i k : Nat} (lt : t < u) (hi : i < w) (hk : k < lanes n t) :
    slot w n t i k < row n u * w :=
  Nat.lt_of_lt_of_le (slot_bounds hi hk).2 (Nat.mul_le_mul_right w (row_before n lt))

theorem slot_inj {w n t u i j k l : Nat} (hi : i < w) (hk : k < lanes n t)
    (hj : j < w) (hl : l < lanes n u) (e : slot w n t i k = slot w n u j l) :
    t = u ∧ i = j ∧ k = l := by
  rcases Nat.lt_trichotomy t u with lt | rfl | gt
  · have := slot_before lt hi hk; have := (slot_bounds hj hl).1; omega
  · have same : i * lanes n t + k = j * lanes n t + l := Nat.add_left_cancel e
    exact ⟨rfl, by exact_mod_cast cell_inj (i := i) (e := j) hk hl (by exact_mod_cast same)⟩
  · have := slot_before gt hj hl; have := (slot_bounds hi hk).1; omega

/-- Conversely every used double belongs to a lane. There are no holes before the tail. -/
theorem slot_cover {w n p : Nat} (hw : 0 < w) (hp : p < n * w) :
    ∃ t < steps n, ∃ i < w, ∃ k < lanes n t, slot w n t i k = p := by
  obtain ⟨t, ht, lo, hi⟩ := row_cover ((Nat.div_lt_iff_lt_mul hw).2 hp)
  rw [Nat.le_div_iff_mul_le hw] at lo
  rw [Nat.div_lt_iff_lt_mul hw, Nat.add_mul, Nat.mul_comm (lanes n t)] at hi
  have pos : 0 < lanes n t := by have := lanes_width n t; omega
  let v := p - row n t * w
  refine ⟨t, ht, v / lanes n t, (Nat.div_lt_iff_lt_mul pos).2 (by unfold v; omega),
    v % lanes n t, Nat.mod_lt _ pos, ?_⟩
  rw [slot, Nat.div_add_mod']
  unfold v
  omega

end AsIf.Machine.Lines.Contiguous
