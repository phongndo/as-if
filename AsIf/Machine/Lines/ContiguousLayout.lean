import AsIf.Optimizations.LineBatch

/-!
Image addresses for `benchmarks/scipy_ndimage/contiguous.h`.

Collapse the positive dimensions before and after the filter axis to their products (an
empty product is 1). Assume a native C-contiguous binary32 array with axis stride
`4 * inner` bytes. The non-singleton axis, the shape and the memory extents come from the
caller. Addresses below are unbounded integers, with one image word at each element start.
Assume valid storage and no hidden aliases through a second mapping. The NumPy flags
are caller inputs. Nothing here proves pointer provenance.
-/

namespace AsIf.Machine.Lines.Contiguous

open AsIf.Optimizations.LineBatch

structure Shape where
  outer : Nat
  length : Nat
  inner : Nat
  outer_pos : 0 < outer
  length_pos : 0 < length
  inner_pos : 0 < inner

namespace Shape

variable (d : Shape)

def lines : Nat := d.outer * d.inner
def pixels : Nat := d.outer * d.length * d.inner

theorem lines_pos : 0 < d.lines := Nat.mul_pos d.outer_pos d.inner_pos

theorem array_lines : d.pixels / d.length = d.lines := by
  rw [pixels, Nat.mul_right_comm, Nat.mul_div_cancel _ d.length_pos]; rfl

/-- Flat element offset of position `i` of line `j`. -/
def index (j i : Nat) : Nat := (j / d.inner * d.length + i) * d.inner + j % d.inner

/-- Recover the line number and the position along its axis from an element offset. -/
def locate (p : Nat) : Nat × Nat :=
  (p / d.inner / d.length * d.inner + p % d.inner, p / d.inner % d.length)

private theorem unpack {r w : Nat} (q : Nat) (h : r < w) :
    (q * w + r) / w = q ∧ (q * w + r) % w = r := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨rfl, rfl⟩

private theorem bound {q a r w : Nat} (hq : q < a) (hr : r < w) : q * w + r < a * w := by
  have := Nat.mul_le_mul_right w hq
  rw [Nat.succ_mul] at this
  omega

theorem index_lt {j i : Nat} (hj : j < d.lines) (hi : i < d.length) :
    d.index j i < d.pixels :=
  bound (bound ((Nat.div_lt_iff_lt_mul d.inner_pos).2 hj) hi) (Nat.mod_lt _ d.inner_pos)

theorem locate_lt {p : Nat} (hp : p < d.pixels) :
    (d.locate p).1 < d.lines ∧ (d.locate p).2 < d.length := by
  have h := (Nat.div_lt_iff_lt_mul d.inner_pos).2 hp
  exact ⟨bound ((Nat.div_lt_iff_lt_mul d.length_pos).2 h) (Nat.mod_lt _ d.inner_pos),
    Nat.mod_lt _ d.length_pos⟩

theorem locate_index (j : Nat) {i : Nat} (hi : i < d.length) :
    d.locate (d.index j i) = (j, i) := by
  obtain ⟨q, r⟩ := unpack (j / d.inner * d.length + i) (Nat.mod_lt j d.inner_pos)
  obtain ⟨q', r'⟩ := unpack (j / d.inner) hi
  rw [locate, index, q, r, q', r', Nat.div_add_mod']

theorem index_locate (p : Nat) : d.index (d.locate p).1 (d.locate p).2 = p := by
  obtain ⟨q, r⟩ := unpack (p / d.inner / d.length) (Nat.mod_lt p d.inner_pos)
  simp only [index, locate, q, r, Nat.div_add_mod']

theorem index_inj {j i j' i' : Nat} (hi : i < d.length) (hi' : i' < d.length)
    (e : d.index j i = d.index j' i') : (j, i) = (j', i') := by
  rw [← d.locate_index j hi, ← d.locate_index j' hi', e]

/-! ## Both branches of the copy -/

/-- Keep the subtraction in the C guard signed, especially when `inner < 16`. -/
abbrev adjacent (first lanes : Nat) : Prop := first % d.inner + lanes ≤ d.inner

theorem signed_guard (first lanes : Nat) :
    ((first % d.inner : Nat) : Int) ≤ (d.inner : Int) - lanes ↔ d.adjacent first lanes := by
  unfold adjacent
  omega

private theorem within_slice {first lanes k : Nat} (h : d.adjacent first lanes) (hk : k < lanes) :
    (first + k) / d.inner = first / d.inner ∧
    (first + k) % d.inner = first % d.inner + k := by
  unfold adjacent at h
  have u := unpack (first / d.inner) (show first % d.inner + k < d.inner by omega)
  rwa [← Nat.add_assoc, Nat.div_add_mod'] at u

theorem adjacent_iff (first lanes : Nat) :
    d.adjacent first lanes ↔ ∀ k < lanes, (first + k) / d.inner = first / d.inner := by
  refine ⟨fun h k hk => (d.within_slice h hk).1, fun h => ?_⟩
  have := Nat.mod_lt first d.inner_pos
  unfold adjacent
  by_cases z : lanes = 0
  · omega
  have e := Nat.div_add_mod' (first + (lanes - 1)) d.inner
  rw [h _ (by omega)] at e
  have := Nat.div_add_mod' first d.inner
  have := Nat.mod_lt (first + (lanes - 1)) d.inner_pos
  omega

/-- Adjacent lines share a base. The tiled path computes `line[k]` separately. -/
def copyIndex (first lanes i k : Nat) : Nat :=
  let base j := j / d.inner * d.length * d.inner + j % d.inner
  if d.adjacent first lanes then base first + i * d.inner + k
  else base (first + k) + i * d.inner

theorem copyIndex_eq {first lanes i k : Nat} (hk : k < lanes) :
    d.copyIndex first lanes i k = d.index (first + k) i := by
  simp only [copyIndex, index, Nat.add_mul]
  split
  · rename_i h
    obtain ⟨q, r⟩ := d.within_slice h hk
    rw [q, r]; omega
  · omega

/-- Both loads and stores run this order. `byTile` clips the last 16-element tile at
`length`, independently of the number of lines left in the buffer. -/
def order (first lanes : Nat) : List (Nat × Nat) :=
  if d.adjacent first lanes then byElement d.length lanes else byTile d.length 16

theorem order_once (first : Nat) {lanes : Nat} (width : lanes = 16 ∨ lanes = 1) :
    Once d.length lanes (d.order first lanes) := by
  rw [order]
  split
  · exact once_byElement ..
  · rename_i h
    have := Nat.mod_lt first d.inner_pos
    unfold adjacent at h
    rw [show lanes = 16 by omega]
    exact once_byTile (by decide)

theorem move_bounds {first lanes : Nat} (fit : first + lanes ≤ d.lines)
    (width : lanes = 16 ∨ lanes = 1) {i k : Nat} (step : (i, k) ∈ d.order first lanes) :
    d.copyIndex first lanes i k < d.pixels := by
  obtain ⟨hi, hk⟩ := ((d.order_once first width).mem (i, k)).mp step
  dsimp only at hi hk
  rw [d.copyIndex_eq hk]
  exact d.index_lt (by omega) hi

/-- With one element per slice, truncated natural subtraction in the branch test
would treat the group as adjacent and use offset 19 for the last lane. -/
example :
    let image : Shape := ⟨17, 7, 1, by decide, by decide, by decide⟩
    0 % image.inner ≤ image.inner - 16 ∧ ¬image.adjacent 0 16 ∧
      image.copyIndex 0 16 4 15 = 109 := by decide

/-! ## Source and destination -/

/-- The numerical part of the overlap test in a single flat address space. -/
def allowed (src dst : Nat) : Prop :=
  src = dst ∨ 4 * d.pixels ≤ if src > dst then src - dst else dst - src

/-- Passing the storage guard of `_uniform_capacity` implies the needed numerical
condition. Separate output also has to report `NPY_ARRAY_OWNDATA`. The flag itself
cannot rule out two virtual mappings of the same physical memory. -/
theorem storage_guard (src dst : Nat) (owned : Bool) :
    (¬(src ≠ dst ∧ (owned = false ∨
      (if src > dst then src - dst else dst - src) < 4 * d.pixels))) ↔
    d.allowed src dst ∧ (src = dst ∨ owned = true) := by
  unfold allowed
  cases owned <;> simp <;> omega

/-- Distinct pixels share no byte, even across visits to one in-place image. -/
theorem disjoint {src dst j i j' i' p q : Nat} (ok : d.allowed src dst)
    (hj : j < d.lines) (hi : i < d.length) (hj' : j' < d.lines) (hi' : i' < d.length)
    (ne : (j, i) ≠ (j', i')) (hp : p < 4) (hq : q < 4) :
    dst + 4 * d.index j i + p ≠ src + 4 * d.index j' i' + q := by
  have := d.index_lt hj hi
  have := d.index_lt hj' hi'
  have diff : d.index j i ≠ d.index j' i' := fun e => ne (d.index_inj hi hi' e)
  rcases ok with e | sep
  · omega
  · split at sep <;> omega

end Shape
end AsIf.Machine.Lines.Contiguous
