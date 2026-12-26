import AsIf.Machine.Lines.ContiguousSchedule

/-!
The load direction of `_uniform_copy`. A single buffer is threaded through the row loop,
including when a visit ends with scalar rows. `pack_at` identifies every double by the
flat index of the original pixel, after reflection. The image is read-only during this
phase. Its values already include the caller's conversion from binary32.
-/

namespace AsIf.Machine.Lines.Contiguous

open AsIf.Optimizations.LineBatch

variable {α : Type} {d : Shape} {length pad n t k : Nat}

abbrev Buffer (α : Type) := Mem α

/-- Double offset of `data = NI_GET_LINE(*buffer, row) + lanes * size1`. -/
def origin (length pad n t : Nat) : Nat :=
  row n t * (length + pad + pad) + lanes n t * pad

/-- Both edge loops use signed offsets from `data`. -/
def position (length pad n t : Nat) (i : Int) (k : Nat) : Int :=
  origin length pad n t + (i * lanes n t + k)

theorem position_slot (length pad n t j k : Nat) :
    position length pad n t (j - (pad : Int)) k = slot (length + pad + pad) n t j k := by
  simp only [position, origin, slot, Int.natCast_mul, Int.natCast_add, Int.sub_mul]
  rw [Int.mul_comm (lanes n t : Int) (pad : Int)]
  omega

/-- One bound covers the interior, both reads from the interior and both writes to
the padding. In particular the negative left offset stays in this group's storage. -/
theorem position_bounds {i : Int} (lo : -(pad : Int) ≤ i) (hi : i < (length : Int) + pad)
    (hk : k < lanes n t) :
    let w := length + pad + pad
    (row n t * w : Nat) ≤ position length pad n t i k ∧
      position length pad n t i k < ((row n t + lanes n t) * w : Nat) := by
  have a := position_slot length pad n t (i + pad).toNat k
  rw [show ((i + pad).toNat : Int) - pad = i by omega] at a
  have := slot_bounds (show (i + pad).toNat < length + pad + pad by omega) hk
  dsimp only; omega

/-- Both the intermediate `data` pointer and the final access lie in the allocation.
The signed displacement fits without wrapping. Take `pad = size / 2` for loads and
`pad = 0` for stores, including a partially filled last visit. -/
theorem Shape.Eligible.access {size : Nat} (h : d.Eligible size) (hp : pad ≤ size / 2)
    (hn : n ≤ d.capacity size) (ht : t < steps n) (hk : k < lanes n t)
    {i : Int} (lo : -(pad : Int) ≤ i) (hi : i < (d.length : Int) + pad) :
    let bytes := 8 * (d.capacity size * (d.length + pad + pad))
    let a := position d.length pad n t i k
    8 * (origin d.length pad n t + 1) ≤ bytes ∧
      0 ≤ a ∧ 8 * (a + 1) ≤ bytes ∧ bytes ≤ 4096000 ∧
      -(2^63) ≤ i * lanes n t + k ∧ i * lanes n t + k < 2^63 := by
  have full := Nat.mul_le_mul_right (d.length + pad + pad) (Nat.le_trans (row_fit ht) hn)
  have := h.pads
  have small := Nat.mul_le_mul_left (d.capacity size)
    (show d.length + pad + pad ≤ d.length + size - 1 by omega)
  have := h.allocation.2.2
  have := d.length_pos
  have base := position_bounds (pad := pad) (length := d.length) (n := n) (t := t)
    (i := 0) (k := 0) (by omega) (by omega) (by omega)
  have addr := position_bounds lo hi hk
  simp only [position, Int.zero_mul, Int.ofNat_zero, Int.add_zero] at base addr ⊢
  omega

/-- Decompose any offset, including one outside the block, at the same origin. -/
private theorem position_cover (length pad n t : Nat) (a : Int) :
    ∃ i : Int, ∃ k < lanes n t, position length pad n t i k = a := by
  let x := a - origin length pad n t
  let w : Int := lanes n t
  have hw : 0 < w := by have := lanes_width n t; unfold w; omega
  have := Int.emod_nonneg x (Int.ne_of_gt hw)
  have := Int.emod_lt_of_pos x hw
  refine ⟨x / w, (x % w).toNat, by unfold w at *; omega, ?_⟩
  rw [position, Int.toNat_of_nonneg (by omega)]
  change (origin length pad n t : Int) + (x / w * w + x % w) = a
  rw [Int.ediv_mul_add_emod]
  unfold x; omega

/-! ## Copying and extending one block relative to its interior pointer -/

private def edge (w count : Nat) (dst dstep src sstep : Int) (m : Buffer α) : Buffer α :=
  loop (fun i c => loop (fun k b =>
    set b ((dst + dstep * i) * w + k) (b ((src + sstep * i) * w + k))) w c) count m

private theorem lane_edge {w : Nat} (hk : k < w) (count : Nat)
    (dst dstep src sstep : Int) (m : Buffer α) :
    lane w (edge w count dst dstep src sstep m) k =
      copy count dst dstep src sstep (lane w m k) :=
  loop_proj (fun b => lane w b k) (fun i _ b =>
    row_mem (e := dst + dstep * i) (g' := fun c => c (src + sstep * i))
      hk (fun _ _ => rfl) (fun _ => rfl) b) m

/-- The two edge loops. Left copies from `i` to `-1-i` and right from
`length-1-i` to `length+i`. Each source is an unextended pixel. -/
private def reflect (w length pad : Nat) (m : Buffer α) : Buffer α :=
  edge w pad length 1 (length - 1) (-1) (edge w pad (-1) (-1) 0 1 m)

private theorem lane_reflect {w : Nat} (hk : k < w) (hp : pad ≤ length)
    (value : α) (m : Buffer α) :
    lane w (reflect w length pad m) k =
      extendLine .reflect length pad pad value (lane w m k) := by
  rw [reflect, lane_edge hk, lane_edge hk]
  simp only [extendLine, Nat.min_eq_left hp, Nat.sub_self]
  rfl

private theorem lane_gather {w : Nat} {order : List (Nat × Nat)}
    (one : Once length w order) (hk : k < w) (x : Nat → Nat → α) (m : Buffer α) (i : Int) :
    lane w (gather w order x m) k i =
      if 0 ≤ i ∧ i < length then x i.toNat k else lane w m k i := by
  by_cases h : 0 ≤ i
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [gather_lane hk (fun c hc => ((one.mem c).mp hc).2), Int.toNat_natCast]
    exact ite_congr (propext ((one.mem _).trans (by omega))) (fun _ => rfl) (fun _ => rfl)
  · rw [ite_eq_right (by omega)]
    have miss : ∀ (l : List (Nat × Nat)) (b : Buffer α),
        lane w (gather w l x b) k i = lane w b k i := by
      intro l
      induction l with
      | nil => intro b; rfl
      | cons c cs ih =>
        intro b
        rw [gather, List.foldl_cons, ← gather, ih, lane, set_other, lane]
        have le := Int.mul_le_mul_of_nonneg_right (show i ≤ -1 by omega)
          (show (0 : Int) ≤ w by omega)
        rw [Int.neg_mul, Int.one_mul] at le
        have := Int.mul_nonneg (show (0 : Int) ≤ c.1 by omega) (show (0 : Int) ≤ w by omega)
        omega
    exact miss _ _

/-- Position in the original image for any signed index along a reflected line. -/
def reflectIndex (length : Nat) (i : Int) := (element .reflect length i).toNat

theorem reflectIndex_lt (hl : 0 < length) (i : Int) : reflectIndex length i < length := by
  have := element_lt .reflect (length := length) (by omega) i
  unfold reflectIndex; omega

theorem reflect_read (hl : 0 < length) (value : α) (m : Buffer α) {i : Int}
    (lo : -(pad : Int) ≤ i) (hi : i < (length : Int) + pad) :
    extendLine .reflect length pad pad value m i = m (reflectIndex length i) := by
  have nonneg : 0 ≤ element .reflect length i :=
    repeated_nonneg (by omega) length i (by decide)
  rw [extendLine_eq _ hl, extended_read _ lo hi nonneg, reflectIndex, Int.toNat_of_nonneg nonneg]
  exact repeated_mid 1 (by omega)

namespace Shape

/-- One execution of the loop body. Shifting by `a` and back only changes the
coordinates in which we address the same shared buffer. -/
def loadBlock (d : Shape) (pad next n t : Nat) (image : Nat → α) (m : Buffer α) : Buffer α :=
  let first := next + row n t
  let w := lanes n t
  let a : Int := origin d.length pad n t
  let b := gather w (d.order first w) (fun i k => image (d.copyIndex first w i k)) (fun j => m (a+j))
  fun j => reflect w d.length pad b (j-a)

private theorem loadBlock_at (hp : pad ≤ d.length) (next : Nat) (image : Nat → α)
    (m : Buffer α) (i : Int) (hk : k < lanes n t) :
    d.loadBlock pad next n t image m (position d.length pad n t i k) =
      if -(pad : Int) ≤ i ∧ i < (d.length : Int) + pad then
        image (d.index (next + row n t + k) (reflectIndex d.length i))
      else m (position d.length pad n t i k) := by
  let first := next + row n t
  let w := lanes n t
  let a : Int := origin d.length pad n t
  let b := gather w (d.order first w) (fun i k => image (d.copyIndex first w i k)) (fun j => m (a+j))
  have ptr : position d.length pad n t i k - a = i * w + k := by
    unfold position a w; omega
  change reflect w d.length pad b (_ - a) = _
  rw [ptr]
  change lane w (reflect w d.length pad b) k i = _
  rw [lane_reflect hk hp (image 0)]
  have one := d.order_once first (lanes_width n t)
  split
  · rename_i h
    rw [reflect_read d.length_pos _ _ h.1 h.2, lane_gather one hk, ite_eq_left
      (by have := reflectIndex_lt d.length_pos i; omega), Int.toNat_natCast, d.copyIndex_eq hk]
  · rename_i h
    rw [extendLine_eq _ d.length_pos, extended, ite_eq_right (by omega),
      lane_gather one hk, ite_eq_right (by omega)]
    rfl

theorem loadBlock_other (hp : pad ≤ d.length) (next : Nat) (image : Nat → α)
    (m : Buffer α) {a : Int}
    (outside : a < (row n t * (d.length + pad + pad) : Nat) ∨
      ((row n t + lanes n t) * (d.length + pad + pad) : Nat) ≤ a) :
    d.loadBlock pad next n t image m a = m a := by
  obtain ⟨i, k, hk, rfl⟩ := position_cover d.length pad n t a
  rw [loadBlock_at hp next image m i hk, ite_eq_right]
  intro h
  have := position_bounds h.1 h.2 hk
  omega

/-- `NI_ArrayToLineGroups` for a visit starting at line `next` of the full image. -/
def pack (d : Shape) (pad next n : Nat) (image : Nat → α) (m : Buffer α) : Buffer α :=
  loop (fun t => d.loadBlock pad next n t image) (steps n) m

/-- The scalar reference for the padded input, indexed from the start of the buffer. -/
def inputLine (d : Shape) (pad j : Nat) (image : Nat → α) : Buffer α :=
  fun i => image (d.index j (reflectIndex d.length (i - pad)))

theorem pack_at (hp : pad ≤ d.length) (next : Nat) (image : Nat → α)
    (m : Buffer α) (ht : t < steps n) {i : Nat} (hi : i < d.length + pad + pad)
    (hk : k < lanes n t) :
    d.pack pad next n image m (slot (d.length + pad + pad) n t i k) =
      d.inputLine pad (next + row n t + k) image i := by
  refine loop_hit (fun b : Buffer α => b (slot (d.length + pad + pad) n t i k))
    (g := fun _ => d.inputLine pad (next + row n t + k) image i) ht (fun b => ?_)
    (fun u _ ne b => ?_) m
  · rw [← position_slot, loadBlock_at hp _ _ _ _ hk, ite_eq_left (by omega)]
    rfl
  · refine loadBlock_other hp _ _ _ ?_
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have := Nat.mul_le_mul_right (d.length + pad + pad) (row_before n lt)
      have := (slot_bounds hi hk).1
      omega
    · have := slot_before gt hi hk
      omega

/-- In a 2-by-5-by-17 image, the second group straddles two slices. Its first
reflected pixel on the new slice, its far right edge and the last tail's left edge
all refer to different original pixels. -/
example (image : Nat → α) (m : Buffer α) :
    let d : Shape := ⟨2, 5, 17, by decide, by decide, by decide⟩
    let v := d.pack 2 0 34 image m
    v 161 = image 85 ∧ v 287 = image 150 ∧ v 297 = image 118 := by
  intro d
  have p (t k : Nat) :=
    pack_at (d := d) (pad := 2) (n := 34) (t := t) (k := k) (by decide) 0 image m
  have a := p 1 1 (i := 1) (by decide) (by decide) (by decide)
  have b := p 1 15 (i := 8) (by decide) (by decide) (by decide)
  have c := p 3 0 (i := 0) (by decide) (by decide) (by decide)
  exact ⟨a.trans (congrArg image (by decide)), b.trans (congrArg image (by decide)),
    c.trans (congrArg image (by decide))⟩

end Shape
end AsIf.Machine.Lines.Contiguous
