import AsIf.X86.FixedTile
import AsIf.X86.PanelGrid

/-!
Group the rows of a matrix product into panels of p tiles each. For
a partial column group, move the start back so that the loads still
cover a whole tile, and store only the suffix owned by that group.
All indices in `schedule` are in units of tiles.
-/

namespace AsIf.X86.Dot.Fixed.Product

open Panel (Shape Tile Index grid)

def groups (x w : Nat) := (x+w-1)/w

private theorem in_groups {x w i : Nat} (hw : 0 < w) : i < groups x w ↔ i*w < x := by
  rw [groups, Nat.lt_div_iff_mul_lt hw]
  omega

def schedule (d : Shape) (a : Layout) (p : Nat) : List Tile :=
  let units := d.m / a.m
  (List.range (groups units p)).flatMap fun h =>
    (List.range (groups d.n a.n)).flatMap fun j =>
      (List.range (min p (units-h*p))).map fun i => ⟨h*p+i, j⟩

def Valid (d : Shape) (a : Layout) (t : Tile) : Prop :=
  t.i < d.m / a.m ∧ t.j*a.n < d.n

variable {d : Shape} {a : Layout} {p i j l : Nat} {t : Tile}

theorem scheduled (hp : 0 < p) (hc : 0 < a.n) :
    t ∈ schedule d a p ↔ Valid d a t := by
  cases t with
  | mk u v =>
    simp only [schedule, List.mem_flatMap, List.mem_map, List.mem_range, Tile.mk.injEq,
      Valid, in_groups hp, in_groups hc]
    constructor
    · rintro ⟨h, _, q, hq, r, hr, eq, rfl⟩
      exact ⟨by omega, hq⟩
    · rintro ⟨hu, hv⟩
      have := Nat.div_mul_le_self u p
      have := Nat.mod_lt u hp
      have e : u/p*p+u%p = u := by rw [Nat.mul_comm, Nat.div_add_mod]
      exact ⟨u/p, by omega, v, hv, u%p, by omega, e, rfl⟩

theorem unique (hp : 0 < p) (d : Shape) (a : Layout) : (schedule d a p).Nodup := by
  unfold schedule
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro h _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      apply List.nodup_range.imp
      intro i k ne eq
      exact ne (Nat.add_left_cancel (congrArg Tile.i eq))
    · apply List.nodup_range.imp
      intro i j ne x hx y hy eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Tile.j eq)
  · apply List.nodup_range.imp
    intro i j ne x hx y hy eq
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
    obtain ⟨_, _, u, hu, rfl⟩ := hx
    obtain ⟨_, _, v, hv, rfl⟩ := hy
    have e := congrArg (fun t : Tile => t.i/p) eq
    dsimp at e
    rw [Nat.mul_comm i, Nat.mul_comm j, Nat.mul_add_div hp, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (show u < p by omega), Nat.div_eq_of_lt (show v < p by omega)] at e
    exact ne e

theorem tile_count (hp : 0 < p) (hc : 0 < a.n) (d : Shape) :
    (schedule d a p).length = d.m/a.m * groups d.n a.n := by
  let grid := (List.range (d.m/a.m)).flatMap fun i =>
    (List.range (groups d.n a.n)).map fun j => Tile.mk i j
  have distinct : grid.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact List.nodup_range.imp (fun ne e => ne (congrArg Tile.j e))
    · apply List.nodup_range.imp
      intro i j ne x hx y hy eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Tile.i eq)
  have perm : (schedule d a p).Perm grid := by
    apply (List.perm_ext_iff_of_nodup (unique hp d a) distinct).mpr
    rintro ⟨i,j⟩
    simp [scheduled hp hc, Valid, grid, in_groups hc]
  rw [perm.length_eq]
  simp [grid, List.length_flatMap, List.map_const', List.sum_replicate_nat]

def rowBase (a : Layout) (t : Tile) := t.i*a.m
def colBase (d : Shape) (a : Layout) (t : Tile) := min (t.j*a.n) (d.n-a.n)

def lanes (d : Shape) (a : Layout) (t : Tile) :=
  (List.range a.size).filter fun l => decide (t.j*a.n ≤ colBase d a t+l/a.m)

def dest (d : Shape) (a : Layout) (t : Tile) (l : Nat) : Index :=
  (rowBase a t + l%a.m, colBase d a t + l/a.m)

def owner (a : Layout) (i j : Nat) : Tile := ⟨i/a.m, j/a.n⟩
def lane (d : Shape) (a : Layout) (i j : Nat) :=
  a.m*(j-colBase d a (owner a i j)) + i%a.m

theorem fit (cols : a.n ≤ d.n) (v : Valid d a t) :
    rowBase a t + a.m ≤ d.m ∧ colBase d a t + a.n ≤ d.n := by
  have hr : 0 < a.m := by
    have := v.1
    by_cases h : a.m = 0
    · simp [h] at this
    omega
  have := (Nat.le_div_iff_mul_le hr).mp (show t.i+1 ≤ d.m/a.m from v.1)
  rw [Nat.succ_mul] at this
  exact ⟨this, by unfold colBase; omega⟩

theorem inputs_pos (h : a.Valid) : 0 < a.m ∧ 0 < a.n := by
  have hn : a.size ≠ 0 := by have := h.1; omega
  constructor <;> apply Nat.pos_of_ne_zero <;> intro eq <;> simp [Layout.size, eq] at hn

theorem owner_mem (hp : 0 < p) (ok : a.Valid) (rows : d.m % a.m = 0)
    (hi : i < d.m) (hj : j < d.n) : owner a i j ∈ schedule d a p := by
  obtain ⟨hr, hc⟩ := inputs_pos ok
  rw [scheduled hp hc, Valid]
  refine ⟨(Nat.div_lt_iff_lt_mul hr).mpr ?_, Nat.lt_of_le_of_lt (Nat.div_mul_le_self j a.n) hj⟩
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero rows)]
  exact hi

theorem inverse (ok : a.Valid) (cols : a.n ≤ d.n) (v : Valid d a t)
    (hl : l ∈ lanes d a t) :
    let u := dest d a t l
    u.1 < d.m ∧ u.2 < d.n ∧ owner a u.1 u.2 = t ∧ lane d a u.1 u.2 = l := by
  have ⟨hr, _⟩ := inputs_pos ok
  obtain ⟨hle, lower⟩ := List.mem_filter.mp hl
  have hm := Nat.mod_lt l hr
  have hn : l/a.m < a.n := (Nat.div_lt_iff_lt_mul hr).mpr
    (by rw [Nat.mul_comm]; exact List.mem_range.mp hle)
  have ⟨rows, high⟩ := fit cols v
  have left : (rowBase a t + l%a.m)/a.m = t.i := by
    rw [rowBase, Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hm, Nat.add_zero]
  have right : (colBase d a t + l/a.m)/a.n = t.j := by
    apply Nat.div_eq_of_lt_le (of_decide_eq_true lower)
    rw [Nat.succ_mul]
    unfold colBase
    omega
  dsimp only [dest, lane, owner]
  rw [left, right]
  refine ⟨by omega, by omega, rfl, ?_⟩
  change a.m*(colBase d a t + l/a.m - colBase d a t) + (t.i*a.m+l%a.m)%a.m = _
  rw [Nat.add_sub_cancel_left, Nat.add_comm (t.i*a.m), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hm, Nat.div_add_mod]

theorem allocated (ok : a.Valid) (cols : a.n ≤ d.n) (hj : j < d.n) (i : Nat) :
    lane d a i j ∈ lanes d a (owner a i j) ∧
      dest d a (owner a i j) (lane d a i j) = (i,j) := by
  have ⟨hr,hc⟩ := inputs_pos ok
  have left := Nat.div_mul_le_self j a.n
  have right : j < j/a.n*a.n+a.n := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  have low : colBase d a (owner a i j) ≤ j := Nat.le_trans (Nat.min_le_left ..) left
  have hq : j-colBase d a (owner a i j) < a.n := by
    simp only [colBase, owner]
    omega
  have rem := Nat.mod_lt i hr
  have div : lane d a i j / a.m = j-colBase d a (owner a i j) := by
    rw [lane, Nat.mul_add_div hr, Nat.div_eq_of_lt rem, Nat.add_zero]
  have mod : lane d a i j % a.m = i%a.m := by
    rw [lane, Nat.mul_add_mod, Nat.mod_eq_of_lt rem]
  constructor
  · rw [lanes, List.mem_filter, List.mem_range, decide_eq_true_eq, Layout.size,
      Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hr, div, Nat.add_sub_of_le low]
    exact ⟨hq, left⟩
  · rw [dest, div, mod, Nat.add_sub_of_le low]
    simp only [rowBase, owner, Nat.mul_comm (i/a.m), Nat.div_add_mod]

theorem writer (hp : 0 < p) (ok : a.Valid) (rows : d.m % a.m = 0) (cols : a.n ≤ d.n)
    (hi : i < d.m) (hj : j < d.n) (t : Tile) (l : Nat) :
    (t ∈ schedule d a p ∧ l ∈ lanes d a t ∧ dest d a t l = (i,j)) ↔
    (t = owner a i j ∧ l = lane d a i j) := by
  constructor
  · rintro ⟨ht,hl,hit⟩
    have e := inverse ok cols ((scheduled hp (inputs_pos ok).2).mp ht) hl
    rw [hit] at e
    exact ⟨e.2.2.1.symm, e.2.2.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨owner_mem hp ok rows hi hj, allocated ok cols hj i⟩

def cells (d : Shape) (a : Layout) (t : Tile) := (lanes d a t).map (dest d a t)
def calls (d : Shape) (a : Layout) (p : Nat) := (schedule d a p).flatMap (cells d a)

theorem calls_grid (hp : 0 < p) (ok : a.Valid) (rows : d.m % a.m = 0) (cols : a.n ≤ d.n) :
    (calls d a p).Perm (grid d) := by
  have inv (t) (ht : t ∈ schedule d a p) (l) (hl : l ∈ lanes d a t) :=
    inverse ok cols ((scheduled hp (inputs_pos ok).2).mp ht) hl
  have first : (calls d a p).Nodup := by
    rw [calls, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro t ht
      rw [cells, List.pairwise_map]
      apply ((List.nodup_range (n := a.size)).filter _).imp_of_mem
      intro i j hi hj ne e
      have left := (inv t ht i hi).2.2.2
      rw [e] at left
      exact ne (left.symm.trans (inv t ht j hj).2.2.2)
    · apply (unique hp d a).imp_of_mem
      intro x y hx hy ne u hu v hv e
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      have left := (inv x hx i hi).2.2.1
      rw [e] at left
      exact ne (left.symm.trans (inv y hy j hj).2.2.1)
  have second : (grid d).Nodup := by
    rw [grid, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      exact List.nodup_range.imp (fun ne e => ne (congrArg Prod.fst e))
    · apply List.nodup_range.imp
      intro i j ne x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.snd e)
  apply (List.perm_ext_iff_of_nodup first second).mpr
  rintro ⟨i,j⟩
  simp only [calls, cells, grid, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, l, hl, eq⟩
    have b := inv t ht l hl
    rw [eq] at b
    exact ⟨j, b.2.1, i, b.1, rfl, rfl⟩
  · rintro ⟨j', hj, i', hi, eq, eq'⟩
    subst i' j'
    exact ⟨_, owner_mem hp ok rows hi hj, _, allocated ok cols hj i⟩

end AsIf.X86.Dot.Fixed.Product
