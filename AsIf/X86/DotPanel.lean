import AsIf.X86.DotTile
import AsIf.X86.Store

/-!
The outer 4×2 loops of experiments/matrix/product.c, at source level.
Use the decoded function as the call semantics. Calls share ordinary
byte-addressed memory and the output can have any initial contents.
In an odd final group the caller backs up one column, calls the whole
tile, and stores only the upper four lanes.
-/

namespace AsIf.X86.Dot.Panel

structure Shape where
  m : Nat
  n : Nat
  steps : Nat
  dst : Nat

def height (d : Shape) := if 64*d.steps ≤ 1024 then 16 else 8
def address (d : Shape) (i j : Nat) := d.dst + 4*(d.m*j+i)
def limit (d : Shape) := d.dst + 4*(d.m*d.n)

structure Tile where
  i : Nat
  j : Nat
  deriving DecidableEq, Repr

def start (d : Shape) (t : Tile) := if t.j+2 ≤ d.n then t.j else d.n-2

def schedule (d : Shape) : List Tile :=
  let p := height d
  (List.range ((d.m+p-1)/p)).flatMap fun h =>
    (List.range ((d.n+1)/2)).flatMap fun j =>
      (List.range ((min p (d.m-h*p))/4)).map fun i => ⟨h*p+4*i, 2*j⟩

def Valid (d : Shape) (t : Tile) :=
  t.i % 4 = 0 ∧ t.i+4 ≤ d.m ∧ t.j % 2 = 0 ∧ t.j < d.n

variable {d : Shape} {s : State} {t : Tile} {i j : Nat}

theorem scheduled : t ∈ schedule d ↔ Valid d t := by
  cases t with
  | mk i j =>
    simp only [schedule, List.mem_flatMap, List.mem_map, List.mem_range, Tile.mk.injEq, Valid]
    constructor
    · rintro ⟨h, _, col, hc, row, hr, ei, ej⟩
      by_cases small : 64*d.steps ≤ 1024 <;> simp only [height, small, ↓reduceIte] at hr ei <;> omega
    · intro h
      refine ⟨i / height d, ?_, j / 2, by omega, (i % height d) / 4, ?_, ?_, by omega⟩ <;>
        unfold height <;> split <;> omega

theorem unique (d : Shape) : (schedule d).Nodup := by
  unfold schedule
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro p _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      apply List.nodup_range.imp
      intro i k h eq
      simp only [Tile.mk.injEq] at eq
      omega
    · apply List.nodup_range.imp
      intro a b ne x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      simp only [ne_eq, Tile.mk.injEq]
      omega
  · apply List.nodup_range.imp
    intro a b ne x hx y hy
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
    obtain ⟨_, _, i, hi, rfl⟩ := hx
    obtain ⟨_, _, k, hk, rfl⟩ := hy
    simp only [ne_eq, Tile.mk.injEq]
    by_cases small : 64*d.steps ≤ 1024 <;>
      simp only [height, small, ↓reduceIte] at hi hk ⊢ <;> omega

/-- Compare with a row-major enumeration to count all calls, including
the one that recomputes a column at each odd tail. -/
theorem length (d : Shape) : (schedule d).length = d.m/4 * ((d.n+1)/2) := by
  let grid := (List.range (d.m/4)).flatMap fun i =>
    (List.range ((d.n+1)/2)).map fun j => Tile.mk (4*i) (2*j)
  have distinct : grid.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      apply List.nodup_range.imp
      intro a b ne eq
      simp only [Tile.mk.injEq] at eq
      omega
    · apply List.nodup_range.imp
      intro a b ne x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      simp only [ne_eq, Tile.mk.injEq]
      omega
  have perm : (schedule d).Perm grid := by
    apply (List.perm_ext_iff_of_nodup (unique d) distinct).mpr
    rintro ⟨i,j⟩
    simp only [scheduled, Valid, grid, List.mem_flatMap, List.mem_range, List.mem_map, Tile.mk.injEq]
    constructor
    · intro h
      exact ⟨i/4, by omega, j/2, by omega, by omega, by omega⟩
    · rintro ⟨a, ha, b, hb, e, f⟩
      omega
  rw [perm.length_eq]
  simp [grid, List.length_flatMap, List.map_const', List.sum_replicate_nat]

def Writes (d : Shape) (t : Tile) (i j : Nat) : Prop :=
  t.i ≤ i ∧ i < t.i+4 ∧
    ((start d t = t.j ∧ j = start d t) ∨ j = start d t+1)

def owner (i j : Nat) : Tile := ⟨4*(i/4), 2*(j/2)⟩

theorem owner_mem (rows : d.m % 4 = 0) (hi : i < d.m) (hj : j < d.n) :
    owner i j ∈ schedule d := by
  rw [scheduled]
  unfold Valid owner
  dsimp
  omega

theorem writes_iff (cols : 2 ≤ d.n) (v : Valid d t) (hj : j < d.n) :
    Writes d t i j ↔ t = owner i j := by
  cases t
  simp only [Writes, start, owner, Tile.mk.injEq, Valid] at *
  split <;> omega

theorem cols_fit (cols : 2 ≤ d.n) (t : Tile) : start d t + 2 ≤ d.n := by
  unfold start
  split <;> omega

def lanes (d : Shape) (t : Tile) : List Nat :=
  (List.range 8).filter (fun l => decide (start d t = t.j ∨ 4 ≤ l))

theorem lanes_unique (d : Shape) (t : Tile) : (lanes d t).Nodup :=
  (List.nodup_range (n := 8)).filter _

def slot (d : Shape) (t : Tile) (l : Nat) :=
  address d (t.i+l%4) (start d t+l/4)

def lane (d : Shape) (t : Tile) (i j : Nat) := i-t.i + 4*(j-start d t)

theorem bounded (hi : i < d.m) (hj : j < d.n) :
    d.dst ≤ address d i j ∧ address d i j+4 ≤ limit d := by
  have := Nat.mul_le_mul_left d.m (show j+1 ≤ d.n from hj)
  rw [Nat.mul_succ] at this
  unfold address limit
  omega

private theorem injective {a b : Nat} (hi : i < d.m) (ha : a < d.m)
    (eq : address d i j = address d a b) : i = a ∧ j = b := by
  unfold address at eq
  have : j = b := by
    rcases Nat.lt_trichotomy j b with e|e|e
    · have := Nat.mul_le_mul_left d.m (show j+1 ≤ b from e)
      rw [Nat.mul_succ] at this
      omega
    · exact e
    · have := Nat.mul_le_mul_left d.m (show b+1 ≤ j from e)
      rw [Nat.mul_succ] at this
      omega
  subst b
  exact ⟨by omega, rfl⟩

theorem lane_fit (h : Writes d t i j) :
    lane d t i j ∈ lanes d t ∧ slot d t (lane d t i j) = address d i j := by
  unfold Writes at h
  simp only [lanes, List.mem_filter, List.mem_range, decide_eq_true_eq, slot, lane]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  congr 1 <;> omega

theorem lane_hit (v : Valid d t) (hi : i < d.m) {l : Nat} (hl : l ∈ lanes d t)
    (eq : slot d t l = address d i j) : Writes d t i j ∧ l = lane d t i j := by
  simp only [lanes, List.mem_filter, List.mem_range, decide_eq_true_eq] at hl
  have ⟨a, b⟩ := injective (i := t.i+l%4) (by have := v.2.1; omega) hi eq
  unfold Writes lane
  omega

/-- `unique` excludes repeated calls. This equation identifies the sole
tile and lane allowed to write a particular result. -/
theorem writer (rows : d.m % 4 = 0) (cols : 2 ≤ d.n) (hi : i < d.m) (hj : j < d.n)
    (t : Tile) (l : Nat) :
    (t ∈ schedule d ∧ l ∈ lanes d t ∧ slot d t l = address d i j) ↔
    (t = owner i j ∧ l = lane d t i j) := by
  constructor
  · rintro ⟨ht, hl, eq⟩
    have v := scheduled.mp ht
    have ⟨w, e⟩ := lane_hit v hi hl eq
    exact ⟨(writes_iff cols v hj).mp w, e⟩
  · rintro ⟨rfl, rfl⟩
    have ht := owner_mem rows hi hj
    exact ⟨ht, lane_fit ((writes_iff cols (scheduled.mp ht) hj).mpr rfl)⟩

theorem store_bound (v : Valid d t) (cols : 2 ≤ d.n) {l : Nat} (hl : l ∈ lanes d t) :
    d.dst ≤ slot d t l ∧ slot d t l+4 ≤ limit d := by
  have low := v.2.1
  have high := cols_fit cols t
  have lt := List.mem_range.mp (List.mem_filter.mp hl).1
  exact bounded (i := t.i+l%4) (j := start d t+l/4) (d := d) (by omega) (by omega)

/- Model each four-lane store as four disjoint little-endian word writes. -/
def save (d : Shape) (t : Tile) (z : Vec) (m : Memory) (ls : List Nat) :=
  ls.foldl (fun a l => storeLE a (slot d t l) (z l).toNat 4) m

theorem save_congr {x y : Vec} (m : Memory) (ls : List Nat)
    (eq : ∀ l ∈ ls, x l = y l) : save d t x m ls = save d t y m ls := by
  induction ls generalizing m with
  | nil => rfl
  | cons l ls ih =>
    simp only [save, List.foldl_cons, eq l (by simp)]
    exact ih _ (fun i hi => eq i (by simp [hi]))

private theorem save_frame (z : Vec) (m : Memory) (ls : List Nat) {a : Nat}
    (outside : ∀ l ∈ ls, a < slot d t l ∨ slot d t l+4 ≤ a) :
    save d t z m ls a = m a := by
  induction ls generalizing m with
  | nil => rfl
  | cons l ls ih =>
    rw [save, List.foldl_cons, ← save, ih _ (fun i hi => outside i (by simp [hi])),
      storeLE_frame _ _ _ _ _ (outside l (by simp))]

private theorem save_read (z : Vec) (m : Memory) (ls : List Nat) (x : DWord)
    (same : ∀ l ∈ ls, slot d t l = address d i j → z l = x)
    (source : readD m (address d i j) = x ∨ ∃ l ∈ ls, slot d t l = address d i j) :
    readD (save d t z m ls) (address d i j) = x := by
  induction ls generalizing m with
  | nil => simpa [save] using source
  | cons l ls ih =>
    rw [save, List.foldl_cons, ← save]
    apply ih _ (fun k hk => same k (by simp [hk]))
    by_cases eq : slot d t l = address d i j
    · left
      rw [eq, readD, readLE_storeLE _ _ _ _ (z l).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact same l (by simp) eq
    rcases source with orig|⟨k, hk, sameAddr⟩
    · left
      rw [readD, readLE_agree (t := m) (by
        intro a lo up
        apply storeLE_frame
        unfold slot address at *
        omega)]
      exact orig
    · right
      refine ⟨k, ?_, sameAddr⟩
      rcases List.mem_cons.mp hk with rfl|h
      · contradiction
      · exact h

def Outside (d : Shape) (a : Nat) := a < d.dst ∨ limit d ≤ a

theorem frame (v : Valid d t) (cols : 2 ≤ d.n) (z : Vec) (m : Memory) (a : Nat)
    (ha : Outside d a) : save d t z m (lanes d t) a = m a := by
  apply save_frame
  intro l hl
  have := store_bound v cols hl
  unfold Outside at ha
  omega

theorem read (v : Valid d t) (cols : 2 ≤ d.n) (z : Vec) (m : Memory)
    (hi : i < d.m) (hj : j < d.n) :
    readD (save d t z m (lanes d t)) (address d i j) =
      if t = owner i j then z (lane d t i j) else readD m (address d i j) := by
  apply save_read
  · intro l hl eq
    have ⟨h, e⟩ := lane_hit v hi hl eq
    rw [ite_eq_left ((writes_iff cols v hj).mp h), e]
  · split
    · rename_i e
      exact .inr ⟨_, lane_fit ((writes_iff cols v hj).mpr e)⟩
    · exact .inl rfl

end AsIf.X86.Dot.Panel
