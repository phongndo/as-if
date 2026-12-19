import AsIf.X86.FixedProduct

/-!
Partition a matrix into contiguous ranges of complete tile rows. A
worker's panels are relative to its own range. Loads in a partial
column group can overlap the preceding group, while each output byte
has one owner. There is no partition of the reduction dimension.
-/

namespace AsIf.X86.Dot.Fixed.Product.Workers

open Panel (Shape Tile Index grid address limit)

def cut (d : Shape) (a : Layout) (n j : Nat) := d.m / a.m * j / n

def localShape (d : Shape) (a : Layout) (n j : Nat) : Shape :=
  { d with m := (cut d a n (j+1) - cut d a n j)*a.m }

def shift (k : Nat) (t : Tile) : Tile := ⟨k+t.i, t.j⟩

/-- Worker `j` in a team of size `n`, with `p` tile rows per panel.
Only the schedule is local. Addresses and column pitch remain global. -/
def job (d : Shape) (a : Layout) (p n j : Nat) : List Tile :=
  (schedule (localShape d a n j) a p).map (shift (cut d a n j))

def team (d : Shape) (a : Layout) (p n : Nat) : List Tile :=
  (List.range n).flatMap (job d a p n)

variable {d : Shape} {a : Layout} {p n j k : Nat} {t u : Tile}

theorem increasing (d : Shape) (a : Layout) (n : Nat) (le : j ≤ k) :
    cut d a n j ≤ cut d a n k :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ le)

theorem last (d : Shape) (a : Layout) (hn : 0 < n) : cut d a n n = d.m/a.m :=
  Nat.mul_div_cancel _ hn

theorem member (hp : 0 < p) (ok : a.Valid) :
    t ∈ job d a p n j ↔
      cut d a n j ≤ t.i ∧ t.i < cut d a n (j+1) ∧ t.j*a.n < d.n := by
  obtain ⟨hr, hc⟩ := inputs_pos ok
  rw [job, List.mem_map]
  simp only [scheduled hp hc, Valid, localShape, Nat.mul_div_cancel _ hr]
  constructor
  · rintro ⟨u, ⟨b, col⟩, rfl⟩
    exact ⟨Nat.le_add_right _ _, by dsimp [shift]; omega, col⟩
  · rintro ⟨lo, hi, col⟩
    exact ⟨⟨t.i - cut d a n j, t.j⟩, ⟨by dsimp; omega, col⟩,
      by simp [shift, Nat.add_sub_of_le lo]⟩

theorem valid (hp : 0 < p) (ok : a.Valid) (hj : j < n) (ht : t ∈ job d a p n j) :
    Valid d a t := by
  have ⟨_, hi, col⟩ := (member hp ok).mp ht
  have le := increasing d a n (show j+1 ≤ n from hj)
  rw [last d a (by omega : 0 < n)] at le
  exact ⟨Nat.lt_of_lt_of_le hi le, col⟩

theorem worker_unique (hp : 0 < p) (ok : a.Valid)
    (hj : t ∈ job d a p n j) (hk : t ∈ job d a p n k) : j = k := by
  have a₁ := (member hp ok).mp hj
  have a₂ := (member hp ok).mp hk
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · have := increasing d a n (show j+1 ≤ k from lt)
    omega
  · exact eq
  · have := increasing d a n (show k+1 ≤ j from gt)
    omega

theorem distinct (hp : 0 < p) (ok : a.Valid) (d : Shape) (n : Nat) :
    (team d a p n).Nodup := by
  rw [team, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro j _
    rw [job, List.pairwise_map]
    apply (unique hp _ _).imp
    rintro ⟨x,y⟩ ⟨u,v⟩ ne eq
    simp [shift] at eq
    exact ne (by rw [eq.1, eq.2])
  · apply List.nodup_range.imp
    rintro i j ne x hx y hy rfl
    exact ne (worker_unique hp ok hx hy)

private theorem first_workers (hp : 0 < p) (ok : a.Valid) (k : Nat) :
    t ∈ (List.range k).flatMap (job d a p n) ↔
      t.i < cut d a n k ∧ t.j*a.n < d.n := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.mem_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, member hp ok]
    have := increasing d a n (Nat.le_succ k)
    simp only [Nat.succ_eq_add_one] at this ⊢
    omega

theorem partition (hp : 0 < p) (hn : 0 < n) (ok : a.Valid) (d : Shape) :
    (team d a p n).Perm (schedule d a p) := by
  apply (List.perm_ext_iff_of_nodup (distinct hp ok d n) (unique hp d a)).mpr
  intro x
  rw [team, first_workers hp ok, last d a hn, scheduled hp (inputs_pos ok).2, Valid]

abbrev Store := Tile × Nat

def writes (d : Shape) (a : Layout) (ts : List Tile) : List Store :=
  ts.flatMap fun tile => (lanes d a tile).map (Prod.mk tile)

def index (d : Shape) (a : Layout) (w : Store) := dest d a w.1 w.2

theorem writes_iff {l : Nat} {ts : List Tile} :
    (t,l) ∈ writes d a ts ↔ t ∈ ts ∧ l ∈ lanes d a t := by
  simp [writes]

theorem covered (hp : 0 < p) (hn : 0 < n) (ok : a.Valid)
    (rows : d.m % a.m = 0) (cols : a.n ≤ d.n) {xs : List Store}
    (order : xs.Perm (writes d a (team d a p n))) :
    (xs.map (index d a)).Perm (grid d) := by
  apply (order.map _).trans
  have same (ts : List Tile) :
      (writes d a ts).map (index d a) = ts.flatMap (cells d a) := by
    simp [writes, List.map_flatMap, List.map_map, Function.comp_def, index]
    rfl
  rw [same]
  exact ((partition hp hn ok d).flatMap_right _).trans (calls_grid hp ok rows cols)

/-- Two different stores cannot overlap even at one byte. This also
handles two lanes of the same tile. -/
theorem one_writer (ok : a.Valid) (cols : a.n ≤ d.n) (ht : Valid d a t) (hu : Valid d a u)
    {l r b : Nat} (hl : l ∈ lanes d a t) (hr : r ∈ lanes d a u)
    (x : slot d a t l ≤ b ∧ b < slot d a t l+4)
    (y : slot d a u r ≤ b ∧ b < slot d a u r+4) : t = u ∧ l = r := by
  have e : slot d a t l = slot d a u r := by unfold slot address at *; omega
  have left := inverse ok cols ht hl
  have right := inverse ok cols hu hr
  have ij := Panel.injective left.1 right.1 e
  have same : dest d a t l = dest d a u r := Prod.ext ij.1 ij.2
  rw [same] at left
  exact ⟨left.2.2.1.symm.trans right.2.2.1, left.2.2.2.symm.trans right.2.2.2⟩

theorem exclusive (hp : 0 < p) (ok : a.Valid) (cols : a.n ≤ d.n)
    (hj : j < n) (hk : k < n) (ht : t ∈ job d a p n j) (hu : u ∈ job d a p n k)
    {l r b : Nat} (hl : l ∈ lanes d a t) (hr : r ∈ lanes d a u)
    (x : slot d a t l ≤ b ∧ b < slot d a t l+4)
    (y : slot d a u r ≤ b ∧ b < slot d a u r+4) : j = k ∧ t = u ∧ l = r := by
  have same := one_writer ok cols (valid hp ok hj ht) (valid hp ok hk hu) hl hr x y
  exact ⟨worker_unique hp ok ht (same.1.symm ▸ hu), same⟩

end AsIf.X86.Dot.Fixed.Product.Workers
