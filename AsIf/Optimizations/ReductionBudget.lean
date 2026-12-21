import AsIf.Optimizations.ReductionVerify

/-!
Accounting on the internal edges. An edge is exposed when both endpoints
branch in the selected leaves, meaning that the three incident subtrees
below the upper endpoint each contain a selected leaf. Even a query
returning the whole ordered induced tree cannot see a rotation about an
unexposed edge.
-/
namespace AsIf.Reduction.Tree

abbrev Support := Nat → Bool

def inner : Tree → Nat
  | tip _ => 0
  | join _ _ => 1

def edges : Tree → Nat
  | tip _ => 0
  | join a b => edges a + edges b + a.inner + b.inner

theorem edge_count (t : Tree) : t.edges = t.size - 2 ∧
    t.edges + t.inner = t.size - 1 := by
  induction t with
  | tip => simp [size, edges, inner]
  | join a b ha hb =>
    have l := a.positive
    have r := b.positive
    rw [edges, size, inner]
    omega

def branches (q : Support) : Tree → Nat
  | tip _ => 0
  | join a b => if 0 < a.active q ∧ 0 < b.active q then 1 else 0

def exposes (a b : Tree) (q : Support) :=
  if 0 < b.active q then a.branches q else 0

def charge (q : Support) : Tree → Nat
  | tip _ => 0
  | join a b => charge q a + charge q b + exposes a b q + exposes b a q

theorem capacity (q : Support) (t : Tree) :
    t.charge q ≤ t.active q - 2 ∧ t.charge q + t.branches q ≤ t.active q - 1 := by
  induction t with
  | tip => simp [charge, branches]
  | join a b ha hb =>
    rw [charge, active, branches, exposes, exposes]
    split <;> split <;> split <;> omega

def total (qs : List Support) (f : Support → Nat) := (qs.map f).sum

theorem total_add (qs : List Support) (f g : Support → Nat) :
    total qs (fun q => f q + g q) = total qs f + total qs g := by
  induction qs with
  | nil => rfl
  | cons q qs h =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, h]
    omega

theorem total_mono {qs : List Support} {f g : Support → Nat}
    (h : ∀ q ∈ qs, f q ≤ g q) : total qs f ≤ total qs g := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    exact Nat.add_le_add (h q List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem total_zero {qs : List Support} {f : Support → Nat} (h : total qs f = 0) :
    ∀ q ∈ qs, f q = 0 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have e : f q + total qs f = 0 := h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · omega
    · exact ih (by omega) i hm

def Paid (qs : List Support) : Tree → Prop
  | tip _ => True
  | join a b =>
    Paid qs a ∧ Paid qs b ∧
    a.inner ≤ total qs (exposes a b) ∧ b.inner ≤ total qs (exposes b a)

theorem budget {qs : List Support} {t : Tree} (h : t.Paid qs) :
    t.size - 2 ≤ total qs (fun q => t.active q - 2) := by
  suffices t.edges ≤ total qs (fun q => t.charge q) by
    rw [← (edge_count t).1]
    exact Nat.le_trans this (total_mono fun q _ => (capacity q t).1)
  induction t with
  | tip => exact Nat.zero_le _
  | join a b ha hb =>
    simp only [edges, charge, total_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ha h.1) (hb h.2.1)) h.2.2.1) h.2.2.2

theorem limited {qs : List Support} {t : Tree} {k : Nat}
    (h : ∀ q ∈ qs, t.active q ≤ k) :
    total qs (fun q => t.active q - 2) ≤ qs.length * (k - 2) := by
  induction qs with
  | nil => simp [total]
  | cons q qs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (Nat.sub_le_sub_right (h q List.mem_cons_self) 2)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

end AsIf.Reduction.Tree
