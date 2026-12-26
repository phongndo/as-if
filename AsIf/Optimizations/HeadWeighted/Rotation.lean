import AsIf.Optimizations.HeadWeighted.Cost

/-!
Cyclic search for a single hidden item (Condon et al., 2009, as stated
in Bui, Lidbetter and Lin, Theorem 4, arXiv:2306.10908). Start at each row
with mass equal to its price. Whatever the target, the weighted total of
the costs through the target is the same triangular sum.

The winner problem can have no target or several. Later modules use the
identity for one arbitrary strong rival and treat the no-hit case separately.
-/

namespace AsIf.Head.Box.Index.Weighted

def through (c : Prices) (j : Nat) : List Nat → Nat
  | [] => 0
  | i :: rows => c i + if i = j then 0 else through c j rows

/-- Start once in each position of `front`. The next positions are those
of the remaining suffix, then `back`, then the already tried starts. -/
def spin (c : Prices) (f : List Nat → Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: rows, back =>
    c i * f (i :: (rows ++ back)) + spin c f rows (back ++ [i])

namespace spin

variable {c : Prices} {xs ys : List Nat} {j : Nat} {f g : List Nat → Nat}

theorem append (c : Prices) (f : List Nat → Nat) (xs ys zs : List Nat) :
    spin c f (xs ++ ys) zs = spin c f xs (ys ++ zs) + spin c f ys (zs ++ xs) := by
  induction xs generalizing zs with
  | nil => simp [spin]
  | cons i xs ih =>
    rw [List.cons_append, spin, ih, spin]
    simp [List.append_assoc, Nat.add_assoc]

theorem rotate (c : Prices) (f : List Nat → Nat) (xs ys : List Nat) :
    spin c f (xs ++ ys) [] = spin c f (ys ++ xs) [] := by
  simp only [append, List.append_nil, List.nil_append, Nat.add_comm]

theorem constant (c : Prices) (k : Nat) (xs ys : List Nat) :
    spin c (fun _ => k) xs ys = bill c xs * k := by
  induction xs generalizing ys with
  | nil => simp [spin, bill]
  | cons i xs ih => rw [spin, bill, ih, Nat.add_mul]

private theorem last (j : Nat) (c : Prices) (xs ys : List Nat) (fresh : j ∉ xs) :
    through c j (xs ++ j :: ys) = bill c xs + c j := by
  induction xs with
  | nil => simp [through, bill]
  | cons i xs ih =>
    simp only [List.mem_cons, not_or] at fresh
    rw [List.cons_append, through, ite_eq_right (Ne.symm fresh.1), ih fresh.2,
      bill, Nat.add_assoc]

private theorem suffixes (j : Nat) (c : Prices) (xs ys : List Nat) (fresh : j ∉ xs) :
    spin c (through c j) xs (j :: ys) = triangle c xs + bill c xs * c j := by
  induction xs generalizing ys with
  | nil => simp [triangle, spin, bill]
  | cons i xs ih =>
    obtain ⟨ne, rest⟩ := (show j ≠ i ∧ j ∉ xs by simpa using fresh)
    rw [spin, through, ite_eq_right (Ne.symm ne), last _ _ _ _ rest, List.cons_append,
      ih _ rest, triangle, bill]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

/-- The total does not depend on the identity of the target. -/
theorem equal (c : Prices) (nd : xs.Nodup) (mem : j ∈ xs) :
    spin c (through c j) xs [] = triangle c xs := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem mem
  have p : (as ++ j :: bs).Perm (j :: (bs ++ as)) := List.perm_append_comm
  have fresh := (List.nodup_cons.mp (p.nodup nd)).1
  rw [rotate, triangle_perm c p, List.cons_append, spin, through, ite_eq_left rfl,
    List.nil_append, suffixes _ _ _ _ fresh, triangle]
  simp only [Nat.add_zero, Nat.mul_add, Nat.mul_comm]
  omega

end spin

end AsIf.Head.Box.Index.Weighted
