import AsIf.Semantics.CyclicRows

/-!
Instead of querying a hidden decision, the sender can save the parity
of a whole block. It need not predict which position a reply will leave
ambiguous. Read the parity after the images so that none of the queries
can use its value.
-/

namespace AsIf.Observation.Carry.Cyclic

variable {n m M d b k : Nat} {p r : Schedule} {L : List Nat}

def parity (xs : List (Fin n)) (p : Schedule) : Bool :=
  xs.foldr (fun i acc => profile n p i ^^ acc) false

private theorem agree {xs : List (Fin n)}
    (eq : ∀ i ∈ xs, profile n p i = profile n r i) : parity xs p = parity xs r := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head := eq a List.mem_cons_self
    have tail := ih (fun i mem => eq i (List.mem_cons_of_mem a mem))
    change (profile n p a ^^ parity xs p) = (profile n r a ^^ parity xs r)
    rw [head,tail]

private theorem parity_diff {xs : List (Fin n)} (nd : xs.Nodup) {i : Fin n}
    (mem : i ∈ xs) (diff : profile n p i ≠ profile n r i)
    (only : ∀ j ∈ xs, profile n p j ≠ profile n r j → i = j) :
    parity xs p ≠ parity xs r := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    have apart := List.nodup_cons.mp nd
    change (profile n p a ^^ parity xs p) ≠ (profile n r a ^^ parity xs r)
    rcases List.mem_cons.mp mem with eq | rest
    · subst a
      have tail : parity xs p = parity xs r := by
        apply agree
        intro j hj
        apply Classical.byContradiction
        intro h
        have := only j (List.mem_cons_of_mem _ hj) h
        exact apart.1 (this.symm ▸ hj)
      rw [tail]
      cases parity xs r <;> simpa using diff
    · have tail := ih apart.2 rest
        (fun j hj => only j (List.mem_cons_of_mem _ hj))
      have head : profile n p a = profile n r a := by
        apply Classical.byContradiction
        intro h
        exact apart.1 ((only a List.mem_cons_self h) ▸ rest)
      rw [head]
      cases profile n r a <;> simpa using tail

/-- Blocks are numbered from zero. Save b parity bits for blocks
k+1 through k+b. Block zero cannot have a collision. -/
def checkBits (L : List Nat) (n M k b : Nat) (p : Schedule) (t : Fin b) : Fin 2 :=
  let xs := (List.finRange n).filter fun j => rank L j.val / M == k+1+t.val
  if parity xs p then 1 else 0

def message (L : List Nat) (n M k b : Nat) (p : Schedule) : Fin (2^b) :=
  ⟨pack (checkBits L n M k b p), pack_bound _⟩

theorem parity_separates {i : Fin n} (pos : 0 < m)
    (given : known n L p r) (replied : replies L pos n d p = replies L pos n d r)
    (diff : profile n p i ≠ profile n r i) (lt : k < rank L i.val / m^d)
    (bound : rank L i.val / m^d < k+1+b) :
    message L n (m^d) k b p ≠ message L n (m^d) k b r := by
  intro eq
  let t : Fin b := ⟨rank L i.val / m^d - (k+1),by omega⟩
  have sum : k+1+t.val = rank L i.val / m^d := by simp [t]; omega
  have bits : checkBits L n (m^d) k b p t = checkBits L n (m^d) k b r t := by
    have plain := congrArg (fun z => unpack (by decide : 0 < 2) b z.val) eq
    simp only [message,unpack_pack] at plain
    exact congrFun plain t
  let xs := (List.finRange n).filter fun j => rank L j.val / m^d == k+1+t.val
  have mem : i ∈ xs := by simp [xs,sum]
  have only (j : Fin n) (h : j ∈ xs) (ne : profile n p j ≠ profile n r j) : i = j := by
    have block : rank L j.val / m^d = rank L i.val / m^d := by simpa [xs,sum] using h
    have ok := (replies_iff pos given).mp replied
    exact Fin.ext (same_block pos i.isLt j.isLt (ok i diff) (ok j ne) block.symm)
  have why : parity xs p ≠ parity xs r := parity_diff ((List.nodup_finRange n).filter _) mem diff only
  change (if parity xs p then (1 : Fin 2) else 0) = (if parity xs r then 1 else 0) at bits
  cases hp : parity xs p <;> cases hr : parity xs r <;> simp [hp,hr] at bits why

/-- Ask at most k pulses, all selected using only returned digits.
A fixed parity message handles every remaining ambiguous block. -/
theorem recover (pos : 0 < m) (fit : (available n L).length ≤ m^d * (1+k+b))
    (given : known n L p r) (replied : replies L pos n d p = replies L pos n d r)
    (answered : ∀ i ∈ pulses L k (replies L pos n d p), profile n p i = profile n r i)
    (saved : message L n (m^d) k b p = message L n (m^d) k b r) :
    profile n p = profile n r := by
  funext i
  apply Classical.byContradiction
  intro diff
  by_cases low : rank L i.val / m^d ≤ k
  · have h := (replies_iff pos given).mp replied i diff
    exact diff (answered i (by simp [pulses,h,low]))
  have bound := block_lt (Nat.pow_pos pos) fit (rank_bound L i.isLt)
  exact parity_separates pos given replied diff (by omega) (by omega) saved

end AsIf.Observation.Carry.Cyclic
