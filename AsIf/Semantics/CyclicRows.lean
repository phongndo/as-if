import AsIf.Semantics.DigitRows
import AsIf.Semantics.RowBudget

/-!
After d digit images row labels repeat with period M = m^d in the
rank of the row. A known decision in L does not advance the rank.
A decision remains hidden exactly when a fresh row would have
the same code as the preceding output. Two such decisions must be
at least M ranks apart. We can therefore ask for one bit per block
of M consecutive rows, or save one parity bit for the entire block.
-/

namespace AsIf.Observation.Carry.Cyclic

variable {m n d M i j : Nat} {p r : Schedule}

def planes (L : List Nat) (pos : 0 < m) (d : Nat) (t : Fin d) (j : Nat) : Fin m :=
  unpack pos d (rank L j % m^d) t

def replies (L : List Nat) (pos : 0 < m) (n d : Nat) (p : Schedule) :=
  results n copy (planes L pos d) p

/-- Only earlier output rows enter a query. Padding beyond n is immaterial. -/
def read (y : Fin d → Fin n → Fin m) (j : Nat) : Nat :=
  if h : j < n then pack (fun t => y t ⟨j,h⟩) else 0

variable {L : List Nat}

theorem read_eq (pos : 0 < m) (lt : j < n) :
    read (replies L pos n d p) j = rank L (source p j) % m^d := by
  simp only [read,dite_eq_left lt,replies,results,image,scan_copy,planes]
  exact pack_unpack pos (Nat.mod_lt _ (Nat.pow_pos pos))

def hidden (L : List Nat) (M : Nat) (y : Nat → Nat) : Nat → Bool
  | 0 => false
  | i+1 => decide (i+1 ∉ L ∧ y i = rank L (i+1) % M)

/-- Every subset of the hidden decisions can be changed independently,
and there is no other freedom in a profile with these replies. -/
theorem replies_iff (pos : 0 < m) (given : known n L p r) :
    replies L pos n d p = replies L pos n d r ↔ ∀ i : Fin n,
      profile n p i ≠ profile n r i →
      hidden L (m^d) (read (replies L pos n d p)) i = true := by
  constructor
  · intro eq i ne
    obtain ⟨_|i,hi⟩ := i
    · exact False.elim (ne rfl)
    have free : i+1 ∉ L := fun yes => ne (given ⟨i+1,hi⟩ yes).symm
    change p (i+1) ≠ r (i+1) at ne
    have same (t : Nat) (lt : t < n) : rank L (source p t) % m^d = rank L (source r t) % m^d := by
      rw [← read_eq pos lt,← read_eq pos lt,eq]
    have a := same i (by omega)
    have b := same (i+1) hi
    rw [source,source] at b
    simp only [hidden,decide_eq_true_eq,read_eq pos (show i < n by omega)]
    refine ⟨free,?_⟩
    cases hp : p (i+1) <;> cases hr : r (i+1) <;> simp [hp,hr] at ne b
    · exact b
    · exact a.trans b.symm
  · intro only
    funext t i
    let x := planes L pos d t
    have valid (j : Nat) (lt : j < n) : scan copy x p j = scan copy x r j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [scan, scan, ← ih (by omega)]
        by_cases same : p (j+1) = r (j+1)
        · rw [same]
        have h := only ⟨j+1,lt⟩ same
        simp only [hidden,decide_eq_true_eq,read_eq pos (show j < n by omega)] at h
        have both : copy (j+1) (scan copy x p j) = x (j+1) := by
          simp only [copy,scan_copy,x,planes,h.2]
        rw [both,ite_self,ite_self]
    exact valid i i.isLt

private theorem gap {a b : Nat} (lt : a < b) (eq : a % M = b % M) :
    a + M ≤ b := by
  have u := Nat.mod_add_div a M
  have v := Nat.mod_add_div b M
  have small : a/M < b/M := by
    apply Nat.lt_of_not_ge
    intro h
    have ge := Nat.add_le_add (Nat.le_of_eq eq.symm) (Nat.mul_le_mul_left M h)
    rw [u,v] at ge
    exact (Nat.not_le_of_gt lt) ge
  have t := Nat.mul_le_mul_left M (Nat.succ_le_of_lt small)
  rw [Nat.mul_succ] at t
  have step := Nat.add_le_add (Nat.le_of_eq eq) t
  rw [← Nat.add_assoc,u,v] at step
  exact step

theorem first_block (pos : 0 < m) (lt : i < n)
    (hi : hidden L (m^d) (read (replies L pos n d p)) i = true) :
    m^d ≤ rank L i := by
  cases i with
  | zero => cases hi
  | succ i =>
    simp only [hidden,decide_eq_true_eq,read_eq pos (show i < n by omega)] at hi
    have := gap (rank_lt (Nat.lt_succ_of_le (source_le p i)) hi.1) hi.2
    exact Nat.le_trans (Nat.le_add_left _ _) this

private theorem later (p : Schedule) (le : i ≤ j) :
    source p j = source p i ∨ i < source p j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · exact .inl (congrArg _ eq.symm)
    rw [source]
    split
    · exact .inr lt
    · exact ih (by omega)

theorem spacing (pos : 0 < m) (lt : i < j) (bound : j < n)
    (hi : hidden L (m^d) (read (replies L pos n d p)) i = true)
    (hj : hidden L (m^d) (read (replies L pos n d p)) j = true) :
    rank L i + m^d ≤ rank L j := by
  cases i with
  | zero => cases hi
  | succ i =>
    obtain _|j := j
    · omega
    simp only [hidden,decide_eq_true_eq,read_eq pos (show i < n by omega)] at hi
    simp only [hidden,decide_eq_true_eq,read_eq pos (show j < n by omega)] at hj
    rcases later (i := i) (j := j) p (by omega) with same | advanced
    · rw [same] at hj
      exact gap (rank_lt lt hj.1) (hi.2.symm.trans hj.2)
    · have reach := rank_le L (Nat.succ_le_of_lt advanced)
      have := gap (rank_lt (Nat.lt_succ_of_le (source_le p j)) hj.1) hj.2
      exact Nat.le_trans (Nat.add_le_add_right reach _) this

theorem block_lt {u : Nat} (pos : 0 < M) (fit : n ≤ M * u) (lt : i < n) :
    i / M < u := by
  exact (Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm]; omega)

/-- Block zero is already determined. Each later block has at most
one unresolved position, known from the image replies alone. -/
theorem same_block (pos : 0 < m) (li : i < n) (lj : j < n)
    (hi : hidden L (m^d) (read (replies L pos n d p)) i = true)
    (hj : hidden L (m^d) (read (replies L pos n d p)) j = true)
    (eq : rank L i / m^d = rank L j / m^d) : i = j := by
  have within {a b : Nat} (e : a / m^d = b / m^d) : b < a + m^d := by
    have u := Nat.mod_add_div a (m^d)
    have v := Nat.mod_add_div b (m^d)
    rw [e] at u
    have lt := Nat.mod_lt b (Nat.pow_pos pos (n := d))
    have le := Nat.le_add_left (m^d) (a % (m^d))
    have t := Nat.add_lt_add_right (Nat.lt_of_lt_of_le lt le) ((m^d) * (b / m^d))
    rw [v,Nat.add_right_comm,u] at t
    exact t
  rcases Nat.lt_trichotomy i j with lt | h | gt
  · exact False.elim (Nat.not_le.mpr (within eq) (spacing pos lt lj hi hj))
  · exact h
  · exact False.elim (Nat.not_le.mpr (within eq.symm) (spacing pos gt li hj hi))

/-- Positions requested after all images, in the first k blocks
that can possibly need disambiguation. -/
def pulses (L : List Nat) (k : Nat) (y : Fin d → Fin n → Fin m) : List (Fin n) :=
  (List.finRange n).filter fun i =>
    hidden L (m^d) (read y) i && decide (rank L i.val / m^d ≤ k)

theorem pulse_bound (L : List Nat) (pos : 0 < m) (k : Nat) :
    (pulses L k (replies L pos n d p)).length ≤ k := by
  let xs := pulses L k (replies L pos n d p)
  let block := fun i : Fin n => rank L i.val / m^d
  have spec (i : Fin n) (mem : i ∈ xs) :
      hidden L (m^d) (read (replies L pos n d p)) i = true ∧ block i ≤ k := by
    simpa [xs,pulses,block] using mem
  have unique : (xs.map block).Nodup := by
    have dis : xs.Nodup := (List.nodup_finRange n).filter _
    apply List.pairwise_map.mpr
    apply dis.imp_of_mem
    intro a b ha hb ne same
    exact ne (Fin.ext (same_block pos a.isLt b.isLt (spec a ha).1 (spec b hb).1 same))
  have sub : xs.map block ⊆ List.range' 1 k := by
    intro t ht
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp ht
    have ok := spec i mem
    have low : 1 ≤ block i := (Nat.le_div_iff_mul_le (Nat.pow_pos pos)).2 (by
      rw [Nat.one_mul]; exact first_block pos i.isLt ok.1)
    rw [List.mem_range'_1]
    omega
  simpa [xs] using unique.length_le_of_subset sub

end AsIf.Observation.Carry.Cyclic
