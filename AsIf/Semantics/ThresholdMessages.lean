/-!
A two-message protocol for a threshold query. The receiver knows the
question, the sender knows a key. Both lie on one of two ordered lists
of length n. The answer is true when the key lies on the same list and
does not exceed the question. An absent key always gives false.

With k questions available on the return channel and m+1 possible
replies, the exact capacity is k*m ordered tests. The lower bound
even allows missing inputs. It needs the absent key, both prefixes
through the question, and the next key on the same list.
-/

namespace AsIf.Observation.ThresholdMessages

variable {n k m : Nat}

/-- Number the first list 0 ... n-1 and the second n ... 2n-1. -/
def test (n i : Nat) (key : Option Nat) : Bool :=
  key.any fun j => decide (j ≤ i ∧ (j < n ↔ i < n))

/-- Ask for a block of m questions. Inputs outside the domain may
select any block, so the encoder and decoder are total functions. -/
def ask (k m i : Nat) (pos : 0 < k) : Fin k :=
  ⟨min (i/m) (k-1), by omega⟩

/-- Return zero if none of the questions in this block can accept.
Otherwise return the first position in the block that accepts. -/
def send (n m : Nat) (q : Fin k) (key : Option Nat) : Fin (m+1) :=
  match key with
  | none => 0
  | some j =>
    let start := q.val*m
    let first := max j start
    if h : first < start + m ∧ (first < n ↔ j < n) then
      ⟨first - start + 1, by omega⟩
    else 0

def answer (n i : Nat) (q : Fin k) (r : Fin (m+1)) : Bool :=
  r.val != 0 && test n i (some (q.val*m + (r.val-1)))

theorem correct (room : 2*n ≤ k*m) (valid : i < 2*n)
    (pos : 0 < k) (key : Option Nat) :
    let q := ask k m i pos
    answer n i q (send n m q key) = test n i key := by
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro eq; rw [eq, Nat.mul_zero] at room; omega)
  have below := (Nat.div_lt_iff_lt_mul mp).mpr (Nat.lt_of_lt_of_le valid room)
  have first : (ask k m i pos).val * m ≤ i := by
    simp only [ask, Nat.min_eq_left (show i/m ≤ k-1 by omega)]
    exact Nat.div_mul_le_self ..
  have last : i < (ask k m i pos).val * m + m := by
    simp only [ask, Nat.min_eq_left (show i/m ≤ k-1 by omega)]
    have l := Nat.mod_lt i mp
    have eq := Nat.mod_add_div i m
    rw [Nat.mul_comm m] at eq
    omega
  cases key with
  | none => rfl
  | some j =>
    simp only [send, answer, test, Option.any_some]
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true]
      omega
    · simp
      omega

/-- For each question use the first key above the preceding question
with this preview, or key zero if there was no such question. -/
private def start (p : Nat → Fin k) (q : Fin k) : Nat → Nat
  | 0 => 0
  | i+1 => if p i = q then i+1 else start p q i

private theorem start_le (p : Nat → Fin k) (q : Fin k) (i : Nat) :
    start p q i ≤ i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [start]; split <;> omega

private theorem previous (p : Nat → Fin k) (q : Fin k) {a b : Nat}
    (lt : a < b) (hit : p a = q) :
    ∃ j, a ≤ j ∧ j < b ∧ p j = q ∧ start p q b = j+1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [start]
    split
    · exact ⟨b, by omega, by omega, ‹_›, rfl⟩
    · have ne : a ≠ b := by intro eq; subst b; contradiction
      obtain ⟨j, lo, hi, tag, eq⟩ := ih (by omega)
      exact ⟨j, lo, by omega, tag, eq⟩

/-- The promised collisions. A question separates an active prefix
from absence, the other prefix and its own first excluded key. -/
structure Separates (n : Nat) (p : Bool → Nat → Fin k)
    (zero : Fin k → Fin (m+1)) (reply : Fin k → Bool → Nat → Fin (m+1)) : Prop where
  absent : ∀ s i, i < n → ∀ a ≤ i, reply (p s i) s a ≠ zero (p s i)
  opposite : ∀ s i, i < n → ∀ a ≤ i, ∀ b ≤ i,
    reply (p s i) s a ≠ reply (p s i) (!s) b
  next : ∀ s i, i+1 < n → ∀ a ≤ i,
    reply (p s i) s a ≠ reply (p s i) s (i+1)

variable {p : Bool → Nat → Fin k} {zero : Fin k → Fin (m+1)}
    {reply : Fin k → Bool → Nat → Fin (m+1)}

/-- Remove the reply reserved for absence and pack the pair of messages. -/
private def number (zero : Fin k → Fin (m+1)) (q : Fin k) (r : Fin (m+1)) :=
  q.val*m + if r.val < (zero q).val then r.val else r.val-1

private theorem range_number {q : Fin k} {r : Fin (m+1)} (ne : r ≠ zero q) :
    q.val*m ≤ number zero q r ∧ number zero q r < (q.val+1)*m := by
  have diff : r.val ≠ (zero q).val := mt Fin.ext ne
  rw [Nat.add_mul, Nat.one_mul, number]
  split <;> omega

private theorem equal_number {q q' : Fin k} {r r' : Fin (m+1)}
    (a : r ≠ zero q) (b : r' ≠ zero q')
    (eq : number zero q r = number zero q' r') : q = q' ∧ r = r' := by
  have x := range_number a
  have y := range_number b
  have same : q = q' := by
    rcases Nat.lt_trichotomy q.val q'.val with lt | e | gt
    · have : (q.val+1)*m ≤ q'.val*m := Nat.mul_le_mul_right m lt
      omega
    · exact Fin.ext e
    · have : (q'.val+1)*m ≤ q.val*m := Nat.mul_le_mul_right m gt
      omega
  subst q'
  have u : r.val ≠ (zero q).val := mt Fin.ext a
  have v : r'.val ≠ (zero q).val := mt Fin.ext b
  refine ⟨rfl, Fin.ext ?_⟩
  unfold number at eq
  split at eq <;> split at eq <;> omega

private def label (p : Bool → Nat → Fin k) (reply : Fin k → Bool → Nat → Fin (m+1))
    (s : Bool) (i : Nat) :=
  reply (p s i) s (start (p s) (p s i) i)

private theorem Separates.different (h : Separates n p zero reply) {s t : Bool} {i j : Nat}
    (hj : j < n) (ord : i ≤ j)
    (same : p s i = p t j) (eq : label p reply s i = label p reply t j) :
    s = t ∧ i = j := by
  have lo := start_le (p s) (p s i) i
  have up := start_le (p t) (p t j) j
  unfold label at eq
  by_cases st : s = t
  · subst t
    refine ⟨rfl, ?_⟩
    by_cases e : i = j
    · exact e
    obtain ⟨b, l, u, tag, prev⟩ := previous (p s) (p s j) (by omega : i < j) same
    rw [prev, same, ← tag] at eq
    rw [same, ← tag] at lo
    exact False.elim (h.next s b (by omega) _ (by omega) eq)
  · have rev : s = !t := by cases s <;> cases t <;> simp_all
    rw [same, rev] at eq lo
    exact False.elim (h.opposite t j hj _ up _ (by omega) eq.symm)

/-- No nonempty class of r questions sharing a preview can fit in r
replies. Count distinct pairs after deleting each class's absent reply. -/
theorem Separates.necessary (h : Separates n p zero reply) : 2*n ≤ k*m := by
  let num := fun s i => number zero (p s i) (label p reply s i)
  have nz (s i) (hi : i < n) : label p reply s i ≠ zero (p s i) :=
    h.absent s i hi _ (start_le ..)
  have injective {s t i j} (hi : i < n) (hj : j < n)
      (eq : num s i = num t j) : s = t ∧ i = j := by
    obtain ⟨tag, msg⟩ := equal_number (nz s i hi) (nz t j hj) eq
    by_cases le : i ≤ j
    · exact h.different hj le tag msg
    · obtain ⟨a, b⟩ := h.different hi (by omega) tag.symm msg.symm
      exact ⟨a.symm, b.symm⟩
  let words := (List.range n).map (num false) ++ (List.range n).map (num true)
  have unique (s : Bool) : ((List.range n).map (num s)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range] at eq
    exact Nat.ne_of_lt lt (injective hi hj eq).2
  have nd : words.Nodup := by
    refine List.nodup_append.mpr ⟨unique false, unique true, ?_⟩
    rintro x hx _ hy rfl
    obtain ⟨i, a, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, b, eq⟩ := List.mem_map.mp hy
    have := (injective (List.mem_range.mp b) (List.mem_range.mp a) eq).1
    contradiction
  have lim (s : Bool) : (List.range n).map (num s) ⊆ List.range (k*m) := by
    intro x hx
    obtain ⟨i, a, rfl⟩ := List.mem_map.mp hx
    have b := (range_number (nz s i (List.mem_range.mp a))).2
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right m (p s i).isLt))
  simpa [words, Nat.two_mul] using nd.length_le_of_subset (List.append_subset.mpr ⟨lim false, lim true⟩)

end AsIf.Observation.ThresholdMessages
