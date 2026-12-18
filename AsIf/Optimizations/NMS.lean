/-!
Greedy non-maximum suppression. The input order is the *result* of
the sort; the score type and sort algorithm are immaterial here.
`hit i j` may be asymmetric. Only kept anchors are allowed to suppress.

The scalar scan marks original IDs, the packed scan marks positions in
the sorted array, and the backwards test visits earlier survivors.
The observable is the entire list of original IDs in order.
-/

namespace AsIf.NMS

variable {α : Type} {w : Nat}

/-- A future candidate is dead iff at least one earlier survivor hits it. -/
def blocked (hit : α → α → Bool) (kept : List α) (j : α) :=
  kept.any (fun i => hit i j)

/-- Compare each candidate with the earlier survivors. This specification
also gives a reverse traversal of the rectangle of pair tests. -/
def greedy (hit : α → α → Bool) : List α → List α → List α
  | [], _ => []
  | j :: js, kept =>
    if blocked hit kept j then greedy hit js kept
    else j :: greedy hit js (kept ++ [j])

section Scalar
variable [DecidableEq α]

/-- The inner loop tests only unsuppressed IDs, in the remaining suffix. -/
def suppress (hit : α → α → Bool) (i : α) : List α → (α → Bool) → (α → Bool)
  | [], dead => dead
  | j :: js, dead =>
    if dead j then suppress hit i js dead
    else if hit i j then suppress hit i js (fun x => if x = j then true else dead x)
    else suppress hit i js dead

def scalar (hit : α → α → Bool) : List α → (α → Bool) → List α
  | [], _ => []
  | i :: is, dead =>
    if dead i then scalar hit is dead
    else i :: scalar hit is (suppress hit i is dead)

theorem suppress_eq (hit : α → α → Bool) (i : α) (is : List α) (dead : α → Bool) (j : α) :
    suppress hit i is dead j = (dead j || (decide (j ∈ is) && hit i j)) := by
  induction is generalizing dead with
  | nil => simp [suppress]
  | cons x xs ih =>
    rw [suppress]
    by_cases h : j = x
    · subst j
      cases hd : dead x <;> cases hh : hit i x <;> simp [hd, hh, ih]
    · cases dead x <;> cases hit i x <;> simp [ih, h]

theorem scalar_greedy (hit : α → α → Bool) (is kept : List α) (dead : α → Bool)
    (agree : ∀ i ∈ is, dead i = blocked hit kept i) :
    scalar hit is dead = greedy hit is kept := by
  induction is generalizing kept dead with
  | nil => rfl
  | cons i is ih =>
    rw [scalar, greedy, agree i (by simp)]
    split
    · exact ih _ _ (fun j hj => agree j (.tail _ hj))
    congr 1
    apply ih
    intro j hj
    rw [suppress_eq, agree j (.tail _ hj)]
    simp [hj, blocked]

end Scalar

/-- Lane 0 is the least significant bit. -/
def mask (w : Nat) (test : Nat → Bool) : BitVec w :=
  (BitVec.ofBoolListLE ((List.range w).map test)).setWidth w

theorem lane (test : Nat → Bool) {j : Nat} (hj : j < w) :
    (mask w test).getLsbD j = test j := by
  rw [mask, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hj, List.getD]

abbrev Flags (w : Nat) := Nat → BitVec w

def marked (flags : Flags w) (i : Nat) :=
  (flags (i/w)).getLsbD (i%w)

/-- Padded loads, no masking of already dead entries, and no masking
of earlier lanes in this anchor's group. A later decision may only
observe bits in the unprocessed, unpadded suffix. -/
def paint (hit : α → α → Bool) (order : Nat → α) (i stop : Nat) (flags : Flags w) :
    Flags w := fun g =>
  if i/w ≤ g ∧ g*w < stop then
    flags g ||| mask w (fun l => hit (order i) (order (g*w+l)))
  else flags g

theorem paint_future (hw : 0 < w) (hit : α → α → Bool) (order : Nat → α)
    {i j stop : Nat} (lo : i < j) (hi : j < stop) (flags : Flags w) :
    marked (paint hit order i stop flags) j =
      (marked flags j || hit (order i) (order j)) := by
  have atBlock : j / w * w + j % w = j := by rw [Nat.mul_comm, Nat.div_add_mod]
  have ok : i/w ≤ j/w ∧ j/w*w < stop :=
    ⟨Nat.div_le_div_right (Nat.le_of_lt lo), by omega⟩
  rw [marked, paint, ite_eq_left ok, BitVec.getLsbD_or, lane _ (Nat.mod_lt _ hw)]
  simp only [atBlock, marked]

def packed (hit : α → α → Bool) (order : Nat → α) :
    Nat → Nat → Flags w → List α
  | _, 0, _ => []
  | i, n+1, flags =>
    if marked flags i then packed hit order (i+1) n flags
    else order i :: packed hit order (i+1) n (paint hit order i (i+n+1) flags)

/-- Arithmetic correctness on *distinct ordered positions* suffices;
inactive lanes and the diagonal may have arbitrary test results. -/
theorem packed_greedy (hw : 0 < w) (hit test : α → α → Bool) (order : Nat → α)
    (i n : Nat) (flags : Flags w) (kept : List α)
    (ok : ∀ a b, i ≤ a → a < b → b < i+n → test (order a) (order b) = hit (order a) (order b))
    (agree : ∀ j, i ≤ j → j < i+n → marked flags j = blocked hit kept (order j)) :
    packed test order i n flags = greedy hit ((List.range' i n).map order) kept := by
  induction n generalizing i flags kept with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, packed, greedy, agree i (by omega) (by omega)]
    have next := fun a b (lo : i+1 ≤ a) (lt : a < b) (hi : b < i+1+n) =>
      ok a b (by omega) lt (by omega)
    split
    · exact ih _ _ _ next (fun j _ _ => agree j (by omega) (by omega))
    congr 1
    apply ih _ _ _ next
    intro j lo hi
    rw [paint_future hw _ _ (by omega) (by omega), agree j (by omega) (by omega),
      ok i j (by omega) (by omega) (by omega)]
    simp [blocked]

theorem correct [DecidableEq α] (hw : 0 < w) (hit test : α → α → Bool)
    (order : Nat → α) (n : Nat)
    (ok : ∀ a b, a < b → b < n → test (order a) (order b) = hit (order a) (order b)) :
    packed test order 0 n (fun _ => 0#w) =
      scalar hit ((List.range n).map order) (fun _ => false) := by
  rw [List.range_eq_range', scalar_greedy _ _ [] _ (by simp [blocked])]
  apply packed_greedy hw
  · exact fun a b _ lt hi => ok a b lt (by omega)
  simp [marked, blocked]

/-- Compare with the next `w` survivors. Pad the final mask with false. -/
def chunk (w : Nat) (p : α → Bool) (xs : List α) :=
  mask w fun j => if h : j < xs.length then p xs[j] else false

theorem chunk_any (p : α → Bool) (xs : List α) :
    decide (chunk w p xs ≠ 0#w) = (xs.take w).any p := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [chunk, lane _ hi, BitVec.getLsbD_zero]
    split
    · rename_i lt
      apply Bool.eq_false_iff.mpr
      intro yes
      apply no
      refine ⟨xs[i], ?_, yes⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_take]; omega, by simp⟩
    · rfl
  · rintro ⟨x, hx, hp⟩ eq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hi
    have h := congrArg (fun v : BitVec w => v.getLsbD i) eq
    simp only [chunk, lane _ (show i < w by omega), dite_eq_left (show i < xs.length by omega),
      BitVec.getLsbD_zero] at h
    simp [h] at hp

/-- A nonempty mask stops the search. Fuel counts groups; the caller
may use any sufficient upper bound. -/
def search (w : Nat) (p : α → Bool) : Nat → List α → Bool
  | 0, _ => false
  | fuel+1, xs => if xs.isEmpty then false else
    if chunk w p xs ≠ 0#w then true else search w p fuel (xs.drop w)

theorem search_any (p : α → Bool) (fuel : Nat) (xs : List α) (enough : xs.length ≤ w*fuel) :
    search w p fuel xs = xs.any p := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := by simpa using enough
    simp [this, search]
  | succ n ih =>
    rw [search]
    split
    · rename_i empty
      simp [List.isEmpty_iff.mp empty]
    have cap : (xs.drop w).length ≤ w*n := by
      rw [List.length_drop]
      rw [Nat.mul_succ] at enough
      omega
    have append := List.any_append (xs := xs.take w) (ys := xs.drop w) (f := p)
    rw [List.take_append_drop] at append
    rw [append, ← chunk_any, ih _ cap]
    split <;> simp [*]

def backwards (w : Nat) (test : α → α → Bool) : List α → List α → List α
  | [], _ => []
  | j :: js, kept =>
    if search w (fun i => test i j) kept.length kept then backwards w test js kept
    else j :: backwards w test js (kept ++ [j])

theorem backwards_greedy (hw : 0 < w) (hit test : α → α → Bool) (is kept : List α)
    (ok : ∀ i ∈ kept ++ is, ∀ j ∈ is, test i j = hit i j) :
    backwards w test is kept = greedy hit is kept := by
  induction is generalizing kept with
  | nil => rfl
  | cons j js ih =>
    have eq : search w (fun i => test i j) kept.length kept = blocked hit kept j := by
      rw [search_any _ _ _ (by simpa using Nat.mul_le_mul_right kept.length hw), blocked]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true, List.any_eq_true]
      apply exists_congr
      intro i
      by_cases hi : i ∈ kept
      · rw [ok i (List.mem_append_left _ hi) j (by simp)]
      simp [hi]
    rw [backwards, greedy, eq]
    split
    · apply ih
      intro i hi k hk
      exact ok i (by simp at hi ⊢; grind) k (.tail _ hk)
    congr 1
    apply ih
    intro i hi k hk
    exact ok i (by simpa [List.append_assoc] using hi) k (.tail _ hk)

theorem backwards_correct [DecidableEq α] (hw : 0 < w) (hit test : α → α → Bool)
    (is : List α) (ok : ∀ i ∈ is, ∀ j ∈ is, test i j = hit i j) :
    backwards w test is [] = scalar hit is (fun _ => false) := by
  rw [scalar_greedy _ _ [] _ (by simp [blocked])]
  exact backwards_greedy hw hit test _ _ (by simpa)

/-- Even an exact pair mask cannot simply be ORed over all anchors.
Consecutive width-three rectangles shifted by one have adjacent IoU
1/2 and endpoint IoU 1/5. For a threshold of 0.3 the middle one dies. -/
theorem chain :
    let hit := fun i j : Nat => decide (j = i+1)
    let ids := [0, 1, 2]
    scalar hit ids (fun _ => false) = [0, 2] ∧
      ids.filter (fun j => !blocked hit ids j) = [0] := by decide +kernel

end AsIf.NMS
