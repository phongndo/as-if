import AsIf.Optimizations.HeadResumeWeights

/-!
Sum over all subsets of a finite list of distinct labels. Truncate a sequence
at the first marked label, including that label. Its mean length is
independent of order. When i is always marked, the mean of the length
plus the indicator for reaching i is exactly two. Both identities use
integer sums, so they need no measure theory or division.
-/

namespace AsIf.Head.Box.Index.Resume.Surveys

abbrev Mask := Nat → Bool

def Within (xs : List Nat) (m : Mask) : Prop :=
  ∀ i, m i = true → i ∈ xs

def mark (i : Nat) (m : Mask) : Mask := fun j => if j = i then true else m j

def cube : List Nat → (Mask → Nat) → Nat
  | [], f => f (fun _ => false)
  | i :: xs, f => cube xs (fun m => f m + f (mark i m))

variable {xs ys : List Nat} {m : Mask} {i j : Nat} {f g : Mask → Nat}

theorem Within.marked (ok : Within xs m) (i : Nat) : Within (i :: xs) (mark i m) := by
  intro j hit
  by_cases eq : j = i
  · simp [eq]
  · exact List.mem_cons_of_mem _ (ok j (by simpa [mark, eq] using hit))

theorem Within.zero (ok : Within xs m) (miss : i ∉ xs) : m i = false := by
  cases h : m i
  · rfl
  · exact False.elim (miss (ok i h))

private theorem split_mask (ok : Within (i :: xs) m) :
    ∃ v, Within xs v ∧ (m = v ∨ m = mark i v) := by
  let v := fun j => if j = i then false else m j
  refine ⟨v, ?_, ?_⟩
  · intro j hit
    by_cases eq : j = i
    · simp [v, eq] at hit
    · exact (List.mem_cons.mp (ok j (by simpa [v, eq] using hit))).resolve_left eq
  · cases hi : m i with
    | false =>
      left
      funext j
      by_cases eq : j = i <;> simp [v, eq, hi]
    | true =>
      right
      funext j
      by_cases eq : j = i <;> simp [v, mark, eq, hi]

theorem cube.bound (lo : ∀ m, Within xs m → f m ≤ g m) :
    cube xs f ≤ cube xs g ∧ (cube xs g ≤ cube xs f → ∀ m, Within xs m → g m ≤ f m) := by
  induction xs generalizing f g with
  | nil =>
    rw [cube, cube]
    refine ⟨lo _ (by intro i hit; contradiction), ?_⟩
    intro hi m ok
    have eq : m = fun _ => false := funext fun i => ok.zero (by simp)
    rwa [eq]
  | cons i rest ih =>
    rw [cube, cube]
    have lower (m : Mask) (ok : Within rest m) : f m ≤ g m :=
      lo m (fun j hit => List.mem_cons_of_mem _ (ok j hit))
    have upper (m : Mask) (ok : Within rest m) := lo _ (ok.marked i)
    obtain ⟨le, all⟩ := ih (f := fun m => f m + f (mark i m))
      (g := fun m => g m + g (mark i m)) (fun m ok => Nat.add_le_add (lower m ok) (upper m ok))
    refine ⟨le, ?_⟩
    intro cap m ok
    obtain ⟨v, valid, eq⟩ := split_mask ok
    have pair := all cap v valid
    have a := lower v valid
    have b := upper v valid
    rcases eq with rfl | rfl <;> omega

theorem cube.congr (same : ∀ m, Within xs m → f m = g m) : cube xs f = cube xs g :=
  Nat.le_antisymm (cube.bound (xs := xs) (f := f) (g := g)
    (fun m ok => Nat.le_of_eq (same m ok))).1
    (cube.bound (xs := xs) (f := g) (g := f) (fun m ok => Nat.le_of_eq (same m ok).symm)).1

theorem cube.plus (xs : List Nat) (f g : Mask → Nat) :
    cube xs (fun m => f m + g m) = cube xs f + cube xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons i rest ih =>
    rw [cube, cube, cube, ← ih]
    apply cube.congr
    intro m _
    omega

theorem cube.perm (eq : xs.Perm ys) (f : Mask → Nat) : cube xs f = cube ys f := by
  induction eq generalizing f with
  | nil => rfl
  | cons i _ ih => rw [cube, cube, ih]
  | swap i j rest =>
    have commute (m : Mask) : mark i (mark j m) = mark j (mark i m) := by
      funext k
      by_cases a : k = i <;> by_cases b : k = j <;> simp [mark, a, b]
    rw [cube, cube, cube, cube]
    apply cube.congr
    intro m _
    rw [commute]
    omega
  | trans _ _ one two => exact (one f).trans (two f)

theorem cube.exchange (xs : List Nat) (fee : Mask → Tree → Nat) (ps : Mixture) :
    cube xs (fun m => total (fee m) ps) = total (fun t => cube xs (fun m => fee m t)) ps := by
  induction xs generalizing fee with
  | nil => rfl
  | cons i rest ih =>
    simp only [cube, ← total.plus]
    exact ih (fun m t => fee m t + fee (mark i m) t)

def takeHit (m : Mask) : List Nat → List Nat
  | [] => []
  | i :: rest => i :: (if m i then [] else takeHit m rest)

def seen (i : Nat) (xs : List Nat) := if i ∈ xs then 1 else 0

theorem takeHit.initial (m : Mask) (xs : List Nat) : takeHit m xs <+: xs := by
  induction xs with
  | nil => exact List.prefix_refl _
  | cons i rest ih =>
    rw [takeHit, List.cons_prefix_cons]
    exact ⟨rfl, by split; exact List.nil_prefix; exact ih⟩

theorem takeHit.none (off : ∀ i ∈ xs, m i = false) : takeHit m xs = xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    simp [takeHit, off i (List.mem_cons_self ..), ih (fun j mem => off j (List.mem_cons_of_mem _ mem))]

theorem takeHit.agree {v : Mask} (agree : ∀ i ∈ xs, m i = v i) :
    takeHit m xs = takeHit v xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [takeHit, takeHit, agree i (List.mem_cons_self ..),
      ih (fun j mem => agree j (List.mem_cons_of_mem _ mem))]

theorem takeHit.add (i : Nat) (m : Mask) (xs : List Nat) :
    seen i (takeHit (mark i m) xs) = seen i (takeHit m xs) := by
  induction xs with
  | nil => rfl
  | cons j rest ih =>
    by_cases eq : i = j
    · simp [takeHit, seen, eq]
    · rw [takeHit, takeHit, show mark i m j = m j by simp [mark, Ne.symm eq]]
      cases test : m j <;> simp [seen, eq] at ih ⊢
      exact ih

/-- Deleting unmarked labels commutes with stopping at the first mark. -/
theorem takeHit.project {keep : Mask} (incl : ∀ i, m i = true → keep i = true)
    (xs : List Nat) :
    takeHit m (xs.filter keep) = (takeHit m xs).filter keep := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases a : m i
    · simp only [List.filter_cons, takeHit, a, Bool.false_eq_true, ite_false]
      cases b : keep i <;> simp [takeHit, a, ih]
    · simp [takeHit, a, incl i a]

/-- The sum of all prefixes depends only on the label set. The empty
mask contributes the length of the entire list. -/
private theorem lengths (nd : xs.Nodup) :
    cube xs (fun m => (takeHit m xs).length) + 2 = cube xs (fun _ => 2) := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨away, once⟩ := List.nodup_cons.mp nd
    have step : cube (i :: rest) (fun m => (takeHit m (i :: rest)).length) =
        cube rest (fun _ => 2) + cube rest (fun m => (takeHit m rest).length) := by
      rw [cube, ← cube.plus]
      apply cube.congr
      intro m ok
      simp [takeHit, ok.zero away, mark]
      omega
    rw [step, Nat.add_assoc, ih once, ← cube.plus]
    rfl

theorem cube.lengths_eq (eq : ys.Perm xs) (nd : xs.Nodup) :
    cube xs (fun m => (takeHit m ys).length) = cube xs (fun m => (takeHit m xs).length) := by
  have h := lengths (eq.nodup_iff.mpr nd)
  rw [cube.perm eq, cube.perm eq] at h
  exact Nat.add_right_cancel (h.trans (lengths nd).symm)

/-- Always mark i. A permutation can change the prefix total only by
the opposite change in the number of prefixes reaching i. -/
private theorem exposures (nd : xs.Nodup) (mem : i ∈ xs) :
    cube xs (fun m => (takeHit (mark i m) xs).length + seen i (takeHit (mark i m) xs)) =
      cube xs (fun _ => 2) := by
  induction xs with
  | nil => contradiction
  | cons j rest ih =>
    by_cases eq : i = j
    · apply cube.congr
      intro m _
      simp [takeHit, mark, seen, eq]
    obtain ⟨away, once⟩ := List.nodup_cons.mp nd
    rw [cube, cube]
    have paired := ih once ((List.mem_cons.mp mem).resolve_left eq)
    have step : cube rest (fun _ => 2 + 2) = cube rest (fun _ => 2) +
        cube rest (fun m => (takeHit (mark i m) rest).length + seen i (takeHit (mark i m) rest)) := by
      rw [paired, ← cube.plus]
    rw [step, ← cube.plus]
    apply cube.congr
    intro m ok
    have left : mark i m j = false := by simp [mark, Ne.symm eq, ok.zero away]
    have right : mark i (mark j m) j = true := by simp [mark, Ne.symm eq]
    simp only [takeHit, left, right, Bool.false_eq_true, ite_false, ite_true,
      List.length_cons, List.length_nil, seen, List.mem_cons, eq, false_or, List.not_mem_nil]
    omega

theorem cube.exposures_eq (eq : ys.Perm xs) (nd : xs.Nodup) (mem : i ∈ xs) :
    cube xs (fun m => (takeHit (mark i m) ys).length + seen i (takeHit (mark i m) ys)) =
      cube xs (fun _ => 2) := by
  have h := exposures (eq.nodup_iff.mpr nd) (eq.mem_iff.mpr mem)
  rwa [cube.perm eq, cube.perm eq] at h

end AsIf.Head.Box.Index.Resume.Surveys
