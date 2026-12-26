import AsIf.Optimizations.HeadSurveys.Cube

/-!
At a fixed weak input, a tree either reads h or it has a permutation
of the rivals. Only the latter trees pay survey-prefix charges. Keep
their original multiplicities, including when the total is zero.
-/

namespace AsIf.Head.Box.Index.Resume.Surveys

variable {v : Scores} {h i : Nat} {xs : List Nat} {ps qs : Mixture} {m : Mask}

def skip (v : Scores) (h : Nat) (t : Tree) := if h ∈ (t.run v).2 then 0 else 1

def path (v : Scores) (h : Nat) (m : Mask) (t : Tree) : List Nat :=
  if h ∈ (t.run v).2 then [] else takeHit m (t.run v).2

def Clean (v : Scores) (h : Nat) (xs : List Nat) (t : Tree) :=
  h ∉ (t.run v).2 → (t.run v).2.Perm xs

def Tidy (v : Scores) (h : Nat) (xs : List Nat) (ps : Mixture) :=
  OnSupport ps (Clean v h xs)

def lengths (v : Scores) (h : Nat) (ps : Mixture) (m : Mask) :=
  total (fun t => (path v h m t).length) ps

def reaches (v : Scores) (h : Nat) (ps : Mixture) (i : Nat) (m : Mask) :=
  total (fun t => seen i (path v h m t)) ps

def charge (v : Scores) (h : Nat) (ps : Mixture) (keep m : Mask) :=
  total (fun t => ((path v h m t).filter keep).length) ps

theorem reaches_mark (v : Scores) (h : Nat) (ps : Mixture) (i : Nat) (m : Mask) :
    reaches v h ps i (mark i m) = reaches v h ps i m := by
  apply total.congr
  intro w t _ _
  unfold path
  split
  · rfl
  · exact takeHit.add ..

theorem Clean.trace {t : Tree} (clean : Clean v h xs t) (nd : xs.Nodup) (m : Mask) :
    (path v h m t).Nodup ∧ path v h m t ⊆ xs := by
  unfold path
  split
  · exact ⟨by simp, List.nil_subset _⟩
  · have perm := clean ‹_›
    have pre := takeHit.initial m (t.run v).2
    exact ⟨pre.sublist.nodup (perm.nodup_iff.mpr nd), fun _ hit => perm.mem_iff.mp (pre.subset hit)⟩

private theorem cube_zero (xs : List Nat) : cube xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i rest ih => exact ih

private theorem sum_lengths (layout : Tidy v h xs ps) (nd : xs.Nodup) :
    cube xs (lengths v h ps) =
      total (skip v h) ps * cube xs (fun m => (takeHit m xs).length) := by
  unfold lengths
  rw [cube.exchange xs (fun m t => (path v h m t).length), ← total.times]
  apply total.congr
  intro w t inc pos
  by_cases hit : h ∈ (t.run v).2
  · simp [path, skip, hit, cube_zero]
  · simpa [path, skip, hit] using cube.lengths_eq (layout w t inc pos hit) nd

/-- Prefix bounds on high inputs must all tie once the masses agree. -/
theorem same_lengths (p : Tidy v h xs ps) (q : Tidy v h xs qs) (nd : xs.Nodup)
    (same : total (skip v h) ps = total (skip v h) qs)
    (cap : ∀ m, Within xs m → lengths v h qs m ≤ lengths v h ps m)
    (ok : Within xs m) : lengths v h qs m = lengths v h ps m := by
  have le := (cube.bound cap).2 (by rw [sum_lengths p nd, sum_lengths q nd, same]; exact Nat.le_refl _)
  exact Nat.le_antisymm (cap m ok) (le m ok)

private theorem sum_reaches (layout : Tidy v h xs ps) (nd : xs.Nodup) {keep : Mask}
    (mem : i ∈ xs.filter keep) :
    cube (xs.filter keep) (fun m => charge v h ps keep (mark i m) +
      reaches v h ps i (mark i m)) =
      total (skip v h) ps * cube (xs.filter keep) (fun _ => 2) := by
  unfold charge reaches
  simp only [← total.plus]
  rw [cube.exchange _ (fun m t => ((path v h (mark i m) t).filter keep).length +
    seen i (path v h (mark i m) t)), ← total.times]
  apply total.congr
  intro w t inc pos
  by_cases hit : h ∈ (t.run v).2
  · simp [path, skip, hit, seen, cube_zero]
  · have perm := (layout w t inc pos hit).filter keep
    simp only [path, skip, ite_eq_right hit, Nat.one_mul]
    rw [← cube.exposures_eq perm (nd.filter _) mem]
    apply cube.congr
    intro m ok
    have incl (j : Nat) (yes : mark i m j = true) : keep j = true := by
      by_cases eq : j = i
      · subst j; exact (List.mem_filter.mp mem).2
      · exact (List.mem_filter.mp (ok j (by simpa [mark, eq] using yes))).2
    rw [takeHit.project incl]
    simp [seen, (List.mem_filter.mp mem).2]

/-- An inequality for the mass reaching i is tight if projected lengths
agree and the inequality holds for every eligible set containing i. -/
theorem same_reaches (p : Tidy v h xs ps) (q : Tidy v h xs qs) (nd : xs.Nodup)
    (same : total (skip v h) ps = total (skip v h) qs) {keep : Mask}
    (mem : i ∈ xs.filter keep)
    (equal : ∀ m, Within (xs.filter keep) m → charge v h qs keep (mark i m) =
      charge v h ps keep (mark i m))
    (le : ∀ m, Within (xs.filter keep) m → reaches v h ps i (mark i m) ≤
      reaches v h qs i (mark i m))
    (ok : Within (xs.filter keep) m) : reaches v h qs i m = reaches v h ps i m := by
  have cap (r : Mask) (hr : Within (xs.filter keep) r) :
      charge v h ps keep (mark i r) + reaches v h ps i (mark i r) ≤
      charge v h qs keep (mark i r) + reaches v h qs i (mark i r) := by
    rw [equal r hr]
    exact Nat.add_le_add_left (le r hr) _
  have other := (cube.bound (xs := xs.filter keep)
      (f := fun r => charge v h ps keep (mark i r) + reaches v h ps i (mark i r))
      (g := fun r => charge v h qs keep (mark i r) + reaches v h qs i (mark i r)) cap).2
    (by rw [sum_reaches q nd mem, sum_reaches p nd mem, same]; exact Nat.le_refl _) m ok
  have one := le m ok
  rw [equal m ok, reaches_mark, reaches_mark] at other
  rw [reaches_mark, reaches_mark] at one
  omega

def complement (p : Mask) : Mask := fun j => !(p j)

private theorem parts (p : Mask) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (complement p)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases key : p i <;> simp [complement, key] at ih ⊢ <;> omega

theorem charge_parts (v : Scores) (h : Nat) (ps : Mixture) (p m : Mask) :
    charge v h ps p m + charge v h ps (complement p) m = lengths v h ps m := by
  unfold charge lengths
  rw [← total.plus]
  exact total.congr (fun _ _ _ _ => parts p _)

private def tally (f : Nat → Nat) (xs : List Nat) := (xs.map f).sum

private theorem tally_cons (f : Nat → Nat) (i : Nat) (xs : List Nat) :
    tally f (i :: xs) = f i + tally f xs := rfl

private theorem tally_congr {a b : Nat → Nat} (eq : ∀ i ∈ xs, a i = b i) :
    tally a xs = tally b xs := congrArg List.sum (List.map_congr_left eq)

private theorem tally_length {ys : List Nat} (once : ys.Nodup) (nd : xs.Nodup) (sub : ys ⊆ xs) :
    ys.length = tally (fun i => seen i ys) xs := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by
      cases ys with
      | nil => rfl
      | cons => exact False.elim (List.not_mem_nil (sub (List.mem_cons_self ..)))
    rw [this]; rfl
  | cons i rest ih =>
    obtain ⟨away, distinct⟩ := List.nodup_cons.mp nd
    have tail : ys.erase i ⊆ rest := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact once.not_mem_erase hj
      exact (List.mem_cons.mp (sub (List.erase_subset hj))).resolve_left ne
    have eq := ih (once.erase _) distinct tail
    rw [tally_congr (b := fun j => seen j ys) (fun j hj => by
      have ne : j ≠ i := by rintro rfl; exact away hj
      simp [seen, List.mem_erase_of_ne ne])] at eq
    rw [tally_cons, ← eq]
    by_cases hit : i ∈ ys
    · have split := (List.perm_cons_erase hit).length_eq
      simp only [List.length_cons] at split
      rw [split, seen, ite_eq_left hit, Nat.add_comm]
    · simp [seen, hit, List.erase_of_not_mem hit]

private theorem charge_tally (layout : Tidy v h xs ps) (nd : xs.Nodup) (keep m : Mask) :
    charge v h ps keep m = tally (fun i => reaches v h ps i m) (xs.filter keep) := by
  have each (w t) (mem : (w,t) ∈ ps) (pos : 0 < w) :
      ((path v h m t).filter keep).length =
        tally (fun i => seen i (path v h m t)) (xs.filter keep) := by
    obtain ⟨once, sub⟩ := (layout w t mem pos).trace nd m
    rw [tally_length (once.filter keep) (nd.filter keep) (List.filter_subset _ sub)]
    exact tally_congr (fun i hi => by simp [seen, (List.mem_filter.mp hi).2])
  unfold charge
  rw [total.congr (g := fun t => tally (fun i => seen i (path v h m t)) (xs.filter keep)) each]
  generalize xs.filter keep = rows
  induction rows with
  | nil => simp [tally, total.constant]
  | cons i rest ih =>
    simp only [tally_cons, total.plus, ih, reaches]

theorem same_charge (p : Tidy v h xs ps) (q : Tidy v h xs qs) (nd : xs.Nodup)
    {keep : Mask} (eq : ∀ i ∈ xs, keep i = true → reaches v h qs i m = reaches v h ps i m) :
    charge v h qs keep m = charge v h ps keep m := by
  rw [charge_tally p nd, charge_tally q nd]
  exact tally_congr fun i hi => eq i (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2

theorem charge_one (layout : Tidy v h xs ps) (nd : xs.Nodup) (mem : i ∈ xs)
    (keep : Mask) (on : keep i = true) (m : Mask) :
    charge v h ps keep m = reaches v h ps i m +
      charge v h ps (fun j => decide (j ≠ i) && keep j) m := by
  have split := List.perm_cons_erase (show i ∈ xs.filter keep by simp [mem, on])
  rw [charge_tally layout nd, charge_tally layout nd]
  have swap {a b : List Nat} (perm : a.Perm b) (f : Nat → Nat) : tally f a = tally f b :=
    (perm.map f).sum_nat
  rw [swap split, tally_cons]
  congr 1
  apply swap
  apply (List.perm_ext_iff_of_nodup ((nd.filter keep).erase _) (nd.filter _)).mpr
  intro j
  by_cases e : j = i
  · subst j; simp [List.Nodup.not_mem_erase (nd.filter keep)]
  · simp [List.mem_erase_of_ne e, e]

end AsIf.Head.Box.Index.Resume.Surveys
