import AsIf.Optimizations.LineVisibility

/-!
Specialize the visibility theorem to the actual scalar and grouped loops
of `LineBatch`, including border extension, loads, stores and scratch.
-/

namespace AsIf.Optimizations.LineBatch

variable {ι α β : Type} {W length before after : Nat}

/-- One complete output row. The extension and conversion functions are
part of the operation whose sensitivity to a single mark is in question. -/
def Pair.onWords (K : Pair α W length before after) (load : β → α) (store : α → β)
    (mode : Mode) (value : α) (x : Fin length → β) (i : Fin length) : β :=
  store (K.line (extendLine mode length before after value
    (fun j => if h : 0 ≤ j ∧ j.toNat < length then load (x ⟨j.toNat, h.2⟩) else value)) i.val)

namespace Layout

variable [DecidableEq ι] (d : Layout ι length)

/-- Map each source and destination word to its underlying storage location.
Values outside a line are irrelevant because `lineOut` uses a bounded copy. -/
def arrays (pad : β) : Arrays (ι → β) β β where
  get s j i := if h : i < length then s (d.src j ⟨i,h⟩) else pad
  put s j i v := fun x => if h : i < length then
    if x = d.dst j ⟨i,h⟩ then v else s x
    else s x

theorem arrays_distinct (pad : β) : Distinct (d.arrays pad) := by
  intro s j i x q k y ne
  funext b
  simp only [arrays]
  by_cases l : i < length
  · by_cases r : k < length
    · simp only [dite_eq_left l, dite_eq_left r]
      by_cases p : b = d.dst q ⟨k,r⟩
      · have n : b ≠ d.dst j ⟨i,l⟩ := by
          intro e
          obtain ⟨rfl, same⟩ := d.unique (e.symm.trans p)
          have := congrArg Fin.val same
          exact ne (Prod.ext rfl this)
        rw [ite_eq_left p, ite_eq_right n, ite_eq_left p]
      · rw [ite_eq_right p, ite_eq_right p]
    · simp only [dite_eq_right r]
  · simp only [dite_eq_right l]

variable (pad : β) (load : β → α) (store : α → β) (mode : Mode)
  (value : α) (K : Pair α W length before after)

theorem line_value (pos : 0 < length) (junk : Mem α) (s : ι → β)
    (j : Nat) (i : Fin length) :
    store (lineOut (d.arrays pad) load mode value K junk s j i.val) =
      K.onWords load store mode value (s ∘ d.src j) i := by
  rw [lineOut_junk (d.arrays pad) load mode value K junk (fun _ => value)
    (s := s) (s' := s) (j := j) (fun _ => rfl) pos _ (by omega) (by omega)]
  unfold lineOut Pair.onWords
  congr 4
  have copy := loop_set (fun z => load ((d.arrays pad).get s j z.toNat)) length (fun _ => value)
  simp only [Int.toNat_natCast] at copy
  funext z
  rw [copy]
  by_cases valid : 0 ≤ z ∧ z.toNat < length
  · rw [ite_eq_left (by omega), dite_eq_left valid]
    simp only [arrays, dite_eq_left valid.2, Function.comp_apply]
  · rw [ite_eq_right (by omega), dite_eq_right valid]

private theorem put_miss (s : ι → β) (j : Nat) (o : Mem α) (x : ι)
    (miss : ∀ i, d.dst j i ≠ x) :
    putLine (length := length) (d.arrays pad) store s j o x = s x := by
  exact loop_miss (fun b : ι → β => b x) (fun i hi b => by
    simp only [arrays, dite_eq_left hi, ite_eq_right (Ne.symm (miss ⟨i,hi⟩))]) s

private theorem put_hit (s : ι → β) (j : Nat) (o : Mem α) (i : Fin length) :
    putLine (length := length) (d.arrays pad) store s j o (d.dst j i) = store (o i.val) := by
  refine loop_hit (fun b : ι → β => b (d.dst j i)) (g := fun _ => store (o i.val))
    i.isLt (fun b => ?_) (fun k hk ne b => ?_) s
  · simp only [arrays, dite_eq_left i.isLt, Fin.eta, ite_true]
  · have miss : d.dst j i ≠ d.dst j ⟨k,hk⟩ :=
      fun e => ne (congrArg Fin.val (d.unique e).2.symm)
    simp only [arrays, dite_eq_left hk, ite_eq_right miss]

/-- A buffer of scalar lines reads exactly the words at the start of its turn. -/
theorem scalar_snapshot (pos : 0 < length) (junk : Nat → Nat → Mem α) :
    Snapshot d (K.onWords load store mode value)
      (fun t => lineTurn (d.arrays pad) load store mode value K (junk t)) where
  keep t s a n x no := by
    refine loop_miss (fun b : ι → β => b x) (fun j hj b =>
      d.put_miss pad store b _ _ x (fun i e => no ⟨a+j, by omega, by omega, i, e⟩)) s
  give t s a n j hj k := by
    refine loop_hit (fun b : ι → β => b (d.dst (a+j) k))
      (g := fun _ => K.onWords load store mode value (s ∘ d.src (a+j)) k)
      hj (fun b => ?_) (fun u _ ne b => ?_) s
    · exact (d.put_hit pad store b _ _ k).trans (d.line_value pad load store mode value K pos _ s _ k)
    · refine d.put_miss pad store b _ _ _ (fun i e => ?_)
      have := (d.unique e).1
      omega

/-- Complete groups and the scalar remainder have the same snapshot. -/
theorem grouped_snapshot (pos : 0 < length) (junk tail : Nat → Nat → Mem α)
    {into from_ : Nat → List (Nat × Nat)}
    (inside : ∀ j, Once length W (into j)) (outside : ∀ j, Once length W (from_ j)) :
    Snapshot d (K.onWords load store mode value)
      (fun t => groupTurn (d.arrays pad) load store mode value K (junk t) (tail t) into from_) := by
  have eq : (fun t => groupTurn (d.arrays pad) load store mode value K (junk t) (tail t) into from_) =
      (fun t => lineTurn (d.arrays pad) load store mode value K (junk t)) := by
    funext t s a n
    exact groupTurn_eq (d.arrays pad) load store mode value K
      (d.arrays_distinct pad) pos _ _ _ inside outside s a n
  rw [eq]
  exact d.scalar_snapshot pad load store mode value K pos junk

end Layout
end AsIf.Optimizations.LineBatch
