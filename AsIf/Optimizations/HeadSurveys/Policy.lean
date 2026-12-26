import AsIf.Optimizations.HeadSurveys.Sweep

/-!
Cover the entire box. Every component faces the same compulsory probes
until the first strong reply or the middle case. A deterministic seed may
choose a different continuation on each possible history. Conditioning
the mixture on a common query keeps every seed at its original weight.
-/

namespace AsIf.Head.Box.Index.Resume

/-- No single sound distribution can spend less on one input while
spending at most as much on all the others. Both distributions must
be fixed before observing the input and have positive mass. -/
def Pareto (l u : Scores) (n : Nat) (ps : Mixture) : Prop :=
  Sound l u n ps ∧ 0 < mass ps ∧
    ∀ qs, Sound l u n qs → 0 < mass qs →
      (∀ s, Inside l u s n → mass ps * work s qs ≤ mass qs * work s ps) →
      ∀ s, Inside l u s n → mass ps * work s qs = mass qs * work s ps

namespace Surveys

variable {l u s : Scores} {n h p : Nat} {t : Tree} {ps qs : Mixture}

/-- Full surveys on a general box. First process the rivals above the
leader's peak in descending order. Once those are gone a component
may query the leader or conduct a full adaptive survey. -/
def Policy (n h : Nat) (l u : Scores) : Nat → Tree → Prop
  | 0, t =>
    if l h = u h then t = search n l u n
    else if Dominates u n h (l h) then t = .leaf h 0
    else Leader n h l u t ∨ Full n h l u t
  | p+1, t =>
    if l h = u h then t = search n l u n
    else
      let k := best u n
      ∃ next, t = Tree.probe k next ∧ ∀ a, l k ≤ a ∧ a ≤ u k →
        if wins a k (l h) h then next a = search n (put l k a) (put u k a) n
        else Policy n h (put l k a) (put u k a) p (next a)

theorem Policy.known (pol : Policy n h l u p t) (eq : l h = u h) :
    t = search n l u n := by
  cases p <;> simpa only [Policy, ite_eq_left eq] using pol

theorem reduced {a : Int} (hv : Inside l u l n) (hh : Top l n h)
    (size : (above u n h).length = p+1) (weak : ¬ wins a (best u n) (l h) h) :
    Top (put l (best u n) a) n h ∧ (above (put u (best u n) a) n h).length = p := by
  have key := best_top u (Nat.zero_lt_of_lt hh.1)
  have mem := top_above key hh.1 (by omega)
  have floor := hv h hh.1
  have drop := delete_rival (a := a) mem (by unfold wins at *; omega)
  refine ⟨same_leader hh (mem_rivals.mp mem).2.1 weak, ?_⟩
  unfold above at size ⊢
  omega

theorem Policy.sound (pol : Policy n h l u p t) (hh : Top l n h)
    (size : (above u n h).length = p) : t.IndexSound l u n := by
  induction p generalizing t l u with
  | zero =>
    rw [Policy] at pol
    split at pol
    · subst t
      exact fun r hr => (search_sound _ _ (Nat.zero_lt_of_lt hh.1) r hr).1
    split at pol
    · rename_i safe
      subst t
      exact fun r hr => safe.top hh.1 (hr _ hh.1).1 (fun j hj => (hr j hj).2)
    exact pol.elim (fun first => first.sound hh) (fun full => full.sound hh)
  | succ p ih =>
    rw [Policy] at pol
    split at pol
    · subst t
      exact fun r hr => (search_sound _ _ (Nat.zero_lt_of_lt hh.1) r hr).1
    obtain ⟨next, rfl, follow⟩ := pol
    intro r hr
    have hn := Nat.zero_lt_of_lt hh.1
    have key := best_top u hn
    have tail := follow _ (hr _ key.1)
    simp only [Tree.run]
    split at tail
    · rw [tail]
      exact (search_sound _ _ hn r (after_probe hr _)).1
    · have step := reduced (valid hr) hh size ‹_›
      exact ih tail step.1 step.2 r (after_probe hr _)

private theorem fixed_bound (hh : Top l n h) (eq : l h = u h)
    (ties : OnSupport ps (fun t => t = search n l u n))
    (ok : OnSupport qs (fun t => t.IndexSound l u n)) (same : mass ps = mass qs)
    (hs : Inside l u s n) : work s ps ≤ work s qs := by
  have hw := best_top s (Nat.zero_lt_of_lt hh.1)
  have left : work s ps = mass ps * (search n l u n).cost s := by
    rw [← total.cost, ← total.constant]
    exact total.congr fun x t inc pos => by rw [ties x t inc pos]
  have right := (total.lower (ps := qs) (f := fun _ => (search n l u n).cost s)
    (g := fun t => t.cost s) (fun x t inc pos => fixed_leader hs hw hh eq
      (Tree.index_certificate (ok x t inc pos) hs hw))).1
  rwa [left, same, ← total.constant, ← total.cost]

private theorem peel (openTop : l h ≠ u h)
    (pol : OnSupport ps (Policy n h l u (p+1))) :
    OnSupport ps (Rigid.Starts (best u n)) := by
  intro x t inc pos
  have phase := pol x t inc pos
  rw [Policy, ite_eq_right openTop] at phase
  obtain ⟨next, eq, _⟩ := phase
  exact ⟨next, eq⟩

private theorem fast (hv : Inside l u l n) (hh : Top l n h) (openTop : l h ≠ u h)
    (size : (above u n h).length = p+1) (pol : OnSupport ps (Policy n h l u (p+1))) :
    work u ps = mass ps * 1 := by
  have hk := best_top u (Nat.zero_lt_of_lt hh.1)
  have mem := above_subset hv hh.1 (top_above hk hh.1 (by omega))
  have ahead := (mem_rivals.mp mem).2.2
  rw [← total.cost, ← total.constant]
  apply total.congr
  intro x t inc pos
  have step := pol x t inc pos
  rw [Policy, ite_eq_right openTop] at step
  obtain ⟨next, rfl, follow⟩ := step
  have strong := follow (u _) ⟨(hv _ hk.1).2, Int.le_refl _⟩
  rw [ite_eq_left ahead] at strong
  rw [Tree.cost_probe, strong, first_cost hk]

/-- On a common reply, carry every tree down its branch. In particular
the leader choice and the subsequent orders can depend on that reply. -/
private theorem child (openTop : l h ≠ u h) (pol : OnSupport ps (Policy n h l u (p+1)))
    (hi : best u n < n) (hs : Inside l u s n) :
    let k := best u n
    let left := put l k (s k)
    let right := put u k (s k)
    OnSupport (Rigid.descend (s k) ps) (fun d =>
      if wins (s k) k (l h) h then d = search n left right n
      else Policy n h left right p d) := by
  dsimp only
  intro x t mem pos
  obtain ⟨⟨y,old⟩, inc, eq⟩ := List.mem_map.mp mem
  cases eq
  have step := pol y old inc pos
  rw [Policy, ite_eq_right openTop] at step
  obtain ⟨next, rfl, follow⟩ := step
  exact follow _ (hs _ hi)

theorem no_saving (hv : Inside l u l n) (hh : Top l n h)
    (size : (above u n h).length = p) (pol : OnSupport ps (Policy n h l u p))
    (ok : OnSupport qs (fun t => t.IndexSound l u n)) (same : mass ps = mass qs)
    (bound : ∀ r, Inside l u r n → work r qs ≤ work r ps) (hs : Inside l u s n) :
    work s ps ≤ work s qs := by
  induction p generalizing l u ps qs with
  | zero =>
    by_cases fixed : l h = u h
    · exact fixed_bound hh fixed (fun x t mem pos => (pol x t mem pos).known fixed) ok same hs
    by_cases safe : Dominates u n h (l h)
    · have zero : work s ps = 0 := by
        rw [← total.cost, ← Nat.mul_zero (mass ps), ← total.constant]
        apply total.congr
        intro x t mem pos
        have base := pol x t mem pos
        rw [Policy, ite_eq_right fixed, ite_eq_left safe] at base
        rw [base]; rfl
      rw [zero]
      exact Nat.zero_le _
    have state : Middle l u n h := by
      refine ⟨hv, hh, top_if_empty hh.1 size, ?_⟩
      apply Classical.byContradiction
      intro absent
      exact safe (fun j hj ne ahead => absent ⟨j, mem_rivals.mpr ⟨hj, ne, ahead⟩⟩)
    have c : Contest l u n h ps qs := by
      refine ⟨state, ?_, ok, same, bound⟩
      intro x t mem pos
      have base := pol x t mem pos
      rwa [Policy, ite_eq_right fixed, ite_eq_right safe] at base
    exact Nat.le_of_eq (c.equal hs).symm
  | succ p ih =>
    by_cases fixed : l h = u h
    · exact fixed_bound hh fixed (fun x t mem pos => (pol x t mem pos).known fixed) ok same hs
    let k := best u n
    have key : Top u n k := best_top u (Nat.zero_lt_of_lt hh.1)
    have mem := top_above key hh.1 (by omega)
    have hu : Inside l u u n := fun j hj => ⟨(hv j hj).2, Int.le_refl _⟩
    have cap := bound u hu
    rw [fast hv hh fixed size pol, same] at cap
    have first := peel fixed pol
    have other := upper_forces hv hh key (mem_rivals.mp mem).2.1 ok cap
    have rest := Rigid.supported other ok hs key.1
    have massNext : mass (Rigid.descend (s k) ps) = mass (Rigid.descend (s k) qs) := by
      rw [Rigid.mass_descend, Rigid.mass_descend, same]
    rw [Rigid.expense first s, Rigid.expense other s, same]
    apply Nat.add_le_add_right
    have sub := after_probe hs k
    have next := child fixed pol key.1 hs
    dsimp only at next
    by_cases strong : wins (s k) k (l h) h
    · simp only [show best u n = k from rfl, ite_eq_left strong] at next
      exact fixed_bound (new_leader hh key.1 strong) (by simp [put]) next rest massNext sub
    · simp only [show best u n = k from rfl, ite_eq_right strong] at next
      obtain ⟨fresh, len⟩ := reduced hv hh size strong
      apply ih (valid sub) fresh len next rest massNext _ sub
      intro r hr
      obtain ⟨old, agree⟩ := original hs key.1 hr
      have prev := bound r old
      rw [Rigid.expense first r, Rigid.expense other r, same, agree] at prev
      exact Nat.le_of_add_le_add_right prev

/-- Each listed component follows the policy on the original box. -/
def Admissible (l u : Scores) (n : Nat) (ps : Mixture) :=
  let h := best l n
  ∀ e ∈ ps, Policy n h l u (above u n h).length e.2

theorem Admissible.sound (valid : Admissible l u n ps) (hn : 0 < n) : Sound l u n ps :=
  fun e mem => (valid e mem).sound (best_top l hn) rfl

private def scale (k : Nat) (ps : Mixture) : Mixture := ps.map fun e => (k * e.1, e.2)

private theorem scaled (k : Nat) (ps : Mixture) (s : Scores) :
    mass (scale k ps) = k * mass ps ∧ work s (scale k ps) = k * work s ps := by
  induction ps with
  | nil => simp [scale, mass, work]
  | cons head rest ih =>
    obtain ⟨q,d⟩ := head
    change k * q + mass (scale k rest) = k * (q + mass rest) ∧
      k * q * d.cost s + work s (scale k rest) = k * (q * d.cost s + work s rest)
    rw [ih.1, ih.2, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    exact ⟨rfl, rfl⟩

private theorem kept (k : Nat) {P : Tree → Prop} (all : ∀ e ∈ ps, P e.2) :
    OnSupport (scale k ps) P := by
  intro x t mem _
  obtain ⟨e, inc, eq⟩ := List.mem_map.mp mem
  cases eq
  exact all _ inc

theorem Admissible.equal (pol : Admissible l u n ps) (hv : Inside l u l n) (hn : 0 < n)
    (ok : Sound l u n qs)
    (bound : ∀ r, Inside l u r n → mass ps * work r qs ≤ mass qs * work r ps)
    (hs : Inside l u s n) : mass ps * work s qs = mass qs * work s ps := by
  have step := no_saving (ps := scale (mass qs) ps) (qs := scale (mass ps) qs)
    hv (best_top l hn) rfl (kept _ pol) (kept _ ok)
    (by rw [(scaled _ _ s).1, (scaled _ _ s).1, Nat.mul_comm])
    (fun r hr => by rw [(scaled _ _ r).2, (scaled _ _ r).2]; exact bound r hr) hs
  rw [(scaled _ _ s).2, (scaled _ _ s).2] at step
  exact Nat.le_antisymm (bound s hs) step

/-- Any positive-mass mixture of admissible policies is Pareto optimal
against all sound finite mixtures of adaptive index trees. -/
theorem Admissible.pareto (pol : Admissible l u n ps) (hv : Inside l u l n)
    (hn : 0 < n) (pos : 0 < mass ps) : Pareto l u n ps :=
  ⟨pol.sound hn, pos, fun _ ok _ cap _ hs => pol.equal hv hn ok cap hs⟩

end Surveys
end AsIf.Head.Box.Index.Resume
