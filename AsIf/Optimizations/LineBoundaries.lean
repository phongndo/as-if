import AsIf.Optimizations.LineSnapshot
import AsIf.Semantics.IntervalPoints

/-!
A list of buffer sizes gives one cut after every buffer except the last.
A write to a cell of row `j` by an earlier row `i` reaches that read
exactly when a cut separates them. Conversely any subset of the internal
gaps is realized by a partition. Thus the interval problem permits exactly
the observations of this schedule model, with no fictitious completions.
-/

namespace AsIf.Optimizations.LineBatch

def cuts : List Nat → List Nat
  | [] => []
  | n :: ns => if ns = [] then [] else n :: (cuts ns).map (n + ·)

theorem cuts_length (ns : List Nat) : (cuts ns).length = ns.length - 1 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases empty : ns = []
    · subst ns; rfl
    rw [cuts, ite_eq_right empty, List.length_cons, List.length_map, ih, List.length_cons]
    have := List.length_pos_iff.mpr empty
    omega

theorem separates (ns : List Nat) (i j : Nat) (hj : j < ns.sum) :
    i < completed ns j ↔ ∃ x ∈ cuts ns, i < x ∧ x ≤ j := by
  induction ns generalizing i j with
  | nil => simp at hj
  | cons n ns ih =>
    rw [List.sum_cons] at hj
    by_cases early : j < n
    · rw [completed, ite_eq_left early]
      constructor
      · intro h; omega
      rintro ⟨x,m,_,_⟩
      rw [cuts] at m
      split at m
      · simp at m
      rcases List.mem_cons.mp m with rfl | h
      · omega
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      omega
    have ne : ns ≠ [] := by intro e; subst ns; simp at hj; omega
    rw [completed, ite_eq_right early, cuts, ite_eq_right ne]
    by_cases cross : i < n
    · exact iff_of_true (by omega) ⟨n,List.mem_cons_self,cross,by omega⟩
    have next := ih (i-n) (j-n) (by omega)
    constructor
    · intro hi
      obtain ⟨y,m,_,_⟩ := next.mp (by omega)
      exact ⟨n+y,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,m,rfl⟩),by omega,by omega⟩
    · rintro ⟨x,m,_,_⟩
      rcases List.mem_cons.mp m with rfl | h
      · omega
      obtain ⟨y,ym,rfl⟩ := List.mem_map.mp h
      have := next.mpr ⟨y,ym,by omega,by omega⟩
      omega

/-- Add one row to the first buffer, starting a singleton if necessary. -/
private def growFirst : List Nat → List Nat
  | [] => [1]
  | x :: xs => (x+1) :: xs

private theorem grow_cuts (ns : List Nat) :
    cuts (growFirst ns) = (cuts ns).map Nat.succ := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    rw [growFirst, cuts, cuts]
    split
    · rfl
    rw [List.map_cons,List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => by simp only [Function.comp_apply]; omega

open Classical in
noncomputable def partition : Nat → (Nat → Prop) → List Nat
  | 0, _ => []
  | n+1, C =>
    let tail := partition n (fun x => C (x+1))
    if C 1 then 1 :: tail else growFirst tail

theorem partition_positive (n : Nat) (C : Nat → Prop) : ∀ l ∈ partition n C, 0 < l := by
  induction n generalizing C with
  | zero => simp [partition]
  | succ n ih =>
    have grow (ns : List Nat) (pos : ∀ l ∈ ns, 0 < l) : ∀ l ∈ growFirst ns, 0 < l := by
      cases ns with
      | nil => simp [growFirst]
      | cons a ns =>
        intro l mem
        rcases List.mem_cons.mp mem with rfl | rest
        · omega
        · exact pos l (List.mem_cons_of_mem _ rest)
    rw [partition]
    dsimp only
    split
    · intro l mem
      rcases List.mem_cons.mp mem with rfl | rest
      · omega
      · exact ih _ _ rest
    · exact grow _ (ih _)

theorem partition_sum (n : Nat) (C : Nat → Prop) : (partition n C).sum = n := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih =>
    have g (ns : List Nat) : (growFirst ns).sum = ns.sum + 1 := by
      cases ns <;> simp only [growFirst, List.sum_cons, List.sum_nil] <;> omega
    rw [partition]
    dsimp only
    split
    · rw [List.sum_cons, ih, Nat.add_comm]
    · rw [g, ih]

open Classical in
private theorem tail_cuts {n : Nat} (hn : 0 < n) (C : Nat → Prop) :
    cuts (partition (n+1) C) =
      (if C 1 then [1] else []) ++ (cuts (partition n fun x => C (x+1))).map Nat.succ := by
  have ne : (partition n fun x => C (x+1)) ≠ [] := by
    intro e
    have total := partition_sum n fun x => C (x+1)
    rw [e,List.sum_nil] at total
    omega
  rw [partition]
  dsimp only
  split
  · rw [cuts,ite_eq_right ne, List.cons_append, List.nil_append]
    congr 1
    exact List.map_congr_left fun x _ => Nat.add_comm _ _
  · exact grow_cuts _

theorem partition_cuts (n : Nat) (C : Nat → Prop) (x : Nat) :
    x ∈ cuts (partition n C) ↔ 0 < x ∧ x < n ∧ C x := by
  induction n generalizing C x with
  | zero => simp [partition,cuts]
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      have one : partition 1 C = [1] := by
        rw [partition]
        simp [partition,growFirst]
      rw [one]
      exact iff_of_false (by simp [cuts]) (by rintro ⟨_,_,_⟩; omega)
    rw [tail_cuts (by omega),List.mem_append,List.mem_map]
    constructor
    · rintro (h | ⟨i,m,rfl⟩)
      · split at h
        · simp at h
          subst x
          exact ⟨by decide,by omega,‹_›⟩
        · simp at h
      · obtain ⟨_,_,last⟩ := (ih _ _).mp m
        exact ⟨by omega,by omega,last⟩
    · rintro ⟨pos,bound,yes⟩
      by_cases one : x = 1
      · subst x
        exact .inl (by simp [yes])
      · refine .inr ⟨x-1,(ih _ _).mpr ⟨by omega,by omega,?_⟩,by omega⟩
        rwa [Nat.sub_add_cancel (by omega)]

theorem partition_distinct (n : Nat) (C : Nat → Prop) : (cuts (partition n C)).Nodup := by
  induction n generalizing C with
  | zero => exact List.nodup_nil
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      rw [partition]
      simp [partition, growFirst, cuts]
    rw [tail_cuts (by omega)]
    have nodup : ((cuts (partition n (fun i => C (i+1)))).map Nat.succ).Nodup :=
      List.Pairwise.map Nat.succ (fun _ _ ne eq => ne (Nat.succ.inj eq)) (ih _)
    split
    · rw [List.cons_append,List.nil_append,List.nodup_cons]
      refine ⟨?_,nodup⟩
      intro h
      obtain ⟨x,mem,e⟩ := List.mem_map.mp h
      have := (partition_cuts _ _ _).mp mem
      omega
    · exact nodup

namespace Layout

open AsIf.Observation

variable {ι : Type} {w n : Nat} (d : Layout ι w)

/-- The potential cuts separating the unique writer from this reader.
An input cell without an earlier writer gives the empty interval. -/
def band (q : Fin n × Fin w) (x : Nat) :=
  ∃ i k, d.dst i k = d.src q.1.val q.2 ∧ i < x ∧ x ≤ q.1.val

theorem intervals (n : Nat) :
    Hit.Intervals (d.band (n := n)) n where
  bound q _ := by rintro ⟨_,_,_,_,h⟩; exact Nat.lt_of_le_of_lt h q.1.isLt
  between _ _ _ _ := by
    rintro ⟨i,k,e,_,_⟩ ⟨_,_,_,_,_⟩ _ _
    exact ⟨i,k,e,by omega,by omega⟩

theorem visible_iff (ns : List Nat) (q : Fin n × Fin w) (total : ns.sum = n) :
    d.visible ns q.1.val q.2 ↔ Hit.hit d.band (· ∈ cuts ns) q := by
  have lt : q.1.val < ns.sum := by omega
  constructor
  · rintro ⟨i,_,h,k,eq⟩
    obtain ⟨x,mem,l,r⟩ := (separates ns i q.1 lt).mp h
    exact ⟨x,⟨i,k,eq,l,r⟩,mem⟩
  · rintro ⟨x,⟨i,k,eq,l,r⟩,mem⟩
    exact ⟨i,Nat.zero_le _,(separates ns i q.1 lt).mpr ⟨x,mem,l,r⟩,k,eq⟩

theorem realize (n : Nat) (C : Nat → Prop) :
    Hit.hit (d.band (n := n)) (· ∈ cuts (partition n C)) = Hit.hit d.band C := by
  funext q
  apply propext
  constructor
  · rintro ⟨x,in_q,mem⟩
    exact ⟨x,in_q,((partition_cuts n C x).mp mem).2.2⟩
  · rintro ⟨x,in_q,mem⟩
    have bound := (d.intervals n).bound q x in_q
    have pos : 0 < x := by obtain ⟨_,_,_,_,_⟩ := in_q; omega
    exact ⟨x,in_q,(partition_cuts n C x).mpr ⟨pos,bound,mem⟩⟩

end Layout
end AsIf.Optimizations.LineBatch
