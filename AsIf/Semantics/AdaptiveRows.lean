import AsIf.Semantics.RowCodes
import AsIf.Semantics.Pruning

/-!
Adaptation cannot buy a cheaper worst case for whole-image probes.
Even though a reply contains n labels, an adversary can preserve a
family of schedules with at least one color class of the live rows
still available. These need not be consecutive rows. We charge only
queries on reachable paths of a deterministic protocol.
-/

namespace AsIf.Observation.Carry

variable {n m a b : Nat} {xs ys : List Nat} {h p r : Schedule}

namespace Family

/-- Fix the prefix before the first live row. Restart at that row.
Every subsequent live row may restart independently. -/
def live (h : Schedule) : List Nat → Schedule → Prop
  | [], _ => False
  | a :: xs, p =>
    (∀ j < a, p j = h j) ∧ p a = true ∧ ∀ j, a < j → p j = true → j ∈ xs

/-- A member of the family with no optional restarts. -/
def anchor (h : Schedule) (a : Nat) : Schedule :=
  fun j => if j < a then h j else decide (j = a)

private theorem first (h : Schedule) (a : Nat) (xs : List Nat) :
    live h (a :: xs) (anchor h a) := by
  simp only [live,anchor]
  refine ⟨fun j hj => ite_eq_left hj, by simp, ?_⟩
  intro j hj eq
  simp [show ¬j < a by omega,show j ≠ a by omega] at eq

private theorem restrict (order : (a :: xs).Pairwise (· < ·))
    (sub : b :: ys ⊆ a :: xs) (ok : live (anchor h a) (b :: ys) p) :
    live h (a :: xs) p := by
  obtain ⟨before,atB,after⟩ := ok
  have ab : a ≤ b := by
    rcases List.mem_cons.mp (sub List.mem_cons_self) with eq | mem
    · omega
    · have := (List.pairwise_cons.mp order).1 _ mem
      omega
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [before j (by omega)]
    exact ite_eq_left hj
  · by_cases eq : a = b
    · exact eq.symm ▸ atB
    · rw [before a (by omega)]
      simp [anchor]
  · intro j hj restart
    apply (List.mem_cons.mp (sub (a := j) ?_)).resolve_left (by omega)
    rcases Nat.lt_trichotomy j b with lt | eq | gt
    · rw [before _ lt] at restart
      simp [anchor,show ¬j < a by omega,show j ≠ a by omega] at restart
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons.mpr (.inr (after _ gt restart))

private theorem flat {α : Type} {x : Sample α} {c : α}
    (same : ∀ j ∈ a :: xs, x j = c) (ok : live h (a :: xs) p) (j : Nat) :
    scan copy x p j = if j < a then scan copy x h j else c := by
  obtain ⟨before,atA,after⟩ := ok
  induction j with
  | zero =>
    cases a with
    | zero => exact same _ List.mem_cons_self
    | succ a => rfl
  | succ j ih =>
    rw [scan,ih]
    rcases Nat.lt_trichotomy (j+1) a with lt | eq | gt
    · rw [ite_eq_left lt,ite_eq_left (show j < a by omega),before _ lt,scan]
    · subst a
      rw [atA,ite_eq_left rfl,ite_eq_right (Nat.lt_irrefl _)]
      exact same _ List.mem_cons_self
    · rw [ite_eq_right (show ¬j+1 < a by omega),ite_eq_right (show ¬j < a by omega)]
      by_cases fresh : p (j+1) = true
      · rw [ite_eq_left fresh]
        exact same _ (List.mem_cons_of_mem _ (after _ gt fresh))
      · rw [ite_eq_right fresh,copy]

end Family

open Family

/-- If a leaf works for this family it has at most one live row.
Otherwise toggle the second, keeping the whole prefix unchanged. -/
private theorem leaf {out : Fin n → Bool}
    (order : xs.Pairwise (· < ·)) (bound : ∀ j ∈ xs, j < n)
    (ok : ∀ p, live h xs p → out = profile n p) : xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | a :: b :: tail =>
    have lt : a < b := (List.pairwise_cons.mp order).1 _ List.mem_cons_self
    have hb := bound b (by simp)
    let r : Schedule := fun j => if j = b then true else anchor h a j
    have alt : live h (a :: b :: tail) r := by
      refine ⟨?_,?_,?_⟩
      · intro i hi
        simp [r,anchor,hi,show i ≠ b by omega]
      · simp [r,anchor]
      · intro j hj fresh
        by_cases eq : j = b
        · simp [eq]
        · simp [r,anchor,eq,show ¬j < a by omega,show j ≠ a by omega] at fresh
    have collision := congrFun ((ok _ (first h a _)).symm.trans (ok r alt)) ⟨b,hb⟩
    simp [profile,r,anchor,show b ≠ 0 by omega,show ¬b < a by omega,show b ≠ a by omega] at collision

abbrev Tree (m n : Nat) := Protocol Unit (Sample (Fin m)) (Fin n → Fin m) (Fin n → Bool)

def respond (n m : Nat) (_ : Unit) (x : Sample (Fin m)) := image n copy x

def answer (t : Tree m n) (p : Schedule) :=
  Protocol.run (respond n m) (fun _ => p) t

def cost (t : Tree m n) (p : Schedule) :=
  (Protocol.trace () (respond n m) (fun _ => p) t).length

/-- Every nonempty color class supplies a *single* possible reply to
the complete image. Thus each has the bound for one fewer query. -/
private theorem count {k : Nat} {x : Sample (Fin m)} (order : xs.Pairwise (· < ·))
    (bound : ∀ c : Fin m, (xs.filter (fun j => x j == c)).length ≤ k) :
    xs.length ≤ m*k := by
  let part := fun c => xs.filter (fun j => x j == c)
  have total (cs : List (Fin m)) : (cs.flatMap part).length ≤ cs.length*k := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (bound c)
  have unique : xs.Nodup := order.imp (fun lt => Nat.ne_of_lt lt)
  have cover : xs ⊆ (List.finRange m).flatMap part := by
    intro i hi
    exact List.mem_flatMap.mpr ⟨x i,List.mem_finRange _,List.mem_filter.mpr ⟨hi,by simp⟩⟩
  have all := total (List.finRange m)
  rw [List.length_finRange] at all
  exact Nat.le_trans (unique.length_le_of_subset cover) all

/-- Each color class yields a subfamily with a common image. Bounding
the number of rows in such subfamilies by `k` pays for one image. -/
theorem Family.image_bound {k : Nat} (n : Nat) (h : Schedule) (x : Sample (Fin m))
    (order : (a :: xs).Pairwise (· < ·))
    (limit : ∀ (ys : List Nat) (h' : Schedule) (reply : Fin n → Fin m),
      ys.Pairwise (· < ·) → ys ⊆ a :: xs →
      (∀ p, live h' ys p → live h (a :: xs) p ∧ image n copy x p = reply) →
      ys.length ≤ k) :
    (a :: xs).length ≤ m * k := by
  apply count (x := x) order
  intro c
  let keep := fun j => x j == c
  generalize eq : (a :: xs).filter keep = rest
  have sub : rest ⊆ a :: xs := eq ▸ List.filter_sublist.subset
  have sorted : rest.Pairwise (· < ·) := eq ▸ order.filter keep
  have mono (i : Nat) (hi : i ∈ rest) : x i = c := by
    rw [← eq] at hi
    exact beq_iff_eq.mp (List.mem_filter.mp hi).2
  cases rest with
  | nil => exact Nat.zero_le _
  | cons b ys =>
    let h' := anchor h a
    let reply := fun i : Fin n => if i.val < b then scan copy x h' i else c
    exact limit _ h' reply sorted sub (fun _ hp =>
      ⟨restrict order sub hp,funext fun i => flat mono hp i⟩)

private theorem lower (pos : 0 < m) (t : Tree m n)
    (order : xs.Pairwise (· < ·)) (bound : ∀ j ∈ xs, j < n)
    (d : Nat) (ok : ∀ p, live h xs p → answer t p = profile n p ∧ cost t p ≤ d) :
    xs.length ≤ m^d := by
  induction t generalizing h xs d with
  | done out =>
    exact Nat.le_trans (leaf (out := out) order bound (fun p hp => (ok p hp).1))
      (Nat.one_le_pow _ _ pos)
  | ask g x next ih =>
    cases g
    cases xs with
    | nil => exact Nat.zero_le _
    | cons a xs =>
      have need : 0 < d := by
        have hd := (ok _ (first h a xs)).2
        simp [cost,Protocol.trace] at hd
        omega
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt need)
      rw [Nat.pow_succ']
      apply Family.image_bound n h x order
      intro ys h' reply sorted sub branch
      apply ih reply (h := h') sorted (fun i hi => bound _ (sub hi))
      intro p hp
      obtain ⟨member,responds⟩ := branch p hp
      have same : respond n m () x p = reply := responds
      obtain ⟨correct,time⟩ := ok p member
      simp only [answer,Protocol.run,same] at correct
      simp only [cost,Protocol.trace,same,ite_true,List.length_cons,
        Nat.succ_le_succ_iff] at time
      exact ⟨correct,time⟩

/-- The bound holds even for adaptive strategies that stop early on
easy inputs and ask a different question following each possible image. -/
theorem adaptive_lower (pos : 0 < m) {t : Tree m n} {d : Nat}
    (ok : ∀ p, answer t p = profile n p ∧ cost t p ≤ d) :
    n ≤ m^d := by
  have h := lower (h := fun _ => false) (xs := List.range n) pos t
    List.pairwise_lt_range (fun _ hi => List.mem_range.mp hi) d (fun p _ => ok p)
  simpa using h

end AsIf.Observation.Carry
