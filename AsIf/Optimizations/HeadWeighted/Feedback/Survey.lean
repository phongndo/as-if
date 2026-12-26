import AsIf.Optimizations.HeadWeighted.Feedback.Lower

/-!
A survey switches to ordinary score search on a strong rival reply, or
after paying more than one for a weak reply with rivals left. All known
scores remain fixed. This decision uses only prices already paid.

Two cases matter. When a certificate reads the winner we may charge
score search to that certificate and bound the survey prefix separately.
Otherwise all rivals are in the certificate. Charge the prefix directly
to those rows, allowing at most one extra winner probe.
-/

namespace AsIf.Head.Box.Index.Weighted.Feedback.Integral

variable {n h w i j R : Nat} {l u s : Scores} {c : Prices} {rows seen : List Nat}

/-- One order of the rivals, with an early exit on a costly reply.
A weak final reply certifies h without another probe at any price. -/
def scan (n h : Nat) (l u : Scores) : List Nat → Policy
  | [] => .leaf h 0
  | i :: tail => .probe i fun x paid =>
    let floor := put l i x
    let ceiling := put u i x
    if wins x i (l h) h ∨ (1 < paid ∧ tail ≠ []) then
      Policy.blind (search n floor ceiling n)
    else scan n h floor ceiling tail

/-- Specialize a survey for analysis at a fixed price vector. -/
def tree (c : Prices) (n h : Nat) (l u : Scores) (rows : List Nat) :=
  (scan n h l u rows).specialize (fun i _ => c i)

private theorem step :
    tree c n h l u (i :: rows) = .probe i fun x =>
      if wins x i (l h) h ∨ (1 < c i ∧ rows ≠ []) then
        search n (put l i x) (put u i x) n
      else tree c n h (put l i x) (put u i x) rows := by
  rw [tree,scan,Policy.specialize]
  apply congrArg (Tree.probe i)
  funext x
  split
  · exact blind_tree ..
  · rfl

private theorem finish_scan : tree c n h l u [] = .leaf h 0 := rfl

private theorem correct (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (ok : ValidOrder n h rows) (live : w = h ∨ w ∈ rows) :
    ((tree c n h l u rows).run s).1.1 = w := by
  induction rows generalizing l u with
  | nil => simpa [finish_scan,Tree.run] using (live.resolve_right (by simp)).symm
  | cons i tail ih =>
    obtain ⟨_, ne⟩ := ok _ (List.mem_cons_self ..)
    simp only [step, Tree.run]
    split
    · exact (search_sound _ _ (Nat.zero_lt_of_lt hw.1) _ (after_probe hs i)).1.unique hw
    · rename_i stay
      have weak : ¬ wins (s i) i (l h) h := fun win => stay (.inl win)
      refine ih (after_probe hs i) (same_leader hh ne weak)
        (fun _ m => ok _ (List.mem_cons_of_mem _ m)) ?_
      rcases live with eq | mem
      · exact .inl eq
      rcases List.mem_cons.mp mem with rfl | mem
      · have lower := hs h hh.1
        have lead := hw.2 h hh.1
        unfold Leads wins at *
        omega
      · exact .inr mem

theorem sound (hh : Top l n h) (perm : rows.Perm (rivals l u n h)) :
    (tree c n h l u rows).IndexSound l u n := by
  intro s hs
  have hw := best_top s (Nat.zero_lt_of_lt hh.1)
  rw [correct hs hw hh (allowed perm) ((winner_mem hs hw hh.1).imp_right perm.mem_iff.mpr)]
  exact hw

private def special (s l : Scores) (h : Nat) (c : Prices) (i : Nat) :=
  wins (s i) i (l h) h ∨ 1 < c i

private theorem quiet (ok : ValidOrder n h rows) (range : Between (fun _ => 1) (fun _ => R) c)
    (all : ∀ i ∈ rows, ¬ special s l h c i) :
    price c s (tree c n h l u rows) = rows.length := by
  induction rows generalizing l u with
  | nil => rfl
  | cons i tail ih =>
    have ne := (ok _ (List.mem_cons_self ..)).2
    have first := all _ (List.mem_cons_self ..)
    unfold special at first
    have unit : c i = 1 := Nat.le_antisymm (Nat.le_of_not_gt fun over => first (.inr over))
      (range i).1
    rw [step,price_probe,List.length_cons]
    split
    · rename_i stop
      exact False.elim (first (stop.imp_right And.left))
    · have rest := ih (l := put l i (s i)) (u := put u i (s i))
        (fun _ m => ok _ (List.mem_cons_of_mem _ m))
        (fun j m => by simpa [special,put,ne] using all j (List.mem_cons_of_mem _ m))
      rw [rest,unit,Nat.add_comm]

private theorem resume (hs : Inside l u s n) (hw : Top s n w) (hi : i < n)
    (cert : IndexCertificate l u s n seen w) (hit : w ∈ seen) :
    price c s (search n (put l i (s i)) (put u i (s i)) n) ≤ bill c seen := by
  have keep : IndexCertificate (put l i (s i)) (put u i (s i)) s n seen w :=
    fun t ht => cert t ⟨(Resume.original hs hi ht.1).1, ht.2⟩
  exact (score_le (after_probe hs i) hw keep c).2 hit

/-- Before a particular strong or expensive reply, each continuing
probe cost exactly one. Either we switch no later than that reply,
or the survey ends with that last expensive weak reply. -/
private theorem prefix_bound (hs : Inside l u s n) (hw : Top s n w)
    (range : Between (fun _ => 1) (fun _ => R) c)
    (cert : IndexCertificate l u s n seen w) (hit : w ∈ seen)
    (target : special s l h c j) (front back : List Nat)
    (ok : ValidOrder n h (front ++ j :: back)) :
    price c s (tree c n h l u (front ++ j :: back)) ≤ bill c seen + front.length + R := by
  induction front generalizing l u with
  | nil =>
    have hi := (ok j (by simp)).1
    have cap : c j ≤ R := (range j).2
    rw [List.nil_append,step,price_probe,List.length_nil]
    split
    · have := resume (c := c) hs hw hi cert hit
      omega
    · rename_i stay
      have last : back = [] := by
        unfold special at target
        by_cases nil : back = []
        · exact nil
        · exact False.elim (stay (target.imp_right (fun over => ⟨over,nil⟩)))
      rw [last,finish_scan]
      change c j + 0 ≤ _
      omega
  | cons i front ih =>
    obtain ⟨hi,ne⟩ := ok i (by simp)
    have cap : c i ≤ R := (range i).2
    rw [List.cons_append,step,price_probe,List.length_cons]
    split
    · have := resume (c := c) hs hw hi cert hit
      omega
    · rename_i stay
      have unit : c i ≤ 1 := Nat.le_of_not_gt fun over => stay (.inr ⟨over,by simp⟩)
      have rest := ih (after_probe hs i)
        (fun t ht => cert t ⟨(Resume.original hs hi ht.1).1,ht.2⟩)
        (by simpa [special,put,ne] using target)
        (fun _ m => ok _ (List.mem_cons_of_mem _ m))
      omega

/-- For a certificate containing the winner, pick any strong or costly
reply as target. Its two prefixes in opposite orders contain q−1 rows
in total. With no target, both scans cost q and the certificate costs
at least one. -/
theorem pair_hit (hs : Inside l u s n) (hw : Top s n w) (ok : ValidOrder n h rows)
    (range : Between (fun _ => 1) (fun _ => R) c)
    (cert : IndexCertificate l u s n seen w) (hit : w ∈ seen) :
    price c s (tree c n h l u rows) + price c s (tree c n h l u rows.reverse) ≤
      2 * bill c seen + twice R rows.length := by
  have rev : ValidOrder n h rows.reverse := fun i m => ok i (List.mem_reverse.mp m)
  by_cases any : ∃ i ∈ rows, special s l h c i
  · obtain ⟨i,mem,target⟩ := any
    obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
    rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at rev ⊢
    have a := prefix_bound hs hw range cert hit target front back ok
    have b := prefix_bound hs hw range cert hit target back.reverse front.reverse rev
    simp only [List.length_append,List.length_cons,List.length_reverse,twice] at a b ⊢
    omega
  · have none : ∀ i ∈ rows, ¬ special s l h c i := fun i m t => any ⟨i,m,t⟩
    rw [quiet ok range none,quiet rev range (fun i m => none i (List.mem_reverse.mp m)),
      List.length_reverse,bill.erase c hit]
    have unit : 1 ≤ c w := (range w).1
    unfold twice
    omega

private theorem covered (hs : Inside l u s n) (hw : Top s n w)
    (ok : ValidOrder n h rows) (nd : rows.Nodup)
    (cert : IndexCertificate l u s n seen w) (sub : rows ⊆ seen) :
    price c s (tree c n h l u rows) ≤ bill c seen + c w := by
  induction rows generalizing l u seen with
  | nil => exact Nat.zero_le _
  | cons i tail ih =>
    have hi := (ok _ (List.mem_cons_self ..)).1
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    have rem := residual hs hw hi cert
    rw [step,price_probe,bill.erase c mem]
    split
    · have := (score_le (after_probe hs i) hw rem c).1
      omega
    · have bound := ih (after_probe hs i) (fun _ m => ok _ (List.mem_cons_of_mem _ m))
        distinct rem (by
          intro j m
          have ne : j ≠ i := by rintro rfl; contradiction
          exact (List.mem_erase_of_ne ne).mpr (rest m))
      omega

/-- If the winner is omitted then all rivals are weak and certified.
A survey surcharge requires at least one additional unit in that bill.
This step uses the integer price grid. -/
theorem miss (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (perm : rows.Perm (rivals l u n h)) (range : Between (fun _ => 1) (fun _ => R) c)
    (cert : IndexCertificate l u s n seen w) (skip : w ∉ seen) :
    rows.length ≤ bill c seen ∧
      price c s (tree c n h l u rows) ≤ bill c seen + c w ∧
      (bill c seen ≤ rows.length → price c s (tree c n h l u rows) ≤ bill c seen) := by
  obtain ⟨_,sub,weak⟩ := omitted hs hw hh cert skip
  have inc : rows ⊆ seen := fun _ m => sub (perm.mem_iff.mp m)
  have nd := perm.symm.nodup (rivals_nodup ..)
  have lower (xs : List Nat) : xs.length ≤ bill c xs := by
    rw [← bill.unit]
    exact bill.le fun i _ => (range i).1
  have paid := bill.mono c nd inc
  have size := Nat.le_trans (lower rows) paid
  refine ⟨size,covered hs hw (allowed perm) nd cert inc,?_⟩
  intro small
  refine Nat.le_trans (Nat.le_of_eq (quiet (allowed perm) range ?_)) size
  intro i m flag
  unfold special at flag
  have over := flag.resolve_left (weak i (perm.mem_iff.mp m))
  rw [bill.erase c m] at paid
  have cost := lower (rows.erase i)
  have length := List.length_erase_of_mem m
  omega

end AsIf.Head.Box.Index.Weighted.Feedback.Integral
