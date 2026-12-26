import AsIf.Optimizations.HeadResumeCore
import AsIf.Optimizations.HeadSupport

/-!
Resume score search on the first rival that beats the current floor.
Earlier weak replies remain known. The transformed survey is equivalent
to a direct loop that never needs the original rival ceilings after that
point. Lifting the transformation to mixtures preserves each weight and
all pointwise upper bounds, including the sharp budget frontier.
-/

namespace AsIf.Head.Box.Index.Resume

variable {l u s : Scores} {n h i p q b : Nat} {rows : List Nat} {ps : Mixture}
    {f : Nat → Nat}

/-- Scan a contested leader's rivals in a chosen order. The first
strong reply fixes the lower leader in the updated box. -/
def scan (n h : Nat) (l u : Scores) : List Nat → Tree
  | [] => .leaf h 0
  | i :: rest => .probe i fun a =>
    let left := put l i a
    let right := put u i a
    if wins a i (l h) h then search n left right n
    else scan n h left right rest

/-- On a suffix the old survey still carries its initial endpoints.
Only its original leader's floor matters to the transformed tree. -/
theorem scan_state {low high : Scores} (hh : Top l n h) (openTop : l h ≠ u h)
    (anchor : low h = l h) (nd : rows.Nodup) (live : rows ⊆ rivals l u n h) :
    tree n l u (Survey.scan low high n h rows) = scan n h l u rows := by
  induction rows generalizing l u with
  | nil => exact leaf hh openTop
  | cons i rest ih =>
    have mem := live (List.mem_cons_self ..)
    obtain ⟨hi, ne, _⟩ := mem_rivals.mp mem
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nd
    rw [Survey.scan, probe hh openTop mem, scan]
    apply congrArg (Tree.probe i)
    funext a
    by_cases ahead : wins a i (l h) h
    · simp only [anchor, ite_eq_left ahead]
      exact strong hh hi ahead _
    · simp only [anchor, ite_eq_right ahead]
      refine ih (same_leader hh ne ahead) (by simpa [put, ne] using openTop)
        (by simpa [put, ne] using anchor) distinct ?_
      intro j hj
      have distinctRow : i ≠ j := by rintro rfl; exact fresh hj
      obtain ⟨hj', other, possible⟩ := mem_rivals.mp (live (List.mem_cons_of_mem _ hj))
      exact mem_rivals.mpr ⟨hj', other, by simpa [put, distinctRow, ne] using possible⟩

theorem survey_sound (hh : Top l n h) (order : rows.Perm (rivals l u n h)) :
    (Survey.scan l u n h rows).IndexSound l u n := by
  intro a ha
  have hw := best_top a (Nat.zero_lt_of_lt hh.1)
  rw [Survey.scan_eq ha hw hh.1 (fun _ mem => (mem_rivals.mp (order.mem_iff.mp mem)).1)
    ((winner_mem ha hw hh.1).imp_right order.mem_iff.mpr)]
  exact hw

/-- On a fixed leader use score search immediately. Otherwise the
direct loop above needs only the current endpoints and remaining rows. -/
def survey (n h : Nat) (l u : Scores) (rows : List Nat) : Tree :=
  if l h = u h then search n l u n else scan n h l u rows

theorem survey_eq (hh : Top l n h) (order : rows.Perm (rivals l u n h)) :
    tree n l u (Survey.scan l u n h rows) = survey n h l u rows := by
  unfold survey
  split
  · exact fixed hh ‹_› _
  · exact scan_state hh ‹_› rfl (order.nodup_iff.mpr (rivals_nodup ..))
      (fun _ mem => order.mem_iff.mp mem)

theorem survey_improves (hs : Inside l u s n) (hh : Top l n h)
    (order : rows.Perm (rivals l u n h)) :
    Improves n s (Survey.scan l u n h rows) (survey n h l u rows) := by
  rw [← survey_eq hh order]
  exact improves (survey_sound hh order) hs

/-- Preserve the compulsory initial probes of the adaptive strategy.
The first successful probe at any stage can resume score search. -/
def adaptive (back : Bool) (n h : Nat) (l u : Scores) (p : Nat) :=
  tree n l u (adapt back n h l u p)

theorem adaptive_base (hh : Top l n h) (back : Bool) :
    adaptive back n h l u 0 = survey n h l u (order h h (rivals l u n h) back) := by
  rw [adaptive, adapt]
  apply survey_eq hh
  cases back <;> simp [order, List.reverse_perm]

theorem adaptive_step (hv : Inside l u l n) (hh : Top l n h) (openTop : l h ≠ u h)
    (size : (above u n h).length = p+1) (back : Bool) :
    adaptive back n h l u (p+1) =
      let k := best u n
      Tree.probe k fun a =>
        let left := put l k a
        let right := put u k a
        if wins a k (l h) h then search n left right n
        else adaptive back n h left right p := by
  have hk := best_top u (Nat.zero_lt_of_lt hh.1)
  have mem := above_subset hv hh.1 (top_above hk hh.1 (by omega))
  rw [adaptive, adapt]
  dsimp only
  rw [probe hh openTop mem]
  apply congrArg (Tree.probe (best u n))
  funext a
  by_cases ahead : wins a (best u n) (l h) h
  · simp only [ite_eq_left ahead]
    exact strong hh hk.1 ahead _
  · simp only [ite_eq_right ahead, adaptive]

theorem adapt_sound (hh : Top l n h) (size : (above u n h).length = p) (back : Bool) :
    (adapt back n h l u p).IndexSound l u n := by
  intro a ha
  have hw := best_top a (Nat.zero_lt_of_lt hh.1)
  rw [adapt_correct ha hw hh size back]
  exact hw

theorem adaptive_improves (hs : Inside l u s n) (hh : Top l n h)
    (size : (above u n h).length = p) (back : Bool) :
    Improves n s (adapt back n h l u p) (adaptive back n h l u p) :=
  improves (adapt_sound hh size back) hs

/-- Choose the same component with the same probability before the
input is revealed. Each component uses only its own observations. -/
def mixture (l u : Scores) (n : Nat) (ps : Mixture) : Mixture :=
  ps.map fun entry => (entry.1, tree n l u entry.2)

theorem weights (l u : Scores) (n : Nat) (ps : Mixture) :
    (mixture l u n ps).map Prod.fst = ps.map Prod.fst := by
  simp [mixture, Function.comp_def]

theorem mass_eq (l u : Scores) (n : Nat) (ps : Mixture) :
    mass (mixture l u n ps) = mass ps := by
  induction ps with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    exact congrArg (x + ·) ih

theorem mixture_sound (ok : Sound l u n ps) : Sound l u n (mixture l u n ps) := by
  intro e mem
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp mem
  exact sound (ok entry hentry)

theorem work_le (ok : Sound l u n ps) (hs : Inside l u s n) :
    work s (mixture l u n ps) ≤ work s ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    exact Nat.add_le_add (Nat.mul_le_mul_left x (cost_le (ok _ (List.mem_cons_self ..)) hs))
      (ih (fun entry mem => ok entry (List.mem_cons_of_mem _ mem)))

/-- Any valid bound transfers, even for a nonmonotone allowance. -/
theorem within (ok : Sound l u n ps) (fits : WithinBudget l u n b f ps) :
    WithinBudget l u n b f (mixture l u n ps) := by
  intro a seen w ha hw cert
  rw [mass_eq]
  exact Nat.le_trans (Nat.mul_le_mul_left b (work_le ok ha)) (fits a seen w ha hw cert)

def balance (l u : Scores) (n : Nat) (f : Nat → Nat) :=
  mixture l u n (Index.balance l u n f)

/-- The improved mixture meets a nondecreasing budget exactly when any
finite mixture can meet it. This uses the original lower bound for all
trees and the pointwise improvement for the constructive direction. -/
theorem frontier (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) (den : 0 < b) (inc : Increasing f) :
    (Sound l u n (balance l u n f) ∧ 0 < mass (balance l u n f) ∧
      WithinBudget l u n b f (balance l u n f)) ↔ b * delta q ≤ capacity p q f := by
  constructor
  · intro ok
    exact (Index.frontier hv hn params den inc).mp ⟨_, ok⟩
  intro room
  obtain ⟨ok, pos, fits⟩ := balance_upper hn den params inc room
  exact ⟨mixture_sound ok, by rw [balance, mass_eq]; exact pos, within ok fits⟩

def tuned (l u : Scores) (n : Nat) := balance l u n (fun k => k)

theorem tuned_work (hn : 0 < n) (hs : Inside l u s n) :
    work s (tuned l u n) ≤ work s (Index.tuned l u n) := by
  have e : splitCounts l u n = ((splitCounts l u n).1, (splitCounts l u n).2) := rfl
  exact work_le (Index.tuned_upper hn e).1 hs

theorem tuned_upper (hn : 0 < n) (params : splitCounts l u n = (p,q)) :
    Sound l u n (tuned l u n) ∧ 0 < mass (tuned l u n) ∧
      ∀ a seen w, Inside l u a n → Top a n w → IndexCertificate l u a n seen w →
        work a (tuned l u n) ≤ (mass (tuned l u n) + delta q) * seen.length := by
  obtain ⟨ok, pos, bound⟩ := Index.tuned_upper hn params
  change Sound l u n (mixture l u n (Index.tuned l u n)) ∧ _
  unfold tuned balance
  rw [mass_eq]
  refine ⟨mixture_sound ok, pos, ?_⟩
  intro a seen w ha hw cert
  exact Nat.le_trans (work_le ok ha) (bound a seen w ha hw cert)

section Example

private def low : Scores := fun _ => 0
private def highRow : Scores := fun i => if i % 2 = 0 then 2 else 1
private def actual : Scores := fun i => if i % 2 = 0 then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Each resumed survey saves one probe. The score component keeps
its two probes. Expected work falls from 32/14 to 30/14. -/
theorem strict :
    Inside low highRow actual 4 ∧ splitCounts low highRow 4 = (0,3) ∧
    ((adapt false 4 0 low highRow 0).run actual).2 = [1,2,0,3] ∧
    ((adapt true 4 0 low highRow 0).run actual).2 = [3,2,0,1] ∧
    ((adaptive false 4 0 low highRow 0).run actual).2 = [1,2,0] ∧
    ((adaptive true 4 0 low highRow 0).run actual).2 = [3,2,0] ∧
    mass (Index.tuned low highRow 4) = 14 ∧ mass (tuned low highRow 4) = 14 ∧
    work actual (Index.tuned low highRow 4) = 32 ∧ work actual (tuned low highRow 4) = 30 := by
  unfold Inside
  decide +kernel

end Example

end AsIf.Head.Box.Index.Resume
