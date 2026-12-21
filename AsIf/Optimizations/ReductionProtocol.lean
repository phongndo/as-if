import AsIf.Optimizations.ReductionRotation

/-!
Allow adaptive, perfect verification. The lower bound gives the
verifier the entire induced ordered tree at each step. The optimal
verifier factors its decision through just one bit per test.
-/
namespace AsIf.Reduction
open Monitor Tree

def Pattern.support (p : Pattern) (s : Style) : Support :=
  fun i => p.query s i != 0

def Tree.trimmed (q : Nat → Nat) : Option Tree → Nat
  | none => 0
  | some t => t.eval q

variable {p : Pattern} {t u : Tree}

private theorem unital (s : Style) (g : p.labels.Distinct) (ht : t.Valid) :
    Probe.add 0 (t.eval (p.query s)) = t.eval (p.query s) ∧
    Probe.add (t.eval (p.query s)) 0 = t.eval (p.query s) := by
  rw [← p.word]
  exact pad (Labels.reaches s g ht)

/-- Padded and induced executions give exactly the same word on these
probes. This claim is about the specified words and mode only. -/
theorem pruning (s : Style) (g : p.labels.Distinct) (ht : t.Valid) :
    trimmed (p.query s) (t.prune (p.support s)) = t.eval (p.query s) := by
  induction t with
  | tip i =>
    rw [prune, eval, Pattern.support]
    split
    · rfl
    · rename_i h
      have e : p.query s i = 0 := by simpa using h
      rw [e]
      change 0 = Probe.leaf 0
      decide +kernel
  | join a b ha hb =>
    rw [prune,eval]
    have l := ha ht.1
    have r := hb ht.2.1
    cases e : a.prune (p.support s) with
    | none =>
      rw [e,trimmed] at l
      rw [← l,(unital s g ht.2.1).1]
      exact r
    | some x =>
      cases f : b.prune (p.support s) with
      | none =>
        rw [f,trimmed] at r
        rw [e] at l
        rw [← r,(unital s g ht.1).2]
        exact l
      | some y =>
        rw [e,trimmed] at l
        rw [f,trimmed] at r
        rw [← l,← r]
        rfl

inductive Protocol where
  | answer (ok : Bool)
  | ask (q : Support) (next : Option Tree → Protocol)

namespace Protocol

def run (t : Tree) : Protocol → Bool
  | answer ok => ok
  | ask q next => run t (next (t.prune q))

def path (t : Tree) : Protocol → List Support
  | answer _ => []
  | ask q next => q :: path t (next (t.prune q))

def Exact (t : Tree) (v : Protocol) :=
  ∀ u : Tree, u.Valid → t.Same u → (v.run u = true ↔ t.Aligned u)

theorem fixed {v : Protocol} (d : ∀ q ∈ v.path t, t.prune q = u.prune q) :
    v.run t = v.run u := by
  induction v with
  | answer => rfl
  | ask q next ih =>
    rw [path] at d
    rw [run,run, ← d q List.mem_cons_self]
    exact ih _ (fun i h => d i (List.mem_cons_of_mem _ h))

theorem self (t : Tree) : t.Aligned t := by
  induction t with
  | tip i => exact .atom i
  | join _ _ l r => exact .direct l r

theorem Exact.determines {v : Protocol} (h : v.Exact t) (ht : t.Valid) :
    t.Determines (v.path t) := by
  intro u hu e d
  exact (h u hu e).mp (by rw [← fixed d]; exact (h t ht (fun _ => Iff.rfl)).mpr (self t))

theorem lower {v : Protocol} (ht : t.Valid) (h : v.Exact t)
    (l : ∀ q ∈ v.path t, t.active q ≤ 4) :
    (t.size - 1) / 2 ≤ (v.path t).length := by
  rw [← count t none]
  exact minimum ht (h.determines ht) l

def check (s : Style) : List Pattern → Bool → Protocol
  | [], ok => answer ok
  | r :: ps, ok =>
    ask (r.support s) fun x =>
      check s ps (ok && observe s r.labels.k (trimmed (r.query s) x))

theorem asked (t : Tree) (s : Style) (ps : List Pattern) (ok : Bool) :
    (check s ps ok).path t = ps.map (fun r => r.support s) := by
  induction ps generalizing ok with
  | nil => rfl
  | cons r ps ih => simp only [check,path,List.map_cons,ih]

theorem checks_iff (s : Style) (hu : u.Valid) (ps : List Pattern) (ok : Bool)
    (h : ∀ r ∈ ps, r.labels.Distinct) :
    (check s ps ok).run u = true ↔ ok = true ∧ ∀ r ∈ ps, r.accept s u = true := by
  induction ps generalizing ok with
  | nil => simp [check,run]
  | cons r ps ih =>
    rw [check,run,pruning s (h _ List.mem_cons_self) hu,
      ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    simp [Pattern.accept,and_assoc]

def verifier (s : Style) (t : Tree) := check s (plan t none) true

theorem upper (s : Style) (ht : t.Valid) :
    (verifier s t).Exact t ∧
    ((verifier s t).path t).length = (t.size - 1) / 2 ∧
    ∀ q ∈ (verifier s t).path t, t.active q ≤ 4 := by
  unfold verifier
  rw [asked, List.length_map, count]
  refine ⟨?_,rfl,?_⟩
  · intro u hu e
    have d : ∀ r ∈ plan t none, r.labels.Distinct := by
      intro r h
      exact (r.admissible ht (own ht r h).1 (own ht r h).2).1
    simp only [checks_iff s hu _ _ d, true_and, recognize s ht hu e]
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    change t.active (fun i => r.query s i != 0) ≤ 4
    rw [sparse s ht hr]
    split <;> decide

end Protocol
end AsIf.Reduction
