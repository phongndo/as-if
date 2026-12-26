import AsIfReal.GuardTests
import Mathlib.Data.Fintype.EquivFin

/-!
One probe of an input returns the verdicts for all entries. A faulty probe
can replace the entire vector. An erased probe leaves its position known.
Neither the input and entry types nor the set of positions must be finite.
Only each failure mask and the two noise budgets have to be finite.
-/

namespace AsIfReal.GuardBatches

open GuardTests

variable {X E I P A B H : Type}

/-- The distance requirement applies to different observations. Different
hidden states that give the same observation need no separation. -/
def Separated (send : H → P → A) (observe : H → B) (d : Nat) : Prop :=
  ∀ u v, observe u ≠ observe v →
    ∃ f : Fin d ↪ P, ∀ j, send u (f j) ≠ send v (f j)

def answers (bad : X × E → Finset I) (p : P → X) (s : I → Prop) (j : P) (k : E) : Prop :=
  verdict bad s (p j,k)

/-- One position may cover several masks. Multiple entries returning the
same mask at one position count only once for that mask. -/
def Covers (bad : X × E → Finset I) (p : P → X) (d : Nat) : Prop :=
  ∀ m : Required bad, ∃ f : Fin d ↪ P, ∀ j, ∃ k, bad (p (f j),k) = m.val

theorem distance_iff (bad : X × E → Finset I) (p : P → X) (d : Nat) :
    Separated (answers bad p) (verdict bad) d ↔ Covers bad p d := by
  classical
  constructor
  · intro ok m
    obtain ⟨s,t,diff,only⟩ := isolated bad m
    obtain ⟨f,all⟩ := ok s t diff
    refine ⟨f,?_⟩
    intro j
    by_contra missing
    apply all j
    funext k
    by_contra clash
    exact missing ⟨k,(only (p (f j),k)).mp clash⟩
  · intro cover s t diff
    obtain ⟨m,seen⟩ := distinction bad diff
    obtain ⟨f,all⟩ := cover m
    refine ⟨f,?_⟩
    intro j eq
    obtain ⟨k,hit⟩ := all j
    exact seen (p (f j),k) hit (congrFun eq k)

/-- Up to e substitutions of whole symbols and r marked erasures.
The decoder sees only the option-valued transcript. -/
def Received (e r : Nat) (sent : P → A) (got : P → Option A) : Prop :=
  ∃ lost wrong : Finset P, lost.card ≤ r ∧ wrong.card ≤ e ∧
    (∀ j, got j = none ↔ j ∈ lost) ∧
    ∀ j, j ∉ lost → j ∉ wrong → got j = some (sent j)

def Correctable (send : H → P → A) (observe : H → B) (e r : Nat) : Prop :=
  ∃ decode : (P → Option A) → B,
    ∀ u got, Received e r (send u) got → decode got = observe u

-- A finite support for the disagreements exists even for an infinite
-- transcript when the requested number of differing positions is absent.
private theorem few (q : P → Prop) (n : Nat) :
    (∃ u : Finset P, u.card ≤ n ∧ ∀ j, q j → j ∈ u) ↔
      ¬ ∃ f : Fin (n+1) ↪ P, ∀ j, q (f j) := by
  classical
  constructor
  · rintro ⟨u,size,inside⟩ ⟨f,all⟩
    have sub : Finset.univ.map f ⊆ u := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      exact inside _ (all i)
    have h : n+1 ≤ n := by simpa using (Finset.card_le_card sub).trans size
    exact Nat.not_succ_le_self n h
  · intro absent
    have no : ¬ Nonempty (Fin (n+1) ↪ {j // q j}) := by
      rintro ⟨f⟩
      exact absent ⟨f.trans (Function.Embedding.subtype q),fun j => (f j).property⟩
    rcases finite_or_infinite {j // q j} with finite | infinite
    · let := Fintype.ofFinite {j // q j}
      have bound : Fintype.card {j // q j} ≤ n := by
        by_contra large
        exact no (Function.Embedding.nonempty_of_card_le (by
          rw [Fintype.card_fin]
          exact Nat.succ_le_of_lt (Nat.lt_of_not_ge large)))
      refine ⟨Finset.univ.map (Function.Embedding.subtype q),by simpa using bound,?_⟩
      intro j hj
      exact Finset.mem_map.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩
    · let rank : Fin (n+1) ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
      exact False.elim (no ⟨rank.trans (Infinite.natEmbedding _)⟩)

private theorem divide (u : Finset P) {a b : Nat} (h : u.card ≤ a+b) :
    ∃ l r : Finset P, l.card ≤ a ∧ r.card ≤ b ∧ ∀ j ∈ u, j ∈ l ∨ j ∈ r := by
  classical
  obtain ⟨l,sub,size⟩ := Finset.exists_subset_card_eq (min_le_right a u.card)
  refine ⟨l,u \ l,size.le.trans (min_le_left _ _),?_,?_⟩
  · rw [Finset.card_sdiff_of_subset sub, size]
    omega
  · intro j hj
    by_cases mem : j ∈ l
    · exact Or.inl mem
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hj,mem⟩)

/-- Two transcripts can give the same damaged report exactly when their
disagreements fit in one shared erasure budget and two error budgets. -/
theorem overlap_iff (u v : P → A) (e r : Nat) :
    (∃ w, Received e r u w ∧ Received e r v w) ↔
      ¬ ∃ f : Fin (2*e+r+1) ↪ P, ∀ j, u (f j) ≠ v (f j) := by
  classical
  rw [← few (fun j => u j ≠ v j)]
  constructor
  · rintro ⟨w,⟨lost,l,hr,hl,noneU,left⟩,⟨lost',t,_,ht,noneV,right⟩⟩
    refine ⟨(l ∪ t) ∪ lost,?_,?_⟩
    · have := Finset.card_union_le l t
      exact (Finset.card_union_le _ _).trans (by omega)
    intro j diff
    by_contra outside
    simp only [Finset.mem_union, not_or] at outside
    obtain ⟨⟨a,b⟩,c⟩ := outside
    have kept : j ∉ lost' := fun h => c ((noneU j).mp ((noneV j).mpr h))
    exact diff (Option.some.inj ((left j c a).symm.trans (right j kept b)))
  · rintro ⟨uDiff,size,all⟩
    obtain ⟨flips,lost,hf,hr,cover⟩ := divide uDiff size
    obtain ⟨l,t,hl,ht,split⟩ := divide flips (a := e) (b := e) (by omega)
    -- Outside the erased positions report v on l, charging the error to u.
    -- Report u elsewhere. Any remaining disagreement must lie in t.
    let w j := if j ∈ lost then none else some (if j ∈ l then v j else u j)
    have erased (j) : w j = none ↔ j ∈ lost := by
      by_cases h : j ∈ lost <;> simp [w,h]
    refine ⟨w,⟨lost,l,hr,hl,erased,?_⟩,⟨lost,t,hr,ht,erased,?_⟩⟩
    · intro j kept ok
      simp [w,kept,ok]
    · intro j kept ok
      by_cases h : j ∈ l
      · simp [w,kept,h]
      have sameAt : u j = v j := by
        by_contra diff
        exact (split j ((cover j (all j diff)).resolve_right kept)).elim h ok
      simp [w,kept,h,sameAt]

/-- Existence of a decoder. On a reachable transcript it can use the
observation of any consistent state. -/
theorem correctable_iff [Nonempty B] (send : H → P → A) (observe : H → B) (e r : Nat) :
    Correctable send observe e r ↔ Separated send observe (2*e+r+1) := by
  classical
  constructor
  · rintro ⟨decode,ok⟩ u v diff
    by_contra small
    obtain ⟨w,left,right⟩ := (overlap_iff (send u) (send v) e r).mpr small
    exact diff ((ok u w left).symm.trans (ok v w right))
  · intro dist
    let decode (w : P → Option A) :=
      if h : ∃ u, Received e r (send u) w then observe h.choose else Classical.arbitrary B
    refine ⟨decode,?_⟩
    intro u w ok
    have h : ∃ v, Received e r (send v) w := ⟨u,ok⟩
    rw [show decode w = observe h.choose from dite_eq_left h]
    by_contra diff
    exact (overlap_iff _ _ e r).mp ⟨w,h.choose_spec,ok⟩ (dist _ _ diff)

/-- Exact multicover criterion when the answer to each probe is one
vector. Each mask needs distinct positions, which other masks may share. -/
theorem correction_iff (bad : X × E → Finset I) (p : P → X) (e r : Nat) :
    Correctable (answers bad p) (verdict bad) e r ↔ Covers bad p (2*e+r+1) :=
  (correctable_iff _ _ _ _).trans (distance_iff bad p _)

/-- For a single verdict per probe, the required copies for different
masks occupy disjoint positions. -/
theorem scalar_budget (bad : X → Finset I) [Nonempty X] (e r : Nat) :
    (∃ p : P → X, Correctable (sample bad p) (verdict bad) e r) ↔
      Nonempty (Required bad × Fin (2*e+r+1) ↪ P) :=
  (exists_congr fun p => correctable_iff (sample bad p) (verdict bad) e r).trans
    (GuardTests.budget bad _)

end AsIfReal.GuardBatches
