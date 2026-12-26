import AsIf.Semantics.Pruning
import AsIfReal.GuardTarget
import Mathlib.Data.Fintype.Card

/-!
An identifying protocol must collect a certificate on every actual path,
including when a question reports several verdicts together.

Binary questions about two independent factors and a bank of switches.
Every mixed question needs a particular switch to be on. Answering it
negatively costs the adversary at most that one switch. On a question
about one factor, keep the larger half of that factor. The surviving
rectangle always contains a state with all switches off.
-/

namespace AsIfReal.GuardDecision

open AsIf.Observation

section Batches

variable {X I E Q Y : Type} (bad : X → Finset I) (batch : Q → E → X)

def batchReply (_ : Unit) (q : Q) (s : I → Prop) := GuardTarget.row bad batch s q

/-- Freeze the questions asked on the target. A competitor agreeing on
every one takes the same branches, so this path meets both the passing
and the failing obligations of a fixed target certificate. -/
theorem path_covers (t : Protocol Unit Q (E → Prop) Y)
    (ok : Sufficient (fun s => Protocol.run (batchReply bad batch) (fun _ => s) t)
      (GuardTests.verdict bad)) (s : I → Prop) :
    let path := Protocol.trace () (batchReply bad batch) (fun _ => s) t
    GuardTarget.Covers bad (fun i : Fin path.length => batch (path.get i).1) s 1 := by
  classical
  apply (GuardTarget.certifies_iff bad _ s 1).mp
  intro u diff
  by_contra none
  apply diff
  apply ok u s
  let reply := batchReply bad batch
  have follow (tree : Protocol Unit Q (E → Prop) Y)
      (same : ∀ qr ∈ Protocol.trace () reply (fun _ => s) tree, reply () qr.1 s = reply () qr.1 u) :
      Protocol.run reply (fun _ => s) tree = Protocol.run reply (fun _ => u) tree := by
    induction tree with
    | done => rfl
    | ask g q next ih =>
      cases g
      have eq : reply () q s = reply () q u := same (q,reply () q s) (by simp [Protocol.trace])
      simp only [Protocol.run,← eq]
      exact ih _ (fun p hp => same p (List.mem_cons_of_mem _ hp))
  apply follow t
  intro qr mem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  by_contra ne
  exact none ⟨⟨fun _ => ⟨i,hi⟩,fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => ne⟩

end Batches

abbrev State (A B K : Type) := A × B × (K → Bool)

variable {A B K Q Y : Type} (read : Q → State A B K → Bool)

/-- The switch may depend on the question. There is no restriction on
the reply when that switch is on. -/
def Allowed : Prop :=
  ∀ q, (∃ f : A → Bool, ∀ x, read q x = f x.1) ∨
       (∃ f : B → Bool, ∀ x, read q x = f x.2.1) ∨
       ∃ k : K, ∀ x : State A B K, x.2.2 k = false → read q x = false

def answer (t : Protocol Unit Q Bool Y) (x : State A B K) :=
  Protocol.run (fun _ => read) (fun _ => x) t

def cost (t : Protocol Unit Q Bool Y) (x : State A B K) :=
  (Protocol.trace () (fun _ => read) (fun _ => x) t).length

private theorem larger {α : Type} (u : Finset α) (live : u.Nonempty) (f : α → Bool) :
    ∃ r : Bool, ∃ v : Finset α, v.Nonempty ∧ u.card ≤ 2 * v.card ∧
      ∀ a ∈ v, a ∈ u ∧ f a = r := by
  have pos := live.card_pos
  have sum := Finset.card_filter_add_card_filter_not (s := u) (fun a => f a = true)
  by_cases h : u.card ≤ 2 * (u.filter fun a => f a = true).card
  · exact ⟨true,u.filter (fun a => f a = true),Finset.card_pos.mp (by omega),h,
      fun _ ha => Finset.mem_filter.mp ha⟩
  refine ⟨false,u.filter (fun a => ¬ f a = true),Finset.card_pos.mp (by omega),by omega,?_⟩
  intro a ha
  obtain ⟨mem,no⟩ := Finset.mem_filter.mp ha
  exact ⟨mem,Bool.eq_false_iff.mpr no⟩

private def inside (u : Finset A) (v : Finset B) (w : Finset K) (x : State A B K) :=
  x.1 ∈ u ∧ x.2.1 ∈ v ∧ ∀ k ∉ w, x.2.2 k = false

private theorem rectangle (form : Allowed read) (t : Protocol Unit Q Bool Y)
    (u : Finset A) (v : Finset B) (w : Finset K) (hu : u.Nonempty) (hv : v.Nonempty)
    (ok : ∀ x y, inside u v w x → inside u v w y → answer read t x = answer read t y → x = y) :
    ∃ a ∈ u, ∃ b ∈ v, ∃ i j : Nat, u.card ≤ 2^i ∧ v.card ≤ 2^j ∧
      i + j + w.card ≤ cost read t (a,b,fun _ => false) := by
  classical
  induction t generalizing u v w with
  | done =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    have eq (x y) (hx : inside u v w x) (hy : inside u v w y) := ok x y hx hy rfl
    have left : u.card ≤ 1 := Finset.card_le_one.mpr fun c hc d hd =>
      congrArg Prod.fst (eq (c,b,fun _ => false) (d,b,fun _ => false)
        ⟨hc,hb,fun _ _ => rfl⟩ ⟨hd,hb,fun _ _ => rfl⟩)
    have right : v.card ≤ 1 := Finset.card_le_one.mpr fun c hc d hd =>
      congrArg (fun x : State A B K => x.2.1) (eq (a,c,fun _ => false) (a,d,fun _ => false)
        ⟨ha,hc,fun _ _ => rfl⟩ ⟨ha,hd,fun _ _ => rfl⟩)
    have none : w.card = 0 := by
      by_contra ne
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
      let on := fun l => decide (l = k)
      have live : inside u v w (a,b,on) := by
        refine ⟨ha,hb,fun l out => ?_⟩
        have diff : l ≠ k := fun e => out (e.symm ▸ hk)
        exact decide_eq_false diff
      have same := congrArg (fun x : State A B K => x.2.2 k) (eq (a,b,on) (a,b,fun _ => false)
        live ⟨ha,hb,fun _ _ => rfl⟩)
      simp [on] at same
    exact ⟨a,ha,b,hb,0,0,left,right,by omega⟩
  | ask g q next ih =>
    cases g
    -- Charge the current question to the same execution found in the child.
    have step (r : Bool) (s : Finset A) (t : Finset B) (z : Finset K)
        (hs : s.Nonempty) (ht : t.Nonempty)
        (keep : ∀ x, inside s t z x → inside u v w x ∧ read q x = r) :
        ∃ a ∈ u, ∃ b ∈ v, ∃ i j : Nat, s.card ≤ 2^i ∧ t.card ≤ 2^j ∧
          i + j + z.card + 1 ≤ cost read (.ask () q next) (a,b,fun _ => false) := by
      obtain ⟨a,ha,b,hb,i,j,ci,cj,bound⟩ := ih r s t z hs ht (by
        intro x y hx hy same
        obtain ⟨px,rx⟩ := keep x hx
        obtain ⟨py,ry⟩ := keep y hy
        apply ok x y px py
        change answer read (next (read q x)) x = answer read (next (read q y)) y
        rw [rx,ry]
        exact same)
      obtain ⟨here,reply⟩ := keep (a,b,fun _ => false) ⟨ha,hb,fun _ _ => rfl⟩
      refine ⟨a,here.1,b,here.2.1,i,j,ci,cj,?_⟩
      change _ ≤ cost read (next (read q (a,b,fun _ => false))) (a,b,fun _ => false) + 1
      rw [reply]
      exact Nat.succ_le_succ bound
    rcases form q with ⟨f,h⟩ | ⟨f,h⟩ | ⟨k,h⟩
    · obtain ⟨r,s,hs,size,hit⟩ := larger u hu f
      obtain ⟨a,ha,b,hb,i,j,ci,cj,d⟩ := step r s v w hs hv (fun x hx =>
        ⟨⟨(hit _ hx.1).1,hx.2⟩,(h x).trans (hit _ hx.1).2⟩)
      exact ⟨a,ha,b,hb,i+1,j,by rw [Nat.pow_succ']; omega,cj,Nat.le_trans (by omega) d⟩
    · obtain ⟨r,t,ht,size,hit⟩ := larger v hv f
      obtain ⟨a,ha,b,hb,i,j,ci,cj,d⟩ := step r u t w hu ht (fun x hx =>
        ⟨⟨hx.1,(hit _ hx.2.1).1,hx.2.2⟩,(h x).trans (hit _ hx.2.1).2⟩)
      exact ⟨a,ha,b,hb,i,j+1,ci,by rw [Nat.pow_succ']; omega,Nat.le_trans (by omega) d⟩
    · obtain ⟨a,ha,b,hb,i,j,ci,cj,d⟩ := step false u v (w.erase k) hu hv (fun x hx =>
        ⟨⟨hx.1,hx.2.1,fun l out => hx.2.2 l (fun hl => out (Finset.erase_subset _ _ hl))⟩,
          h x (hx.2.2 k (Finset.notMem_erase k w))⟩)
      have lost : w.card - 1 ≤ (w.erase k).card := Finset.pred_card_le_card_erase
      exact ⟨a,ha,b,hb,i,j,ci,cj,Nat.le_trans (by omega) d⟩

variable [Fintype A] [Fintype B] [Fintype K] [Nonempty A] [Nonempty B]
  {read} {t : Protocol Unit Q Bool Y}

/-- Some all-off execution pays the sum of the separately rounded binary
information bounds, plus one question per switch. Output labels may be
arbitrary provided they identify the state. -/
theorem lower (form : Allowed read) (ok : Sufficient (answer read t) id) :
    ∃ a b, ∃ i j : Nat, Fintype.card A ≤ 2^i ∧ Fintype.card B ≤ 2^j ∧
      i + j + Fintype.card K ≤ cost read t (a,b,fun _ => false) := by
  obtain ⟨a,_,b,_,i,j,ci,cj,d⟩ := rectangle read form t Finset.univ Finset.univ Finset.univ
    ⟨Classical.arbitrary A,Finset.mem_univ _⟩ ⟨Classical.arbitrary B,Finset.mem_univ _⟩
    (fun x y _ _ same => ok y x same)
  exact ⟨a,b,i,j,ci,cj,d⟩

/-- The product has 900 states, but the allowed questions require
five bits for the first factor, four for the second and two switches. -/
theorem eleven (form : Allowed read) (ok : Sufficient (answer read t) id)
    (left : Fintype.card A = 25) (right : Fintype.card B = 9) (switches : Fintype.card K = 2) :
    ∃ a b, 11 ≤ cost read t (a,b,fun _ => false) := by
  obtain ⟨a,b,i,j,ci,cj,d⟩ := lower form ok
  have hi : 5 ≤ i := by
    by_contra small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ 4)
    omega
  have hj : 4 ≤ j := by
    by_contra small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 3)
    omega
  exact ⟨a,b,by omega⟩

end AsIfReal.GuardDecision
