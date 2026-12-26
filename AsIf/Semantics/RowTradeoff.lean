import AsIf.Semantics.RowLower
import AsIf.Semantics.RowParity

/-!
Exact tradeoff for finding every boundary. The lower bound lets the
strategy interleave images and pulses and choose both adaptively.
Fixed digit images followed by one set of pulses suffice. If the
pulse positions have to be chosen before any observation, their
benefit can be much smaller.
-/

namespace AsIf.Observation.Carry

variable {m n d k b : Nat} {allow : Nat → Prop} {S : Schedule → Prop}

private theorem askPulses (xs : List (Fin n)) (fit : xs.length ≤ k)
    (ok : ∀ i ∈ xs, allow i.val) (send : Schedule → Fin (2^b))
    (solves : ∀ p r, S p → S r →
      (∀ i ∈ xs, profile n p i = profile n r i) → send p = send r →
      profile n p = profile n r) :
    Budget m n b allow 0 k S := by
  induction xs generalizing k S with
  | nil => exact .done send (fun p r hp hr => solves p r hp hr (by simp))
  | cons i xs ih =>
    cases k with
    | zero => simp at fit
    | succ k =>
      apply Budget.pulse i (ok i List.mem_cons_self)
      intro y
      apply ih (by simpa using fit) (fun j mem => ok j (List.mem_cons_of_mem _ mem))
      intro p r hp hr same
      apply solves p r hp.1 hr.1
      intro j mem
      rcases List.mem_cons.mp mem with eq | rest
      · subst j
        exact hp.2.trans hr.2.symm
      · exact same j rest

/-- A fixed list of images can be followed by a protocol for each
nonempty answer class. Unreachable answers need no further queries. -/
private theorem askImages {E : Type} (xs : List E) (tests : E → Sample (Fin m))
    (finish : ∀ V : Schedule → Prop, (∀ p, V p → S p) → (∃ p, V p) →
      (∀ p r, V p → V r → ∀ e ∈ xs, image n copy (tests e) p = image n copy (tests e) r) →
      Budget m n b allow 0 k V) :
    Budget m n b allow xs.length k S := by
  induction xs generalizing S with
  | nil =>
    by_cases nonempty : ∃ p, S p
    · exact finish S (fun _ h => h) nonempty (by simp)
    · exact .done (fun _ => ⟨0,Nat.pow_pos (by decide)⟩)
        (fun p _ hp => False.elim (nonempty ⟨p,hp⟩))
  | cons a xs ih =>
    apply Budget.paint (tests a)
    intro y
    apply ih
    intro V sub nonempty same
    apply finish V (fun p hp => (sub p hp).1) nonempty
    intro p r hp hr e mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst e
      exact (sub p hp).2.trans (sub r hr).2.symm
    · exact same p r hp hr e rest

open Cyclic

private theorem paintDigits {L : List Nat} (pos : 0 < m)
    (finish : ∀ (V : Schedule → Prop) (p : Schedule),
      (∀ r, V r → S r) →
      (∀ r, V r → replies L pos n d r = replies L pos n d p) → Budget m n b allow 0 k V) :
    Budget m n b allow d k S := by
  suffices Budget m n b allow (List.finRange d).length k S by simpa
  apply askImages (List.finRange d) (planes L pos d)
  intro V sub some same
  obtain ⟨p,hp⟩ := some
  exact finish V p sub (fun r hr => funext fun e => same r p hr hp e (List.mem_finRange _))

/-- Exact worst-case cost after revealing any fixed menu of boundaries.
Row zero, out-of-range indices and repeated positions carry no extra information.
The upper bound uses one choice of images and message for all initial answers. -/
theorem given_tradeoff (pos : 0 < m) (n d k b : Nat) (L : List Nat) :
    (∀ h, Budget m n b (fun _ => True) d k (known n L h)) ↔
      (available n L).length ≤ m^d * (1+k+b) := by
  refine ⟨fun ok => (ok (fun _ => false)).given_lower pos, fun fit h => ?_⟩
  apply paintDigits (L := L) pos
  intro V p sub agree
  refine askPulses (pulses L k (replies L pos n d p)) (pulse_bound L pos k)
    (by simp) (message L n (m^d) k b) ?_
  intro r s hr hs same
  have given : known n L r s := fun i mem => (sub s hs i mem).trans (sub r hr i mem).symm
  apply recover pos fit given ((agree r hr).trans (agree s hs).symm)
  rwa [agree r hr]

theorem tradeoff (pos : 0 < m) (n d k b : Nat) :
    Budget m n b (fun _ => True) d k (fun _ => True) ↔ n ≤ m^d * (1+k+b) := by
  refine ⟨fun ok => ok.lower pos, fun fit => ?_⟩
  have length : (available n []).length = n := by
    cases n with
    | zero => rfl
    | succ j => simp [available_length]
  have empty : known n [] (fun _ => false) = fun _ => True := by funext p; simp [known]
  rw [← empty]
  exact (given_tradeoff pos n d k b []).mpr (by rwa [length]) (fun _ => false)

/-- Cost for this exact registered menu, with enough pulses to read it
once. The image labels, pulse sites and encoder are all chosen in advance. -/
theorem fixed_menu (pos : 0 < m) (xs : List (Fin n)) (cost : xs.length ≤ k) :
    Budget m n b (· ∈ xs.map Fin.val) d k (fun _ => True) ↔
      (available n (xs.map Fin.val)).length ≤ m^d * (1+b) := by
  refine ⟨fun ok => ok.fixed_lower pos, fun fit => ?_⟩
  let L := xs.map Fin.val
  apply paintDigits (L := L) pos
  intro V p _ agree
  refine askPulses xs cost (fun i mem => List.mem_map.mpr ⟨i,mem,rfl⟩)
    (message L n (m^d) 0 b) ?_
  intro r s hr hs same
  have given : known n L r s := by
    intro i mem
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    rw [← Fin.ext eq]
    exact (same j hj).symm
  have none : pulses L 0 (replies L pos n d r) = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (pulse_bound L pos 0))
  apply recover pos (k := 0) (by simpa [L] using fit) given ((agree r hr).trans (agree s hs).symm)
  simp [none]

/-- A fixed menu of k positions suffices exactly up to this many rows.
Even on the lower-bound side the images may depend on earlier answers. -/
theorem fixed_tradeoff (pos : 0 < m) (n d k b : Nat) :
    (∃ L : List Nat, L.length ≤ k ∧ Budget m n b (· ∈ L) d k (fun _ => True)) ↔
      n ≤ m^d * (1+b) + k := by
  constructor
  · rintro ⟨L,le,ok⟩
    have bound := ok.fixed_with_advice (L := L) pos
    omega
  · intro fit
    let xs := (List.finRange n).drop (m^d * (1+b))
    have size : xs.length ≤ k := by simp [xs]; omega
    refine ⟨xs.map Fin.val,by simpa using size, ?_⟩
    apply (fixed_menu pos xs size).mpr
    have nonzero : 0 < m^d * (1+b) := Nat.mul_pos (Nat.pow_pos pos) (by omega)
    let rows := available n (xs.map Fin.val)
    have nd : rows.Nodup := List.nodup_range.filter _
    suffices rows ⊆ List.range (m^d * (1+b)) by simpa [rows] using nd.length_le_of_subset this
    intro j mem
    have lt : j < n := List.mem_range.mp (List.mem_filter.mp mem).1
    have ok : j = 0 ∨ j ∉ xs.map Fin.val := of_decide_eq_true (List.mem_filter.mp mem).2
    apply List.mem_range.mpr
    apply Nat.lt_of_not_le
    intro le
    have free := ok.resolve_left (show j ≠ 0 by omega)
    apply free
    refine List.mem_map.mpr ⟨⟨j,lt⟩,?_,rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨j - m^d * (1+b),by simp [xs]; omega,?_⟩
    simp only [xs,List.getElem_drop,List.getElem_finRange]
    exact Fin.ext (by simp; omega)

end AsIf.Observation.Carry
