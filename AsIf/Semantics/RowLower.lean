import AsIf.Semantics.RowBudget

/-!
A live family has a fixed first row and an independent restart decision
on every later live row. A color class survives an image, a pulse can
remove one live decision, and a final message must separate all
remaining Boolean vectors. Pulses outside the live tail reveal nothing.
-/

namespace AsIf.Observation.Carry.Budget

open Family

variable {m n b d k a : Nat} {xs : List Nat} {h : Schedule}

/-- An arbitrary mapping into a b-bit alphabet cannot encode a longer
Boolean vector injectively. Apply the independent-lane bound with no
other information available to the decoder. -/
private theorem bits {r : Nat} (send : (Fin r → Bool) → Fin (2^b))
    (separate : ∀ x y, send x = send y → x = y) : r ≤ b := by
  have pair : [false,true].Pairwise (Confusable (fun _ : Bool => ()) id id) := by
    refine List.pairwise_cons.mpr ⟨?_,by simp⟩
    intro y hy
    have same := List.mem_singleton.mp hy
    subst y
    exact ⟨false,true,rfl,rfl,rfl,by decide⟩
  have size : 2^r ≤ 2^b :=
    block_alphabet (xs := [false,true]) (main := fun _ : Bool => ())
      (side := id) (observe := id) (send := send)
      (fun x y eq => separate y x (congrArg Prod.snd eq))
      (by decide) pair (fun z _ => ⟨z,rfl⟩)
  apply Nat.le_of_not_gt
  intro lt
  have beyond := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ r from lt)
  rw [Nat.pow_succ] at beyond
  have pos : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  omega

/-- Embed all Boolean vectors on the tail into the family. Reading their
profiles at those positions recovers the vectors even when row zero is
outside the live set. -/
private theorem leaf (send : Schedule → Fin (2^b))
    (order : (a :: xs).Pairwise (· < ·)) (bound : ∀ j ∈ a :: xs, j < n)
    (separate : ∀ p r, live h (a :: xs) p → live h (a :: xs) r →
      send p = send r → profile n p = profile n r) : xs.length ≤ b := by
  classical
  let index (i : Fin xs.length) := xs[i.val]
  have mem (i : Fin xs.length) : index i ∈ xs := List.getElem_mem i.isLt
  have later (i : Fin xs.length) : a < index i := (List.pairwise_cons.mp order).1 _ (mem i)
  have unique (i j : Fin xs.length) (eq : index i = index j) : i = j := by
    have strict (u v : Fin xs.length) (lt : u.val < v.val) : index u < index v :=
      (List.pairwise_cons.mp order).2.rel_getElem_of_lt u.isLt v.isLt lt
    rcases Nat.lt_trichotomy i.val j.val with lt | same | gt
    · exact False.elim ((Nat.ne_of_lt (strict i j lt)) eq)
    · exact Fin.ext same
    · exact False.elim ((Nat.ne_of_lt (strict j i gt)) eq.symm)
  let set (v : Fin xs.length → Bool) : Schedule := fun j =>
    if e : ∃ i, index i = j then v (Classical.choose e) else anchor h a j
  have pick (v : Fin xs.length → Bool) (i : Fin xs.length) : set v (index i) = v i := by
    have e : ∃ k, index k = index i := ⟨i,rfl⟩
    dsimp only [set]
    rw [dite_eq_left e,unique _ _ (Classical.choose_spec e)]
  have member (v : Fin xs.length → Bool) : live h (a :: xs) (set v) := by
    have early (j : Nat) (le : j ≤ a) : set v j = anchor h a j := by
      apply dite_eq_right
      rintro ⟨i,rfl⟩
      exact Nat.not_lt_of_ge le (later i)
    refine ⟨fun j lt => (early j (by omega)).trans (ite_eq_left lt),?_,?_⟩
    · rw [early a (Nat.le_refl _)]
      simp [anchor]
    · intro j gt fresh
      by_cases e : ∃ i, index i = j
      · obtain ⟨i,rfl⟩ := e
        exact mem i
      · simp [set,e,anchor,show ¬j < a by omega,show j ≠ a by omega] at fresh
  apply bits (fun v => send (set v))
  intro x y same
  have eq := separate _ _ (member x) (member y) same
  funext i
  have at_i := congrFun eq ⟨index i,bound _ (List.mem_cons_of_mem _ (mem i))⟩
  have ne : index i ≠ 0 := by have := later i; omega
  simpa only [profile,ite_eq_right ne,pick] using at_i

/-- Deleting a list of rows removes at most its length, including when
it names duplicates or positions outside the current family. -/
private theorem without (order : xs.Pairwise (· < ·)) (L : List Nat) :
    xs.length ≤ (xs.filter fun i => decide (i ∉ L)).length + L.length := by
  have unique : xs.Nodup := order.imp (fun lt => Nat.ne_of_lt lt)
  rw [← List.length_append]
  apply unique.length_le_of_subset
  intro i mem
  by_cases hit : i ∈ L
  · exact List.mem_append.mpr (.inr hit)
  · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨mem,decide_eq_true hit⟩))

/-- Keep the answer given by the schedule with no optional restarts.
Only a query in the tail can require dropping a row. -/
private theorem keep_pulse (i : Fin n) (h : Schedule)
    (order : (a :: xs).Pairwise (· < ·)) :
    ∃ ys : List Nat, ys.Pairwise (· < ·) ∧ ys ⊆ a :: xs ∧
      (a :: xs).length ≤ ys.length + 1 ∧
      ∀ p, live h ys p → live h (a :: xs) p ∧ profile n p i = profile n (anchor h a) i := by
  let lost := [i.val]
  let keep := fun j => decide (j ∉ lost)
  let ys := xs.filter keep
  have sub : ys ⊆ xs := List.filter_sublist.subset
  have away : i.val ∉ ys := by
    intro in_ys
    have skip : i.val ∉ lost := of_decide_eq_true (List.mem_filter.mp in_ys).2
    exact skip (by simp [lost])
  obtain ⟨first,sorted⟩ := List.pairwise_cons.mp order
  refine ⟨a :: ys, List.pairwise_cons.mpr ⟨fun j mem => first _ (sub mem),sorted.filter keep⟩,
    ?_,?_,?_⟩
  · intro j mem
    rcases List.mem_cons.mp mem with eq | rest
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (sub rest)
  · have len : xs.length ≤ ys.length + lost.length := without sorted lost
    simp only [lost,List.length_cons,List.length_nil] at len ⊢
    omega
  intro p hp
  obtain ⟨before,atA,after⟩ := hp
  have same : p i = anchor h a i := by
    rcases Nat.lt_trichotomy i.val a with lt | eq | gt
    · exact (before _ lt).trans (ite_eq_left lt).symm
    · simp [anchor,eq,atA]
    · have no : p i = false := Bool.eq_false_iff.mpr (fun e => away (after _ gt e))
      simp [no,anchor,show ¬i.val < a by omega,show i.val ≠ a by omega]
  exact ⟨⟨before,atA,fun j gt yes => sub (after j gt yes)⟩,by simp only [profile,same]⟩

/-- Each pulse costs at most one live row and each image divides the
number of live rows by at most m, in any order. -/
private theorem capacity {allow : Nat → Prop} {S : Schedule → Prop}
    (ok : Budget m n b allow d k S) (pos : 0 < m)
    (order : xs.Pairwise (· < ·)) (bound : ∀ j ∈ xs, j < n)
    (inside : ∀ p, live h xs p → S p) :
    xs.length ≤ m^d * (1+k+b) := by
  induction ok generalizing h xs with
  | @done d k S send separate =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons a xs =>
      have last := leaf (h := h) send order bound (fun p r hp hr =>
        separate p r (inside p hp) (inside r hr))
      have one : 1 ≤ m^d := Nat.one_le_pow _ _ pos
      apply Nat.le_trans (show (a :: xs).length ≤ 1+k+b by rw [List.length_cons]; omega)
      simpa using Nat.mul_le_mul_right (1+k+b) one
  | @paint d k S x next ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons a xs =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      apply Family.image_bound n h x order
      intro ys h' reply sorted sub branch
      apply ih reply (h := h') sorted (fun j mem => bound _ (sub mem))
      intro p hp
      obtain ⟨member,e⟩ := branch p hp
      exact ⟨inside _ member,e⟩
  | @pulse d k S i allowed next ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons a xs =>
      obtain ⟨ys,sorted,sub,len,branch⟩ := keep_pulse i h order
      have smaller := ih (profile n (anchor h a) i) (h := h) sorted
        (fun j mem => bound _ (sub mem))
        (fun p hp => ⟨inside _ (branch p hp).1,(branch p hp).2⟩)
      have one : 1 ≤ m^d := Nat.one_le_pow _ _ pos
      refine Nat.le_trans len (Nat.le_trans (Nat.add_le_add smaller one) ?_)
      rw [← Nat.mul_succ]
      apply Nat.mul_le_mul_left
      omega

/-- The pulse and final-message allowances both belong inside the image
factor. The terminal message can depend on the observed branch. -/
theorem lower {m n b d k : Nat} {allow : Nat → Prop}
    (ok : Budget m n b allow d k (fun _ => True)) (pos : 0 < m) :
    n ≤ m^d * (1+k+b) := by
  have bound := capacity (xs := List.range n) (h := fun _ => false)
    ok pos List.pairwise_lt_range (fun _ hi => List.mem_range.mp hi)
    (fun _ _ => trivial)
  simpa using bound

/-- Answer all initially prescribed probes by cuts. This retains
the full live family on the remaining rows. -/
theorem given_lower {L : List Nat}
    (ok : Budget m n b (fun _ => True) d k (known n L (fun _ => false)))
    (pos : 0 < m) :
    (available n L).length ≤ m^d * (1+k+b) := by
  let xs := available n L
  have order : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have bound (j : Nat) (mem : j ∈ xs) : j < n :=
    List.mem_range.mp (List.mem_filter.mp mem).1
  let h : Schedule := fun _ => false
  have inside : ∀ p, live h xs p → known n L h p := by
    intro p hp i taken
    by_cases zero : i.val = 0
    · simp [profile,zero]
    have away : i.val ∉ xs := by simp [xs,available,taken,zero]
    generalize eq : xs = ys at hp away
    cases ys with
    | nil => cases hp
    | cons a ys =>
      have ne : i.val ≠ a := fun e => away (List.mem_cons.mpr (.inl e))
      have same : p i = h i := by
        rcases Nat.lt_or_gt_of_ne ne with lt | gt
        · exact hp.1 _ lt
        · exact Bool.eq_false_iff.mpr (fun fresh =>
            away (List.mem_cons_of_mem _ (hp.2.2 _ gt fresh)))
      simp only [profile,same]
  have le := capacity ok pos order bound inside
  simpa using le

/-- Given the whole menu we can simulate a strategy that chooses among
its entries, even if it chooses adaptively or asks for a row twice. -/
private theorem skip {L : List Nat} {S V : Schedule → Prop}
    (ok : Budget m n b (· ∈ L) d k S) (sub : ∀ p, V p → S p)
    (seen : ∀ p, V p → known n L h p) :
    Budget m n b (fun _ => True) d 0 V := by
  induction ok generalizing V with
  | done send same => exact .done send (fun p r hp hr => same p r (sub p hp) (sub r hr))
  | paint x _ ih =>
    apply Budget.paint x
    intro y
    exact ih y (fun p hp => ⟨sub p hp.1,hp.2⟩) (fun p hp => seen p hp.1)
  | pulse i allowed _ ih =>
    exact ih (profile n h i) (fun p hp => ⟨sub p hp,seen p hp i allowed⟩) seen

theorem fixed_lower {L : List Nat}
    (ok : Budget m n b (· ∈ L) d k (fun _ => True)) (pos : 0 < m) :
    (available n L).length ≤ m^d * (1+b) := by
  have no := skip (h := fun _ => false) (V := known n L (fun _ => false))
    ok (fun _ _ => trivial) (fun _ hp => hp)
  simpa using no.given_lower pos

theorem fixed_with_advice {L : List Nat}
    (ok : Budget m n b (· ∈ L) d k (fun _ => True)) (pos : 0 < m) :
    n ≤ m^d * (1+b) + L.length := by
  have le := without (xs := List.range n) List.pairwise_lt_range L
  rw [List.length_range] at le
  have sub : ((List.range n).filter fun i => decide (i ∉ L)) ⊆ available n L := by
    intro j mem
    simp at mem
    simp [available, mem.1, mem.2]
  have nd : ((List.range n).filter fun i => decide (i ∉ L)).Nodup := List.nodup_range.filter _
  have bound := Nat.le_trans (nd.length_le_of_subset sub) (ok.fixed_lower pos)
  exact Nat.le_trans le (Nat.add_le_add bound (Nat.le_refl _))

end AsIf.Observation.Carry.Budget
