import AsIfReal.NaNParity

/-!
Optimal packet codes. Through 30 parities, send the positions and the
residual tag of each exception. The last two widths use a different view.
-/

namespace AsIfReal.NaNMessage.Packet

open AsIf.Observation (Sufficient)
open AsIfReal.SparseCode
open Fintype (card)

attribute [local instance] wordFintype

variable {F R V M α : Type} {n r k : Nat} {dev host : F → Word → R}
  {v : Word → V} {s : Input n r → M}

/-- Any single-word code that reserves its ordinary symbol can use
the sparse alphabet instead of the unrestricted product. -/
def sparseSend (u : Word → Option α) (flag : ∀ x, (u x).isSome = nan x)
    (x : Input n r) : Pattern α n r :=
  ⟨u ∘ x.val, by
    refine (weight_eq (y := profile ∘ x.val) ?_).trans_le x.property
    intro i
    simp only [Function.comp_apply, flag, profile_some]⟩

theorem sparse_valid (repair : Repairable dev host) {u : Word → Option α}
    (word : Recovers v u) (flag : ∀ x, (u x).isSome = nan x) :
    Valid dev host v (sparseSend (n := n) (r := r) u flag) := by
  apply recover repair
  intro x y eq
  obtain ⟨labels, sent⟩ := Prod.mk.inj eq
  funext i
  have same : u (y.val i) = u (x.val i) := congrFun (congrArg Subtype.val sent) i
  have tags := word (x.val i) (y.val i) (Prod.ext (congrFun labels i) same)
  have flags : nan (y.val i) = nan (x.val i) := by rw [← flag, ← flag, same]
  change profile (y.val i) = profile (x.val i)
  cases h : nan (x.val i) <;> simp [profile, tag, flags, h] at tags ⊢
  exact tags

theorem reveal_flag (k : Nat) (x : Word) : (residual k x).isSome = nan x := by
  unfold residual
  split <;> simp_all

theorem batch_flag (x : Word) : (short x).isSome = nan x := by
  unfold short
  split <;> simp_all

theorem batch_exact (probes : Probes dev host) (repair : Repairable dev host) (n r : Nat) :
    Valid dev host batch (sparseSend (n := n) (r := r) short batch_flag) ∧
    card (Pattern Payload n r) = sparse 32768 n r ∧
    ∀ (M : Type) [Fintype M] (send : Input n r → M), Valid dev host batch send →
      sparse 32768 n r ≤ card M := by
  refine ⟨sparse_valid repair batch_upper batch_flag, ?_, ?_⟩
  · rw [pattern_card]
    have h : card Payload = 32768 := by
      simp only [Payload, Fintype.card_prod, Fintype.card_bool, bits_card]
      decide
    rw [h]
  intro M _ send ok
  exact small_lower probes ok (Nat.le_of_eq (bits_card 8)) batch_linear (by decide)

abbrev Magnitude := BitVec 8 × Bool × BitVec 22
def magnitude (x : Word) : Magnitude := x.2

theorem magnitude_linear : LinearView magnitude := by
  intro a b x y eq same
  have e := congrArg magnitude eq.symm
  unfold magnitude at same
  simp [magnitude, diff, same, BitVec.xor_eq_zero_iff] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

private theorem sign_iff {x y : Word} (ne : x ≠ y) :
    diff x y = sign ↔ magnitude x = magnitude y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨w,z,u,t⟩
  cases a <;> cases w <;>
    simp [diff, sign, magnitude, BitVec.xor_eq_zero_iff] at ne ⊢ <;> exact ne

/-- With a proper nonempty budget and at most 31 public bits, every
optimal parity view makes exactly the same distinctions as magnitude.
No assumption about which public labels it uses is required. -/
theorem unique_partition [Fintype V] [Fintype M] (probes : Probes dev host)
    (ok : Valid dev host v s) (lin : LinearView v) (size : card V < 2^32)
    (pos : 0 < r) (few : r < n) (optimal : card M ≤ 2^r) (x y : Word) :
    v x = v y ↔ magnitude x = magnitude y := by
  by_cases ne : x = y
  · rw [ne]
    exact iff_of_true rfl rfl
  rw [← sign_iff ne]
  refine ⟨fun h => only_sign probes ok lin pos few optimal h ne, fun h => ?_⟩
  have bad : ¬Function.Injective v := by
    intro inj
    have le := Fintype.card_le_of_injective v inj
    rw [word_card] at le
    exact Nat.not_le_of_lt size le
  obtain ⟨a,b,e,different⟩ := Function.not_injective_iff.mp bad
  exact lin a b x y ((only_sign probes ok lin pos few optimal e different).trans h.symm) e

private def flagSign (x : Word) : Option Bool := if nan x then some x.1 else none

private theorem sign_present (x : Word) : (flagSign x).isSome = nan x := by
  unfold flagSign
  split <;> simp_all

theorem magnitude_valid (repair : Repairable dev host)
    {send : Pattern Bool n r → M} (ok : Lossless mask send) :
    Valid dev host magnitude (send ∘ sparseSend flagSign sign_present) := by
  apply recover repair
  intro x y eq
  obtain ⟨pub,sent⟩ := Prod.mk.inj eq
  have mag (i : Fin n) : (y.val i).2 = (x.val i).2 := congrFun pub i
  have masks : mask ∘ (sparseSend flagSign sign_present y).val =
      mask ∘ (sparseSend flagSign sign_present x).val := by
    funext i
    change mask (flagSign _) = mask (flagSign _)
    simp [mask, flagSign, nan, mag]
  have signs := ok _ _ (Prod.ext masks sent)
  funext i
  have same : flagSign (y.val i) = flagSign (x.val i) := congrFun signs i
  change profile (y.val i) = profile (x.val i)
  by_cases flag : nan (x.val i) = true
  · have other : nan (y.val i) = true := by simpa [nan,mag] using flag
    simp [flagSign,flag,other] at same
    rw [show y.val i = x.val i from Prod.ext same (mag i)]
  · have other : nan (y.val i) ≠ true := by simpa [nan,mag] using flag
    simp [profile,flag,other]

def cost (k n r : Nat) :=
  if k < 31 then sparse (2^(23-k)) n r else if k = 31 then 2^min n r else 1

theorem lower [Fintype V] [Fintype M] (probes : Probes dev host)
    (ok : Valid dev host v s) (size : card V ≤ 2^k) (lin : LinearView v) :
    cost k n r ≤ card M := by
  unfold cost
  split
  · rename_i h
    by_cases small : k ≤ 22
    · exact small_lower probes ok size lin small
    rw [Nat.sub_eq_zero_of_le (by omega : 23 ≤ k), Nat.pow_zero]
    exact medium_lower probes ok (size.trans_lt (Nat.pow_lt_pow_right (by decide) h)) lin
  split
  · rename_i e
    subst k
    exact last_lower probes ok (size.trans_lt (by decide)) lin
  refine Fintype.card_pos_iff.mpr ⟨s ⟨fun _ => negInf, ?_⟩⟩
  have : weight (profile ∘ fun _ : Fin n => negInf) = 0 :=
    (weight_zero _).mpr fun _ => rfl
  exact this.trans_le (Nat.zero_le _)

private theorem identity : LinearView (id : Word → Word) := by
  intro a b x y eq same
  change a = b at same
  subst b
  by_contra ne
  exact nonzero ne (eq.symm.trans (by simp [diff]))

theorem attainable (repair : Repairable dev host) (k n r : Nat) :
    ∃ (V M : Type) (_ : Fintype V) (_ : Fintype M) (v : Word → V) (s : Input n r → M),
      card V ≤ 2^k ∧ card M = cost k n r ∧ LinearView v ∧ Valid dev host v s := by
  unfold cost
  split
  · refine ⟨BitVec k, Pattern (BitVec (23-k)) n r, inferInstance, inferInstance,
      reveal k, sparseSend (residual k) (reveal_flag k), Nat.le_of_eq (bits_card k), ?_,
      reveal_linear k, sparse_valid repair (upper k) (reveal_flag k)⟩
    rw [pattern_card, bits_card]
  split
  · rename_i e
    subst k
    obtain ⟨send,ok⟩ := (sign_cost (n := n) (r := r) (M := Fin (2^min n r))).mpr
      (Nat.le_of_eq (Fintype.card_fin _).symm)
    refine ⟨Magnitude, Fin (2^min n r), inferInstance, inferInstance, magnitude,
      send ∘ sparseSend flagSign sign_present, ?_, Fintype.card_fin _, magnitude_linear,
      magnitude_valid repair ok⟩
    simp only [Magnitude, Fintype.card_prod, bits_card, Fintype.card_bool]
    decide
  refine ⟨Word, Unit, inferInstance, inferInstance, id, fun _ => (), ?_,
    Fintype.card_unit, identity, ?_⟩
  · rw [word_card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro f x y h
  have same : y.val = x.val := (Prod.mk.inj h).1
  exact congrArg (fun t => host f ∘ t) same

end AsIfReal.NaNMessage.Packet
