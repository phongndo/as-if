import AsIf.Semantics.Observation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Price of a local public encoding and an unrestricted private message.

Fix the locations of the exceptional words. A block of t such words
receives t public labels. Each block's public encoding may inspect its
entire input. Only the private encoder may look across block boundaries.
Enumerate the nonempty blocks, so an empty mask has an empty index type.
-/

namespace AsIfReal.BlockMessage

open Fintype (card)
open AsIf.Observation (Sufficient)

variable {ι α β M : Type} {t : ι → Nat}

abbrev Rows (t : ι → Nat) (α : Type) := ∀ i, Fin (t i) → α

abbrev Local (t : ι → Nat) (α β : Type) :=
  ∀ i, (Fin (t i) → α) → (Fin (t i) → β)

def applyRows (v : Local t α β) (x : Rows t α) : Rows t β :=
  fun i => v i (x i)

def Lossless (v : Local t α β) (s : Rows t α → M) : Prop :=
  Sufficient (fun x => (applyRows v x, s x)) id

/-- Cost of one occupied block containing t tags. -/
def charge (q p t : Nat) := (q^t + (p^t-1)) / p^t

theorem charge_le {q p t m : Nat} (pos : 0 < p) :
    charge q p t ≤ m ↔ q^t ≤ p^t*m := by
  have h := Nat.pow_pos (n := t) pos
  rw [charge, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul, Nat.mul_comm m]
  omega

/-- Choose a largest class in each block simultaneously. Every
assignment of its ranks must have a distinct global message. -/
theorem lower_bound [Fintype ι] [Fintype α] [Fintype β] [Fintype M] [Nonempty α]
    {v : Local t α β} {s : Rows t α → M} (ok : Lossless v s) (k : ι → Nat)
    (need : ∀ i m, card α ^ t i ≤ card β ^ t i * m → k i ≤ m) :
    (∏ i, k i) ≤ card M := by
  classical
  have classes (i : ι) : ∃ (y : Fin (t i) → β)
      (e : Fin (k i) ↪ (Fin (t i) → α)), ∀ j, v i (e j) = y := by
    let size := fun u => card {x // v i x = u}
    obtain ⟨y,_,maximal⟩ := Finset.exists_max_image Finset.univ size
      ⟨v i (fun _ => Classical.arbitrary α),Finset.mem_univ _⟩
    have total : (∑ u, size u) = card (Fin (t i) → α) := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (v i))
    have bound := Finset.sum_le_sum maximal
    rw [total] at bound
    have fits : k i ≤ size y := need i (size y) (by simpa [Fintype.card_fun] using bound)
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show card (Fin (k i)) ≤ card {x // v i x = y} by rw [Fintype.card_fin]; exact fits)
    exact ⟨y, f.trans (Function.Embedding.subtype _), fun j => (f j).property⟩
  choose common embed fixed using classes
  let packet (flags : ∀ i, Fin (k i)) : Rows t α := fun i => embed i (flags i)
  have inj : Function.Injective (s ∘ packet) := by
    intro x y e
    have pub : applyRows v (packet x) = applyRows v (packet y) :=
      funext fun i => (fixed i _).trans (fixed i _).symm
    have same : packet x = packet y := ok (packet y) (packet x) (Prod.ext pub e)
    exact funext fun i => (embed i).injective (congrFun same i)
  simpa only [Fintype.card_pi, Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- Independent balanced encodings. The producer can combine their
private symbols into a single message without using any padding. -/
theorem upper_bound [Fintype ι] [Fintype α] [Fintype β] [Fintype M]
    (k : ι → Nat) (fits : ∀ i, card α ^ t i ≤ card β ^ t i * k i)
    (bits : (∏ i, k i) ≤ card M) :
    ∃ (v : Local t α β) (s : Rows t α → M), Lossless v s := by
  classical
  have space (i : ι) : Nonempty ((Fin (t i) → α) ↪ (Fin (t i) → β) × Fin (k i)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using fits i
  let e (i : ι) := Classical.choice (space i)
  have enough : card (∀ i, Fin (k i)) ≤ card M := by
    simpa only [Fintype.card_pi, Fintype.card_fin] using bits
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨fun i x => (e i x).1, fun x => pack (fun i => (e i (x i)).2), ?_⟩
  intro x y eq
  obtain ⟨pub,privateBits⟩ := Prod.mk.inj eq
  have flags := pack.injective privateBits
  exact funext fun i => (e i).injective (Prod.ext (congrFun pub i) (congrFun flags i))

theorem product [Fintype ι] [Fintype α] [Fintype β] [Fintype M] [Nonempty α]
    (pos : 0 < card β) :
    (∃ (v : Local t α β) (s : Rows t α → M), Lossless v s) ↔
      (∏ i, charge (card α) (card β) (t i)) ≤ card M := by
  constructor
  · rintro ⟨v,s,ok⟩
    exact lower_bound ok _ (fun _ _ => (charge_le pos).mpr)
  exact upper_bound _ (fun _ => (charge_le pos).mp le_rfl)

theorem lower [Fintype ι] [Fintype α] [Fintype β] [Fintype M]
    {v : Local t α β} {s : Rows t α → M} (ok : Lossless v s)
    (more : card β < card α) (occupied : ∀ i, 0 < t i) : 2^card ι ≤ card M := by
  have := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt more)
  have need (i : ι) (m : Nat) (h : card α ^ t i ≤ card β ^ t i * m) : 2 ≤ m := by
    by_contra small
    have le := Nat.mul_le_mul_left (card β ^ t i) (by omega : m ≤ 1)
    rw [Nat.mul_one] at le
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_left more (occupied i).ne') (h.trans le)
  simpa using lower_bound ok (fun _ => 2) need

/-- Deleting a single symbol removes at most t * (p+1)^(t-1) words.
The proof counts a word once per occurrence of the missing symbol.
Multiplying by p+1 keeps t = 0 in the same inequality. -/
theorem missing (p t : Nat) :
    (p+1)*(p+1)^t ≤ (p+1)*p^t + t*(p+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((p+1)*(p+1)^t)*p + (p+1)^(t+1) := by ring
      _ ≤ ((p+1)*p^t + t*(p+1)^t)*p + (p+1)^(t+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right p ih) _
      _ = (p+1)*p^(t+1) + t*(p+1)^t*p + (p+1)^(t+1) := by ring
      _ ≤ (p+1)*p^(t+1) + t*(p+1)^t*(p+1) + (p+1)^(t+1) :=
        Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _) _
      _ = _ := by ring

theorem twice {p t : Nat} (short : 2*t ≤ p+1) : (p+1)^t ≤ p^t * 2 := by
  have h := missing p t
  have small := Nat.mul_le_mul_right ((p+1)^t) short
  rw [Nat.mul_assoc, Nat.two_mul] at small
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p+1 by omega)
  rw [← Nat.mul_assoc, Nat.mul_two]
  omega

theorem exact_cost [Fintype ι] [Fintype α] [Fintype β] [Fintype M]
    (one : card α = card β + 1) (occupied : ∀ i, 0 < t i)
    (short : ∀ i, 2*t i ≤ card α) :
    (∃ (v : Local t α β) (s : Rows t α → M), Lossless v s) ↔ 2^card ι ≤ card M := by
  constructor
  · rintro ⟨v,s,ok⟩
    exact lower ok (by omega) occupied
  intro bits
  apply upper_bound (fun _ => 2) _ (by simpa using bits)
  intro i
  rw [one]
  exact twice ((short i).trans (le_of_eq one))

end AsIfReal.BlockMessage
