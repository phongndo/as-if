import AsIfReal.BlockMessage
import AsIfReal.NaNPacket

/-!
A mask-preserving 23-bit public field has one label for ordinary words
and 2^23 - 1 labels for NaNs. Fix the mask and enumerate its nonempty
blocks. The positions below are *only* those marked as NaNs. Ordinary
positions have a known profile and their outputs therefore follow from
Repairable and the device outputs. For a lower bound they may be fixed
to negative infinity. No additional information travels in their labels.
-/

namespace AsIfReal.NaNMessage.Packet.Blocks

open Fintype (card)
open AsIf.Observation (Sufficient)
open AsIfReal.BlockMessage

attribute [local instance] wordFintype

abbrev Marked := {x : Word // nan x = true}

variable {ι F R M Label : Type} {dev host : F → Word → R} {t : ι → Nat}

def results (op : Word → R) (x : Rows t Marked) : Rows t R :=
  fun i j => op (x i j).val

def ValidOnMask (dev host : F → Word → R) (v : Local t Marked Label)
    (s : Rows t Marked → M) : Prop :=
  ∀ f, Sufficient (fun x => (applyRows v x, results (dev f) x, s x)) (results (host f))

private def mark (a : Tag) : Marked := ⟨quiet a, by simp [nan, quiet]⟩

/-- The lower bound allows arbitrary encodings of the raw NaN words in
each block, including encodings sensitive to the quiet bit. -/
theorem necessary [Fintype ι] [Fintype M] [Fintype Label] (probes : Probes dev host)
    (available : card Label < 2^23)
    {v : Local t Marked Label} {s : Rows t Marked → M}
    (ok : ValidOnMask dev host v s) (occupied : ∀ i, 0 < t i) :
    2^card ι ≤ card M := by
  let inputs (x : Rows t Tag) : Rows t Marked := fun i => mark ∘ x i
  let view : Local t Tag Label := fun i u => v i (mark ∘ u)
  have lossless : Lossless view (s ∘ inputs) := by
    intro x y eq
    obtain ⟨pub, sent⟩ := Prod.mk.inj eq
    have same : results (dev probes.log) (inputs y) = results (dev probes.log) (inputs x) :=
      funext fun i => funext fun j => probes.log_fixed _ _ (fiber_quiet _) (fiber_quiet _)
    have h := ok probes.log (inputs x) (inputs y) (Prod.ext pub (Prod.ext same sent))
    funext i j
    have e := probes.log_tag _ _ (fiber_quiet (y i j)) (fiber_quiet (x i j))
      (congrFun (congrFun h i) j)
    rwa [tag_quiet, tag_quiet] at e
  exact BlockMessage.lower lossless (by rw [tag_card]; exact available) occupied

/-- Exact cost. Both sides agree on every position in the mask, and
the local encoders can depend on its shape. -/
theorem sharp [Fintype ι] [Fintype M] [Fintype Label] (probes : Probes dev host)
    (available : card Label = 2^23-1)
    (repair : Repairable dev host) (occupied : ∀ i, 0 < t i)
    (short : ∀ i, t i ≤ 2^22) :
    (∃ (v : Local t Marked Label) (s : Rows t Marked → M), ValidOnMask dev host v s) ↔
    2^card ι ≤ card M := by
  constructor
  · rintro ⟨v,s,ok⟩
    exact necessary probes (by omega) ok occupied
  intro bits
  have room (i : ι) : 2*t i ≤ card Tag := by
    rw [tag_card]
    have := short i
    omega
  obtain ⟨v,s,ok⟩ := (exact_cost (α := Tag) (β := Label)
    (by rw [tag_card, available]; decide) occupied room (M := M)).mpr bits
  let fields (x : Marked) := raw x.val
  let tags (x : Rows t Marked) : Rows t Tag := fun i => fields ∘ x i
  refine ⟨fun i u => v i (fields ∘ u), s ∘ tags, ?_⟩
  intro f x y eq
  obtain ⟨pub,rest⟩ := Prod.mk.inj eq
  obtain ⟨device,sent⟩ := Prod.mk.inj rest
  have same : tags y = tags x := ok (tags x) (tags y) (Prod.ext pub sent)
  funext i j
  apply repair f _ _ (congrFun (congrFun device i) j)
  have e : raw (y i j).val = raw (x i j).val := congrFun (congrFun same i) j
  simp [profile, (y i j).property, (x i j).property, e]

end AsIfReal.NaNMessage.Packet.Blocks
