import AsIf.Optimizations.BFOne.Clique
import AsIf.Semantics.Block

/-!
For independent FMA lanes the exact alphabet grows as 55^lanes, even
if a single encoder sees the entire vector of addends. A 64-bit word
therefore suffices for eleven lanes and cannot cover twelve.
-/

namespace AsIf.BFOne.Message

open Observation X86

def vectorTag {lanes : Nat} (cs : Fin lanes → Word) : Fin (55^lanes) :=
  let tags := fun i => encode (cs i).toNat
  ⟨pack tags, pack_bound tags⟩

theorem vector_sufficient {lanes : Nat} {n : DWord} (hn : Odd.wideNaN n) :
    Sufficient (fun x : Fin lanes → Inputs => (wideResult n ∘ x, vectorTag (side ∘ x)))
      (fun x => target n ∘ x) := by
  intro x y eq
  apply pack_sufficient (n := lanes) (by decide : 0 < 55) (sufficient hn) x y
  have same := congrArg Prod.fst eq
  exact Prod.ext same (congrArg (fun z => z.2.val) eq)

theorem vector_necessary {lanes k : Nat} {send : (Fin lanes → Word) → Fin k}
    (ok : Sufficient (fun x : Fin lanes → Inputs => (wideResult 0x7fc00000 ∘ x, send (side ∘ x)))
      (fun x => target 0x7fc00000 ∘ x)) :
    55^lanes ≤ k :=
  block_alphabet ok (by decide : 0 < clique.length) confusable (fun a _ => ⟨(0,0,a),rfl⟩)

def packed11 (cs : Fin 11 → Word) : BitVec 64 :=
  BitVec.ofNat 64 (vectorTag cs).val

def unpack11 (x : BitVec 64) (i : Fin 11) : Fin 55 :=
  unpack (by decide) 11 x.toNat i

/-- Executable pack and lane extraction followed by the ordinary decoder. -/
theorem eleven {n : DWord} (hn : Odd.wideNaN n) (x : Fin 11 → Inputs) (i : Fin 11) :
    decode (wideResult n (x i)) (unpack11 (packed11 (side ∘ x)) i) = target n (x i) := by
  have fit : (vectorTag (side ∘ x)).val < 2^64 :=
    Nat.lt_of_lt_of_le (vectorTag _).isLt (by decide)
  rw [unpack11, packed11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  simp only [vectorTag, unpack_pack]
  exact correct hn _ _ _

theorem twelve (send : (Fin 12 → Word) → BitVec 64) :
    ¬ Sufficient (fun x : Fin 12 → Inputs => (wideResult 0x7fc00000 ∘ x, send (side ∘ x)))
      (fun x => target 0x7fc00000 ∘ x) := by
  intro ok
  have enough := vector_necessary (lanes := 12) (send := fun cs => (send cs).toFin) (by
    intro x y eq
    have same := congrArg Prod.fst eq
    exact ok x y (Prod.ext same
      (BitVec.eq_of_toFin_eq (congrArg Prod.snd eq))))
  exact (by decide : ¬ 55^12 ≤ 2^64) enough

end AsIf.BFOne.Message
