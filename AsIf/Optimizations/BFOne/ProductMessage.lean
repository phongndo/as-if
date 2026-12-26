import AsIf.Optimizations.BFOne.Information
import AsIf.Semantics.Block

/-!
Suppose the decoder also knows the rounded product, computed by the
same binary32 FMA with a zero addend. Both signed zeros can share a
message. Otherwise just send the sign. The three-message lower bound
holds even if the decoder can inspect the original factors themselves.
-/

namespace AsIf.BFOne.Message

open Observation X86

def signTag (c : Word) : Fin 3 :=
  if c.toNat%32768 = 0 then 0 else if 32768 ≤ c.toNat then 2 else 1

/-- The product distinguishes a lost addend from an exact sum. Use
the smallest nonzero representative with the transmitted sign. -/
def withProduct (w p : DWord) (tag : Fin 3) : Nat :=
  let d := if w = p ∧ tag ≠ 0 then (if tag = 2 then 32769 else 1) else 0
  narrow d w.toNat

def productView (n : DWord) (t : Inputs) :=
  (wideResult n t, rn n t.1 t.2.1 0)

theorem product_correct {n : DWord} (hn : Odd.wideNaN n) (a b c : Word) :
    withProduct (rn n a b c) (rn n a b 0) (signTag c) = reference n a b c := by
  let w := rn n a b c
  let p := rn n a b 0
  let d := if w = p ∧ signTag c ≠ 0 then (if signTag c = 2 then 32769 else 1) else 0
  refine (narrow_eq (c := c.toNat) (d := d) ?_).trans (BFOne.correct hn a b c)
  intro i hi hit
  have marker : Far i (c.toNat%32768) ↔ c.toNat%32768 ≠ 0 ∧ w = p := by
    rw [(info hn a b c i hi hit).1]
    exact and_congr_right fun _ => ⟨fun eq => (BitVec.eq_of_toNat_eq eq).symm,
      fun eq => congrArg BitVec.toNat eq.symm⟩
  by_cases far : Far i (c.toNat%32768)
  · have shift := far.2
    obtain ⟨nz, same⟩ := marker.mp far
    have tiny : Far i 1 := ⟨by decide, by omega⟩
    by_cases minus : 32768 ≤ c.toNat
    · have eq : d = 32769 := by simp [d, signTag, nz, same, minus]
      simp [eq, bump, minus]
      rw [ite_eq_left tiny, ite_eq_left far]
    · have eq : d = 1 := by simp [d, signTag, nz, same, minus]
      simp [eq, bump, minus]
      rw [ite_eq_left tiny, ite_eq_left far]
  · have zero : d = 0 := by
      have ne := mt marker.mpr far
      by_cases same : w = p
      · have eq : c.toNat%32768 = 0 := Classical.byContradiction fun nz => ne ⟨nz, same⟩
        simp [d, signTag, eq]
      · simp [d, same]
    simp only [bump, ite_eq_right far, zero]
    simp [Far]

theorem product_sufficient {n : DWord} (hn : Odd.wideNaN n) :
    Sufficient (fun t => (productView n t, signTag (side t))) (target n) :=
  sufficient_of_decoder (fun x => withProduct x.1.1 x.1.2 x.2)
    (fun _ => product_correct hn _ _ _)

/-- An observer may retain even the factors, the rounded product and
the wide exponent. Both witnesses have biased exponent 18. -/
def factorsView (t : Inputs) := (t.1, t.2.1, productView 0x7fc00000 t)

def three : List Word := [0, 1, 0x8001]

set_option exponentiation.threshold 3072 in
set_option maxRecDepth 4096 in
theorem triple : three.Pairwise (Confusable factorsView side (target 0x7fc00000)) := by
  simp [three, List.pairwise_cons]
  exact ⟨⟨⟨(0x0940,0x3f83,0), (0x0940,0x3f83,1), rfl, rfl, by decide +kernel,
      by decide +kernel⟩,
    ⟨(0x08e0,0x3f94,0), (0x08e0,0x3f94,0x8001), rfl, rfl, by decide +kernel,
      by decide +kernel⟩⟩,
    ⟨(0x0940,0x3f83,1), (0x0940,0x3f83,0x8001), rfl, rfl, by decide +kernel,
      by decide +kernel⟩⟩

theorem product_necessary {k : Nat} {send : Word → Fin k}
    (ok : Sufficient (fun t => (productView 0x7fc00000 t, send (side t))) (target 0x7fc00000)) :
    3 ≤ k := by
  apply alphabet (send := send) _ triple
  intro x y eq
  have p := congrArg (fun z => z.1.2.2) eq
  have r := congrArg Prod.snd eq
  exact ok x y (Prod.ext p r)

theorem joint_product_bound {lanes k : Nat} {send : (Fin lanes → Word) → Fin k}
    (ok : Sufficient (fun x : Fin lanes → Inputs => (factorsView ∘ x, send (side ∘ x)))
      (fun x => target 0x7fc00000 ∘ x)) :
    3^lanes ≤ k :=
  block_alphabet ok (by decide : 0 < three.length) triple (fun a _ => ⟨(0,0,a),rfl⟩)

end AsIf.BFOne.Message
