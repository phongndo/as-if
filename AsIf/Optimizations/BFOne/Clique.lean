import AsIf.Optimizations.BFOne.Message

/-!
An explicit fooling set for the decoder. For each pair of different
addends, two triples have the same ordinary binary32 FMA result and
different single-round BF16 results. This rules out *all* smaller
alphabets, not just variants of the band encoder.
-/

namespace AsIf.BFOne.Message

open Observation X86

/-- Signed 2^(9g) in units of the smallest subnormal, for g < 27. -/
def power (sign g : Nat) : Word :=
  BitVec.ofNat 16 (32768*sign + if g = 0 then 1 else 128 * (9*g - 6))

def powers (sign : Nat) : List Word := (List.range 27).map (power sign)

def clique : List Word := 0 :: (powers 0 ++ powers 1)

/-- The products use 160 × 244 = 39040 and 169 × 231 = 39039.
The former lands on a midpoint. The latter leaves room for the
larger addend to land *exactly* on that same midpoint. -/
def factors (e sign : Nat) (offset : Bool) (c : Word) : Inputs :=
  let base := 32768 * sign + 128 * (e - 1)
  if offset then (BitVec.ofNat 16 (base+41), 0x3fe7, c)
  else (BitVec.ofNat 16 (base+32), 0x3ff4, c)

def witnesses (a b : Word) : Inputs × Inputs :=
  let sign := b.toNat / 32768
  if a = 0 ∨ a.toNat / 32768 ≠ sign then
    (factors 252 sign false a, factors 252 sign false b)
  else
    let e := 9 * band (b.toNat%32768) + 9
    (factors e sign false a, factors e sign true b)

def conflicts (a b : Word) : Bool :=
  let (x, y) := witnesses a b
  let n : DWord := 0x7fc00000
  side x == a && side y == b && wideResult n x == wideResult n y && target n x != target n y

set_option exponentiation.threshold 3072 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem checked : clique.Pairwise (fun a b => conflicts a b = true) := by
  decide +kernel

theorem confusable : clique.Pairwise
    (Confusable (wideResult 0x7fc00000) side (target 0x7fc00000)) := by
  apply checked.imp
  intro a b h
  unfold conflicts at h
  cases eq : witnesses a b with
  | mk x y =>
    rw [eq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    exact ⟨x, y, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A decoder that works even just for this fixed choice of NaN
requires at least 55 symbols for the side input. -/
theorem necessary {k : Nat} {send : Word → Fin k}
    (ok : Sufficient (fun t => (wideResult 0x7fc00000 t, send (side t))) (target 0x7fc00000)) :
    55 ≤ k :=
  alphabet ok confusable

end AsIf.BFOne.Message
