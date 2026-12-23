import AsIfReal.TrigSincLanes
import AsIfReal.TrigSincScan
import AsIfReal.TrigSincMask

/-!
What a passed run of `AsIf.TrigSinc.run` says about each input `M/2^t` of its blocks: its lane is within
`2^-45*|lv t M| + 2^-49` of `lv t M` and far from the midpoints, or `deep M` holds. The lanes of the integers of the
binades `t ≤ 14` are masked.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.Sweep AsIf.Packed Complex
open AsIf.Trig (Fits)
open AsIf.TrigSinc (coefF blocks rot bits run)
open AsIf.BesselJ (Vec comb pi80 Level Small Tests flags scan leaf levelF smallF mulF)
open AsIfReal.BesselJ (cx rotor Rows ones LComb comb_spec fits_shifted mulP mulF_eq lvl sml)
open scoped Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- What the sweep says about the input `M`. -/
def Seen (deep : ℕ → Bool) (t M : ℕ) : Prop :=
  ∃ V : ℤ, |(V:ℝ)/2^111 - lv t M| ≤ 1/2^45*|lv t M| + 1/2^49 ∧ (Far V.natAbs ∨ deep M = true)

/-! ### The tests -/

def tests : Tests := ⟨lvl (2^15) (209*2^65) 84, lvl (2^15) (216*2^60) 79, lvl (2^15) (2^64) 74, sml (2^15) 108,
  sml (2^15) 103, sml (2^15) 98, 2^113*ones (2^15)⟩

def testsOf (o : ℕ) : Tests := ⟨⟨209*2^65*o, (2^84-1)*o, (2^113+2*(209*2^65)-1)*o⟩, ⟨216*2^60*o, (2^79-1)*o,
  (2^113+2*(216*2^60)-1)*o⟩, ⟨2^64*o, (2^74-1)*o, (2^113+2*2^64-1)*o⟩, ⟨2^108*o, (2^113-2^(108+1))*o⟩,
  ⟨2^103*o, (2^113-2^(103+1))*o⟩, ⟨2^98*o, (2^113-2^(98+1))*o⟩, 2^113*o⟩

theorem testsF_of {α : Type} (o : ℕ) (f : Tests → α) : AsIf.TrigSinc.testsF o f = f (testsOf o) := by
  simp only [AsIf.TrigSinc.testsF, levelF, smallF, forceNat_eq, Nat.mul_eq, testsOf]

theorem testsOf_eq : testsOf (ones (2^15)) = tests := rfl

/-- `lanes_any` for the fields of a structure of tests, without evaluating the packed constants. -/
theorem lanes_ok' {V : ℕ → ℤ} {Y K : ℕ} {deep : ℕ → Bool} {m : ℕ} (hy : Fits 118 (2^15) (fun i => (V i + 2^113).toNat) Y)
    (b : ∀ i < 2^15, |V i| < 2^112) {ts : Tests} {L1 L2 L3 : Level} {S1 S2 S3 : Small} {T : ℕ}
    (h : scan (leaf 208 (2^63) (2^120) deep m) 15 Y (Nat.land (flags ts.l1 ts.l2 ts.l3 ts.s1 ts.s2 ts.s3 ts.top Y) K) 0 = true)
    (ets : ts = ⟨L1, L2, L3, S1, S2, S3, T⟩) (e1 : L1 = lvl (2^15) (209*2^65) 84) (e2 : L2 = lvl (2^15) (216*2^60) 79)
    (e3 : L3 = lvl (2^15) (2^64) 74) (e4 : S1 = sml (2^15) 108) (e5 : S2 = sml (2^15) 103) (e6 : S3 = sml (2^15) 98)
    (e7 : T = 2^113*ones (2^15)) : ∀ i < 2^15, K.testBit (118*i+113) = true → Far (V i).natAbs ∨ deep (m+i) = true := by
  subst ets
  change scan (leaf 208 (2^63) (2^120) deep m) 15 Y (flags L1 L2 L3 S1 S2 S3 T Y &&& K) 0 = true at h
  rw [e1, e2, e3, e4, e5, e6, e7] at h
  exact lanes_any 15 hy b h

end AsIfReal.TrigSinc
