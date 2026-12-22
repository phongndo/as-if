import AsIf.MathCore.RsqrtRight

/-!
The checks behind `rsqrtf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Rsqrt
open Grid MathCore Real32 Model EFT EFT.Lane Program

set_option maxRecDepth 100000
set_option Elab.async false

/-! The sweep needs each skipped input, and the right one. The first cell of a group starts
from `2^150`, so this is exactly the first cell of `clear 2 near1 0`. -/

noncomputable def firstCell (K : Nat) (l : List Nat) (c : Nat) : Bool :=
  Sweep.forceMoments (Packed.moments 98 12) fun s => cells s K [l] c (2^150)

theorem first_is_listed : near1.head! = [76367] := by decide
theorem sweep_accepts : firstCell 2 [76367] (2^23 + half) = true := by decide +kernel
theorem sweep_needs_input : firstCell 2 [] (2^23 + half) = false := by decide +kernel
theorem sweep_needs_right_input : firstCell 2 [76368] (2^23 + half) = false := by decide +kernel

/-! The polynomial of a cell must be within `err` of `1/sqrt`. -/

noncomputable def taylorFollows (K c : Nat) (f : List Int → List Int) : Bool :=
  sqrtN (target/(K*c)) 6 (2^150) fun x => taylor c 7 0 x fun q => follows K c (f q)

theorem follows_accepts : taylorFollows 2 (2^23 + half) id = true := by decide +kernel
/-- Without the term of degree 6. -/
theorem follows_needs_degree_six :
    taylorFollows 2 (2^23 + half) (fun q => q.take 6) = false := by decide +kernel
/-- With `2^-49` added to the constant term. -/
theorem follows_rejects_offset :
    taylorFollows 2 (2^23 + half) (fun q => Poly.add q [2^101]) = false := by decide +kernel

/-! The direct evaluation tells the right result from its neighbors, and needs the final step. -/

/-- `1/sqrt a` lies between the midpoints around `n/2^24`, for `a = m*2^r/2^23`. -/
def bracket (r m n : Nat) : Bool :=
  Nat.blt (2^r*m*((2*n-1)*(2*n-1))) (2^73) && Nat.blt (2^73) (2^r*m*((2*n+1)*(2*n+1)))

/-- The result of the core moved by `d` words. -/
noncomputable def movedOk (r m : Nat) (d : Int) : Bool :=
  coreFast (unit r m) fun w => bracket r m (((w.toNat - 125*2^23 : Nat) : Int) + d).toNat

/-- The core without `pick`. -/
noncomputable def polishedOk (r m : Nat) : Bool :=
  forceWord (seed (unit r m)) fun y => newtonFast (unit r m) y fun y =>
  newtonFast (unit r m) y fun y => polishFast (unit r m) y fun w =>
  bracket r m (w.toNat - 125*2^23)

theorem moved_accepts : (points near1).all (fun m => movedOk 1 m 0) = true := by decide +kernel
theorem moved_rejects :
    (points near1).all (fun m => !movedOk 1 m 1 && !movedOk 1 m (-1)) = true := by decide +kernel
theorem pick_is_needed : (points near1).all (polishedOk 1) = false := by decide +kernel

/-! The seed check rejects a magic constant `2^17` codes too high. -/

def seedWith (k i : Nat) : Bool :=
  let c := 127*2^23 + i*2^17
  let a0 := value F.n c
  let a1 := value F.n (c + 2^17)
  let y0 := value F.n (k - (c + 2^17)/2)
  let y1 := value F.n (k - c/2)
  Nat.ble (9*2^447) (10*(a0*y0*y0)) && Nat.ble (10*(a1*y1*y1)) (11*2^447)

theorem seed_is_seedOk : seedWith 0x5f375a86 = seedOk := rfl
theorem seed_rejects : (List.range 128).all (seedWith 0x5f3a0000) = false := by decide +kernel

end AsIf.Rsqrt
