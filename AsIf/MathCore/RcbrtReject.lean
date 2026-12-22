import AsIf.MathCore.RcbrtPoints
import AsIf.MathCore.RcbrtSeed

/-!
The checks behind `rcbrtf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Rcbrt
open MathCore Grid EFT EFT.Lane Alg Poly

set_option maxRecDepth 100000
set_option Elab.async false

/-! The sweep needs each skipped input, and the right one. Cell 8 is the first cell of group 1
of `clear 1 near0 1`, which starts from `2^150`. -/

noncomputable def firstCell (K : Nat) (l : List Nat) (c : Nat) : Bool :=
  Sweep.forceMoments (Packed.moments 98 12) fun s => cells s K [l] c (2^150)

theorem cell_is_listed : near0[8]! = [73052] := by decide
theorem sweep_accepts : firstCell 1 [73052] (2^23 + 2^20 + half) = true := by decide +kernel
theorem sweep_needs_input : firstCell 1 [] (2^23 + 2^20 + half) = false := by decide +kernel
theorem sweep_needs_right_input : firstCell 1 [73053] (2^23 + 2^20 + half) = false := by
  decide +kernel

/-! The polynomial of a cell must be within `err` of `a^(-1/3)`. -/

noncomputable def taylorFollows (K c : Nat) (f : List Int → List Int) : Bool :=
  cbrtN (target/(K*c)) 6 (2^150) fun x => taylor c 7 0 x fun q => follows K c (f q)

theorem follows_accepts : taylorFollows 1 (2^23 + half) id = true := by decide +kernel
/-- Without the term of degree 6. -/
theorem follows_needs_degree_six :
    taylorFollows 1 (2^23 + half) (fun q => q.take 6) = false := by decide +kernel
/-- With `2^-49` added to the constant term. -/
theorem follows_rejects_offset :
    taylorFollows 1 (2^23 + half) (fun q => Poly.add q [2^101]) = false := by decide +kernel

/-! The direct evaluation tells the right result from its neighbors, and needs the Halley step. -/

/-- `a^(-1/3)` lies between the midpoints around `n/2^24`, for `a = 2^r*m/2^23`. -/
def bracket (r m n : Nat) : Bool :=
  Nat.blt (2^r*m*((2*n-1)*(2*n-1)*(2*n-1))) (2^98) &&
    Nat.blt (2^98) (2^r*m*((2*n+1)*(2*n+1)*(2*n+1)))

/-- The result of the core moved by `d` words. -/
noncomputable def movedOk (r m : Nat) (d : Int) : Bool :=
  forceWord (bodyFast (sig m) (BitVec.ofNat 32 r)) fun w =>
  bracket r m (((w.toNat - 125*2^23 : Nat) : Int) + d).toNat

/-- The core up to the Newton step, rounded there. -/
noncomputable def newtonOk (r m : Nat) : Bool :=
  forceWord (cond (BitVec.ofNat 32 r == 0#32) 0x3f800000#32
    (cond (BitVec.ofNat 32 r == 1#32) 0x40000000#32 0x40800000#32)) fun k =>
  mulF (sig m) k fun X => mulF (sig m) (sig m) fun m2 =>
  fmaF 0xbffc6c70#32 (sig m) 0x3ff03567#32 fun p01 => fmaF 0xbfa0459b#32 (sig m) 0x3ffa16b7#32 fun p23 =>
  fmaF 0xbddc2a58#32 (sig m) 0x3efb7aad#32 fun p45 => fmaF 0x3c24eee1#32 m2 p45 fun p46 =>
  fmaF p46 m2 p23 fun i => fmaF i m2 p01 fun y0 =>
  forceWord (cond (BitVec.ofNat 32 r == 0#32) 0x3f800000#32
    (cond (BitVec.ofNat 32 r == 1#32) 0x3f4b2ff5#32 0x3f214518#32)) fun sr =>
  mulF y0 sr fun y0 => mulF y0 y0 fun a => mulF a y0 fun b =>
  fmaF X b (fneg 0x3f800000#32) fun r0 => mulF (fneg y0) 0x3eaaaaab#32 fun t =>
  fmaF t r0 y0 fun y1 => bracket r m (y1.toNat - 125*2^23)

theorem moved_accepts : (points near0).all (fun m => movedOk 0 m 0) = true := by decide +kernel
theorem moved_rejects :
    (points near0).all (fun m => !movedOk 0 m 1 && !movedOk 0 m (-1)) = true := by decide +kernel
theorem halley_is_needed : (points near0).all (newtonOk 0) = false := by decide +kernel

/-! The seed check rejects a seed polynomial `2^-17` too high or without its last term. -/

def seedWith (Q : List Int) (c : Nat) : Bool :=
  let q := comp [(c : Int), 1] Q
  let up := add q [2^150]
  let dn := add q [-2^150]
  positive (add [2^527 + 2^512] (scale (-1) (mul [(c : Int), 1] (mul (mul up up) up)))) (2^16) &&
    positive (add (mul [(c : Int), 1] (mul (mul dn dn) dn)) [-(2^527 - 2^512)]) (2^16) &&
    positive dn (2^16)

theorem seed_is_seedCell : seedWith seedQ = seedCell := rfl
theorem seed_rejects_offset : (List.range 64).all (fun k =>
    seedWith ((15742311 + 64)*2^145 :: seedQ.tail) (2^23 + 2^16 + k*2^17)) = false := by
  decide +kernel
theorem seed_needs_degree_six : (List.range 64).all (fun k =>
    seedWith (seedQ.take 6) (2^23 + 2^16 + k*2^17)) = false := by decide +kernel

end AsIf.Rcbrt
