import AsIf.Float.Direct
import AsIf.X86.DotMerge

/-!
Accelerate kernel reduction of concrete dots. Use a single normalization
to locate each rounding interval and the proved two-add merge. Retain
the original x86 word operations in the statements of concrete results.
-/

namespace AsIf.X86.Dot.Direct
open Fused

private abbrev f := Format.binary32

def encode (nan : Nat) : Exact → Nat
  | .nan => nan
  | .infinity s => f.pack s f.inf
  | .finite v z => f.pack (negative v z) (Grid.direct f 23 (2^149) v.natAbs)

theorem encode_eq (nan : Nat) (r : Exact) : encode nan r = write f .nearest nan r := by
  cases r
  · rfl
  · rfl
  · simp only [encode, Grid.direct_correct f (p := 23) rfl (by decide : 0 < 2^149)]
    rfl

def fused (c a b : DWord) : DWord :=
  let nan := payload f a.toNat b.toNat (payload f c.toNat 0 (indefinite f))
  let input (x : DWord) := read f (flush x).toNat
  flush (BitVec.ofNat 32 (encode nan
    (((input a).mul (input b)).add .nearest ((input c).scale 149))))

def fast : Arithmetic where
  dp c a b :=
    let hi (x : DWord) := x &&& 0xffff0000
    fused (fused c (hi a) (hi b)) (a <<< 16) (b <<< 16)
  add a b :=
    let nan := payload f a.toNat b.toNat (indefinite f)
    let sum := (read f a.toNat).add .nearest (read f b.toNat)
    BitVec.ofNat 32 (encode nan (sum.scale 149))
  ext := x86.ext
  addD := x86.addD
  trunc := x86.trunc

theorem fast_eq : fast = x86 := by
  simp only [fast, fused, encode_eq]
  rfl

def two (a b : Vec) (n : Nat) :=
  let half (p : Nat) := reduce fast.add (chain fast a b p n)
  fast.add (fast.add (half 0) 0) (half 1)

theorem row_eq (a b : Vec) (n : Nat) : row x86 a b n = two a b n := by
  rw [row, two, fast_eq, Merge.correct]

theorem single_eq (a b : Vec) (n : Nat) : single x86 a b n = single fast a b n := by
  rw [fast_eq]

end AsIf.X86.Dot.Direct
