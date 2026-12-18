import AsIf.X86.Convert

/-!
AVX-512 packed integer and BF16 operations. A ZMM register is a function
on the 32 word lanes, and an opmask on the 64 mask bits. The backing
functions may be arbitrary above those bounds; no instruction here reads
outside the corresponding register. Dword lanes alias pairs of words with
the low half at the lower index. Lane zero is at the low address.
-/

namespace AsIf.X86

abbrev Zmm := Nat → Word
abbrev Mask := Nat → Bool

namespace Zmm

def dword (v : Zmm) (i : Nat) : DWord :=
  BitVec.ofNat 32 ((v (2*i)).toNat + 65536 * (v (2*i+1)).toNat)

def ofDwords (f : Nat → DWord) : Zmm := fun i =>
  let x := (f (i/2)).toNat
  BitVec.ofNat 16 (if i % 2 = 0 then x else x / 65536)

theorem dword_of (f : Nat → DWord) (i : Nat) : dword (ofDwords f) i = f i := by
  rw [← BitVec.toNat_inj]
  simp only [dword, ofDwords, BitVec.toNat_ofNat,
    show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
    ite_eq_left (show 2*i%2 = 0 by omega),
    ite_eq_right (show ¬ (2*i+1)%2 = 0 by omega)]
  have : (f i).toNat < 2^32 := (f i).isLt
  omega

def bcW (x : Word) : Zmm := fun _ => x
def bcD (x : DWord) : Zmm := ofDwords fun _ => x

def testND (a b : Zmm) : Mask := fun i =>
  decide (i < 16) && ((dword a i &&& dword b i) == 0)

def testNW (a b : Zmm) : Mask := fun i =>
  decide (i < 32) && ((a i &&& b i) == 0)

def addD (old a b : Zmm) (k : Mask) : Zmm := ofDwords fun i =>
  if k i then dword a i + dword b i else dword old i

def subW (old a b : Zmm) (k : Mask) : Zmm := fun i =>
  if k i then a i - b i else old i

/-- VCVTNE2PS2BF16: Intel SRC2 contributes the low half. -/
def cvt2 (src1 src2 : Zmm) : Zmm := fun i =>
  if i < 16 then neBF16 (dword src2 i) else neBF16 (dword src1 (i-16))

end Zmm

namespace Mask

def all : Mask := fun _ => true
def low (n : Nat) : Mask := fun i => decide (i < n)

/-- KUNPCKWD uses low 16 bits of each source and clears bits 63:32. -/
def unpack (src1 src2 : Mask) : Mask := fun i =>
  if i < 16 then src2 i else decide (i < 32) && src1 (i-16)

def shrD (src : Mask) (count : Nat) : Mask := fun i =>
  decide (i + count < 32) && src (i + count)

def moveD (v : DWord) : Mask := v.toNat.testBit

def orZeroD (a b : Mask) : Bool :=
  !(List.range 32).any fun i => a i || b i

def orFullD (a b : Mask) : Bool :=
  (List.range 32).all fun i => a i || b i

theorem orZero_iff (a b : Mask) :
    orZeroD a b = true ↔ ∀ i, i < 32 → a i = false ∧ b i = false := by
  simp [orZeroD]

end Mask
end AsIf.X86
