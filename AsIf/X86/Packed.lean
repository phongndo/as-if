import AsIf.X86.PackedMemory

/-!
Register, flag and memory effects for a long-mode subset with 512-bit
vectors. Projection: the Core, ZMM0..15 and masks k0..7. The decoder
never names a higher register. PCs are offsets into a separate code
region until a near RET. Data permissions are checked in `Safe` at the
state *before* each instruction. Displacements are nonnegative; all
active memory accesses must fit without address wrap.

The only floating-point instruction is VCVTNE2PS2BF16. It neither reads nor
writes MXCSR, so the theorems over this model hold for every MXCSR value.
-/

namespace AsIf.X86.Packed

inductive Op where
  | mov (d : Reg) (x : DWord)
  | add (d : Reg) (x : QWord)
  | sub (d : Reg) (x : QWord)
  | cmp (d : Reg) (x : QWord)
  | test (a b : Reg)
  | bzhi (d a count : Reg)
  | kmovD (d src : Reg)
  | kshrD (d src : Reg) (count : Nat)
  | kunpack (d a b : Reg)
  | kortestD (a b : Reg)
  | bcW (d src : Reg)
  | bcD (d src : Reg)
  | load (d base : Reg) (disp : Nat) (k : Reg)
  | store (src base : Reg) (disp : Nat) (k : Reg)
  | testND (d a b : Reg)
  | testNW (d a b : Reg)
  | addD (d a b k : Reg)
  | subW (d a b k : Reg)
  | cvt2 (d a b : Reg)
  | cvtMem (d a base : Reg) (disp : Nat)
  | vzero
  deriving DecidableEq

structure State extends Core where
  z : Reg → Zmm
  k : Reg → Mask

def State.putZ (s : State) (d : Reg) (v : Zmm) : State :=
  { s with z := fun r => if r = d then v else s.z r }

def State.putK (s : State) (d : Reg) (v : Mask) : State :=
  { s with k := fun r => if r = d then v else s.k r }

def State.mask (s : State) (k : Reg) : Mask := if k = 0 then Mask.all else s.k k

def State.addr (s : State) (r : Reg) (disp : Nat) : Nat := (s.reg r).toNat + disp

def zeroHigh (x index : DWord) : DWord :=
  BitVec.ofNat 32 (x.toNat % 2^(min 32 (index.toNat % 256)))

def step (s : State) : Op → State
  | .mov d x => { s with toCore := s.write32 d x }
  | .add d x =>
    let y := s.reg d + x
    { s with toCore := { s.write d y with
        cf := decide ((s.reg d).toNat + x.toNat ≥ 2^64), zf := y == 0 } }
  | .sub d x =>
    let y := s.reg d - x
    { s with toCore := { s.write d y with
        cf := decide ((s.reg d).toNat < x.toNat), zf := y == 0 } }
  | .cmp d x => { s with cf := decide ((s.reg d).toNat < x.toNat), zf := s.reg d == x }
  | .test a b => { s with cf := false, zf := (s.reg a &&& s.reg b) == 0 }
  | .bzhi d a c =>
    let y := zeroHigh (s.low a) (s.low c)
    { s with toCore := { s.write32 d y with
        cf := decide ((s.low c).toNat % 256 ≥ 32), zf := y == 0 } }
  | .kmovD d src => s.putK d (Mask.moveD (s.low src))
  | .kshrD d src count => s.putK d (Mask.shrD (s.k src) count)
  | .kunpack d a b => s.putK d (Mask.unpack (s.k a) (s.k b))
  | .kortestD a b =>
    { s with cf := Mask.orFullD (s.k a) (s.k b), zf := Mask.orZeroD (s.k a) (s.k b) }
  | .bcW d src => s.putZ d (Zmm.bcW ((s.reg src).setWidth 16))
  | .bcD d src => s.putZ d (Zmm.bcD (s.low src))
  | .load d base disp k => s.putZ d (loadD s.mem (s.addr base disp) (s.mask k))
  | .store src base disp k =>
    { s with mem := storeW s.mem (s.addr base disp) (s.mask k) (s.z src) }
  | .testND d a b => s.putK d (Zmm.testND (s.z a) (s.z b))
  | .testNW d a b => s.putK d (Zmm.testNW (s.z a) (s.z b))
  | .addD d a b k => s.putZ d (Zmm.addD (s.z d) (s.z a) (s.z b) (s.mask k))
  | .subW d a b k => s.putZ d (Zmm.subW (s.z d) (s.z a) (s.z b) (s.mask k))
  | .cvt2 d a b => s.putZ d (Zmm.cvt2 (s.z a) (s.z b))
  | .cvtMem d a base disp =>
    s.putZ d (Zmm.cvt2 (s.z a) (loadD s.mem (s.addr base disp) Mask.all))
  | .vzero => { s with z := fun r i => if i < 8 then s.z r i else 0 }

def eval (s : State) (ops : List Op) := ops.foldl step s

structure Permissions where
  read : Nat → Nat → Prop
  write : Nat → Nat → Prop
  stack : Nat → Prop

def Allowed (p : Permissions) (s : State) : Op → Prop
  | .load _ base disp k =>
    ∀ i, i < 16 → s.mask k i = true → p.read (s.addr base disp + 4*i) 4
  | .store _ base disp k =>
    ∀ i, i < 32 → s.mask k i = true → p.write (s.addr base disp + 2*i) 2
  | .cvtMem _ _ base disp => p.read (s.addr base disp) 64
  | _ => True

def Safe (p : Permissions) (s : State) : List Op → Prop
  | [] => True
  | op :: ops => Allowed p s op ∧ Safe p (step s op) ops

inductive Cond where
  | below | aboveEq | zero | nonzero | always
  deriving DecidableEq

def taken (s : State) : Cond → Bool
  | .below => s.cf
  | .aboveEq => !s.cf
  | .zero => s.zf
  | .nonzero => !s.zf
  | .always => true

inductive Exit where
  | branch (cc : Cond) (target fallthrough : Nat)
  | ret
  deriving DecidableEq

abbrev Block := List Op × Exit

end AsIf.X86.Packed
