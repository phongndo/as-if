import AsIf.X86.Dot
import AsIf.Kernels.BF16

/-!
Word arithmetic for the finite path of ggml's AVX-512 SwiGLU.
The constants are read from the pinned ELF. The exponential here is the
range reduction and polynomial evaluated by that program. No assumption
about the error with respect to the real exponential is needed.
-/

namespace AsIf.X86.Dot.Act

open Fused

def ma (x y z : Nat) :=
  let f := Format.binary32
  fma f .nearest 0xffc00000 (read f x) (read f y) (read f z)

def mul := Division.mul .binary32 0xffc00000
def add := addRN .binary32
def sub (x y : Nat) := add x (y ^^^ 0x80000000)

/-- Scale by an integral floating exponent. Decline the exceptional
or alternate paths. The integer lengths below are in units of 2⁻¹⁴⁹. -/
def scale (y n : Nat) : Option Nat := do
  let f := Format.binary32
  guard (y < f.inf ∧ n % f.sign ≤ 0x43400000)
  let k := Grid.value f.n (n % f.sign)
  let e := k / 2^f.q
  guard (e * 2^f.q = k)
  let v := Grid.value f.n y
  return if n < f.sign then Grid.round f 1 (v*2^e) else Grid.round f (2^e) v

def exponent (x : Nat) :=
  let t := ma x 0x3fb8aa3b 0x4b400000
  sub t 0x4b400000

def poly (x : Nat) : Option Nat :=
  let n := exponent x
  let b := ma n 0xb5bfbe8e (ma n 0xbf317200 x)
  let u := mul b b
  let p := ma b 0x3c072010 0x3d2b9f17
  let q := ma b 0x3e2aaf33 0x3efffedb
  let r := ma b 0x3f7ffff6 0x3f800000
  scale (ma u (ma u p q) r) n

def swiglu (up gate : Nat) : Option Nat := do
  guard (up % 0x80000000 < 0x7f800000 ∧ up < 2^32 ∧
    gate % 0x80000000 < 0x7f800000 ∧ gate < 2^32)
  let e ← poly (sub 0 gate)
  return mul (Division.divide .binary32 0xffc00000 gate (add e 0x3f800000)) up

def packed (up gate : Nat) : Option Nat :=
  (swiglu up gate).map fun x => BF16.spec (BitVec.ofNat 32 x)

def observed (up gate y b : Nat) : Prop :=
  swiglu up gate = some y ∧ BF16.spec (BitVec.ofNat 32 y) = b

theorem observed.packed_eq {up gate y b : Nat} (h : observed up gate y b) :
    packed up gate = some b := by
  rw [packed, h.1]
  exact congrArg some h.2

set_option maxHeartbeats 4000000

/-- Last FFN coordinate 1326 on `[xd`. Each pair of up-branch
values gives a different pair of activations straddling the same
BF16 midpoint. The gate change alone determines the stored word. -/
theorem first :
    observed 0x404c0f7c 0xc0af1db5 0xbd958001 0xbd96 ∧
    observed 0x404c0f7c 0xc0af1db6 0xbd957ffd 0xbd95 ∧
    observed 0x404c0f7e 0xc0af1db5 0xbd958003 0xbd96 ∧
    observed 0x404c0f7e 0xc0af1db6 0xbd957fff 0xbd95 := by
  unfold observed; decide +kernel

/-- Last FFN coordinates 205 and 948 on `."l`. -/
theorem second :
    observed 0x40289454 0x36960000 0x36c58def 0x36c6 ∧
    observed 0x40289454 0x36930000 0x36c19a74 0x36c2 ∧
    observed 0x3fe4d150 0x3a094e00 0x39f583eb 0x39f6 ∧
    observed 0x3fe4d150 0x3a094800 0x39f57931 0x39f5 := by
  unfold observed; decide +kernel

end AsIf.X86.Dot.Act
