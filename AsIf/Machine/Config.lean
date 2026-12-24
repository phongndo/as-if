import AsIf.Machine.Lift
import AsIf.X86.Micro
import AsIf.X86.Image64
import AsIf.AArch64.Micro
import AsIf.AArch64.Image64

/-!
The two images as programs for the symbolic executor, with the calling conventions of x86-64 Linux
and of AArch64 macOS.
-/

namespace AsIf.Machine

open Sym

namespace X64

/-- The code and the constants. -/
def text : Chunk := ⟨X86.Image64.textOffset, X86.Image64.textSize, X86.Image64.text⟩
def rodata : Chunk := ⟨X86.Image64.rodataOffset, X86.Image64.rodataSize, X86.Image64.rodata⟩

/-- `rbx`, `rbp` and `r12` to `r15`. -/
def keep : List Nat := [3, 5, 12, 13, 14, 15]

/-- The function at `entry`. Its arguments and results are pairs of a register and the relation, and
it uses `frame` bytes of the stack below its return address. -/
def call (entry : Nat) (args : List (Nat × Tag)) (res : List (Nat × Tag × Nat)) (frame : Nat := 0) :
    Call := { id := entry, args, res, frame, keep }

/-- The function `c` of an image with this code and these constants. It calls functions from `calls`,
and the executor stops at the keys of `cut`. -/
def cfgOf (code rom : Chunk) (calls : Callees) (c : Call)
    (cut : Nat → Option (List Nat) := fun _ => none) : Cfg where
  dec := X86.Micro.decode
  code := code
  rom := rom
  entry := c.id
  sp := 4
  frame := c.frame
  mod := 8
  link := none
  mode := X86.Micro.mode
  page := 4096
  top := some (2^47)
  ret := 127
  calls := calls.find
  cut := cut
  obs := 4 :: (c.keep ++ c.res.map (·.1))
  whole := wholeOf c
  «lazy» := fun r => Nat.ble 80 r && Nat.ble r 84 || Nat.ble 112 r && Nat.ble r 119

/-- The function `c` of the binary64 library. -/
abbrev cfg (calls : Callees) (c : Call) (cut : Nat → Option (List Nat) := fun _ => none) : Cfg :=
  cfgOf text rodata calls c cut

end X64

namespace A64

def text : Chunk := ⟨AArch64.Image64.textOffset, AArch64.Image64.textSize, AArch64.Image64.text⟩
def rodata : Chunk :=
  ⟨AArch64.Image64.rodataOffset, AArch64.Image64.rodataSize, AArch64.Image64.rodata⟩

/-- `x19` to `x29`, and `d8` to `d15`. -/
def keep : List Nat :=
  [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 48, 50, 52, 54, 56, 58, 60, 62]

/-- The function at `entry`, which uses `frame` bytes of the stack. -/
def call (entry : Nat) (args : List (Nat × Tag)) (res : List (Nat × Tag × Nat)) (frame : Nat := 0) :
    Call := { id := entry, args, res, frame, keep }

@[inherit_doc X64.cfgOf]
def cfgOf (code rom : Chunk) (calls : Callees) (c : Call)
    (cut : Nat → Option (List Nat) := fun _ => none) : Cfg where
  dec := AArch64.Micro.decode
  code := code
  rom := rom
  entry := c.id
  sp := 31
  frame := c.frame
  mod := 0
  link := some 30
  mode := AArch64.Micro.mode
  page := 4096
  step := 4
  top := some (2^47)
  ret := 30
  calls := calls.find
  cut := cut
  obs := 31 :: (c.keep ++ c.res.map (·.1))
  whole := wholeOf c
  «lazy» := fun r => Nat.ble 96 r && Nat.ble r 99 || Nat.ble 112 r && Nat.ble r 119

/-- The function `c` of the binary64 library. -/
abbrev cfg (calls : Callees) (c : Call) (cut : Nat → Option (List Nat) := fun _ => none) : Cfg :=
  cfgOf text rodata calls c cut

end A64

end AsIf.Machine
