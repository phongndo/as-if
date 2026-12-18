import AsIf.X86.DotTile
import AsIf.X86.Store

/-!
Projection for the compiled ggml row routine. The caller uses default
MXCSR controls and masked exceptions. Only MXCSR bits 31:6 are observed
here; the low six sticky bits are removed by `project` at the boundary.
There is no subsequent instruction reading those bits. Compare-and-jump
is decoded as a single terminator. The condition is signed, independent
of incoming flags. Other instructions can still set CF and ZF.
-/

namespace AsIf.X86.Library

abbrev State := Dot.State
abbrev Arithmetic := Dot.Arithmetic
abbrev Vec := Dot.Vec

def project (s : Core) : Core := { s with mxcsr := s.mxcsr &&& 0xffffffc0 }

def keep (n : Nat) (x : Vec) : Vec := fun i => if i < n then x i else 0

def scalar (x : DWord) (hi : Vec) : Vec := keep 4 (fun i => if i = 0 then x else hi i)

def scalarD (x : QWord) (hi : Vec) : Vec :=
  keep 4 (fun i => if i < 2 then Dot.ofDouble (fun _ => x) i else hi i)

theorem laneD (x : QWord) (hi : Vec) : Dot.toDouble (scalarD x hi) 0 = x :=
  Dot.double_lane (fun _ => x) 0

def address (s : State) (base : Reg) (disp : Nat) :=
  (s.reg base).toNat + 2*(s.reg rdx).toNat + disp

def vector (s : State) (base : Reg) (disp : Nat) : Vec :=
  keep 16 (Dot.source s.mem (address s base disp))

inductive Op where
  | pushBP
  | popBP
  | copy (d src : Reg)
  | signed (d src : Reg)           -- MOVSXD r64,r32
  | clear (d : Reg)
  | lea (d base : Reg) (off : QWord)
  | sub (d : Reg) (x : DWord)
  | nop
  | zero (d : Nat)
  | load (d : Nat) (base : Reg) (disp : Nat)
  | pair (d a : Nat) (base : Reg) (disp : Nat)
  | extract (d a width imm : Nat) -- width in dwords
  | plus (d a b width : Nat)
  | shufD (d a b imm : Nat)       -- VSHUFPD xmm,xmm,xmm,imm8
  | odds (d a : Nat)              -- VMOVSHDUP xmm,xmm
  | addS (d a b : Nat)
  | widenS (d hi a : Nat)
  | addD (d a b : Nat)
  | narrowS (d hi a : Nat)
  | store (base : Reg) (a : Nat)
  | upper
  deriving DecidableEq, Repr

def step (f : Arithmetic) (s : State) : Op → State
  | .pushBP =>
    let sp := s.reg rsp - 8
    { s with toCore := { s.write rsp sp with mem := storeLE s.mem sp.toNat (s.reg rbp).toNat 8 } }
  | .popBP =>
    let bp := BitVec.ofNat 64 (readLE s.mem (s.reg rsp).toNat 8)
    { s with toCore := (s.write rbp bp).write rsp (s.reg rsp + 8) }
  | .copy d src => { s with toCore := s.write d (s.reg src) }
  | .signed d src => { s with toCore := s.write d ((s.low src).signExtend 64) }
  | .clear d => { s with toCore := {s.write d 0 with cf := false, zf := true} }
  | .lea d base off => { s with toCore := s.write32 d ((s.reg base + off).setWidth 32) }
  | .sub d x =>
    let y := s.low d
    { s with toCore := { s.write32 d (y-x) with cf := decide (y < x), zf := y == x } }
  | .nop => s
  | .zero d => s.put d (fun _ => 0)
  | .load d base off => s.put d (vector s base off)
  | .pair d a base off =>
    s.put d fun i => f.dp (s.z d i) (s.z a i) (vector s base off i)
  | .extract d a n imm => s.put d (keep n fun i => s.z a (n*(imm%2)+i))
  | .plus d a b n => s.put d (keep n fun i => f.add (s.z a i) (s.z b i))
  | .shufD d a b imm =>
    s.put d (keep 4 fun i =>
      (if i < 2 then s.z a else s.z b) (2*(imm / 2^(i/2) % 2) + i%2))
  | .odds d a => s.put d (keep 4 fun i => s.z a (2*(i/2) + 1))
  | .addS d a b => s.put d (scalar (f.add (s.z a 0) (s.z b 0)) (s.z a))
  | .widenS d hi a => s.put d (scalarD (f.ext (s.z a 0)) (s.z hi))
  | .addD d a b =>
    s.put d (scalarD (f.addD (Dot.toDouble (s.z a) 0) (Dot.toDouble (s.z b) 0)) (s.z a))
  | .narrowS d hi a => s.put d (scalar (f.trunc (Dot.toDouble (s.z a) 0)) (s.z hi))
  | .store base a =>
    { s with toCore := { s.toCore with mem := storeLE s.mem (s.reg base).toNat (s.z a 0).toNat 4 } }
  | .upper => { s with z := fun i => if i < 16 then keep 4 (s.z i) else s.z i }

def eval (f : Arithmetic) (s : State) (ops : List Op) := ops.foldl (step f) s

theorem eval_append (f : Arithmetic) (s : State) (xs ys : List Op) :
    eval f s (xs ++ ys) = eval f (eval f s xs) ys := List.foldl_append

inductive Operand where
  | reg (r : Reg)
  | imm (x : DWord)
  deriving DecidableEq, Repr

inductive CC where
  | ge
  | le
  deriving DecidableEq, Repr

structure Test where
  src : Reg
  rhs : Operand
  cc : CC
  deriving DecidableEq, Repr

def Test.arg (t : Test) (s : State) : DWord :=
  match t.rhs with
  | .reg r => s.low r
  | .imm x => x

def taken (s : State) (t : Test) : Bool :=
  let a := (s.low t.src).toInt
  let b := (t.arg s).toInt
  match t.cc with
  | .ge => decide (b ≤ a)
  | .le => decide (a ≤ b)

def compare32 (s : State) (t : Test) : State :=
  let a := s.low t.src
  let b := t.arg s
  { s with cf := decide (a < b), zf := a == b }

inductive Exit where
  | branch (test : Test) (yes no : Nat)
  | ret
  deriving DecidableEq, Repr

abbrev Block := List Op × Exit

structure Permissions where
  read : Nat → Nat → Prop
  write : Nat → Nat → Prop
  stack : Nat → Prop

def Allowed (p : Permissions) (s : State) : Op → Prop
  | .pushBP => p.write (s.reg rsp - 8).toNat 8
  | .popBP => p.read (s.reg rsp).toNat 8
  | .load _ base off | .pair _ _ base off => p.read (address s base off) 64
  | .store base _ => p.write (s.reg base).toNat 4
  | _ => True

def Safe (f : Arithmetic) (p : Permissions) (s : State) : List Op → Prop
  | [] => True
  | op :: ops => Allowed p s op ∧ Safe f p (step f s op) ops

theorem safe_append (f : Arithmetic) (p : Permissions) (s : State) (xs ys : List Op) :
    Safe f p s (xs ++ ys) ↔ Safe f p s xs ∧ Safe f p (eval f s xs) ys := by
  induction xs generalizing s with
  | nil => simp [Safe, eval]
  | cons x xs ih => simp only [List.cons_append, Safe, ih, and_assoc, eval, List.foldl_cons]

end AsIf.X86.Library
