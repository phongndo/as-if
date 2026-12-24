import AsIf.GPU.PTX64.Machine
import AsIf.Machine.Lift
import AsIf.Machine.Math64.HeapCalls

/-!
A PTX function as a program of `AsIf.Machine`, for the symbolic executor.

The program counter is the number of the statement, counted from `Env.base`. Statements are not in
memory, so an instruction has the size 0, and every statement says where the function goes next. A
function that is called is an imported function at an offset after all statements. Register 65 holds
the address to go back to, and the first statement copies it, because a call overwrites it.

Nothing here is trusted. `Bridge.lean` proves that the thread of `Machine.lean` follows this
program.
-/

namespace AsIf.GPU.PTX64

open AsIf.Math64 AsIf.Machine Sym

/-- The register with the address to go back to, and its copy. -/
def back : Nat := 65
def goBack : Nat := 131 + 4*86

/-- Where the function number `k` of `calls` is, and where a function goes at `exit` and `trap`. -/
def outside (k : Nat) : Nat := 2^32 + k
def theEnd : Nat := 2^33

/-- The contract of a function without a heap, as one of a function with a heap. -/
def Spec.heap (c : Spec) : HSpec where
  args := c.args
  res := c.res
  pre := fun args _ => c.pre args
  post := fun args h vs h' => vs = (List.range c.res.length).map (c.f · args) ∧ h' = h
  quits := c.quits

/-- A function that is called: its name, the bytes of its parameters and of its result, and its
contract. -/
structure HCallee where
  name : Nat
  params : List Nat
  out : Nat
  spec : HSpec

/-- The same for a function without a heap. -/
structure Callee where
  name : Nat
  params : List Nat
  out : Nat
  spec : Spec

def Callee.heap (d : Callee) : HCallee := ⟨d.name, d.params, d.out, d.spec.heap⟩

/-- The position of a function in a list. -/
def position (n : Nat) : Nat → List HCallee → Option Nat
  | _, [] => none
  | k, c :: l => cond (Nat.beq n c.name) (some k) (position n (k+1) l)

/-- The instruction for statement `i`. -/
def Stmt.insn (calls : List HCallee) (i : Nat) : Stmt → Option Insn
  | .op ms => some ⟨0, cond (Nat.beq i 0) (.set goBack (.reg back) :: ms) ms, .jump (i+1)⟩
  | .label _ => some ⟨0, [], .jump (i+1)⟩
  | .jump l => some ⟨0, [], .jump l⟩
  | .branch neg p l => some ⟨0, [], .goto (.tr .sel (.reg p) (.image (cond neg (i+1) l))
      (.image (cond neg l (i+1))))⟩
  | .call g _ _ => (position g 0 calls).map fun k =>
      ⟨0, [.set back (.image (i+1))], .jump (outside k)⟩
  | .ret => some ⟨0, [], .goto (.reg goBack)⟩
  | .exit | .trap => some ⟨0, [.set back (.image (i+1))], .jump theEnd⟩
  | .bad _ => none

def Func.insn (f : Func) (calls : List HCallee) (i : Nat) : Option Insn :=
  match f.code[i]? with
  | some s => s.insn calls i
  | none => none

/-- The contract of a callee with the registers of its caller, which keeps the registers `keep`. -/
def Callee.call (c : Callee) (k : Nat) (keep : List Nat) : Call where
  id := outside k
  args := sent c.spec.args
  res := got c.spec.res
  frame := 0
  keep := keep

def HCallee.call (c : HCallee) (k : Nat) (keep : List Nat) : Call where
  id := outside k
  args := sent c.spec.args
  res := got c.spec.res
  frame := 0
  keep := keep
  heap := true

/-- `exit` and `trap`. -/
def endCall : Call := ⟨theEnd, [], [], 0, [], false, false⟩

/-- The functions that `f` calls, and the end. `k` is the number of the first. -/
def callees (keep : List Nat) : Nat → List Callee → Callees
  | _, [] => [⟨endCall, fun _ => True, fun _ _ => 0#64⟩]
  | k, d :: l => ⟨d.call k keep, d.spec.pre, d.spec.f⟩ :: callees keep (k+1) l

/-- The functions with a heap that `f` calls. `k` is the number of the first. -/
def hcallees (keep : List Nat) : Nat → List HCallee → HCallees
  | _, [] => []
  | k, d :: l => ⟨d.call k keep, d.spec.pre, d.spec.post⟩ :: hcallees keep (k+1) l

/-- For `Cfg.loose`: pairs of a statement and a register. -/
def looseAt : List (Nat × Nat) → Nat → List Nat
  | [], _ => []
  | p :: l, i => cond (Nat.beq p.1 i) (p.2 :: looseAt l i) (looseAt l i)

/-- The function `f` for the executor. It calls the functions `all`, and `calls` has their
contracts. `rom` has the bytes of its first table. -/
def Func.cfgOf (f : Func) (all : List HCallee) (calls : Nat → Option Call) (rom : Chunk)
    (cut : Nat → Option (List Nat)) (depth : Nat) (loose : List (Nat × Nat)) (heap : Bool)
    (c : Call) : Cfg where
  dec := fun _ i => f.insn all i
  code := ⟨f.code.length, 0, 0⟩
  rom := rom
  entry := 0
  sp := localEnd
  frame := c.frame
  mod := f.size % f.align
  link := some back
  mode := fun _ => true -- an instruction names its rounding
  ret := back
  calls := calls
  cut := cut
  obs := localEnd :: c.res.map (·.1)
  whole := wholeOf c
  depth := depth
  text := some ⟨f.insn all, fun _ _ => rfl⟩
  unit := f.align
  heap := heap
  loose := looseAt loose

/-- The function `f`, which has no heap. `keep` are the registers that it uses after a call. -/
def Func.cfg (f : Func) (calls : List Callee) (keep : List Nat) (rom : Chunk)
    (cut : Nat → Option (List Nat) := fun _ => none) (depth : Nat := 10) (c : Call)
    (loose : List (Nat × Nat) := []) : Cfg :=
  f.cfgOf (calls.map Callee.heap) (callees keep 0 calls).find rom cut depth loose false c

/-- The function `f` with a heap. The functions `hs` that it calls have a heap, and the functions
`calls` have none. -/
def Func.hcfg (f : Func) (calls : List Callee) (hs : List HCallee) (keep : List Nat) (rom : Chunk)
    (cut : Nat → Option (List Nat) := fun _ => none) (depth : Nat := 10) (c : Call)
    (loose : List (Nat × Nat) := []) : Cfg :=
  f.cfgOf (calls.map Callee.heap ++ hs)
    (HeapCalls.calls (callees keep 0 calls) (hcallees keep calls.length hs)) rom cut depth loose
    true c

/-- The contract of `f` for the executor. -/
def Func.call (f : Func) (c : Spec) : Call := ⟨0, c.args, c.res, f.size, [], true, false⟩
def Func.hcall (f : Func) (c : HSpec) : Call := ⟨0, c.args, c.res, f.size, [], true, false⟩

/-! What the kernel checks for a function -/

/-- The registers that belong to this file. -/
def free (r : Nat) : Bool := !Nat.beq r back && !Nat.beq r goBack

def _root_.AsIf.Machine.Exp.clean : Exp → Bool
  | .reg r => free r
  | .const _ | .image _ => true
  | .un _ a => a.clean
  | .bi _ a b => a.clean && b.clean
  | .tr _ a b c => a.clean && b.clean && c.clean

def _root_.AsIf.Machine.Micro.clean : Micro → Bool
  | .set d e | .low d e | .load d _ e => free d && e.clean
  | .store _ a v => a.clean && v.clean
  | .junk d | .blur _ d => free d
  | .guard e => e.clean

/-- A branch may go to any statement but the first. -/
def target (l : Nat) : Bool := Nat.blt 0 l && Nat.blt l (2^32)

def Stmt.fits (calls : List HCallee) (quits : Bool) : Stmt → Bool
  | .op ms => ms.all Micro.clean
  | .label _ | .ret => true
  | .jump l => target l
  | .branch _ p l => free p && target l
  | .call g sizes res => match (position g 0 calls).bind (calls[·]?) with
    | some d => decide (d.params = sizes) && Nat.beq d.out res
    | none => false
  | .exit | .trap => quits
  | .bad _ => false

/-- The number of a slot of the result, seen by the function. -/
def isRet (r : Nat) : Bool :=
  Nat.ble (retSlot 0) r && Nat.blt r (gotSlot 0) && Nat.beq ((r - retSlot 0) % 4) 0

def HCallee.fits (quits : Bool) (d : HCallee) : Bool :=
  (d.spec.args.all fun p => Nat.blt p.1 64) && (d.spec.res.all fun p => isRet p.1) &&
    (!d.spec.quits || quits)

/-- A register that a call keeps. The slots of a result are every fourth number from `gotSlot 0` on,
and `%rd73` and others are between them. -/
def kept (r : Nat) : Bool :=
  !Nat.beq r back && !Nat.beq r carryFlag &&
    (Nat.blt r (gotSlot 0) || Nat.ble (gotSlot 32) r || !Nat.beq (r % 4) 3)

def Func.hfits (f : Func) (c : HSpec) (calls : List HCallee) (keep : List Nat) (rom : Nat) : Bool :=
  Nat.blt f.code.length (2^32) && Nat.ble rom (2^32) && Nat.blt calls.length (2^32) &&
  (match f.code with
    | .op _ :: _ => true
    | _ => false) &&
  f.code.all (Stmt.fits calls c.quits) && calls.all (HCallee.fits c.quits) && keep.all kept &&
  (c.args.all fun p => Nat.blt p.1 64) && c.res.all fun p => isRet p.1

def Func.fits (f : Func) (c : Spec) (calls : List Callee) (keep : List Nat) (rom : Nat) : Bool :=
  f.hfits c.heap (calls.map Callee.heap) keep rom

end AsIf.GPU.PTX64
