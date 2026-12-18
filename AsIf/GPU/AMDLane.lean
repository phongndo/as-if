import AsIf.GPU.AMDScalar

namespace AsIf.GPU.AMD

/-!
After the single branch, vector operations are independent of every
other lane. Scalar work is common to the wave, including the second
descriptor load even if this lane is masked. Each projection sees the
same stable table. A vector load emits a global memory action and a
continuation. Its result is unavailable until the VM wait.
-/

structure Thread where
  s : Scalar
  v : Regs
  vcc : Option Bool := none
  vmem : Option (Nat × Word) := none

def Thread.write (r : Thread) (dst : Nat) (x : Word) : Thread :=
  { r with v := put r.v dst x }

def Thread.issue (r : Thread) (dst : Nat) (x : Word) : Thread :=
  { r with v := fun j => if j = dst then none else r.v j, vmem := some (dst, x) }

def waitV (r : Thread) : Thread :=
  match r.vmem with
  | some (i, v) => { r.write i v with vmem := none }
  | none => r

def regAddr (r : Thread) (addr resource : Nat) : Option Nat := do
  let desc ← get4 r.s.reg resource
  let offset ← r.v addr
  address desc offset

def vector (r : Thread) : Op → Option Thread
  | .vshl d a s => do
    let x ← r.v s
    return r.write d (x <<< a)
  | .highAnd d imm s => do
    let x ← r.v s
    return r.write d (BitVec.ofNat 32 imm &&& (x >>> 16))
  | .highOr d imm s => do
    let x ← r.v s
    return r.write d (BitVec.ofNat 32 imm ||| (x >>> 16))
  | .add3 d a imm b => do
    let x ← r.v a
    let y ← r.v b
    return r.write d (x + BitVec.ofNat 32 imm + y)
  | .mask d imm s => do
    let x ← r.v s
    return r.write d (BitVec.ofNat 32 imm &&& x)
  | .cmp imm s => do
    let x ← r.v s
    return { r with vcc := some (decide (imm < x.toNat)) }
  | .choose d high whole => do
    let cond ← r.vcc
    let x ← r.v high
    let y ← r.v whole
    return r.write d (if cond then y else x >>> 16)
  | _ => none

def finish (r : Thread) : Task :=
  if r.vmem.isNone && r.s.smem.isNone then .done else .fault

def loadAt (addr : Option Nat) (f : Word → Task) : Task :=
  match addr with
  | some a => .load a f
  | none => .fault

def storeAt (addr : Option Nat) (value : Option Word) (rest : Task) : Task :=
  match addr, value with
  | some a, some v => .store a v rest
  | _, _ => .fault

def body (t : Table) (enabled : Bool) : List Op → Thread → Task
  | [], r => finish r
  | .sload d b off :: rest, r =>
    match issue t r.s d b off with
    | none => .fault
    | some s => body t enabled rest { r with s }
  | .swait :: rest, r => body t enabled rest { r with s := waitS r.s }
  | .vwait :: rest, r => body t enabled rest (waitV r)
  | .load data addr res :: rest, r =>
    if enabled then
      if r.vmem.isNone then
        loadAt (regAddr r addr res) fun x => body t enabled rest (r.issue data x)
      else .fault
    else body t enabled rest r
  | .store data addr res :: rest, r =>
    if enabled then
      storeAt (regAddr r addr res) (r.v data) (body t enabled rest r)
    else body t enabled rest r
  | op :: rest, r =>
    if enabled then
      match vector r op with
      | none => .fault
      | some r' => body t enabled rest r'
    else body t enabled rest r

def project (w : Wave) (l : Lane) : Thread :=
  ⟨w.s, put (fun _ => none) 0 (w.v0 l), none, none⟩

/-- S_CBRANCH_EXECZ may skip the body only when the *whole* wave is
inactive. Otherwise all lanes follow the fallthrough with EXEC masking. -/
def execute (p : Program) (t : Table) (group : Nat) (l : Lane) : Task :=
  match enter t p.entry (initial t group) with
  | none => .fault
  | some w =>
    let r := project w l
    if anyActive w then body t (w.exec l) p.body r else finish r

def lane (i : Nat) : Lane := ⟨i%64, Nat.mod_lt _ (by decide)⟩

def invoke (words : List Nat) (t : Table) (i : Nat) : Task :=
  match decode words with
  | some p => execute p t (i / 64) (lane i)
  | none => .fault

def binary (bytes : List X86.Byte) (t : Table) : Nat → Task :=
  match wordsLE bytes with
  | some words => invoke words t
  | none => fun _ => .fault

/-- The vector program computes these bits for each enabled lane. -/
def result (x : Word) : Word :=
  if decide (0x7f800000 < ((0x7fffffff : Word) &&& x).toNat)
  then (64 : Word) ||| (x >>> 16)
  else (((1 : Word) &&& (x >>> 16)) + 0x7fff + x) >>> 16

theorem result_eq (x : Word) : result x = encode x := by
  rw [← convert_eq]
  simp only [result, convert, decide_eq_true_eq, gt_iff_lt]
  rw [BitVec.and_comm 0x7fffffff x, BitVec.or_comm (64 : Word), BitVec.and_comm (1 : Word)]
  split
  · rfl
  · rw [BitVec.add_comm (_ + _) x, BitVec.add_comm (_ &&& _) 0x7fff, ← BitVec.add_assoc]

end AsIf.GPU.AMD
