import AsIf.X86.QuantColumns.Run8

/-!
Tests of the theorems about the Q4 tiles in `AsIf/X86/QuantColumns`.

The first part gives a machine for each theorem that has all its hypotheses, with one block of
zeros. So the hypotheses can be met.

The program then plants wrong instructions. The theorems compare the bytes of a tile with a list of
instructions, and `found` compares what such a list does with an expression for each lane, the
integer registers, the flag of the branch, the loads and the stores. For each instruction of the
eight lists one change leaves it out, and others change an operand, an address or the operation.
Each change has to be refused. The lists without a change have to pass.

`found` can refuse a list for two reasons. The list gives another expression, address or access, or
the evaluator has no rule for one of its instructions with these operands. The second one says
nothing about what the list does. So the program then runs both lists in the model of the CPU, with
one set of numbers, and compares the registers and the memory that the theorem speaks about. If they
are equal, nothing is known about the change. The program counts the three outcomes apart.

For an empty row the eight accumulators are zero, so a store of another one of them does the same.
These seven changes are no wrong instructions. They have to pass, and they are counted apart.
-/

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.QuantColumns AsIf.QuantScale AsIf.QuantDot

/-! ## The hypotheses can be met -/

/-- Zeros, and the constant of the image at 0x2000. -/
def m0 : Memory := fun a => if 0x2000 ≤ a ∧ a < 0x2010 then 0x0f#8 else 0#8

/-- One block, with the panel, the vectors, the output and the stack far from each other. -/
def o (rip : QWord) : Machine where
  reg := fun r => match r.val with
    | 7 => 0x10000#64 | 6 => 0x20000#64 | 2 => 0x30000#64 | 1 => 1#64 | 4 => 0x40000#64
    | 8 => 16#64 | _ => 0#64
  rip := rip
  mem := m0
  mxcsr := 0x1f80#32
  cf := false
  zf := false
  sf := false
  of := false
  pf := false
  nearest := by decide
  zmm := fun _ _ => 0
  k := fun _ => 0

def all : Permissions := ⟨fun _ _ => True, fun _ _ => True, fun _ => True⟩

theorem constant (a k : Nat) (h : a = 0x2000) (hk : k < 16) : m0 (a + k) = 0x0f#8 := by
  subst h; unfold m0; rw [ite_eq_left (by omega)]

theorem entry (rip : QWord) (c : Int) (h : (rip + BitVec.ofInt 64 c).toNat = 0x2000) :
    Entry all (o rip) c 1 := by
  refine ⟨rfl, show 0x10000 + 320*1 < 2^64 by decide, show 0x20000 + 40*1 < 2^64 by decide,
    show 0x10000 % 64 = 0 by decide, ?_, ?_, fun _ => trivial, trivial,
    .inl (show 0x30000 + 64 ≤ 0x40000 by decide), trivial, fun k hk => constant _ k h hk,
    fun b hb => ?_⟩
  · intros; trivial
  · intros; trivial
  · have : b = 0 := by omega
    subst this
    show SumStored m0 (0x20000 + 40*0)
    unfold SumStored
    decide +kernel

theorem entry8 (rip : QWord) (c : Int) (h : (rip + BitVec.ofInt 64 c).toNat = 0x2000) :
    Entry8 all (o rip) c 1 := by
  refine ⟨rfl, show 16 ≤ 16 by decide, show 0x10000 + 320*1 < 2^64 by decide,
    show 0x20000 + 320*1 < 2^64 by decide, show 0x30000 + 28*16 + 64 < 2^64 by decide,
    show 0x10000 % 64 = 0 by decide, ?_, ?_, ?_, trivial, show 8 ≤ 0x40000 by decide,
    ⟨trivial, trivial⟩, ?_, .inl (show 0x10000 + 320*1 ≤ 0x40000 - 8 by decide),
    .inl (show 0x20000 + 320*1 ≤ 0x40000 - 8 by decide), ?_, trivial,
    fun k hk => constant _ k h hk, ?_⟩
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro t ht
    refine .inl ?_
    show 0x30000 + 4*16*t + 64 ≤ 0x40000
    omega
  · refine .inl ?_
    show (rip + BitVec.ofInt 64 c).toNat + 16 ≤ 0x40000 - 8
    omega
  · intro t ht b hb
    have : b = 0 := by omega
    subst this
    show SumStored m0 (0x20000 + 40*1*t + 40*0)
    unfold SumStored
    revert t
    decide +kernel

/-- The scale is +0 in each block, and both checks accept it. -/
theorem zero_weight : Weight 0 := by unfold Weight; decide
theorem zero_activation : Activation 0 := by unfold Activation; decide

theorem checked (rip : QWord) : Checked (o rip) 1 := by
  refine ⟨fun b hb r hr => ?_, fun b hb => ?_⟩
  · have : b = 0 := by omega
    subst this
    show Weight (readD m0 (0x10000 + 320*0 + 256 + 4*r)).toNat
    have e : ∀ r < 16, readD m0 (0x10000 + 320*0 + 256 + 4*r) = 0#32 := by decide +kernel
    rw [e r hr]; exact zero_weight
  · have : b = 0 := by omega
    subst this
    show Activation (readD m0 (0x20000 + 40*0)).toNat
    have e : readD m0 (0x20000 + 40*0) = 0#32 := by decide +kernel
    rw [e]; exact zero_activation

theorem checked8 (rip : QWord) : Checked8 (o rip) 1 := by
  refine ⟨(checked rip).weights, fun t ht b hb => ?_⟩
  have : b = 0 := by omega
  subst this
  show Activation (readD m0 (0x20000 + 40*1*t + 40*0)).toNat
  have e : ∀ t < 8, readD m0 (0x20000 + 40*1*t + 40*0) = 0#32 := by decide +kernel
  rw [e t ht]; exact zero_activation

/-- The four theorems for these machines. -/
example := tile1_fused (nan := 0x7fc00000) (by unfold IsNaN; decide)
  (entry 0x1000#64 0x1000 (by decide)) (checked _)
example := tile1_separate (nan := 0x7fc00000) (by unfold IsNaN; decide)
  (entry 0x1130#64 0xed0 (by decide))
example := tile8_fused (nan := 0x7fc00000) (by unfold IsNaN; decide)
  (entry8 0x1270#64 0xd90 (by decide)) (checked8 _)
example := tile8_separate (nan := 0x7fc00000) (by unfold IsNaN; decide)
  (entry8 0x1760#64 0x8a0 (by decide))

/-! ## Wrong instructions -/

def moved (a : Addr) (n : Int) : Addr := { a with disp := a.disp + n }

/-- A source with the next word, or the next register. -/
def other : VecSrc → VecSrc
  | .reg z => .reg (z + 1)
  | .bcst32 a => .bcst32 (moved a 4)
  | x => x

/-- Wrong instructions in place of one. -/
def wrong : Instr → List Instr
  | .vmovaLoad d a => [.vmovaLoad d (moved a 64)]
  | .load32 d a => [.load32 d (moved a 4)]
  | .shlImm32 d n => [.shlImm32 d (n + 1)]
  | .neg32 d => [.neg32 (d + 1)]
  | .vpbcast32GPR d k z r => [.vpbcast32GPR (d + 1) k z r]
  | .vpsrl32 d a n => [.vpsrl32 d a (n + 1)]
  | .vxor128 d a b => [.vxor128 (d + 1) a b]
  | .vint64 .band d k z a b => [.vint64 .bxor d k z a b]
  | .vint32 .add d k z a b => [.vint32 .sub d k z a b]
  | .vpdpbusd d k z a b => [.vpdpbusd d k z a (other b)]
  | .vfp32 op d k z a b => [.vfp32 op d k z a (other b)]
  | .vfma32 .fmadd231 d k z a b => [.vfma32 .fmadd213 d k z a b]
  | .vcvtdq2ps _ d k z b => [.vcvtdq2ps .rz d k z b]
  | .addImm64 d c => [.addImm64 d (c + 1)]
  | .dec64 d => [.dec64 (d + 1)]
  | .lea d a => [.lea d (moved a 1)]
  | .vbcst128Rip d c => [.vbcst128Rip d (c + 16)]
  | .xor32 d a => [.xor32 (d + 1) (a + 1)]
  | .mov64 d a => [.mov64 d (a + 1)]
  | .shlImm64 d n => [.shlImm64 d (n + 1)]
  | .add64 d a => [.add64 d (a + 1)]
  | .vmovStore32 a k z =>
    [.vmovStore32 a k (z + 1), .vmovStore32 a k (z + 8), .vmovStore32 (moved a 4) k z]
  | _ => []

/-- The change stores another one of the eight accumulators. -/
def another : Instr → Instr → Bool
  | .vmovStore32 a _ z, .vmovStore32 b _ y => a.disp == b.disp && z.val < 8 && y.val < 8
  | _, _ => false

def says (P : Sym × List Acc → Prop) [DecidablePred P] (ops : List Instr) : Bool :=
  (symRun .init ops).any fun y => decide (P y)

/-! ## The lists on numbers -/

def noise (a : Nat) : Nat := (a * 2654435761 + 40503) % 2^32 / 2^9 ^^^ a * 97

/-- A float with 23 fraction bits and one of 16 exponents around that of 1. -/
def float (a : Nat) : Nat := (120 + noise a % 16) * 2^23 + noise (a + 7) % 2^23

/-- For the loops the panel begins at 0x10040, and the vectors are at 0x20008 + 40t. The scales are
floats, and the second word of a vector is the sum of its 32 numbers. -/
def bytesAt (a : Nat) : Byte :=
  let t := a - a % 40
  let sum := ((List.range 32).map fun k => (BitVec.ofNat 8 (noise (t + 8 + k))).toInt).sum
  let byte (w : Nat) : Byte := .ofNat 8 (w / 2^(8 * (a % 4)))
  if 0x10140 ≤ a && a < 0x10180 then byte (float (a / 4))
  else if 0x20008 ≤ a && a < 0x20008 + 320 then
    if a - t < 4 then byte (float (a / 4))
    else if a - t < 8 then byte (BitVec.ofInt 32 sum).toNat
    else .ofNat 8 (noise a)
  else .ofNat 8 (noise a)

/-- A machine before a loop: `mask` is the register with the bytes 0x0f. -/
def before (mask : Nat) : Machine where
  reg := fun r => match r.val with
    | 0 => 40#64 | 1 => 3#64 | 2 => 0x30000#64 | 4 => 0x40000#64 | 8 => 16#64 | 9 => 0#64
    | 6 => if mask = 1 then 0x20000#64 else 0x2000c#64
    | 7 => if mask = 1 then 0x10000#64 else 0x10040#64
    | n => .ofNat 64 (noise (1000 + n))
  rip := 0x1000#64
  mem := bytesAt
  mxcsr := 0x1f80#32
  cf := false
  zf := false
  sf := false
  of := false
  pf := false
  nearest := by decide
  zmm := fun z i => if z.val = mask then 0x0f0f0f0f#32 else .ofNat 32 (float (16 * z.val + i.val))
  k := fun _ => 0

/-- The same machine with its registers in tables, so that each value is computed once. -/
def tab (s : Machine) : Machine :=
  let a := Array.ofFn fun r : Fin 16 => s.reg r
  let b := Array.ofFn fun n : Fin 512 => s.zmm ⟨n.val / 16, by omega⟩ ⟨n.val % 16, by omega⟩
  { s with reg := fun r => a[r.val]!, zmm := fun z i => b[16 * z.val + i.val]! }

/-- What a theorem speaks about: the first vector registers, all integer registers but some, the
flag of the branch after a loop, and the outputs. -/
structure View where
  vectors : Nat
  scratch : List Nat
  flag : Bool := false
  outputs : Bool := false

def View.see (v : View) (s : Machine) : List Nat :=
  ((List.finRange 32).filter (·.val < v.vectors)).flatMap
      (fun z => (List.finRange 16).map fun i => (s.zmm z i).toNat)
    ++ ((List.finRange 16).filter (!v.scratch.contains ·.val)).map (fun r => (s.reg r).toNat)
    ++ (if v.flag then [s.zf.toNat] else [])
    ++ (if v.outputs then (List.range 160).map fun n => readLE s.mem (0x2ffc0 + 4 * n) 4 else [])

structure Case where
  name : String
  ops : List Instr
  right : List Instr → Bool
  mask : Nat
  view : View
  /-- The accumulators are zero. -/
  zero : Bool := false

def Case.run (c : Case) (ops : List Instr) : List Nat :=
  c.view.see (ops.foldl (fun s op => tab (step s op)) (before c.mask))

def one : View := ⟨2, [8], true, false⟩
def eight : View := ⟨9, [3, 10, 11], true, false⟩
def out : View := ⟨0, [0, 1], false, true⟩

def cases : List Case :=
  [⟨"the loop for one token, fused", loop1Fused,
      says (After1 (fusedLane 1 panel1 token1 dot1 0)), 1, one, false⟩,
    ⟨"the loop for one token, separate", loop1Separate,
      says (After1 (separateLane 1 panel1 token1 dot1 0)), 1, one, false⟩,
    ⟨"the loop for eight tokens, fused", loop8Fused,
      says (After8 fun t => fusedLane 8 panel8 (token8 t) dot8 (acc8 t)), 8, eight, false⟩,
    ⟨"the loop for eight tokens, separate", loop8Separate,
      says (After8 fun t => separateLane 8 panel8 (token8 t) dot8 (acc8 t)), 8, eight, false⟩,
    ⟨"the start for eight tokens, fused", .vbcst128Rip 8 0xd90 :: set8, says (Set8 0xd90), 8,
      ⟨9, [], false, false⟩, false⟩,
    ⟨"the start for eight tokens, separate", .vbcst128Rip 8 0x8a0 :: set8, says (Set8 0x8a0), 8,
      ⟨9, [], false, false⟩, false⟩,
    ⟨"the stores", stores8, says (Stored8 fun t => .lane (acc8 t)), 8, out, false⟩,
    ⟨"the stores of an empty row", zeros8 ++ stores8, says (Stored8 fun _ => .zero), 8, out, true⟩]

def main : IO Unit := do
  let mut all := (0, 0, 0)
  for c in cases do
    unless c.right c.ops do throw <| .userError s!"refused without a change: {c.name}"
    let good := c.run c.ops
    let mut (found, ran, unknown, same) := (0, 0, 0, 0)
    for h : i in [0:c.ops.length] do
      let op := c.ops[i]'h.2.1
      if op = .nop then continue
      if (wrong op).isEmpty then throw <| .userError s!"no change for {repr op}"
      for x in .nop :: wrong op do
        let ops := c.ops.set i x
        let equal := c.zero && another op x
        unless c.right ops = equal do
          let word := if equal then "refused" else "not found"
          throw <| .userError s!"{word} in {c.name}: {repr x} for {repr op}"
        if equal then
          unless c.run ops = good do throw <| .userError s!"not equal in {c.name}: {repr x}"
          same := same + 1
        else if (symRun .init ops).isSome then found := found + 1
        else if c.run ops != good then ran := ran + 1
        else
          unknown := unknown + 1
          IO.println s!"unknown in {c.name}: {repr x} for {repr op}"
    IO.println <| s!"{c.name}: {found} found by the expressions, {ran} by numbers, "
      ++ s!"{unknown} unknown, {same} equal"
    all := (all.1 + found, all.2.1 + ran, all.2.2 + unknown)
  IO.println <| s!"quant-tile: {all.1} changes found by the expressions, {all.2.1} by numbers, "
    ++ s!"{all.2.2} unknown"
