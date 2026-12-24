import AsIf.X86.Micro
import Std.Data.HashMap

/-!
Uses of the decoder `AsIf.X86.Micro` for `x86_micro.py`.

`decode` reads lines `offset bytes` and prints the instruction. `replay` reads the records that
`x86_micro.c` wrote on a CPU, runs the decoded instruction with `fetch` and `Insn.exec`, and
compares everything: 16 general registers, all 64 lanes of 16 ymm registers, five flags, 8 KiB of
memory, the next address, and whether there was a fault. `tails` changes the bytes behind an
instruction, which must not change the answer.

What `Env` leaves open is fixed as follows. An undefined flag has the value that the CPU gave, and
the number of such values is printed. The bits of a NaN come from `nan1`, `nan2` and `nan3` below,
which are a prediction for the CPU and get nothing from the record.
-/

open AsIf.Machine AsIf.X86.Micro
open AsIf.Math64 (W64)

/-! The state for a seed, the same function as in x86_micro.c -/

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def doubles : Array UInt64 := #[0, 1, 0xfffffffffffff, 0x10000000000000, 0x3ff0000000000000,
  0x3ff0000000000001, 0x3fe0000000000000, 0x4008000000000000, 0x7fefffffffffffff,
  0x7ff0000000000000, 0x7ff8000000000005, 0x7ff0000000000007, 0x3ca0000000000000,
  0x41dfffffffc00000, 0x43e0000000000000, 0x3fefffffffffffff]

def floats : Array UInt64 := #[0, 1, 0x7fffff, 0x800000, 0x3f800000, 0x3f800001, 0x3f000000,
  0x40400000, 0x7f7fffff, 0x7f800000, 0x7fc00005, 0x7f800007, 0x33800000, 0x4effffff, 0x4f000000,
  0x3f7fffff]

def floatExp (r : UInt64) : UInt64 :=
  if (r &&& 15) < 8 then (124 : UInt64) + (r &&& 7) else (127 : UInt64) + (r >>> 4) % 40

def base (seed k : UInt64) : UInt64 :=
  let h := mix (seed + (k+1) * 0x9e3779b97f4a7c15)
  let g := mix h
  let r := h >>> 3
  let sign := g &&& 0x8000000000000000
  let man := g &&& 0xfffffffffffff
  match (h % 8).toNat with
  | 0 => g
  | 1 => sign ||| (((1020 : UInt64) + r % 8) <<< 52) ||| man
  | 2 => sign ^^^ doubles[(r % 16).toNat]!
  | 3 => (g &&& (0x807fffff807fffff : UInt64)) ||| (floatExp r <<< 23) ||| (floatExp (r >>> 12) <<< 55)
  | 4 => (g &&& (0x8000000080000000 : UInt64)) ^^^ floats[(r % 16).toNat]! ^^^
      (floats[((r >>> 4) % 16).toNat]! <<< 32)
  | 5 =>
    let p := (1 : UInt64) <<< (g % 64)
    match (r % 4).toNat with
    | 0 => g % 17 - 8
    | 1 => p
    | 2 => p - 1
    | _ => ~~~p
  | 6 => sign ||| (((993 : UInt64) + r % 61) <<< 52) ||| (g &&& (0xfffffe0000000 : UInt64)) |||
      (((h >>> 9) &&& (1 : UInt64)) <<< 28)
  | _ => sign ||| (((1023 : UInt64) + r % 70) <<< 52) ||| man

/-- One word in eight is a copy of another one, give or take 1. -/
def word (seed k : UInt64) : UInt64 :=
  let h := mix (seed + (k+1) * 0x9e3779b97f4a7c15)
  if h >>> 61 == 0 then base seed ((h >>> 40) % 80) + (h >>> 58) % 3 - 1 else base seed k

def codeBase : Nat := 0x10000000
def codeSize : Nat := 0x200000
def slot : Nat := codeBase + 0x100000
def dataBase : Nat := 0x20000000

/-! The NaN of the CPU -/

def quiet64 (a : W64) : W64 := a ||| 0x8000000000000#64
def quiet32 (a : W64) : W64 := (a &&& 0xffffffff#64) ||| 0x400000#64
def indefinite (k : Kind) : W64 := if k = .d then 0xfff8000000000000#64 else 0xffc00000#64

/-- The first operand that is a NaN, made quiet, or the default NaN. -/
def first (k : Kind) : List W64 → W64
  | [] => indefinite k
  | a :: l =>
    if k = .d then (if isNaN64 a then quiet64 a else first k l)
    else if isNaN32 (lo a) then quiet32 a else first k l

/-- A conversion keeps the sign and the upper bits of the payload. -/
def nan1 (o : Un) (a : W64) : W64 :=
  match o with
  | .s2d => ((a &&& 0x80000000#64) <<< 32) ||| 0x7ff8000000000000#64 ||| ((a &&& 0x3fffff#64) <<< 29)
  | .d2s => ((a >>> 32) &&& 0x80000000#64) ||| 0x7fc00000#64 ||| ((a >>> 29) &&& 0x3fffff#64)
  | _ => first o.res [a]

def nan2 (o : Bi) (a b : W64) : W64 := first o.res [a, b]

/-- Which operands of the fused operation in an instruction are negated. The CPU returns a NaN
operand with the sign it had before, so the prediction needs this, and it is the reason why
`Env.nan3` depends on the step. -/
def negated : List Micro → Bool × Bool
  | [] => (false, false)
  | .set _ (.tr o a _ c) :: l =>
    let neg : Exp → Bool | .un .dneg _ | .un .sneg _ => true | _ => false
    if o = .dfma || o = .sfma then (neg a, neg c) else negated l
  | _ :: l => negated l

def nan3 (n : Bool × Bool) (o : Tr) (a b c : W64) : W64 :=
  let s : W64 := if o = .dfma then 0x8000000000000000#64 else 0x80000000#64
  first o.res [if n.1 then a ^^^ s else a, b, if n.2 then c ^^^ s else c]

/-! Text -/

def nib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def hexNat (s : String) : Nat := s.foldl (fun n c => 16 * n + nib c) 0
def hexBytes (s : String) : Array Nat := Id.run do
  let cs := s.toList.toArray
  let mut a := #[]
  for i in [0:cs.size/2] do a := a.push (16 * nib cs[2*i]! + nib cs[2*i+1]!)
  return a

def name {α} [Repr α] (a : α) : String :=
  let s := (reprStr a).splitOn "." |>.getLast!
  s.map fun c => if c = ' ' then ':' else c

partial def showExp : Exp → String
  | .reg r => s!"r{r}"
  | .const n => s!"{n}"
  | .image n => s!"@{n}"
  | .un o a => s!"({name o} {showExp a})"
  | .bi o a b => s!"({name o} {showExp a} {showExp b})"
  | .tr o a b c => s!"({name o} {showExp a} {showExp b} {showExp c})"

def showMicro : Micro → String
  | .set d e => s!"set {d} {showExp e}"
  | .low d e => s!"low {d} {showExp e}"
  | .load d n a => s!"load {d} {n} {showExp a}"
  | .store n a v => s!"store {n} {showExp a} {showExp v}"
  | .junk d => s!"junk {d}"
  | .guard e => s!"guard {showExp e}"
  | .blur _ d => s!"blur {d}"

def showFlow : Flow → String
  | .next => "next"
  | .jump t => s!"jump {t}"
  | .branch c t => s!"branch {t} {showExp c}"
  | .goto e => s!"goto {showExp e}"

def window (b : Array Nat) (i : Nat) : Nat := b.getD i 0

def runDecode : IO Unit := do
  let i ← IO.getStdin
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    let [off, code] := l.trimAscii.toString.splitOn " " | throw <| IO.userError s!"bad line {l}"
    match decode (window (hexBytes code)) (hexNat off) with
    | none => IO.println "none"
    | some n => IO.println s!"{n.size};{showFlow n.flow};{";".intercalate (n.body.map showMicro)}"

/-! Records: `code seed mxcsr input sum rip mxcsr output`. Input and output are lists `n=word` for a
register and `@a=word` for 8 bytes of memory, or `-`. `rip` is `fault` after a signal. -/

structure Record where
  code : Array Nat
  regs : Array UInt64
  mem : Array UInt8
  ctl : Nat
  fault : Bool
  rip : Nat
  outRegs : Array UInt64
  outMem : Array UInt8

def changes (s : String) (regs : Array UInt64) (mem : Array UInt8) :
    Array UInt64 × Array UInt8 := Id.run do
  let mut out := (regs, mem)
  if s ≠ "-" then
    for x in s.splitOn "," do
      let p := x.splitOn "="
      let v := hexNat p[1]!
      if p[0]!.startsWith "@" then
        let a := hexNat (p[0]!.drop 1).toString - dataBase
        for i in [0:8] do out := (out.1, out.2.set! (a+i) (UInt8.ofNat (v / 256^i % 256)))
      else out := (out.1.set! p[0]!.toNat! (UInt64.ofNat v), out.2)
  return out

def parse (l : String) : Except String Record := do
  let p := l.splitOn " "
  if p.length ≠ 8 then throw "wrong number of fields"
  let seed := UInt64.ofNat (hexNat p[1]!)
  let mut regs : Array UInt64 := (Array.range 80).map fun k => word seed (UInt64.ofNat k)
  let f := word seed 80
  for i in [0:5] do regs := regs.push ((f >>> UInt64.ofNat i) &&& 1)
  let mut mem : Array UInt8 := Array.replicate 8192 0
  for k in [0:64] do
    let v := word seed (UInt64.ofNat (128+k))
    for i in [0:8] do mem := mem.set! (8*k+i) (v >>> UInt64.ofNat (8*i)).toUInt8
  (regs, mem) := changes p[3]! regs mem
  let mut sum : UInt64 := 0
  for r in regs do sum := mix (sum ^^^ r)
  for k in [0:64] do
    let mut v : UInt64 := 0
    for i in [0:8] do v := v ||| ((mem[8*k+i]!).toUInt64 <<< UInt64.ofNat (8*i))
    sum := mix (sum ^^^ v)
  if sum.toNat ≠ hexNat p[4]! then throw "the input state differs from the one on the CPU"
  let (outRegs, outMem) := changes p[7]! regs mem
  -- The sticky bits are not modeled. No other bit of MXCSR may change.
  if hexNat p[2]! / 64 ≠ hexNat p[6]! / 64 then throw "MXCSR changed"
  return { code := hexBytes p[0]!, regs, mem, ctl := hexNat p[2]!, fault := p[5]! = "fault",
           rip := if p[5]! = "fault" then 0 else hexNat p[5]!, outRegs, outMem }

def Record.start (r : Record) : State where
  reg n := if h : n < r.regs.size then r.regs[n].toBitVec else 0
  mem a :=
    if dataBase ≤ a && a < dataBase + 8192 then (r.mem[a - dataBase]!).toBitVec
    else if slot ≤ a && a < slot + r.code.size then BitVec.ofNat 8 r.code[a - slot]!
    else 0xcc
  -- One page to read and write, then one to read.
  rd a := (dataBase ≤ a && a < dataBase + 8192) || (codeBase ≤ a && a < codeBase + codeSize)
  wr a := dataBase ≤ a && a < dataBase + 4096
  pc := BitVec.ofNat 64 slot
  ctl := BitVec.ofNat 64 r.ctl
  tick := 0

/-- Whether the instruction is SHLD or SHRD (0F A4, A5, AC, AD) and its masked count is 0 or 1.
Then the CPU defines OF. -/
def Record.ofDefined (r : Record) : Bool :=
  let c := window r.code
  let i := if c 0 / 16 = 4 then 1 else 0
  let op := c (i+1)
  let count := if op % 2 = 0 then c (r.code.size-1) else (r.regs[1]!).toNat
  c i = 0x0f && [0xa4, 0xa5, 0xac, 0xad].contains op &&
    count % (if i = 1 && c 0 / 8 % 2 = 1 then 64 else 32) ≤ 1

def Record.env (r : Record) (n : Bool × Bool) : Env where
  base := BitVec.ofNat 64 codeBase
  size := codeSize
  mode := mode
  nan1 _ := nan1
  nan2 _ := nan2
  nan3 _ := nan3 n
  -- The value of the CPU. `t4` stands for OF in SHLD and SHRD. Where OF is defined, `t4` is the
  -- other value, so that a rule that takes it from there is wrong.
  junk _ d :=
    if d = t4 then (r.outRegs[of]! ^^^ if r.ofDefined then 1 else 0).toBitVec
    else (r.outRegs[d]!).toBitVec
  ext _ _ _ := False

/-- How the model can differ from the CPU: the decoder refuses the instruction, the model stops
where the CPU went on or goes on where the CPU had a fault, or both go on with another result. -/
inductive Outcome where
  | refused | stop | result
  deriving DecidableEq

/-- What differs, or nothing. `f` changes the decoded instruction, for the planted defects. -/
def Record.check (r : Record) (f : Insn → Insn) (plainNaN : Bool := false)
    (dec : Decoder := decode) : Option (Outcome × String) :=
  let s := r.start
  match fetch dec (r.env (false, false)) s with
  | none => some (.refused, "not decoded")
  | some i =>
    let i := f i
    let n := if plainNaN then (false, false) else negated i.body
    match i.exec (r.env n) s, r.fault with
    | none, true => none
    | none, false => some (.stop, "fault only in the model")
    | some _, true => some (.stop, "fault only on the CPU")
    | some t, false => Id.run do
      for k in [0:85] do
        let v := (r.outRegs[k]!).toBitVec
        unless t.reg k == v do
          return some (.result, s!"register {k}: model {(t.reg k).toHex}, CPU {v.toHex}")
      for a in [0:8192] do
        -- Only the changed bytes and the ones that the model may have changed.
        unless t.mem (dataBase + a) == (r.outMem[a]!).toBitVec do
          return some (.result, s!"memory {a}")
      unless t.pc.toNat = r.rip do
        return some (.result, s!"next address {t.pc.toHex}")
      return none

/-- Whether `check` tells the three ways apart on a record without a fault: the wrong next address,
an instruction that stops, and a decoder that refuses. -/
def Record.controls (r : Record) : Bool :=
  let kind (f : Insn → Insn) (dec : Decoder := decode) := (r.check f false dec).map (·.1)
  kind id == none && kind (fun i => { i with flow := .jump 0 }) == some .result &&
    kind (fun i => { i with body := .guard (.const 0) :: i.body }) == some .stop &&
    kind id (fun _ _ => none) == some .refused

/-! Planted defects: each replaces one operation in every instruction. -/

partial def mapExp (u : Un → Un) (b : Bi → Bi) (t : Tr → Tr) : Exp → Exp
  | .un o a => .un (u o) (mapExp u b t a)
  | .bi o x y => .bi (b o) (mapExp u b t x) (mapExp u b t y)
  | .tr o x y z => .tr (t o) (mapExp u b t x) (mapExp u b t y) (mapExp u b t z)
  | e => e

def mapInsn (f : Exp → Exp) (i : Insn) : Insn :=
  { i with
    body := i.body.map fun
      | .set d e => .set d (f e)
      | .low d e => .low d (f e)
      | .load d n a => .load d n (f a)
      | .store n a v => .store n (f a) (f v)
      | .guard e => .guard (f e)
      | .junk d => .junk d
      | .blur k d => .blur k d
    flow := match i.flow with
      | .branch c t => .branch (f c) t
      | .goto e => .goto (f e)
      | w => w }

def opDefect (u : Un → Un := id) (b : Bi → Bi := id) (t : Tr → Tr := id) : Insn → Insn :=
  mapInsn (mapExp u b t)

def biSwap (x y : Bi) : Insn → Insn := opDefect (b := fun o => if o = x then y else o)
def unSwap (x y : Un) : Insn → Insn := opDefect (u := fun o => if o = x then y else o)
def trSwap (x y : Tr) : Insn → Insn := opDefect (t := fun o => if o = x then y else o)
def dropSet (p : Nat → Bool) (i : Insn) : Insn :=
  { i with body := i.body.filter fun | .set d _ => !p d | _ => true }

/-- Replace each expression for which `f` gives another one. -/
partial def subst (f : Exp → Option Exp) (e : Exp) : Exp :=
  match f e, e with
  | some x, _ => x
  | none, .un o a => .un o (subst f a)
  | none, .bi o x y => .bi o (subst f x) (subst f y)
  | none, .tr o x y z => .tr o (subst f x) (subst f y) (subst f z)
  | none, e => e

/-- A carry out that does not count the carry in. -/
def noCarryIn (o : Tr) : Insn → Insn :=
  mapInsn (subst fun | .tr p a b (.reg 80) => if p = o then some (.tr o a b (.const 0)) else none
                     | _ => none)

/-- INC or DEC with OF = 0. They write OF and not CF, and only DEC subtracts. The one of 64 bits has
no extension. -/
def noOF (dec wide : Bool) (i : Insn) : Insn :=
  let flag := i.body.any (fun | .set d _ => d = of | _ => false) &&
    !i.body.any (fun | .set d _ | .junk d => d = cf | _ => false)
  let is := i.body.any fun
    | .set 112 (.un _ (.bi .sub _ _)) => dec && !wide
    | .set 112 (.un _ (.bi .add _ _)) => !dec && !wide
    | .set 112 (.bi .sub _ _) => dec && wide
    | .set 112 (.bi .add _ _) => !dec && wide
    | _ => false
  if flag && is then { i with body := i.body.map fun
    | .set d x => .set d (if d = of then .const 0 else x)
    | m => m }
  else i

/-- A jump of two bytes that never happens if its condition is the flag `d`. -/
def neverJumps (d : Nat) (i : Insn) : Insn :=
  match i.flow with
  | .branch (.reg k) _ => if k = d && i.size = 2 then { i with flow := .next } else i
  | _ => i

/-- A displacement of 4 bytes, below those of one byte, that has lost its sign. -/
def unsignedDisplacement (i : Insn) : Insn :=
  let wrong := subst fun
    | .const k => if 2^63 ≤ k && k < 2^64 - 128 then some (.const (k % 2^32)) else none
    | _ => none
  { i with body := i.body.map fun
    | .load d n a => .load d n (wrong a)
    | .store n a v => .store n (wrong a) v
    | m => m }

/-- Another expression for a number, where the first one is not a NaN. -/
def unlessNaN (uno : Bi) (x y : Exp) : Exp := .tr .sel (.bi uno x x) x y

/-- An integer that is halfway between two numbers goes up, not to the even one. `big` is a bound
above which the lowest bit counts in no other case. -/
def tieUp (o : Un) (big : Nat) : Insn → Insn :=
  mapInsn (subst fun
    | .un p x => if p = o then some (.tr .sel (.bi .ult (.bi .add x (.const big)) (.const (2*big)))
        (.un o x) (.un o (.bi .or x (.const 1)))) else none
    | _ => none)

/-! Planted defects for the instructions without VEX and for POPCNT. The bodies of the first are the
only ones that write lane 0 or 1 of a register and not lane 2. -/

def withoutVEX (i : Insn) : Option Nat :=
  let d := i.body.filterMap fun | .set r _ => some r | _ => none
  match d.find? fun r => 16 ≤ r && r < 80 && r % 4 < 2 with
  | some r => if d.contains (r / 4 * 4 + 2) then none else some (r / 4 * 4)
  | none => none

/-- `f` gets the number of lane 0 of the target and the body. -/
def legacy (f : Nat → List Micro → List Micro) (i : Insn) : Insn :=
  match withoutVEX i with
  | some d => { i with body := f d i.body }
  | none => i

/-- Another value for both lanes of a packed operation `x op y`, from the lane `j`, `x` and `y`. -/
def packed (p : Bi → Bool) (f : Nat → Bi → Exp → Exp → Exp) : Insn → Insn :=
  legacy fun _ l => match l with
    | [.set a (.bi o x y), .set b (.bi _ x' y')] =>
      if p o then [.set a (f 0 o x y), .set b (f 1 o x' y')] else l
    | l => l

/-- The next lane after or before a register. -/
def otherLane : Exp → Exp
  | .reg r => .reg (if r % 2 = 0 then r+1 else r-1)
  | e => e

/-- Another body for a load of one number, from the number of lane 0 and the address. -/
def movsd (f : Nat → Exp → List Micro) (i : Insn) : Insn :=
  match i.body with
  | [.load d 8 a, .set b (.const 0)] =>
    if 16 ≤ d && d < 80 && b = d+1 then { i with body := f d a } else i
  | _ => i

def isPopcount (i : Insn) : Bool :=
  i.body.any fun | .set _ (.bi .shr (.bi .mul _ _) (.const 56)) => true | _ => false

/-- `f` changes the expression for the register `d` in POPCNT. -/
def inPopcount (d : Nat) (f : Exp → Exp) (i : Insn) : Insn :=
  if isPopcount i then
    { i with body := i.body.map fun | .set r e => .set r (if r = d then f e else e) | m => m }
  else i

def withoutFlag (d : Nat) (i : Insn) : Insn := if isPopcount i then dropSet (· = d) i else i

def newDefects : List (String × (Insn → Insn)) :=
  [("no VEX: the lanes 2 and 3 become 0", legacy fun d l =>
      l ++ [.set (d+2) (.const 0), .set (d+3) (.const 0)]),
   ("ADDPD: the operands swapped", packed (· = .dadd) fun _ o x y => .bi o y x),
   ("SUBPD: the operands swapped", packed (· = .dsub) fun _ o x y => .bi o y x),
   ("DIVPD: the operands swapped", packed (· = .ddiv) fun _ o x y => .bi o y x),
   ("ADDPD is SUBPD", packed (· = .dadd) fun _ _ x y => .bi .dsub x y),
   ("SUBPD is ADDPD", packed (· = .dsub) fun _ _ x y => .bi .dadd x y),
   ("DIVPD is MULPD", packed (· = .ddiv) fun _ _ x y => .bi .dmul x y),
   ("XORPD is ORPD", packed (· = .xor) fun _ _ x y => .bi .or x y),
   ("ADDPD, lane 1: the source from lane 0", packed (· = .dadd) fun j o x y =>
      .bi o x (if j = 0 then y else otherLane y)),
   ("SUBPD, lane 1: the source from lane 0", packed (· = .dsub) fun j o x y =>
      .bi o x (if j = 0 then y else otherLane y)),
   ("DIVPD, lane 1: the source from lane 0", packed (· = .ddiv) fun j o x y =>
      .bi o x (if j = 0 then y else otherLane y)),
   ("XORPD, lane 1: the source from lane 0", packed (· = .xor) fun j o x y =>
      .bi o x (if j = 0 then y else otherLane y)),
   ("ADDPD is ADDSD", packed (· = .dadd) fun j o x y => if j = 0 then .bi o x y else x),
   ("SUBPD is SUBSD", packed (· = .dsub) fun j o x y => if j = 0 then .bi o x y else x),
   ("DIVPD is DIVSD", packed (· = .ddiv) fun j o x y => if j = 0 then .bi o x y else x),
   ("MOVAPD: the lanes swapped", legacy fun _ l => match l with
      | [.set a (.reg x), .set b (.reg y)] => [.set a (.reg y), .set b (.reg x)]
      | l => l),
   ("MOVAPD is MOVSD", legacy fun _ l => match l with
      | [.set a (.reg x), .set _ (.reg _)] => [.set a (.reg x)]
      | l => l),
   ("UNPCKLPD: the operands swapped", legacy fun d l => match l with
      | [.set b (.reg r)] => [.set 112 (.reg d), .set d (.reg r), .set b (.reg 112)]
      | l => l),
   ("UNPCKLPD: the source from lane 1", legacy fun _ l => match l with
      | [.set b (.reg r)] => [.set b (.reg (r+1))]
      | l => l),
   ("UNPCKLPD is UNPCKHPD", legacy fun d l => match l with
      | [.set b (.reg r)] => [.set 112 (.reg (d+1)), .set b (.reg (r+1)), .set d (.reg 112)]
      | l => l),
   ("MOVUPD: a load faults if the address is not aligned", legacy fun _ l => match l with
      | .load r n a :: l => .guard (.bi .eq (.bi .and a (.const 15)) (.const 0)) :: .load r n a :: l
      | l => l),
   ("MOVUPD: a load has the lanes swapped", legacy fun _ l => match l with
      | [x, y, .set a e, .set b f] => [x, y, .set a f, .set b e]
      | l => l),
   ("a store of 16 bytes faults if the address is not aligned", fun i => match i.body with
      | [.store 8 a v, .store 8 b w] => { i with body :=
          [.guard (.bi .eq (.bi .and a (.const 15)) (.const 0)), .store 8 a v, .store 8 b w] }
      | _ => i),
   ("a store of 16 bytes has the lanes swapped", fun i => match i.body with
      | [.store 8 a v, .store 8 b w] => { i with body := [.store 8 a w, .store 8 b v] }
      | _ => i),
   ("CVTSI2SD clears lane 1", legacy fun d l => match l with
      | [.set a (.un o e)] => [.set a (.un o e), .set (d+1) (.const 0)]
      | l => l),
   ("CVTSI2SD reads 32 bits", legacy fun _ l => match l with
      | [.set a (.un _ e)] => [.set a (.un (.i2d 32) e)]
      | l => l),
   ("CVTSI2SD is unsigned", legacy fun _ l => match l with
      | [.set a (.un _ e)] => [.set a (.un (.u2d 64) e)]
      | l => l),
   ("MULPD: the operands swapped", packed (· = .dmul) fun _ o x y => .bi o y x),
   ("MULPD is ADDPD", packed (· = .dmul) fun _ _ x y => .bi .dadd x y),
   ("MULPD is DIVPD", packed (· = .dmul) fun _ _ x y => .bi .ddiv x y),
   ("MULPD: a product in binary32", packed (· = .dmul) fun _ _ x y => .bi .smul x y),
   ("MULPD, lane 1: the source from lane 0", packed (· = .dmul) fun j o x y =>
      .bi o x (if j = 0 then y else otherLane y)),
   ("MULPD is MULSD", packed (· = .dmul) fun j o x y => if j = 0 then .bi o x y else x),
   ("MULPD: lane 1 is 0", packed (· = .dmul) fun j o x y => if j = 0 then .bi o x y else .const 0),
   ("MOVSD: a load keeps lane 1", movsd fun d a => [.load d 8 a]),
   ("MOVSD: a load clears the lanes 2 and 3", movsd fun d a =>
      [.load d 8 a, .set (d+1) (.const 0), .set (d+2) (.const 0), .set (d+3) (.const 0)]),
   ("MOVSD loads 4 bytes", movsd fun d a => [.load d 4 a, .set (d+1) (.const 0)]),
   ("MOVSD loads 16 bytes", movsd fun d a => [.load d 8 a, .load (d+1) 8 (.bi .add a (.const 8))]),
   ("MOVSD is MOVDDUP", movsd fun d a => [.load d 8 a, .set (d+1) (.reg d)]),
   ("MOVSD loads into lane 1", movsd fun d a => [.load (d+1) 8 a, .set d (.const 0)]),
   ("MOVSD: a load faults if the address is not aligned", movsd fun d a =>
      [.guard (.bi .eq (.bi .and a (.const 7)) (.const 0)), .load d 8 a, .set (d+1) (.const 0)]),
   ("POPCNT keeps CF", withoutFlag cf), ("POPCNT keeps ZF", withoutFlag zf),
   ("POPCNT keeps SF", withoutFlag sf), ("POPCNT keeps OF", withoutFlag of),
   ("POPCNT keeps PF", withoutFlag pf),
   ("POPCNT: ZF is 1 if the source is not 0", inPopcount zf fun e => .bi .xor e (.const 1)),
   ("POPCNT: ZF of 32 bits from the whole register", inPopcount zf fun
      | .bi .eq (.un (.zext 32) e) c => .bi .eq e c
      | e => e),
   ("POPCNT of 32 bits counts 64", inPopcount 112 fun | .un (.zext 32) e => e | e => e),
   ("POPCNT of 64 bits counts 32", inPopcount 112 fun
      | .reg r => if r < 16 then .un (.zext 32) (.reg r) else .reg r
      | e => e)]

def defects : List (String × (Insn → Insn)) :=
  [("add sub", biSwap .add .sub), ("sub add", biSwap .sub .add), ("mul add", biSwap .mul .add),
   ("mulhu mulhs", biSwap .mulhu .mulhs), ("mulhs mulhu", biSwap .mulhs .mulhu),
   ("and or", biSwap .and .or), ("or xor", biSwap .or .xor), ("xor or", biSwap .xor .or),
   ("shl shr", biSwap .shl .shr), ("shr sar", biSwap .shr .sar), ("sar shr", biSwap .sar .shr),
   ("ult slt", biSwap .ult .slt), ("eq ult", biSwap .eq .ult),
   ("dadd dsub", biSwap .dadd .dsub), ("dsub dadd", biSwap .dsub .dadd),
   ("dmul ddiv", biSwap .dmul .ddiv), ("ddiv dmul", biSwap .ddiv .dmul),
   ("dlt dle", biSwap .dlt .dle), ("dle dlt", biSwap .dle .dlt), ("deq dle", biSwap .deq .dle),
   ("duno deq", biSwap .duno .deq),
   ("sadd ssub", biSwap .sadd .ssub), ("ssub sadd", biSwap .ssub .sadd),
   ("smul sdiv", biSwap .smul .sdiv), ("sdiv smul", biSwap .sdiv .smul),
   ("slts sles", biSwap .slts .sles), ("sles slts", biSwap .sles .slts),
   ("seqs sles", biSwap .seqs .sles), ("suno seqs", biSwap .suno .seqs),
   ("zext sext 32", unSwap (.zext 32) (.sext 32)), ("sext zext 32", unSwap (.sext 32) (.zext 32)),
   ("zext sext 8", unSwap (.zext 8) (.sext 8)), ("sext zext 8", unSwap (.sext 8) (.zext 8)),
   ("zext sext 16", unSwap (.zext 16) (.sext 16)), ("sext zext 16", unSwap (.sext 16) (.zext 16)),
   ("clz ctz 64", unSwap (.clz 64) (.ctz 64)), ("ctz clz 32", unSwap (.ctz 32) (.clz 32)),
   ("dneg dabs", unSwap .dneg .dabs), ("sneg sabs", unSwap .sneg .sabs),
   ("dsqrt drint", unSwap .dsqrt .drint), ("ssqrt srint", unSwap .ssqrt .srint),
   ("drint dfloor", unSwap .drint .dfloor), ("dfloor dtrunc", unSwap .dfloor .dtrunc),
   ("dceil drint", unSwap .dceil .drint), ("dtrunc dfloor", unSwap .dtrunc .dfloor),
   ("srint sfloor", unSwap .srint .sfloor), ("sfloor strunc", unSwap .sfloor .strunc),
   ("sceil srint", unSwap .sceil .srint), ("strunc sfloor", unSwap .strunc .sfloor),
   ("i2d u2d 32", unSwap (.i2d 32) (.u2d 32)), ("i2d u2d 64", unSwap (.i2d 64) (.u2d 64)),
   ("i2s u2s 32", unSwap (.i2s 32) (.u2s 32)), ("i2s u2s 64", unSwap (.i2s 64) (.u2s 64)),
   ("d2iX d2iA 32", unSwap (.d2iX 32) (.d2iA 32)), ("d2iX d2iA 64", unSwap (.d2iX 64) (.d2iA 64)),
   ("s2iX s2iA 32", unSwap (.s2iX 32) (.s2iA 32)), ("s2iX s2iA 64", unSwap (.s2iX 64) (.s2iA 64)),
   ("quot rem", trSwap .quot .rem), ("rem quot", trSwap .rem .quot),
   ("carry borrow", trSwap .carry .borrow), ("borrow carry", trSwap .borrow .carry),
   ("keep the upper lanes", dropSet fun d => 16 ≤ d && d < 80 && 2 ≤ d % 4),
   ("keep CF", dropSet (· = cf)), ("keep ZF", dropSet (· = zf)), ("keep SF", dropSet (· = sf)),
   ("keep OF", dropSet (· = of)), ("keep PF", dropSet (· = pf)),
   ("low writes all", fun i => { i with body := i.body.map fun | .low d e => .set d e | m => m }),
   ("no guard", fun i => { i with body := i.body.filter fun | .guard _ => false | _ => true }),
   ("size + 1", fun i => { i with size := i.size + 1 }),
   ("jp rel8 never jumps", neverJumps pf),
   ("a displacement of 4 bytes has no sign", unsignedDisplacement),
   ("the carry out of ADC ignores CF", noCarryIn .carry),
   ("the borrow of SBB ignores CF", noCarryIn .borrow),
   ("OF of INC is 0", noOF false false), ("OF of INC is 0, 64 bits", noOF false true),
   ("OF of DEC is 0", noOF true false), ("OF of DEC is 0, 64 bits", noOF true true),
   ("OF of SHLD and SHRD is undefined for a count of 1",
     mapInsn (subst fun | .tr .sel _ _ (.reg d) => if d = t4 then some (.reg d) else none
                        | _ => none)),
   ("dadd: x + -x is -0", mapInsn (subst fun
     | .bi .dadd x y => some (unlessNaN .duno (.bi .dadd x y)
         (.un .dneg (.bi .dadd (.un .dneg x) (.un .dneg y))))
     | _ => none)),
   ("sadd: x + -x is -0", mapInsn (subst fun
     | .bi .sadd x y => some (unlessNaN .suno (.bi .sadd x y)
         (.un .sneg (.bi .sadd (.un .sneg x) (.un .sneg y))))
     | _ => none)),
   ("dsub: x - x is -0", mapInsn (subst fun
     | .bi .dsub x y => some (unlessNaN .duno (.bi .dsub x y) (.un .dneg (.bi .dsub y x)))
     | _ => none)),
   ("ssub: x - x is -0", mapInsn (subst fun
     | .bi .ssub x y => some (unlessNaN .suno (.bi .ssub x y) (.un .sneg (.bi .ssub y x)))
     | _ => none)),
   ("dfma: an exact zero is -0", mapInsn (subst fun
     | .tr .dfma x y z => some (unlessNaN .duno (.tr .dfma x y z)
         (.un .dneg (.tr .dfma (.un .dneg x) y (.un .dneg z))))
     | _ => none)),
   ("sfma: an exact zero is -0", mapInsn (subst fun
     | .tr .sfma x y z => some (unlessNaN .suno (.tr .sfma x y z)
         (.un .sneg (.tr .sfma (.un .sneg x) y (.un .sneg z))))
     | _ => none)),
   ("i2d 64: a tie goes up", tieUp (.i2d 64) (2^54)),
   ("i2s 64: a tie goes up", tieUp (.i2s 64) (2^25))] ++ newDefects

/-- Whether the records notice when a micro-operation is left out: for each form, given by a line
that starts with `#`, and each position in the list. Prints the positions that no record needs. -/
def runDrops : IO Unit := do
  let i ← IO.getStdin
  let mut form := ""
  let mut seen : Std.HashMap (String × Nat × Nat) (String × Nat) := {}
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    let l := l.trimAscii.toString
    if l.startsWith "#" then form := l; continue
    if form.startsWith "# mode" then continue
    match parse l, decode (window (hexBytes (l.splitOn " ")[0]!)) (slot - codeBase) with
    | .ok r, some k =>
      let n := k.body.length
      for j in [0:n] do
        let hit := (r.check fun i => { i with body := i.body.eraseIdx j }).isSome
        let (m, c) := seen.getD (form, n, j) ("", 0)
        seen := seen.insert (form, n, j)
          (if m.isEmpty then showMicro (k.body.getD j (.junk 0)) else m, if hit then c+1 else c)
    | _, _ => throw <| IO.userError s!"bad record {l}"
  let kept := seen.toList.filter (·.2.2 = 0)
  for ((f, n, j), (m, _)) in kept do IO.println s!"{f} | {j+1} of {n} | {m}"
  IO.println s!"{seen.size} micro-operations of forms, {kept.length} that no record needs"

def runReplay (args : List String) : IO Unit := do
  let i ← IO.getStdin
  let mut rs : Array (Insn × Record) := #[]
  let mut n := 0
  let mut bad := 0
  let mut faults := 0
  let mut junk := 0
  let mut plain := 0
  let mut told := 0
  let mut other : List (String × Nat × Nat) := []
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    let l := l.trimAscii.toString
    if l.startsWith "#" || l.isEmpty then continue
    match parse l with
    | .error e => throw <| IO.userError s!"record {n}: {e}: {l}"
    | .ok r =>
      if mode (BitVec.ofNat 64 r.ctl) then
        n := n+1
        match r.check id with
        | some (_, e) =>
          bad := bad+1
          if bad ≤ 40 then IO.println s!"MISMATCH in record {n}: {e}: {l}"
        | none => pure ()
        if r.fault then faults := faults+1
        else if r.controls then told := told+1
        else if (r.check id).isNone then
          throw <| IO.userError s!"record {n}: the three ways to differ are not told apart: {l}"
        if (r.check id true).isSome then plain := plain+1
        if let some k := decode (window r.code) (slot - codeBase) then
          junk := junk + (k.body.filter fun | .junk d => d < t0 | _ => false).length
          if args.contains "defects" then rs := rs.push (k, r)
      else
        -- Another rounding mode, or flushing: outside of the hypothesis. Count the differences.
        let key := (l.splitOn " ")[2]!
        -- The decoder does not read MXCSR. So a refusal is an error here too, and not a difference.
        let e := r.check id
        if let some (.refused, e) := e then
          bad := bad+1
          IO.println s!"MISMATCH in another mode: {e}: {l}"
        let d := if e.isSome then 1 else 0
        let (a, b) := ((other.find? (·.1 = key)).map (·.2)).getD (0, 0)
        other := (key, a+1, b+d) :: other.filter (·.1 ≠ key)
  IO.println s!"{n} records, {bad} mismatches, {faults} faults, {junk} undefined flags"
  let others := other.foldl (fun n (_, a, _) => n + a) 0
  IO.println s!"{others} more records in other modes, which the theorems exclude"
  IO.println s!"{plain} mismatches if the NaN of a fused operation ignores the negation"
  IO.println s!"{told} records without a fault tell a wrong result, a stop and a refusal apart"
  for (k, a, b) in other.mergeSort (·.1 ≤ ·.1) do
    IO.println s!"MXCSR {k}: {b} of {a} records differ from the model"
  if args.contains "defects" then
    let mut missed := 0
    let mut result := 0
    let mut stop := 0
    let mut goes := 0
    for (name, f) in defects do
      let use := rs.filter fun (k, _) => f k ≠ k
      let find (k : Outcome) := use.findIdx? fun (_, r) => (r.check f).any (·.1 == k)
      let say (k : Nat) (how : String) :=
        IO.println s!"defect {name}: {use.size} records have it, number {k+1} {how}"
      match find .result, find .stop with
      | some k, _ =>
        say k "has another result"
        result := result+1
      | none, some k =>
        let on := (use.filter fun (_, r) => r.fault && (r.check f).isSome).size
        let off := (use.filter fun (_, r) => !r.fault && (r.check f).isSome).size
        say k <| "is the first. No result differs: " ++
          s!"{off} where only the model stops, {on} where only the CPU does"
        if off > 0 then stop := stop+1 else goes := goes+1
      | none, none =>
        IO.println s!"defect {name}: MISSED by {use.size} records"
        missed := missed+1
    IO.println s!"{defects.length} planted defects, {missed} missed"
    IO.println <| s!"found by another result: {result}, only by a stop of the model: {stop}, " ++
      s!"only because it goes on where the CPU had a fault: {goes}"
    if missed ≠ 0 then throw <| IO.userError "a planted defect was not found"
  if bad ≠ 0 then throw <| IO.userError s!"{bad} mismatches"

/-! Bytes behind an instruction. A record always has 0xcc there. -/

/-- A wrong decoder: it refuses an instruction before a byte 0x48, a REX prefix. -/
def decodeBehind : Decoder := fun c off =>
  match decode c off with
  | some i => if c i.size = 0x48 then none else some i
  | none => none

/-- Byte `j` behind an instruction, for 256 endings `k`. The first one takes every value. -/
def ending (k j : Nat) : Nat :=
  if j = 0 then k else (mix (UInt64.ofNat (256*j + k))).toNat % 256

/-- Reads lines `offset size bytes`, where the bytes go on behind the instruction. The decoder must
give the size, and the same instruction for every ending. -/
def runTails : IO Unit := do
  let i ← IO.getStdin
  let mut n := 0
  let mut bad := 0
  let mut found := 0
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    let [off, size, bytes] := l.trimAscii.toString.splitOn " "
      | throw <| IO.userError s!"bad line {l}"
    let off := hexNat off
    let some size := size.toNat? | throw <| IO.userError s!"bad line {l}"
    let b := hexBytes bytes
    let depends (D : Decoder) : Bool :=
      let here := D (window b) off
      (List.range 256).any fun k =>
        D (fun j => if j < size then b[j]! else ending k (j-size)) off ≠ here
    n := n+1
    if (decode (window b) off).map (·.size) ≠ some size || depends decode then
      bad := bad+1
      if bad ≤ 20 then IO.println s!"BAD {l.trimAscii}"
    if depends decodeBehind then found := found+1
  IO.println s!"{n} instructions, {256*n} endings, {bad} with another size or another instruction"
  IO.println s!"a decoder that reads the byte behind an instruction is found at {found} of them"
  if n = 0 || bad ≠ 0 || found ≠ n then throw <| IO.userError "the bytes behind an instruction"

/-! ## Encodings that the kernel checks -/

/-- The bytes of a list, and zero after them. -/
def code (l : List Nat) (i : Nat) : Nat := l.getD i 0

/-- vaddsd xmm1, xmm0, xmm2: the sum, lane 1 of the first operand, and zeros. -/
example : decode (code [0xc5, 0xfb, 0x58, 0xca]) 0 = some ⟨4,
    [.set 20 (.bi .dadd (.reg 16) (.reg 24)), .set 21 (.reg 17), .set 22 (.const 0),
      .set 23 (.const 0)], .next⟩ := by decide +kernel

/-- vfnmadd231sd xmm0, xmm1, [rip + 8]: -(xmm1 * m64) + xmm0. The address counts from the end. -/
example : decode (code [0xc4, 0xe2, 0xf1, 0xbd, 0x05, 8, 0, 0, 0]) 0x100 = some ⟨9,
    [.load 113 8 (.image 0x111), .set 16 (.tr .dfma (.un .dneg (.reg 20)) (.reg 113) (.reg 16)),
      .set 17 (.reg 17), .set 18 (.const 0), .set 19 (.const 0)], .next⟩ := by decide +kernel

/-- movaps [rsp], xmm3 faults if rsp is not a multiple of 16. -/
example : decode (code [0xc5, 0xf8, 0x29, 0x1c, 0x24]) 0 = some ⟨5,
    [.guard (.bi .eq (.bi .and (.reg 4) (.const 15)) (.const 0)), .store 8 (.reg 4) (.reg 28),
      .store 8 (.bi .add (.reg 4) (.const 8)) (.reg 29)], .next⟩ := by decide +kernel

/-- jb -4, ret, and call [rip + 0x10]. -/
example : decode (code [0x72, 0xfc]) 0x40 = some ⟨2, [], .branch (.reg 80) 0x3e⟩ := by
  decide +kernel
example : decode (code [0xc3]) 0 = some ⟨1,
    [.load 112 8 (.reg 4), .set 4 (.bi .add (.reg 4) (.const 8))], .goto (.reg 112)⟩ := by
  decide +kernel
example : decode (code [0xff, 0x15, 0x10, 0, 0, 0]) 0x20 = some ⟨6,
    [.load 113 8 (.image 0x36), .set 112 (.reg 113),
      .store 8 (.bi .sub (.reg 4) (.const 8)) (.image 0x26),
      .set 4 (.bi .sub (.reg 4) (.const 8))], .goto (.reg 112)⟩ := by decide +kernel

/-- Encodings that are not modeled. Most are valid instructions. -/
def refused : List (List Nat) :=
  [[0xcc], [0xf4], [0x0f, 0x05], [0x0f, 0x0b],             -- int3, hlt, syscall, ud2
   [0xf0, 0x48, 0x01, 0x08],                               -- lock add
   [0x64, 0x48, 0x8b, 0x00], [0x67, 0x8d, 0x00],           -- fs and the address size
   [0x66, 0x01, 0xc8], [0x66, 0x89, 0xc8],                 -- 16 bits
   [0x88, 0xe0], [0x00, 0xc4], [0xb4, 0x01],               -- ah
   [0x48, 0x88, 0xc8], [0x48, 0x50], [0x48, 0xc3],         -- REX.W that is ignored
   [0x42, 0x01, 0xc8], [0x4a, 0x01, 0x08],                 -- REX.X without an index
   [0x48, 0x48, 0x01, 0xc8], [0x48, 0xc5, 0xfb, 0x58, 0xca],  -- two REX, REX before VEX
   [0xf3, 0xc3], [0xf2, 0x48, 0x01, 0xc8],                 -- rep ret, and F2 on add
   [0x8b, 0x04, 0x25, 0, 0, 0, 0],                         -- an absolute address
   [0x8d, 0xc0], [0x48, 0x0f, 0xa3, 0x08],                 -- lea of a register, bt on memory
   [0xc1, 0xe0, 0], [0xc1, 0xe0, 32], [0xc1, 0xf0, 1],     -- counts 0 and 32, and /6
   [0xd3, 0xe0], [0xf7, 0xc8, 1, 0, 0, 0], [0xf7, 0xf8],   -- shl by cl, test /1, idiv
   [0xc7, 0xc8, 1, 0, 0, 0], [0x0f, 0x90, 0xc8],           -- mov /1, seto with a reg field
   [0xf2, 0x0f, 0x58, 0xca], [0x66, 0x0f, 0x59, 0x08],     -- addsd, and mulpd with memory
   [0xf2, 0x0f, 0x10, 0xca], [0xf2, 0x0f, 0x11, 0x08],     -- movsd of registers, and a store
   [0xf2, 0x48, 0x0f, 0x10, 0x08], [0xf2, 0x42, 0x0f, 0x10, 0x08],  -- movsd with REX.W or REX.X
   [0x66, 0x0f, 0x28, 0x08], [0x66, 0x0f, 0x57, 0x08],     -- movapd, xorpd, addpd, subpd, divpd
   [0x66, 0x0f, 0x58, 0x08], [0x66, 0x0f, 0x5c, 0x08],     -- and unpcklpd with memory
   [0x66, 0x0f, 0x5e, 0x08], [0x66, 0x0f, 0x14, 0x08],
   [0x66, 0x0f, 0x10, 0xca], [0x66, 0x0f, 0x29, 0xca],     -- movupd and movapd that llvm-mc avoids
   [0x66, 0x48, 0x0f, 0x58, 0xca], [0x48, 0x66, 0x0f, 0x58, 0xca],  -- REX.W, and REX before 66
   [0x66, 0x42, 0x0f, 0x58, 0xca], [0x0f, 0x58, 0xca],     -- REX.X without an index, addps
   [0xf2, 0x0f, 0x2a, 0xc1], [0xf2, 0x48, 0x0f, 0x2a, 0x01],  -- cvtsi2sd of 32 bits and memory
   [0x66, 0xf3, 0x0f, 0xb8, 0xc1], [0x0f, 0xb8, 0xc1],     -- popcnt of 16 bits, and without F3
   [0xc5, 0xff, 0x58, 0xca], [0xc5, 0xfd, 0x58, 0xca],     -- VEX.L = 1
   [0xc5, 0xf0, 0x28, 0xc1], [0xc5, 0xf1, 0x2e, 0xc1],     -- VEX.vvvv that is not 1111
   [0xc4, 0xe1, 0xfb, 0x58, 0xca], [0xc4, 0xa1, 0x7b, 0x58, 0xca],  -- VEX.W and VEX.X
   [0xc4, 0xe0, 0x7b, 0x58, 0xca], [0xc4, 0xe4, 0x7b, 0x58, 0xca],  -- the maps 0 and 4
   [0xc5, 0xfb, 0xc2, 0xca, 8], [0xc4, 0xe3, 0x79, 0x0b, 0xc1, 16],  -- predicate 8, rounding 16
   [0xc5, 0xf9, 0xc6, 0xc1, 4], [0xc4, 0xe3, 0x79, 0x0c, 0xc1, 16],  -- shufpd 4, blendps 16
   [0xc4, 0xe3, 0x79, 0x4b, 0xc1, 0x21], [0xc5, 0xf8, 0x77],  -- blendvpd bits 3:0, vzeroupper
   [0x62, 0xf1, 0xfc, 0x48, 0x10, 0x07], [0xc5, 0xf8, 0xae, 0x10]]  -- EVEX, vldmxcsr

theorem refuses : refused.all (fun l => (decode (code l) 0).isNone) = true := by decide +kernel

/-- MXCSR after reset, with sticky bits, and with each mode that is not allowed. -/
example : mode 0x1f80#64 = true ∧ mode 0x1fbf#64 = true ∧ mode 0x3f80#64 = false ∧
    mode 0x5f80#64 = false ∧ mode 0x9f80#64 = false ∧ mode 0x1fc0#64 = false ∧
    mode 0x1f00#64 = false := by decide +kernel

def main (args : List String) : IO Unit :=
  match args with
  | "decode" :: _ => runDecode
  | "replay" :: a => runReplay a
  | "drops" :: _ => runDrops
  | "tails" :: _ => runTails
  | _ => throw <| IO.userError "decode, replay, drops or tails"
