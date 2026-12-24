import AsIf.AArch64.Micro
import Std.Data.HashSet

/-!
Replays the vectors of `tests/isa/arm_micro.c` with `AsIf.AArch64.Micro.decode` and `Insn.exec`, and
compares the whole state: X0 to X30, SP, all halves of V0 to V31, the flags, the program counter
and 512 bytes of memory. `docs/arm-micro.md` describes the test. The commands are

* `check FILE`: replay the vectors,
* `filter FILE`: keep the tests with an instruction that the decoder accepts,
* `sets FILE`: the registers and numbers of the instructions, for lines with an offset and a word.

They run with `lake env lean --run tests/isa/ArmMicro.lean COMMAND FILE`.
-/

open AsIf.Machine AsIf.Math64

namespace ArmMicro

/-! The NaN results of Apple silicon -/

/-- `FPProcessNaNs` and `FPProcessNaNs3`: the first signaling NaN of the list, else the first quiet
one, made quiet. No NaN among them: the default NaN, for an invalid operation. -/
def firstNaN (dn : Bool) (nan : W64 → Bool) (quiet default : W64) (l : List W64) : W64 :=
  if dn then default else
  match l.find? fun a => nan a && a &&& quiet == 0#64 with
  | some a => a ||| quiet
  | none => (l.find? nan).getD default

def nan64 (dn : Bool) : List W64 → W64 :=
  firstNaN dn isNaN64 0x0008000000000000#64 0x7ff8000000000000#64
def nan32 (dn : Bool) (l : List W64) : W64 :=
  firstNaN dn (fun a => isNaN32 (lo a)) 0x00400000#64 0x7fc00000#64 (l.map fun a => up (lo a))

/-- `FPConvertNaN`: the sign and the high bits of the fraction stay. -/
def nan1 (dn : Bool) (o : Un) (a : W64) : W64 :=
  match o with
  | .d2s => if dn then 0x7fc00000#64 else
      (a >>> 32 &&& 0x80000000#64) ||| 0x7fc00000#64 ||| (a >>> 29 &&& 0x003fffff#64)
  | .s2d => if dn then 0x7ff8000000000000#64 else
      (a <<< 32 &&& 0x8000000000000000#64) ||| 0x7ff8000000000000#64 |||
        (a &&& 0x003fffff#64) <<< 29
  | .ssqrt | .srint | .sfloor | .sceil | .strunc => nan32 dn [a]
  | _ => nan64 dn [a]

def nan2 (dn : Bool) (o : Bi) (a b : W64) : W64 :=
  match o with
  | .sadd | .ssub | .smul | .sdiv => nan32 dn [a, b]
  | _ => nan64 dn [a, b]

/-- `FPMulAdd` looks at the addend first. A quiet NaN there does not hide an invalid product. -/
def nan3 (dn : Bool) (o : Tr) (a b c : W64) : W64 :=
  let bad (inf mask quiet : W64) :=
    let zi (x y : W64) := x &&& mask == 0#64 && y &&& mask == inf
    (zi a b || zi b a) && c &&& quiet != 0#64
  match o with
  | .sfma => if bad 0x7f800000#64 0x7fffffff#64 0x00400000#64 then 0x7fc00000#64
      else nan32 dn [c, a, b]
  | _ => if bad 0x7ff0000000000000#64 0x7fffffffffffffff#64 0x0008000000000000#64
      then 0x7ff8000000000000#64 else nan64 dn [c, a, b]

/-! The memory of the harness -/

def code : Nat := 0x200000000000
def size : Nat := 0x100000
def words : Nat := 64
def data : Nat := 0x210000000000 + 0x4000 - 8*words

/-- An `Env` for this CPU, with FPCR.DN as `dn`. -/
def env (dn : Bool) : Env where
  base := BitVec.ofNat 64 code
  size := size
  mode := AsIf.AArch64.Micro.mode
  nan1 _ := nan1 dn
  nan2 _ := nan2 dn
  nan3 _ := nan3 dn
  junk _ _ := 0xbad#64
  ext _ _ _ := False

/-! Lines -/

def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

def hex? (s : String) : Option Nat :=
  if s.isEmpty then none else
    s.foldl (fun a c => do return 16 * (← a) + (← digit c)) (some 0)

def hex (s : String) : IO Nat :=
  match hex? s with
  | some n => if n < 2^64 then return n else throw <| IO.userError s!"too large: {s}"
  | none => throw <| IO.userError s!"no number: {s}"

def mix (seed i : UInt64) : UInt64 :=
  let z := seed + (i + 1) * 0x9e3779b97f4a7c15
  let z := (z ^^^ z >>> 30) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ z >>> 27) * 0x94d049bb133111eb
  z ^^^ z >>> 31

structure Tables where
  g : Array UInt64 := #[]
  f : Array UInt64 := #[]

def Tables.value (t : Tables) (seed i : UInt64) : UInt64 :=
  let r := mix seed i
  let a := if i < 32 then t.g else t.f
  if r >>> 62 == 0 then mix seed (i + 512) else a[(r % a.size.toUInt64).toNat]!

structure Test where
  off : Nat
  word : Nat
  fpcr : Nat
  nzcv : Nat
  reg : Array UInt64
  mem : Array UInt64

/-- `r=v` changes a register, and `m<j>=v` a word of memory. -/
def assign (reg mem : Array UInt64) (s : String) : IO (Array UInt64 × Array UInt64) := do
  match s.splitOn "=" with
  | [r, v] =>
    let v := (← hex v).toUInt64
    let isMem := r.startsWith "m"
    match (if isMem then (r.drop 1).toString else r).toNat? with
    | some n =>
      let a := if isMem then mem else reg
      unless n < a.size do throw <| IO.userError s!"no such place: {s}"
      let a := a.set! n v
      return if isMem then (reg, a) else (a, mem)
    | none => throw <| IO.userError s!"no assignment: {s}"
  | _ => throw <| IO.userError s!"no assignment: {s}"

def parse (t : Tables) (fields : List String) : IO Test := do
  match fields with
  | "T" :: off :: word :: seed :: fpcr :: nzcv :: sets =>
    let seed := (← hex seed).toUInt64
    let mut reg := (Array.range 96).map fun i => t.value seed i.toUInt64
    let mut mem := (Array.range words).map fun i => t.value seed (128 + i).toUInt64
    for s in sets do (reg, mem) ← assign reg mem s
    reg := reg.set! 18 0
    return ⟨← hex off, ← hex word, ← hex fpcr, ← hex nzcv, reg, mem⟩
  | _ => throw <| IO.userError s!"no test: {fields}"

def byte (v : UInt64) (i : Nat) : Byte := BitVec.ofNat 8 (v.toNat / 256^i)

/-- The harness fills the program with breakpoints that count. -/
def filler (off : Nat) : Nat := 0xd4200000 + off / 4 % 4096 * 32

def Test.state (t : Test) : State where
  reg r :=
    if r < 96 then t.reg[r]!.toBitVec
    else if r < 100 then BitVec.ofNat 64 (t.nzcv / 2^(99-r) % 2)
    else 0xdeadbeefdeadbeef#64
  mem a :=
    if data ≤ a ∧ a < data + 8*words then byte t.mem[(a-data)/8]! ((a-data) % 8)
    else if code ≤ a ∧ a < code + size then
      let o := a - code
      BitVec.ofNat 8 ((if o / 4 = t.off / 4 then t.word else filler o) / 256^(o % 4))
    else 0
  rd a := (data ≤ a && a < data + 8*words) || (code ≤ a && a < code + size)
  wr a := data ≤ a && a < data + 8*words
  pc := BitVec.ofNat 64 (code + t.off)
  ctl := BitVec.ofNat 64 t.fpcr
  tick := 0

def Test.insn (t : Test) : Option Insn :=
  AsIf.AArch64.Micro.decode (fun i => t.word / 256^i % 256) t.off

/-- What is different between the result of the model and the output of the harness. -/
def compare (t : Test) (out : List String) : IO (Option String) := do
  let s := t.state
  let some i := fetch AsIf.AArch64.Micro.decode (env (t.fpcr.testBit 25)) s | return some "refused"
  match i.exec (env (t.fpcr.testBit 25)) s, out with
  | none, ["fault"] => return none
  | none, _ => return some "the model faults"
  | some u, pc :: nzcv :: diffs =>
    let pc ← hex pc
    let nzcv ← hex nzcv
    let mut reg := t.reg
    let mut mem := t.mem
    for d in diffs do (reg, mem) ← assign reg mem d
    let mut bad := #[]
    if u.pc != BitVec.ofNat 64 (code + pc) then
      bad := bad.push s!"pc={(u.pc - BitVec.ofNat 64 code).toHex}"
    if u.ctl != s.ctl then bad := bad.push "fpcr"
    for r in [0:96] do
      if u.reg r != reg[r]!.toBitVec then bad := bad.push s!"{r}={(u.reg r).toHex}"
    for k in [0:4] do
      if u.reg (96+k) != BitVec.ofNat 64 (nzcv / 2^(3-k) % 2) then
        bad := bad.push s!"{"NZCV".toList[k]!}={(u.reg (96+k)).toHex}"
    for j in [0:words] do
      let v := u.mem.read (data + 8*j) 8
      if v != mem[j]!.toNat then bad := bad.push s!"m{j}={(BitVec.ofNat 64 v).toHex}"
    return if bad.isEmpty then none else some s!"model {bad}"
  | some _, _ => return some s!"hardware {out}"

/-! What an instruction names -/

def regs : Exp → List Nat
  | .reg r => [r]
  | .const _ | .image _ => []
  | .un _ a => regs a
  | .bi _ a b => regs a ++ regs b
  | .tr _ a b c => regs a ++ regs b ++ regs c

def nums : Exp → List Nat
  | .reg _ => []
  | .const n | .image n => [n]
  | .un _ a => nums a
  | .bi _ a b => nums a ++ nums b
  | .tr _ a b c => nums a ++ nums b ++ nums c

def exps : Micro → List Exp
  | .set _ e | .low _ e | .load _ _ e | .guard e => [e]
  | .store _ a v => [a, v]
  | .blur _ d => [.reg d]
  | .junk _ => []

def dest : Micro → List Nat
  | .set d _ | .low d _ | .load d _ _ | .junk d | .blur _ d => [d]
  | .store .. | .guard _ => []

def flowExps : Flow → List Exp
  | .branch c _ => [c]
  | .goto e => [e]
  | _ => []

def reads (i : Insn) : List Nat :=
  (((i.body.flatMap exps ++ flowExps i.flow).flatMap regs).filter (· < 100)).eraseDups
def writes (i : Insn) : List Nat := ((i.body.flatMap dest).filter (· < 100)).eraseDups

def sets (i : Insn) : String :=
  let list (l : List Nat) := ",".intercalate (l.map toString)
  let access := i.body.filterMap fun
    | .load _ n _ => some s!"l{n}"
    | .store n _ _ => some s!"s{n}"
    | _ => none
  let flow := match i.flow with
    | .next => "next" | .jump t => s!"jump {t}" | .branch _ t => s!"branch {t}" | .goto _ => "goto"
  let consts := (i.body.flatMap exps ++ flowExps i.flow).flatMap nums
  s!"w {list (writes i)} r {list (reads i)} n {list consts} a {",".intercalate access} f {flow}"

/-! Commands -/

def table (l : String) : IO (Array UInt64) :=
  ((l.splitOn " ").drop 1).toArray.mapM fun s => return (← hex s).toUInt64

def check (file : String) : IO UInt32 := do
  let mut t : Tables := {}
  let mut count := 0
  let mut bad := 0
  let mut faults := 0
  let mut words : Std.HashSet Nat := {}
  -- FPCR values that `mode` refuses, with the number of tests and of different results.
  let mut other : Array (Nat × Nat × Nat) := #[]
  for l in ← IO.FS.lines file do
    if l.startsWith "#" then IO.println l
    else if l.startsWith "G" then t := { t with g := ← table l }
    else if l.startsWith "F" then t := { t with f := ← table l }
    else
      let [i, o] := l.splitOn " > " | throw <| IO.userError s!"no result: {l}"
      let test ← parse t (i.splitOn " ")
      let r ← compare test (o.splitOn " ")
      if AsIf.AArch64.Micro.mode (BitVec.ofNat 64 test.fpcr) then
        count := count + 1
        words := words.insert test.word
        if o == "fault" then faults := faults + 1
        if let some e := r then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"DIFFERENT {l}\n  {e}"
      else
        let d := if r.isSome then 1 else 0
        match other.findIdx? (·.1 == test.fpcr) with
        | some k => other := other.modify k fun (f, n, m) => (f, n+1, m+d)
        | none => other := other.push (test.fpcr, 1, d)
  IO.println s!"{count} vectors, {words.size} different words, {faults} faults"
  IO.println s!"{bad} different results"
  -- A mode that `mode` refuses without need would show no difference.
  let mut needless := false
  for (f, n, d) in other do
    if d == 0 then needless := true
    IO.println s!"FPCR {(BitVec.ofNat 32 f).toHex}, not in `mode`: {n} vectors, {d} different"
  return if bad == 0 && !needless && count + other.size != 0 then 0 else 1

def filter (file : String) : IO UInt32 := do
  let mut refused := 0
  let mut x18 := 0
  for l in ← IO.FS.lines file do
    if l.startsWith "T" then
      let w ← hex ((l.splitOn " ")[2]!)
      match AsIf.AArch64.Micro.decode (fun i => w / 256^i % 256) 0 with
      | none => refused := refused + 1
      | some i => if (reads i ++ writes i).contains 18 then x18 := x18 + 1 else IO.println l
    else IO.println l
  IO.eprintln s!"{refused} refused by the decoder, {x18} with X18"
  return 0

def showSets (file : String) : IO UInt32 := do
  for l in ← IO.FS.lines file do
    match (l.splitOn " ").map hex? with
    | [some o, some w] =>
      match AsIf.AArch64.Micro.decode (fun i => w / 256^i % 256) o with
      | none => IO.println s!"{l} refused"
      | some i => IO.println s!"{l} {sets i}"
    | _ => throw <| IO.userError s!"no word: {l}"
  return 0

end ArmMicro

def main (args : List String) : IO UInt32 :=
  match args with
  | ["check", f] => ArmMicro.check f
  | ["filter", f] => ArmMicro.filter f
  | ["sets", f] => ArmMicro.showSets f
  | _ => do IO.eprintln "check, filter or sets, and a file"; return 2
