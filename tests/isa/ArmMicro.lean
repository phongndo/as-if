import AsIf.AArch64.Micro
import Std.Data.HashMap
import Std.Data.HashSet

/-!
Replays the vectors of `tests/isa/arm_micro.c` with `AsIf.AArch64.Micro.decode` and `Insn.exec`, and
compares the whole state: X0 to X30, SP, all halves of V0 to V31, the flags, the program counter
and 512 bytes of memory. `docs/arm-micro.md` describes the test. The commands are

* `check FILE`: replay the vectors, and compare their number with a line `# vectors: N`,
* `filter FILE`: keep the tests with an instruction that the decoder accepts,
* `sets FILE`: the registers and numbers of the instructions, for lines with an offset and a word,
* `changes FILE [TESTS]`: change the decoder's answers in one place at a time, and print the changes
  that no vector of the first file notices. With a second file, print the vectors from there that
  notice more of them, as few as a greedy choice needs.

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
    -- The others are temporary. With two values, a read of one that is not set is seen. No condition
    -- is the parity of the flags.
    else bif (t.nzcv / 8 + t.nzcv / 4 + t.nzcv / 2 + t.nzcv) % 2 == 0 then 0#64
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

/-- How the model can differ from the CPU: the decoder refuses the instruction, the model stops
where the CPU went on or goes on where the CPU had a fault, or both go on with another result. -/
inductive Outcome where
  | refused | stop | result
  deriving DecidableEq

/-- What is different between the result of the model and the output of the harness. -/
def compare (t : Test) (out : List String) : IO (Option (Outcome × String)) := do
  let s := t.state
  let some i := fetch AsIf.AArch64.Micro.decode (env (t.fpcr.testBit 25)) s |
    return some (.refused, "refused")
  match i.exec (env (t.fpcr.testBit 25)) s, out with
  | none, ["fault"] => return none
  | none, _ => return some (.stop, "the model faults")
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
    return if bad.isEmpty then none else some (.result, s!"model {bad}")
  | some _, _ => return some (.stop, s!"hardware {out}")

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
  -- The numbers of vectors that differ in each way.
  let mut result := 0
  let mut stop := 0
  let mut refused := 0
  let mut faults := 0
  let mut words : Std.HashSet Nat := {}
  -- The number of tests, and the one in the line `# vectors: N` if there is one.
  let mut all := 0
  let mut said : Option Nat := none
  -- FPCR values that `mode` refuses, with the number of tests and of different results.
  let mut other : Array (Nat × Nat × Nat) := #[]
  for l in ← IO.FS.lines file do
    if l.startsWith "#" then
      IO.println l
      if let ["# vectors", n] := l.splitOn ": " then said := some (n.toNat?.getD 0)
    else if l.startsWith "G" then t := { t with g := ← table l }
    else if l.startsWith "F" then t := { t with f := ← table l }
    else
      let [i, o] := l.splitOn " > " | throw <| IO.userError s!"no result: {l}"
      let test ← parse t (i.splitOn " ")
      let r ← compare test (o.splitOn " ")
      all := all + 1
      if AsIf.AArch64.Micro.mode (BitVec.ofNat 64 test.fpcr) then
        count := count + 1
        words := words.insert test.word
        if o == "fault" then faults := faults + 1
        if let some (k, e) := r then
          match k with
          | .result => result := result + 1
          | .stop => stop := stop + 1
          | .refused => refused := refused + 1
          if result + stop + refused ≤ 20 then IO.println s!"DIFFERENT {l}\n  {e}"
      else
        -- The decoder does not read FPCR. So a refusal is an error here too, and not a difference.
        if let some (.refused, _) := r then
          refused := refused + 1
          IO.println s!"REFUSED {l}"
        let d := if r.isSome then 1 else 0
        match other.findIdx? (·.1 == test.fpcr) with
        | some k => other := other.modify k fun (f, n, m) => (f, n+1, m+d)
        | none => other := other.push (test.fpcr, 1, d)
  IO.println s!"{count} vectors, {words.size} different words, {faults} faults"
  let bad := result + stop + refused
  IO.println s!"{bad} different: {result} another result, {stop} stops, {refused} refused"
  -- A mode that `mode` refuses without need would show no difference.
  let mut needless := false
  for (f, n, d) in other do
    if d == 0 then needless := true
    IO.println s!"FPCR {(BitVec.ofNat 32 f).toHex}, not in `mode`: {n} vectors, {d} different"
  if said.any (· != all) then
    IO.println s!"{all} tests, and not the number in the file"
    return 1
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

/-! Changes of an instruction in one place -/

def commutes : Bi → Bool
  | .add | .mul | .mulhu | .mulhs | .and | .or | .xor | .eq | .dadd | .dmul | .deq | .duno
  | .sadd | .smul | .seqs | .suno => true
  | _ => false

/-- Operations that could be taken for this one. -/
def likeUn : Un → List Un
  | .zext w => [.sext w] | .sext w => [.zext w]
  | .clz w => [.ctz w, .clz (96-w)] | .ctz w => [.clz w, .ctz (96-w)] | .rbit w => [.rbit (96-w)]
  | .dneg => [.dabs, .sneg] | .dabs => [.dneg, .sabs]
  | .sneg => [.sabs, .dneg] | .sabs => [.sneg, .dabs]
  | .dsqrt => [.drint, .ssqrt] | .ssqrt => [.srint, .dsqrt]
  | .drint => [.dfloor, .dceil, .dtrunc] | .dfloor => [.drint, .dtrunc]
  | .dceil => [.drint, .dtrunc] | .dtrunc => [.dfloor, .drint, .dceil]
  | .srint => [.sfloor, .sceil, .strunc] | .sfloor => [.srint, .strunc]
  | .sceil => [.srint, .strunc] | .strunc => [.sfloor, .srint, .sceil]
  | .s2d => [.d2s] | .d2s => [.s2d]
  | .i2d w => [.u2d w, .i2d (96-w)] | .u2d w => [.i2d w, .u2d (96-w)]
  | .i2s w => [.u2s w, .i2s (96-w)] | .u2s w => [.i2s w, .u2s (96-w)]
  | .d2iX w => [.d2iA w, .d2iX (96-w)] | .d2iA w => [.d2iX w, .d2iA (96-w)]
  | .s2iX w => [.s2iA w, .s2iX (96-w)] | .s2iA w => [.s2iX w, .s2iA (96-w)]

def likeBi : Bi → List Bi
  | .add => [.sub, .or] | .sub => [.add]
  | .mul => [.mulhu] | .mulhu => [.mulhs] | .mulhs => [.mulhu]
  | .and => [.or, .xor] | .or => [.xor, .and] | .xor => [.or, .and]
  | .shl => [.shr] | .shr => [.sar, .shl] | .sar => [.shr]
  | .eq => [.ult] | .ult => [.slt] | .slt => [.ult]
  | .dadd => [.dsub] | .dsub => [.dadd] | .dmul => [.ddiv] | .ddiv => [.dmul]
  | .sadd => [.ssub] | .ssub => [.sadd] | .smul => [.sdiv] | .sdiv => [.smul]
  | .dlt => [.dle, .slt] | .dle => [.dlt] | .deq => [.dle, .eq] | .duno => [.deq]
  | .slts => [.sles] | .sles => [.slts] | .seqs => [.sles] | .suno => [.seqs]

def likeTr (o : Tr) (a b c : Exp) : List (String × Exp) :=
  match o with
  | .sel => [("the first", b), ("the second", c), ("swapped", .tr .sel a c b)]
  | .carry => [("borrow", .tr .borrow a b c)]
  | .borrow => [("carry", .tr .carry a b c), ("swapped", .tr .borrow b a c)]
  | .quot => [("rem", .tr .rem a b c)]
  | .rem => [("quot", .tr .quot a b c)]
  | .dfma => fused .dfma .dadd .dmul .dneg
  | .sfma => fused .sfma .sadd .smul .sneg
where
  fused (f : Tr) (sum prod : Bi) (neg : Un) : List (String × Exp) :=
    [("two roundings", .bi sum (.bi prod a b) c), ("-a", .tr f (.un neg a) b c),
     ("-c", .tr f a b (.un neg c)), ("a c b", .tr f a c b), ("c b a", .tr f c b a)]

/-- An operation, for messages. -/
def nameOf {α} [Repr α] (o : α) : String :=
  (((reprStr o).splitOn ".").getLast!).replace " " ""

/-- The expressions that differ from this one in one operation, register or number. -/
def nearExp : Exp → List (String × Exp)
  | .reg r => [(s!"r{r} := 0", .const 0), (s!"r{r} ^ 1", .bi .xor (.reg r) (.const 1))]
  | .const n =>
    [(s!"{n} + 1", .const ((n + 1) % 2^64)), (s!"{n} - 1", .const ((n + 2^64 - 1) % 2^64))]
  | .image n => [(s!"image {n} + 1", .image ((n + 1) % 2^64))]
  | .un o a =>
    (s!"no {nameOf o}", a) :: (likeUn o).map (fun p => (s!"{nameOf o} -> {nameOf p}", .un p a)) ++
      (nearExp a).map fun (s, x) => (s, .un o x)
  | .bi o a b =>
    [(s!"{nameOf o}: only a", a), (s!"{nameOf o}: only b", b)] ++
      (if commutes o then [] else [(s!"{nameOf o}: swapped", .bi o b a)]) ++
      (likeBi o).map (fun p => (s!"{nameOf o} -> {nameOf p}", .bi p a b)) ++
      (nearExp a).map (fun (s, x) => (s, .bi o x b)) ++ (nearExp b).map fun (s, x) => (s, .bi o a x)
  | .tr o a b c =>
    (likeTr o a b c).map (fun (s, x) => (s!"{nameOf o}: {s}", x)) ++
      (nearExp a).map (fun (s, x) => (s, .tr o x b c)) ++
      (nearExp b).map (fun (s, x) => (s, .tr o a x c)) ++
      (nearExp c).map fun (s, x) => (s, .tr o a b x)

instance : Inhabited Insn := ⟨⟨0, [], .next⟩⟩

/-- One micro-operation left out or changed. -/
def nearMicro (m : Micro) : List (String × List Micro) :=
  let change (e : Exp) (f : Exp → Micro) : List (String × List Micro) :=
    (nearExp e).map fun p => (p.1, [f p.2])
  match m with
  | .set d e => ("left out", []) :: change e (.set d)
  | .low d e => ("left out", []) :: ("set", [.set d e]) :: change e (.low d)
  | .load d n a => (s!"half of {n} bytes", [.load d (n/2) a]) :: change a (.load d n)
  | .store n a v => ("left out", []) :: (s!"half of {n} bytes", [.store (n/2) a v]) ::
      change a (.store n · v) ++ change v (.store n a)
  | .guard e => ("left out", []) :: change e .guard
  | .junk _ | .blur _ _ => [("left out", [])]

def nearBody : List Micro → List (String × List Micro)
  | [] => []
  | m :: l => (nearMicro m).map (fun (s, x) => (s, x ++ l)) ++
      (nearBody l).map fun (s, x) => (s, m :: x)

def nearFlow : Flow → List (String × Flow)
  | .next => []
  | .jump t => [("jump + 1", .jump ((t + 1) % 2^64))]
  | .branch c t => ("never", .next) :: ("branch + 1", .branch c ((t + 1) % 2^64)) ::
      (nearExp c).map fun (s, x) => (s, .branch x t)
  | .goto e => (nearExp e).map fun (s, x) => (s, .goto x)

/-- All instructions that differ from this one in one place. -/
def near (i : Insn) : Array (String × Insn) :=
  let body : List (String × Insn) := (nearBody i.body).map fun p => (p.1, { i with body := p.2 })
  let flow : List (String × Insn) := (nearFlow i.flow).map fun p => (p.1, { i with flow := p.2 })
  (body ++ flow ++ [("size + 1", { i with size := i.size + 1 })]).toArray

/-- An expression without its constants and the numbers of its registers. The first `g` registers are
general ones, and those from there to `v` are of vectors. `near` gives the same list for all
instructions of a shape, but for these numbers. -/
def shapeExp (g v : Nat) : Exp → String
  | .reg r => if r < g then "x" else if r < v then "v" else s!"r{r}"
  | .const _ => "#"
  | .image _ => "@"
  | .un o a => s!"({nameOf o} {shapeExp g v a})"
  | .bi o a b => s!"({nameOf o} {shapeExp g v a} {shapeExp g v b})"
  | .tr o a b c => s!"({nameOf o} {shapeExp g v a} {shapeExp g v b} {shapeExp g v c})"

def shape (g v : Nat) (i : Insn) : String :=
  let shapeExp := shapeExp g v
  let micro : Micro → String
    | .set _ e => s!"set {shapeExp e}"
    | .low _ e => s!"low {shapeExp e}"
    | .load _ n a => s!"load {n} {shapeExp a}"
    | .store n a v => s!"store {n} {shapeExp a} {shapeExp v}"
    | .guard e => s!"guard {shapeExp e}"
    | .junk _ => "junk"
    | .blur _ _ => "blur"
  let flow := match i.flow with
    | .next => "next" | .jump _ => "jump" | .branch c _ => s!"branch {shapeExp c}"
    | .goto e => s!"goto {shapeExp e}"
  "; ".intercalate (i.body.map micro ++ [flow])

/-- A test with the result of the CPU. `none` is a fault. -/
structure Vector where
  line : String
  test : Test
  insn : Insn
  out : Option (Nat × Nat × Array UInt64 × Array UInt64)

/-- The vectors of a file in the modes of `mode`. -/
def vectors (file : String) : IO (Array Vector) := do
  let mut t : Tables := {}
  let mut all := #[]
  for l in ← IO.FS.lines file do
    if l.startsWith "G" then t := { t with g := ← table l }
    else if l.startsWith "F" then t := { t with f := ← table l }
    else if l.startsWith "T" then
      let [i, o] := l.splitOn " > " | throw <| IO.userError s!"no result: {l}"
      let test ← parse t (i.splitOn " ")
      unless AsIf.AArch64.Micro.mode (BitVec.ofNat 64 test.fpcr) do continue
      let some insn := test.insn | throw <| IO.userError s!"refused: {l}"
      let out ← match o.splitOn " " with
        | pc :: nzcv :: diffs =>
          let mut reg := test.reg
          let mut mem := test.mem
          for d in diffs do (reg, mem) ← assign reg mem d
          pure (some (← hex pc, ← hex nzcv, reg, mem))
        | _ => pure none
      all := all.push ⟨l, test, insn, out⟩
  return all

/-- How this instruction in place of the decoded one differs from the CPU. The memory counts only for
a store. The decoder has no part in it, so nothing is refused. -/
def Vector.kind (v : Vector) (i : Insn) : Option Outcome :=
  match i.exec (env (v.test.fpcr.testBit 25)) v.test.state, v.out with
  | none, none => none
  | some u, some (pc, nzcv, reg, mem) =>
    if u.pc != BitVec.ofNat 64 (code + pc) ||
      (List.range 96).any (fun r => u.reg r != reg[r]!.toBitVec) ||
      (List.range 4).any (fun k => u.reg (96+k) != BitVec.ofNat 64 (nzcv / 2^(3-k) % 2)) ||
      v.insn.body.any (fun | .store .. => true | _ => false) &&
        (List.range words).any (fun j => u.mem.read (data + 8*j) 8 != mem[j]!.toNat)
    then some .result else none
  | _, _ => some .stop

def Vector.notices (v : Vector) (i : Insn) : Bool := (v.kind i).isSome

/-- Three changes of a right instruction, and how each has to differ if the CPU had no fault. -/
def controls (i : Insn) : List (Insn × Option Outcome) :=
  [(i, none), ({ i with body := .guard (.const 0) :: i.body }, some .stop),
   ({ i with body := i.body ++ [.set 96 (.bi .xor (.reg 96) (.const 1))] }, some .result)]

def changes (file : String) (more : Option String) : IO UInt32 := do
  -- For each shape the numbers of the changes that no vector has noticed, and one instruction.
  let mut left : Std.HashMap String (List Nat × Insn) := {}
  -- The changes that a vector notices, but so far only because one side stops.
  let mut stops : Std.HashMap String (List Nat) := {}
  let mut total := 0
  let vs ← vectors file
  for v in vs do
    if v.notices v.insn then throw <| IO.userError s!"different without a change: {v.line}"
    if v.out.isSome && v.insn.flow matches .next then
      for (i, k) in controls v.insn do
        if v.kind i != k then throw <| IO.userError s!"a control is not told apart: {v.line}"
    let n := near v.insn
    let key := shape 32 96 v.insn
    let (l, i) := left.getD key (List.range n.size, v.insn)
    unless left.contains key do total := total + n.size
    let now := l.map fun k => (k, v.kind n[k]!.2)
    let old := (stops.getD key []).filter fun k => v.kind n[k]!.2 != some .result
    stops := stops.insert key (old ++ (now.filter (·.2 == some .stop)).map (·.1))
    left := left.insert key ((now.filter (·.2 == none)).map (·.1), i)
  let count (left : Std.HashMap String (List Nat × Insn)) :=
    left.fold (fun n _ (l, _) => n + l.length) 0
  let say := if more.isSome then IO.eprintln else IO.println
  say s!"{vs.size} vectors, {left.size} shapes, {total} changes, {count left} not noticed"
  let only := stops.fold (fun n _ l => n + l.length) 0
  say s!"{only} noticed only because the model stops or goes on, and no result shows them"
  let some more := more |
    for (key, l, i) in left.toList.mergeSort (·.1 ≤ ·.1) do
      for k in l do IO.println s!"{key} | {(near i)[k]!.1}"
    return 0
  -- First each vector that notices something new, then a greedy choice among them.
  let mut found : Std.HashMap String (Array (String × List Nat)) := {}
  let mut rest := left
  for v in ← vectors more do
    if v.notices v.insn then throw <| IO.userError s!"different without a change: {v.line}"
    let key := shape 32 96 v.insn
    let some (l, i) := rest[key]? | continue
    if l.isEmpty then continue
    let n := near v.insn
    let new := l.filter fun k => v.notices n[k]!.2
    unless new.isEmpty do
      rest := rest.insert key (l.filter (!new.contains ·), i)
      let hit := (left[key]!).1.filter fun k => v.notices n[k]!.2
      found := found.insert key ((found.getD key #[]).push (v.line, hit))
  let mut kept := 0
  for (key, list) in found.toList.mergeSort (·.1 ≤ ·.1) do
    let mut l := (left[key]!).1
    let mut go := true
    while go do
      let now := l
      let (line, n) := list.foldl (fun (a, n) (b, hit) =>
        let m := (hit.filter now.contains).length
        if m > n then (b, m) else (a, n)) ("", 0)
      if n = 0 then go := false
      else
        IO.println line
        kept := kept + 1
        let hit := ((list.find? (·.1 == line)).map (·.2)).getD []
        l := l.filter (!hit.contains ·)
    left := left.insert key (l, (left[key]!).2)
  IO.eprintln s!"{kept} more vectors, {count left} not noticed"
  return 0

end ArmMicro

def main (args : List String) : IO UInt32 :=
  match args with
  | ["check", f] => ArmMicro.check f
  | ["filter", f] => ArmMicro.filter f
  | ["sets", f] => ArmMicro.showSets f
  | ["changes", f] => ArmMicro.changes f none
  | ["changes", f, g] => ArmMicro.changes f (some g)
  | _ => do IO.eprintln "check, filter, sets or changes, and a file"; return 2
