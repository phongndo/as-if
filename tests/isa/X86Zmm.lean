import AsIf.X86.ISA.Semantics

/-!
Compares the records of `x86_zmm.c` with the model `AsIf.X86.ISA`, for `x86_zmm.py`.

Each record is one instruction with the state that a CPU made of a given one. The instruction goes
through the decoder of the model and `step`, and everything is compared: 16 general registers, five
flags, 32 zmm registers, and 512 bytes of memory with 64 bytes on each side. The CPU has to fault
where `Allowed` does not hold, and nowhere else. The records only select the cases: the model gets
nothing from their results. SHL leaves OF undefined for a count that is not 1. Such a flag is not
compared, and the number of them is printed.

The same records then have to refute each rule of `planted`.
-/

open AsIf.X86 AsIf.X86.ISA

/-! The state for a seed, the same function as in x86_zmm.c -/

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def word (seed k : UInt64) : UInt64 :=
  let h := mix (seed + (k+1) * 0x9e3779b97f4a7c15)
  let g := mix h
  let p := (1 : UInt64) <<< (g % 64)
  let q := (1 : UInt64) <<< (g % 32) ||| (1 : UInt64) <<< ((g >>> 8) % 32) <<< 32
  match (h % 8).toNat with
  | 0 => (g >>> 16) &&& 15
  | 1 => p
  | 2 => p - 1
  | 3 => if h &&& 8 != 0 then q else ~~~q
  | _ => g

def code : Nat := 0x10000000
def data : Nat := 0x20000000
def page : Nat := 4096
def flags : Nat := 16
def zmms : Nat := 17
def mems : Nat := 273
def window : Nat := 64
def words : Nat := mems + window
/-- The address of the first word of memory in a state. -/
def place : Nat := data + page - 4 * window

def machine (w : Array UInt64) : Machine where
  reg r := w[r.val]!.toBitVec
  cf := w[flags]!.toNat.testBit 0
  zf := w[flags]!.toNat.testBit 1
  sf := w[flags]!.toNat.testBit 2
  of := w[flags]!.toNat.testBit 3
  pf := w[flags]!.toNat.testBit 4
  mem a := if place ≤ a ∧ a < place + 8 * window then
      BitVec.ofNat 8 (w[mems + (a - place) / 8]!.toNat >>> (8 * (a % 8))) else 0
  rip := BitVec.ofNat 64 code
  mxcsr := 0x1f80
  nearest := by decide
  zmm z i := BitVec.ofNat 32 (w[zmms + 8 * z.val + i.val / 2]!.toNat >>> (32 * (i.val % 2)))
  k _ := 0

def dump (s : Machine) : Array UInt64 := Id.run do
  let mut w := Array.mkEmpty words
  for h : r in [0:16] do w := w.push ⟨s.reg ⟨r, h.2.1⟩⟩
  let bits := [s.cf, s.zf, s.sf, s.of, s.pf]
  w := w.push (.ofNat (bits.foldr (fun b n => 2 * n + b.toNat) 0))
  for h : z in [0:32] do
    for h' : q in [0:8] do
      have a : z < 32 := h.2.1
      have b : q < 8 := h'.2.1
      let v := s.zmm ⟨z, a⟩
      w := w.push (.ofNat ((v ⟨2*q, by omega⟩).toNat + 2^32 * (v ⟨2*q+1, by omega⟩).toNat))
  for k in [0:window] do w := w.push (.ofNat (readLE s.mem (place + 8*k) 8))
  return w

/-! What may be accessed, as a program -/

def reads (a n : Nat) : Bool := decide (data ≤ a ∧ a + n ≤ data + 2 * page)
def writes (a n : Nat) : Bool := decide (data ≤ a ∧ a + n ≤ data + page)
def perms : Permissions := ⟨fun a n => reads a n, fun a n => writes a n, fun _ => False⟩

/-- `AllowedSrc perms`. -/
def source (s : Machine) : VecSrc → Option Bool
  | .reg _ => some true
  | .bcst32 a => some (reads (evalAddr s a).toNat 4)
  | _ => none

theorem source_iff {s : Machine} {x : VecSrc} {b : Bool} (h : source s x = some b) :
    AllowedSrc perms s x ↔ b = true := by
  cases x <;> simp only [source, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [AllowedSrc, perms]

/-- `Allowed perms` for the instructions of this test. -/
def allowed (s : Machine) : Instr → Option Bool
  | .vmovaLoad _ addr =>
    some (reads (evalAddr s addr).toNat 64 && decide ((evalAddr s addr).toNat % 64 = 0))
  | .vbcst128Rip _ off => some (reads (ripAddr s off).toNat 16)
  | .load32 _ addr => some (reads (evalAddr s addr).toNat 4)
  | .push64 _ => some (writes (s.reg rsp - 8).toNat 8)
  | .pop64 _ => some (reads (s.reg rsp).toNat 8)
  | .vxor128 .. | .vpsrl32 .. | .shlImm32 .. | .neg32 .. | .dec64 .. | .add64 .. => some true
  | .vfp32 _ _ _ _ _ b | .vint64 _ _ _ _ _ b | .vint32 _ _ _ _ _ b | .vpdpbusd _ _ _ _ b
  | .vfma32 _ _ _ _ _ b | .vcvtdq2ps _ _ _ _ b => source s b
  | .vmovStore32 addr k _ => if k = 0 then
      some (decide (∀ i : Fin 16, writes ((evalAddr s addr).toNat + 4*i.val) 4 = true)) else none
  | .vpbcast32GPR .. | .addImm64 .. | .lea .. | .movImm32 .. | .mov64 .. | .shlImm64 ..
  | .test64 .. | .xor32 .. | .vzeroupper => some true
  | _ => none

theorem allowed_iff {s : Machine} {op : Instr} {b : Bool} (h : allowed s op = some b) :
    Allowed perms s op ↔ b = true := by
  cases op <;> simp only [allowed, reduceCtorEq] at h <;>
    first
    | exact source_iff h
    | (split at h
       · next hk =>
         simp only [Option.some.injEq] at h
         subst h hk
         simp [Allowed, perms, maskActive]
       · cases h)
    | (simp only [Option.some.injEq] at h; subst h; simp [Allowed, perms])

/-! Wrong rules. Each one changes the result of an instruction, or when it faults. -/

abbrev Rule := (Machine → Instr → Machine) × (Machine → Instr → Bool)

def right : Rule := (step, fun s op => (allowed s op).getD false)

def planted : List (String × Rule) :=
  let state (f : Machine → Instr → Machine) : Rule := (f, right.2)
  let high (s t : Machine) (r : Reg) : Machine :=
    t.putGPR r (t.reg r ||| (s.reg r >>> 32 <<< 32))
  [("VPSRLD takes the count modulo 32", state fun s op => match op with
      | .vpsrl32 d a n => step s (.vpsrl32 d a (n % 32)) | _ => step s op),
    ("VPSRLD copies the sign", state fun s op => match op with
      | .vpsrl32 d a n => s.putZMM d fun i => (s.zmm a i).sshiftRight n | _ => step s op),
    ("VXORPS of xmm keeps the lanes above", state fun s op => match op with
      | .vxor128 d .. => (step s op).putZMM d fun i =>
        if i.val < 4 then (step s op).zmm d i else s.zmm d i
      | _ => step s op),
    ("VXORPS of xmm writes 256 bits", state fun s op => match op with
      | .vxor128 d a b => s.putZMM d fun i => if i.val < 8 then s.zmm a i ^^^ s.zmm b i else 0
      | _ => step s op),
    ("VBROADCASTI32X4 repeats 64 bits", state fun s op => match op with
      | .vbcst128Rip d off => s.putZMM d fun i => readD s.mem ((ripAddr s off).toNat + 4*(i.val % 2))
      | _ => step s op),
    ("RIP is the start of the instruction", state fun s op => match op with
      | .vbcst128Rip d off => step s (.vbcst128Rip d (off - 10)) | _ => step s op),
    ("an aligned load puts each lane one too low", state fun s op => match op with
      | .vmovaLoad d a => s.putZMM d fun i => readD s.mem ((evalAddr s a).toNat + 4*((i.val+1) % 16))
      | _ => step s op),
    ("an aligned load needs no alignment", step, fun s op => match op with
      | .vmovaLoad _ a => reads (evalAddr s a).toNat 64 | _ => right.2 s op),
    ("an aligned load needs 32 bytes of alignment", step, fun s op => match op with
      | .vmovaLoad _ a => reads (evalAddr s a).toNat 64 && decide ((evalAddr s a).toNat % 32 = 0)
      | _ => right.2 s op),
    ("MOV r32, m32 keeps the upper half", state fun s op => match op with
      | .load32 d _ => high s (step s op) d | _ => step s op),
    ("SHL r32 keeps the upper half", state fun s op => match op with
      | .shlImm32 d _ => high s (step s op) d | _ => step s op),
    ("SHL takes CF from the next bit", state fun s op => match op with
      | .shlImm32 d n => { step s op with cf := BitVec.getLsbD (s.reg d) (31 - n) } | _ => step s op),
    ("SHL by 1 sets OF as ADD does not", state fun s op => match op with
      | .shlImm32 .. => { step s op with of := false } | _ => step s op),
    ("NEG r32 keeps the upper half", state fun s op => match op with
      | .neg32 d => high s (step s op) d | _ => step s op),
    ("NEG sets CF for zero", state fun s op => match op with
      | .neg32 _ => (let t := step s op; { t with cf := !t.cf }) | _ => step s op),
    ("NEG clears OF", state fun s op => match op with
      | .neg32 _ => { step s op with of := false } | _ => step s op),
    ("DEC writes CF", state fun s op => match op with
      | .dec64 d => { step s op with cf := (s.reg d == 0) } | _ => step s op),
    ("DEC clears OF", state fun s op => match op with
      | .dec64 _ => { step s op with of := false } | _ => step s op),
    ("ADD keeps CF", state fun s op => match op with
      | .add64 .. => { step s op with cf := s.cf } | _ => step s op),
    ("ADD sets OF as SUB does", state fun s op => match op with
      | .add64 d a => { step s op with
          of := (s.reg d).msb != (s.reg a).msb && (step s op).sf != (s.reg d).msb }
      | _ => step s op),
    ("PF counts all bits", state fun s op => match op with
      | .add64 d _ =>
        let y := (step s op).reg d
        let odd := (List.range 64).foldl (fun b i => b != y.getLsbD i) false
        { step s op with pf := !odd }
      | _ => step s op),
    ("PUSH writes at the old RSP", state fun s op => match op with
      | .push64 a => (s.putGPR rsp (s.reg rsp - 8)).putMem (writeQ s.mem (s.reg rsp).toNat (s.reg a))
      | _ => step s op),
    ("POP leaves RSP", state fun s op => match op with
      | .pop64 _ => (step s op).putGPR rsp (s.reg rsp) | _ => step s op),
    ("VPDPBUSD saturates", state fun s op => match op with
      | .vpdpbusd d _ _ a b => s.putZMM d fun i =>
        let sum := (s.zmm d i).toInt +
          (BitVec.toInt (dpbusdLane 0 (s.zmm a i) (evalVecSrc s b i)))
        BitVec.ofInt 32 (max (-2^31) (min (2^31 - 1) sum))
      | _ => step s op),
    ("VPDPBUSD takes the bytes of both operands with a sign", state fun s op => match op with
      | .vpdpbusd d _ _ a b => s.putZMM d fun i => s.zmm d i + BitVec.ofInt 32 (((List.range 4).map
          fun j => sByte32 (s.zmm a i) j * sByte32 (evalVecSrc s b i) j).foldl (· + ·) 0)
      | _ => step s op),
    ("VPDPBUSD takes the signed bytes from the other operand", state fun s op => match op with
      | .vpdpbusd d _ _ a b => s.putZMM d fun i => dpbusdLane (s.zmm d i) (evalVecSrc s b i) (s.zmm a i)
      | _ => step s op),
    ("{1to16} takes 16 words", state fun s op => match op with
      | .vpdpbusd d k z a (.bcst32 m) => step s (.vpdpbusd d k z a (.mem m))
      | .vfp32 f d k z a (.bcst32 m) => step s (.vfp32 f d k z a (.mem m))
      | _ => step s op),
    ("VPANDQ is VPXORQ", state fun s op => match op with
      | .vint64 _ d k z a b => step s (.vint64 .bxor d k z a b) | _ => step s op),
    ("VPADDD carries into the next lane", state fun s op => match op with
      | .vint32 _ d k z a b => step s (.vint64 .add d k z a b) | _ => step s op),
    ("VPBROADCASTD takes the upper half", state fun s op => match op with
      | .vpbcast32GPR d _ _ a => s.putZMM d fun _ => (s.reg a >>> 32).setWidth 32
      | _ => step s op),
    ("VFMADD231PS rounds the product", state fun s op => match op with
      | .vfma32 _ d _ _ a b => s.putZMM d fun i =>
        FloatOps.add32 (FloatOps.mul32 (s.zmm a i) (evalVecSrc s b i)) (s.zmm d i)
      | _ => step s op),
    ("VCVTDQ2PS rounds to zero", state fun s op => match op with
      | .vcvtdq2ps _ d k z b => step s (.vcvtdq2ps .rz d k z b) | _ => step s op),
    ("a store of VMOVUPS needs alignment", step, fun s op => match op with
      | .vmovStore32 a .. => right.2 s op && decide ((evalAddr s a).toNat % 64 = 0)
      | _ => right.2 s op),
    ("VMOVUPS stores the halves of a word in the other order", state fun s op => match op with
      | .vmovStore32 a _ z => s.putMem (writeZMM s.mem (evalAddr s a).toNat fun i =>
          (s.zmm z i).rotateLeft 16)
      | _ => step s op),
    ("VZEROUPPER clears ZMM16 to ZMM31", state fun s op => match op with
      | .vzeroupper => { s with zmm := fun z i => if i.val < 4 then s.zmm z i else 0 }
      | _ => step s op),
    ("VZEROUPPER clears the low 128 bits", state fun s op => match op with
      | .vzeroupper => { s with zmm := fun z i => if z.val < 16 then 0 else s.zmm z i }
      | _ => step s op),
    ("LEA gives 32 bits", state fun s op => match op with
      | .lea d a => s.putGPR d ((evalAddr s a).setWidth 32 |>.setWidth 64) | _ => step s op),
    ("MOV r32, imm32 keeps the upper half", state fun s op => match op with
      | .movImm32 d _ => high s (step s op) d | _ => step s op),
    ("XOR r32 keeps the upper half", state fun s op => match op with
      | .xor32 d _ => high s (step s op) d | _ => step s op),
    ("TEST keeps CF", state fun s op => match op with
      | .test64 .. => { step s op with cf := s.cf } | _ => step s op),
    ("SHL r64 takes CF from the next bit", state fun s op => match op with
      | .shlImm64 d n => { step s op with cf := (s.reg d).getLsbD (63 - n % 64) }
      | _ => step s op),
    ("MOV r64 copies 32 bits", state fun s op => match op with
      | .mov64 d a => s.putGPR d ((s.reg a).setWidth 32 |>.setWidth 64) | _ => step s op),
    ("ADD r64, imm sets the flags of the operand", state fun s op => match op with
      | .addImm64 d _ => { step s op with zf := s.reg d == 0 } | _ => step s op)]

/-! Reading -/

def hexNat (s : String) : Option Nat := s.foldl (fun n c => do
  let n ← n
  if c.isDigit then return 16*n + (c.toNat - '0'.toNat)
  if 'a' ≤ c ∧ c ≤ 'f' then return 16*n + (c.toNat - 'a'.toNat + 10)
  none) (if s.isEmpty then none else some 0)

def hexCode : List Char → Option Code
  | [] => some []
  | a :: b :: u => return BitVec.ofNat 8 (← hexNat (String.ofList [a, b])) :: (← hexCode u)
  | _ => none

def changes (w : Array UInt64) (s : String) : Option (Array UInt64) :=
  if s = "-" then some w else
  (s.splitOn ",").foldlM (init := w) fun w e => do
    let [n, v] := e.splitOn "=" | none
    let n ← n.toNat?
    guard (n < words)
    return w.set! n (.ofNat (← hexNat v))

/-- The only instruction of a function that then returns. -/
def decode (s : String) : Option Instr := do
  let ([op], .ret) ← decodeAt ((← hexCode s.toList) ++ [0xc3]) 0 | none
  return op

structure Case where
  text : String
  op : Instr
  start : Array UInt64
  /-- Nothing for a fault. -/
  stop : Option (Array UInt64)

def parse (line : String) : Option Case := do
  let [ins, seed, input, sum, result] := line.splitOn " " | none
  let op ← decode ins
  let seed ← hexNat seed
  let w := (Array.range words).map fun k => word (.ofNat seed) (.ofNat k)
  let w ← changes (w.modify flags (· &&& 31)) input
  guard ((← hexNat sum) = (w.foldl (fun s v => mix (s ^^^ v)) 0).toNat)
  if result = "fault" then return ⟨line, op, w, none⟩
  return ⟨line, op, w, some (← changes w result)⟩

/-- SHL leaves OF undefined. -/
def open? : Instr → Bool
  | .shlImm32 _ n => n != 1
  | .shlImm64 _ n => n % 64 != 1
  | _ => false

/-- The rule gives what the CPU did. -/
def Case.agrees (c : Case) (r : Rule) : Bool := Id.run do
  let s := machine c.start
  let some stop := c.stop | return !r.2 s c.op
  if !r.2 s c.op then return false
  let t := r.1 s c.op
  let mut out := dump t
  if open? c.op then out := out.modify flags fun f => (f &&& 23) ||| (stop[flags]! &&& 8)
  let around := (List.range 64).all fun i =>
    t.mem (place - 1 - i) == 0 && t.mem (place + 8*window + i) == 0
  return out == stop && around

def main (args : List String) : IO Unit := do
  let [records, refused] := args | throw <| .userError "usage: X86Zmm RECORDS REFUSED"
  let mut cases := #[]
  for line in ← IO.FS.lines records do
    if line.startsWith "#" then continue
    let some c := parse line | throw <| .userError s!"cannot read or decode: {line}"
    cases := cases.push c
  for c in cases do
    if (allowed (machine c.start) c.op).isNone then throw <| .userError s!"no rule: {c.text}"
    unless c.agrees right do throw <| .userError s!"MISMATCH {repr c.op}: {c.text}"
  let mut none' := 0
  for line in ← IO.FS.lines refused do
    if line.startsWith "#" then continue
    if let some op := decode line then throw <| .userError s!"{line} decodes to {repr op}"
    if (hexCode line.toList).isNone then throw <| .userError s!"not hex: {line}"
    none' := none' + 1
  for (name, rule) in planted do
    let found := (cases.filter fun c => !c.agrees rule).size
    if found = 0 then throw <| .userError s!"not found: {name}"
    IO.println s!"planted, found by {found} records: {name}"
  let faults := (cases.filter (·.stop.isNone)).size
  let free := (cases.filter fun c => c.stop.isSome && open? c.op).size
  IO.println s!"x86-zmm: {cases.size} records match the model, {faults} of them faults, \
    {free} without OF; {none'} codes refused; {planted.length} wrong rules found"
