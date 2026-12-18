import AsIf.GPU.Convert

/-!
Partial instruction decoder for RDNA 2 (gfx1036, wave64).
Byte ordering is in `wordsLE`. Unsupported modifiers and addressing
modes are rejected. The only supported transfer of control is a forward
EXECZ branch to the unique final `s_endpgm`. The instruction immediately
after the branch starts the body. No branches in the body.
-/

namespace AsIf.GPU.AMD

inductive Op where
  | smov (dst src : Nat)
  | smovk (dst imm : Nat)
  | sload (dst base offset : Nat)
  | swait
  | sshr (dst src amount : Nat)
  | vshlAdd (dst scalar amount src : Nat)
  | cmpx (scalar src : Nat)
  | branch (skip : Nat)
  | vshl (dst amount src : Nat)
  | load (data address resource : Nat)
  | vwait
  | highAnd (dst imm src : Nat)
  | highOr (dst imm src : Nat)
  | add3 (dst first imm last : Nat)
  | mask (dst imm src : Nat)
  | cmp (imm src : Nat)
  | choose (dst high whole : Nat)
  | store (data address resource : Nat)
  | halt
  deriving DecidableEq, Repr

structure Program where
  entry : List Op
  body : List Op
  deriving DecidableEq, Repr

private def field (w start width : Nat) := w / 2^start % 2^width

/-- Inline constants [0,64] use source encodings 128..192. The shift
instructions here accept only amounts below 32. Vector sources in
unified fields use encodings 256..511. -/
def next : List Nat → Option (Op × List Nat)
  | [] => none
  | w::tail => do
    let sd := field w 16 7
    let a := field w 0 8
    let b := field w 8 8
    let vd := field w 17 8
    let vx := field w 0 9
    let vy := field w 9 8
    let imm := w % 65536
    if w = 0xbe800300 + sd*65536 + a && a < 8 && sd < 8 then
      return (.smov sd a, tail)
    if w = 0xb0000000 + sd*65536 + imm && sd < 8 then
      return (.smovk sd imm, tail)
    if w = 0xbf8cc07f then return (.swait, tail)
    if w = 0xbf8c3f70 then return (.vwait, tail)
    if w = 0x90000000 + sd*65536 + b*256 + a && sd < 8 && a < 8 && 128 ≤ b && b < 160 then
      return (.sshr sd a (b-128), tail)
    if w = 0x7da80000 + vy*512 + vx && vx < 8 then return (.cmpx vx vy, tail)
    if w = 0xbf880000 + imm && imm < 32768 then return (.branch imm, tail)
    if w = 0x34000000 + vd*131072 + vy*512 + vx && 128 ≤ vx && vx < 160 then
      return (.vshl vd (vx-128) vy, tail)
    if w = 0xbf810000 then return (.halt, tail)
    let u::rest := tail | none
    -- SMEM, 32-byte register file fragment s0..s7, signed offset
    -- restricted to a nonnegative immediate. S_OFFSET is null.
    let base := w % 64
    let dst := field w 6 7
    if w = 0xf4080000 + dst*64 + base && dst % 4 = 0 && dst ≤ 4 && base < 4 &&
       0xfa000000 ≤ u && u < 0xfa100000 then
      return (.sload dst (base*2) (u-0xfa000000), rest)
    -- MUBUF, offen only, no cache flags, zero immediate and inline
    -- zero SOFFSET. The resource index is in groups of four SGPRs.
    if w = 0xe0301000 || w = 0xe0701000 then
      let index := field u 16 5
      let data := field u 8 8
      let offset := u % 256
      guard (u = 0x80000000 + index*65536 + data*256 + offset ∧ index < 2)
      let op := if w = 0xe0301000 then Op.load else Op.store
      return (op data offset (index*4), rest)
    -- VOP3, all modifiers disabled, with a literal second source for ADD3.
    let s0 := field u 0 9
    let s1 := field u 9 9
    let s2 := field u 18 9
    if w = 0xd7460000 + a && u < 2^27 && s0 < 8 && 128 ≤ s1 && s1 < 160 && 256 ≤ s2 then
      return (.vshlAdd a s0 (s1-128) (s2-256), rest)
    if w = 0xd76d0000 + a && u < 2^27 && 256 ≤ s0 && s1 = 255 && 256 ≤ s2 then
      let lit::more := rest | none
      return (.add3 a (s0-256) lit (s2-256), more)
    -- VOP2 SDWA. 249 denotes the SDWA operand word. Unsigned
    -- WORD_1 selects bits 31:16, DWORD selects all 32 bits.
    let src := u % 256
    if vx = 249 && u = 0x05860600 + src && 128 ≤ src && src ≤ 192 then
      if w / 2^25 = 27 then return (.highAnd vd (src-128) vy, rest)
      if w / 2^25 = 28 then return (.highOr vd (src-128) vy, rest)
    if vx = 249 && w / 2^25 = 1 && u = 0x06050600 + src then
      return (.choose vd src vy, rest)
    if vx = 255 && w / 2^25 = 27 then return (.mask vd u vy, rest)
    if w = 0x7d8200ff + vy*512 then return (.cmp u vy, rest)
    none

private def straight : Nat → List Nat → Option (List Op)
  | 0, _ => none
  | fuel+1, words => do
    let (op, rest) ← next words
    match op with
    | .halt => if rest.isEmpty then some [] else none
    | .branch _ => none
    | _ => return op :: (← straight fuel rest)

private def untilBranch : Nat → List Nat → Option Program
  | 0, _ => none
  | fuel+1, words => do
    let (op, rest) ← next words
    match op with
    | .halt => none
    | .branch skip =>
      -- SIMM16 is a signed dword displacement relative to the next
      -- instruction. Consume the fallthrough as well as the target.
      guard (rest.length = skip+1 ∧ rest.drop skip = [0xbf810000])
      return ⟨[], ← straight fuel rest⟩
    | _ =>
      let p ← untilBranch fuel rest
      return { p with entry := op :: p.entry }

def decode (words : List Nat) : Option Program := do
  guard (words.all (· < 2^32))
  untilBranch words.length words

def program : Program :=
  ⟨[.smov 0 3, .smovk 3 0x8000, .sload 4 2 0, .vshlAdd 0 0 6 0, .swait,
    .sshr 1 6 2, .cmpx 1 0],
   [.sload 0 2 16, .vshl 0 2 0, .load 1 0 4, .vwait,
    .highAnd 2 1 1, .highOr 3 64 1, .add3 2 2 0x7fff 1,
    .mask 1 0x7fffffff 1, .cmp 0x7f800000 1, .choose 2 2 3,
    .swait, .store 2 0 0]⟩

def image : List Nat :=
  [0xbe800303, 0xb0038000, 0xf4080101, 0xfa000000, 0xd7460000, 0x04010c00,
   0xbf8cc07f, 0x90018206, 0x7da80001, 0xbf880016, 0xf4080001, 0xfa000010,
   0x34000082, 0xe0301000, 0x80010100, 0xbf8c3f70, 0x360402f9, 0x05860681,
   0x380602f9, 0x058606c0, 0xd76d0002, 0x0405ff02, 0x00007fff, 0x360202ff,
   0x7fffffff, 0x7d8202ff, 0x7f800000, 0x020406f9, 0x06050602, 0xbf8cc07f,
   0xe0701000, 0x80000200, 0xbf810000]

set_option maxRecDepth 4096 in
theorem decoded : decode image = some program := by decide +kernel

end AsIf.GPU.AMD
