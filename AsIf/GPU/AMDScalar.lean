import AsIf.GPU.AMDCode

namespace AsIf.GPU.AMD

/-!
The scalar data visible to this wave consists of two 16-byte raw
descriptors. The table is immutable during dispatch and disjoint from
both data ranges. GPU addresses here are the low 48 bits. The ISA
projection admits only the observed 32-bit descriptor address space.
-/

structure Descriptor where
  lo : Word
  hi : Word
  bytes : Word
  control : Word
  deriving DecidableEq

def Descriptor.words (r : Descriptor) : List Nat :=
  [r.lo.toNat, r.hi.toNat, r.bytes.toNat, r.control.toNat]

/-- Zero stride, no swizzle, R32_FLOAT, resource level 1 and raw OOB.
The untyped dword operations do not perform a format conversion. -/
def raw (base bytes : Nat) : Descriptor :=
  ⟨BitVec.ofNat 32 base, BitVec.ofNat 32 (base / 2^32), BitVec.ofNat 32 bytes, 0x31016fac⟩

structure Table where
  low : Word
  source : Descriptor
  destination : Descriptor
  deriving DecidableEq

def Table.base (t : Table) := 0x800000000000 + t.low.toNat
def Table.words (t : Table) := t.source.words ++ t.destination.words

def table (d : Layout) (low : Word) : Table :=
  ⟨low, raw d.src d.srcBytes, raw d.dst d.dstBytes⟩

structure Bound (d : Layout) (t : Table) : Prop where
  aligned : t.base % 4 = 0
  room : t.low.toNat + 32 ≤ 2^32
  input : t.base + 32 ≤ d.src ∨ d.src + d.srcBytes ≤ t.base
  output : t.base + 32 ≤ d.dst ∨ d.dst + d.dstBytes ≤ t.base
  source : t.source = raw d.src d.srcBytes
  destination : t.destination = raw d.dst d.dstBytes

theorem Bound.same {d : Layout} {t : Table} (h : Bound d t) : t = table d t.low := by
  rw [table, ← h.source, ← h.destination]

/-- In addition to the hardware's offset check, insist the whole dword
is accessible. There is no reliance on out-of-bounds load values. -/
def address (r : Descriptor) (offset : Word) : Option Nat :=
  if r.hi.toNat < 65536 ∧ r.control = 0x31016fac ∧ offset.toNat % 4 = 0 ∧
     offset.toNat + 4 ≤ r.bytes.toNat then
    some (r.lo.toNat + r.hi.toNat*2^32 + offset.toNat)
  else none

theorem address_raw {base bytes i : Nat} (endAddr : base + bytes ≤ 2^48)
    (size : bytes < 2^31) (hi : 4*i + 4 ≤ bytes) :
    address (raw base bytes) (BitVec.ofNat 32 (4*i)) = some (base + 4*i) := by
  simp only [address, raw, BitVec.toNat_ofNat]
  split
  · congr 1; omega
  · rename_i bad
    exfalso
    exact bad ⟨by omega, trivial, by omega, by omega⟩

abbrev Regs := Nat → Option Word

def put (r : Regs) (i : Nat) (x : Word) : Regs :=
  fun j => if j = i then some x else r j

def put4 (r : Regs) (i : Nat) (x : Descriptor) : Regs :=
  put (put (put (put r i x.lo) (i+1) x.hi) (i+2) x.bytes) (i+3) x.control

def get4 (r : Regs) (i : Nat) : Option Descriptor := do
  return ⟨← r i, ← r (i+1), ← r (i+2), ← r (i+3)⟩

structure Scalar where
  reg : Regs
  smem : Option (Nat × Descriptor) := none

/-- S_LOAD_DWORDX4 reads its base before reserving the destination.
An operand still waiting on LGKM is unavailable; a second concurrent
request is outside this fragment. -/
def issue (t : Table) (s : Scalar) (dst base offset : Nat) : Option Scalar := do
  guard s.smem.isNone
  let lo ← s.reg base
  let hi ← s.reg (base+1)
  guard (lo = t.low ∧ hi = 0xffff8000)
  let x ← match offset with
    | 0 => some t.source
    | 16 => some t.destination
    | _ => none
  let blocked := fun j => if dst ≤ j ∧ j < dst+4 then none else s.reg j
  return ⟨blocked, some (dst, x)⟩

def waitS (s : Scalar) : Scalar :=
  match s.smem with
  | some (i, r) => ⟨put4 s.reg i r, none⟩
  | none => s

def scalar (t : Table) (s : Scalar) : Op → Option Scalar
  | .sload dst base offset => issue t s dst base offset
  | .swait => some (waitS s)
  | .smov dst src => do
    let v ← s.reg src
    return { s with reg := put s.reg dst v }
  | .smovk dst imm =>
    let v := BitVec.ofNat 32 (if imm < 0x8000 then imm else 0xffff0000 + imm)
    some { s with reg := put s.reg dst v }
  | .sshr dst src amount => do
    let v ← s.reg src
    return { s with reg := put s.reg dst (v >>> amount) }
  | _ => none

abbrev Lane := Fin 64

structure Wave where
  s : Scalar
  v0 : Lane → Word
  exec : Lane → Bool

/-- RADV compute ABI for these shader arguments. RADV reserves s0:s1;
s2 gives the descriptor table pointer, s3 the workgroup X coordinate,
v0 the local X coordinate. The other initial registers are unreadable. -/
def initial (t : Table) (group : Nat) : Wave :=
  ⟨⟨put (put (fun _ => none) 2 t.low) 3 (BitVec.ofNat 32 group), none⟩,
   fun l => BitVec.ofNat 32 l.val, fun _ => true⟩

/-- The entry can change EXEC using all 64 lanes before the branch.
Only v0 is used here; the other VGPRs are first defined in the body. -/
def enter (t : Table) : List Op → Wave → Option Wave
  | [], w => some w
  | .vshlAdd 0 src amount 0 :: rest, w => do
    let a ← w.s.reg src
    enter t rest { w with v0 := fun l => if w.exec l then (a <<< amount) + w.v0 l else w.v0 l }
  | .cmpx src 0 :: rest, w => do
    let a ← w.s.reg src
    enter t rest { w with exec := fun l => w.exec l && decide (a.toNat > (w.v0 l).toNat) }
  | op :: rest, w => do
    let s ← scalar t w.s op
    enter t rest { w with s }

def anyActive (w : Wave) : Bool := (List.finRange 64).any w.exec

theorem active {w : Wave} {l : Lane} (yes : w.exec l = true) : anyActive w = true := by
  exact List.any_eq_true.mpr ⟨l, List.mem_finRange l, yes⟩

end AsIf.GPU.AMD
