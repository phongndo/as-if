import AsIf.Float.IEEE754
import AsIf.X86.Core

/-!
The AArch64 and Advanced SIMD subset used by the NEON leaves: 32 integer
registers, 32 vector registers viewed as four binary32 lanes, the Z flag,
byte-addressed little-endian memory and a decoder for fixed 32-bit words.

Arithmetic rounds to nearest even and keeps subnormals. FPCR is part of the
state together with a proof that it selects that mode (`State.nearest`), so
every theorem about a `State` applies only while FPCR.RMode, FZ, AH and FIZ
are zero. No modeled instruction writes FPCR.

Every arithmetic NaN result is the default NaN `0x7fc00000`. Hardware does
that for NaN operands only when FPCR.DN is set. With DN clear it propagates
an operand NaN, so the modeled bits then apply only to lanes where no
arithmetic instruction receives a NaN.

Not modeled: faults, alignment, SP (index 31 is an ordinary register),
exception flags and traps.
-/

namespace AsIf.AArch64.ISA

open AsIf AsIf.Fused AsIf.Ordered

abbrev Byte := BitVec 8
abbrev DWord := BitVec 32
abbrev QWord := BitVec 64
abbrev XReg := Fin 32
abbrev VReg := Fin 32
abbrev Vec4 := Fin 4 → DWord
abbrev Memory := Nat → Byte

/-- ARMv8-A default binary32 quiet NaN (`0x7fc00000`). -/
def qnan32 : Nat := 0x7fc00000

def readD (m : Memory) (a : Nat) : DWord :=
  BitVec.ofNat 32 (
    (m a).toNat +
    256 * ((m (a + 1)).toNat +
    256 * ((m (a + 2)).toNat +
    256 * (m (a + 3)).toNat)))

def writeD (m : Memory) (a : Nat) (v : DWord) : Memory :=
  fun p =>
    if p = a then BitVec.ofNat 8 v.toNat
    else if p = a + 1 then BitVec.ofNat 8 (v.toNat / 256)
    else if p = a + 2 then BitVec.ofNat 8 (v.toNat / 65536)
    else if p = a + 3 then BitVec.ofNat 8 (v.toNat / 16777216)
    else m p

def loadVec4 (m : Memory) (base : Nat) : Vec4 :=
  fun i => readD m (base + 4 * i.val)

def storeVec4 (m : Memory) (base : Nat) (v : Vec4) : Memory :=
  let m0 := writeD m base (v ⟨0, by decide⟩)
  let m1 := writeD m0 (base + 4) (v ⟨1, by decide⟩)
  let m2 := writeD m1 (base + 8) (v ⟨2, by decide⟩)
  writeD m2 (base + 12) (v ⟨3, by decide⟩)

theorem readD_writeD_same (m : Memory) (a : Nat) (v : DWord) :
    readD (writeD m a v) a = v := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 32 := v.isLt
  simp only [readD, writeD, ↓reduceIte,
    show a + 1 ≠ a by omega, show a + 2 ≠ a by omega, show a + 3 ≠ a by omega,
    show a + 2 ≠ a + 1 by omega, show a + 3 ≠ a + 1 by omega, show a + 3 ≠ a + 2 by omega,
    BitVec.toNat_ofNat]
  omega

theorem readD_writeD_disjoint (m : Memory) {a b : Nat} (v : DWord)
    (h : a + 4 ≤ b ∨ b + 4 ≤ a) : readD (writeD m a v) b = readD m b := by
  simp only [readD, writeD]
  have h0 : b ≠ a ∧ b ≠ a + 1 ∧ b ≠ a + 2 ∧ b ≠ a + 3 := by omega
  have h1 : b + 1 ≠ a ∧ b + 1 ≠ a + 1 ∧ b + 1 ≠ a + 2 ∧ b + 1 ≠ a + 3 := by omega
  have h2 : b + 2 ≠ a ∧ b + 2 ≠ a + 1 ∧ b + 2 ≠ a + 2 ∧ b + 2 ≠ a + 3 := by omega
  have h3 : b + 3 ≠ a ∧ b + 3 ≠ a + 1 ∧ b + 3 ≠ a + 2 ∧ b + 3 ≠ a + 3 := by omega
  simp [h0, h1, h2, h3]

theorem loadVec4_storeVec4_same (m : Memory) (base : Nat) (v : Vec4) (i : Fin 4) :
    loadVec4 (storeVec4 m base v) base i = v i := by
  match i with
  | ⟨0, _⟩ =>
    simp only [loadVec4, storeVec4]
    rw [readD_writeD_disjoint _ _ (by omega), readD_writeD_disjoint _ _ (by omega),
        readD_writeD_disjoint _ _ (by omega), show base + 4 * 0 = base by omega,
        readD_writeD_same]
  | ⟨1, _⟩ =>
    simp only [loadVec4, storeVec4]
    rw [readD_writeD_disjoint _ _ (by omega), readD_writeD_disjoint _ _ (by omega),
        show base + 4 * 1 = base + 4 by omega, readD_writeD_same]
  | ⟨2, _⟩ =>
    simp only [loadVec4, storeVec4]
    rw [readD_writeD_disjoint _ _ (by omega), show base + 4 * 2 = base + 8 by omega,
        readD_writeD_same]
  | ⟨3, _⟩ =>
    simp only [loadVec4, storeVec4, show base + 4 * 3 = base + 12 by omega, readD_writeD_same]

theorem loadVec4_storeVec4_disjoint (m : Memory) {a b : Nat} (v : Vec4)
    (h : a + 16 ≤ b ∨ b + 16 ≤ a) (i : Fin 4) :
    loadVec4 (storeVec4 m a v) b i = loadVec4 m b i := by
  have hi : i.val < 4 := i.isLt
  simp only [loadVec4, storeVec4]
  rw [readD_writeD_disjoint _ _ (by omega), readD_writeD_disjoint _ _ (by omega),
      readD_writeD_disjoint _ _ (by omega), readD_writeD_disjoint _ _ (by omega)]

/-- Exact FP32 NEON lane helpers grounded in `AsIf.Float.IEEE754` / `AsIf.Fused` / `AsIf.Ordered`. -/
def fabs32 (x : DWord) : DWord := x &&& BitVec.ofNat 32 0x7fffffff
def fneg32 (x : DWord) : DWord := x ^^^ BitVec.ofNat 32 0x80000000

def fadd32 (a b : DWord) : DWord :=
  BitVec.ofNat 32 (Fused.write .binary32 .nearest qnan32
    (((read .binary32 a.toNat).add .nearest (read .binary32 b.toNat)).scale Format.binary32.q))

def fsub32 (a b : DWord) : DWord :=
  BitVec.ofNat 32 (Fused.write .binary32 .nearest qnan32
    (((read .binary32 a.toNat).add .nearest (read .binary32 (fneg32 b).toNat)).scale Format.binary32.q))

def fmul32 (a b : DWord) : DWord :=
  BitVec.ofNat 32 (Fused.write .binary32 .nearest qnan32
    ((read .binary32 a.toNat).mul (read .binary32 b.toNat)))

def fdiv32 (a b : DWord) : DWord :=
  BitVec.ofNat 32 (Division.divide .binary32 qnan32 a.toNat b.toNat)

def fsqrt32 (a : DWord) : DWord :=
  let f := Format.binary32
  let m := a.toNat % f.sign
  let neg := f.sign ≤ a.toNat
  BitVec.ofNat 32 (
    if f.inf < m then qnan32
    else if m = 0 then a.toNat
    else if neg then qnan32
    else if m = f.inf then f.inf
    else Grid.root f.n f.q m f.last)

def fma32 (a b c : DWord) : DWord :=
  BitVec.ofNat 32 (Fused.fma .binary32 .nearest qnan32
    (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat))

def mask32 (b : Bool) : DWord := if b then BitVec.ofNat 32 0xffffffff else 0

def fcmgt32 (a b : DWord) : DWord := mask32 (Ordered.ordLt .binary32 b.toNat a.toNat)
def fcmge32 (a b : DWord) : DWord := mask32 (Ordered.ordLe .binary32 b.toNat a.toNat)
def fcmltZero32 (a : DWord) : DWord := mask32 (Ordered.ordLt .binary32 a.toNat 0)

/-- Signed 8-bit byte lane `k ∈ {0,1,2,3}` extracted from a 32-bit word (`[-128, 127]`). -/
def sbyteLane (w : DWord) (k : Nat) : Int :=
  let b := (w.toNat / 2 ^ (8 * k)) % 256
  if b < 128 then (b : Int) else (b : Int) - 256

/-- ARMv8.4-A `SDOT` 32-bit lane semantics: `acc + ∑_{k=0}^3 s8(a[k]) * s8(b[k]) (mod 2^32)`. -/
def sdotLane (acc a b : DWord) : DWord :=
  let dot : Int :=
    sbyteLane a 0 * sbyteLane b 0 +
    sbyteLane a 1 * sbyteLane b 1 +
    sbyteLane a 2 * sbyteLane b 2 +
    sbyteLane a 3 * sbyteLane b 3
  acc + BitVec.ofInt 32 dot

/-- ARMv8-A / NEON instruction AST. -/
inductive Instr where
  | dup4s (vd vn : VReg)
  | movi4sZero (vd : VReg)
  | ldrQ (vt : VReg) (xn : XReg)
  | ldrQ16 (vt : VReg) (xn : XReg)
  | strQ (vt : VReg) (xn : XReg)
  | strQ16 (vt : VReg) (xn : XReg)
  | strQ32 (vt : VReg) (xn : XReg)
  | strQ48 (vt : VReg) (xn : XReg)
  | sdot4s (vd vn vm : VReg)
  | fabs4s (vd vn : VReg)
  | fcmgt4s (vd vn vm : VReg)
  | fcmge4s (vd vn vm : VReg)
  | fcmlt4sZero (vd vn : VReg)
  | and16b (vd vn vm : VReg)
  | orr16b (vd vn vm : VReg)
  | fmla4s (vd vn vm : VReg)
  | fadd4s (vd vn vm : VReg)
  | fsub4s (vd vn vm : VReg)
  | fmul4s (vd vn vm : VReg)
  | fdiv4s (vd vn vm : VReg)
  | fsqrt4s (vd vn : VReg)
  | fneg4s (vd vn : VReg)
  | ldrQPost16 (vt : VReg) (xn : XReg)
  | strQPost16 (vt : VReg) (xn : XReg)
  | subsX1 (xd xn : XReg)
  | ret
  deriving DecidableEq, Repr

/-- Block terminators for arbitrary-`n` AArch64 control-flow graphs (`decodeAt` / `Run`). -/
inductive Term where
  | ret
  | cbz (xt : XReg) (taken fall : Nat)
  | bne (taken fall : Nat)
  deriving DecidableEq, Repr

private def field (w start width : Nat) : Nat := w / 2 ^ start % 2 ^ width
private def mkV (n : Nat) : VReg := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
private def mkX (n : Nat) : XReg := ⟨n % 32, Nat.mod_lt _ (by decide)⟩

/-- Exact 32-bit ARMv8-A / Advanced SIMD instruction decoder. -/
def decodeWord (w : Nat) : Option Instr :=
  let rd := field w 0 5
  let rn := field w 5 5
  let rm := field w 16 5
  if w = 0xd65f03c0 then some .ret
  else if w = 0x4f000400 + rd then some (.movi4sZero (mkV rd))
  else if w = 0x4e040400 + rn * 32 + rd then some (.dup4s (mkV rd) (mkV rn))
  else if w = 0x3dc00000 + rn * 32 + rd then some (.ldrQ (mkV rd) (mkX rn))
  else if w = 0x3dc00400 + rn * 32 + rd then some (.ldrQ16 (mkV rd) (mkX rn))
  else if w = 0x3d800000 + rn * 32 + rd then some (.strQ (mkV rd) (mkX rn))
  else if w = 0x3d800400 + rn * 32 + rd then some (.strQ16 (mkV rd) (mkX rn))
  else if w = 0x3d800800 + rn * 32 + rd then some (.strQ32 (mkV rd) (mkX rn))
  else if w = 0x3d800c00 + rn * 32 + rd then some (.strQ48 (mkV rd) (mkX rn))
  else if w = 0x4e809400 + rm * 65536 + rn * 32 + rd then some (.sdot4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x4ea0f800 + rn * 32 + rd then some (.fabs4s (mkV rd) (mkV rn))
  else if w = 0x4ea0e800 + rn * 32 + rd then some (.fcmlt4sZero (mkV rd) (mkV rn))
  else if w = 0x6ea0e400 + rm * 65536 + rn * 32 + rd then some (.fcmgt4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x6e20e400 + rm * 65536 + rn * 32 + rd then some (.fcmge4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x4e201c00 + rm * 65536 + rn * 32 + rd then some (.and16b (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x4ea01c00 + rm * 65536 + rn * 32 + rd then some (.orr16b (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x4e20cc00 + rm * 65536 + rn * 32 + rd then some (.fmla4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x4e20d400 + rm * 65536 + rn * 32 + rd then some (.fadd4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x4ea0d400 + rm * 65536 + rn * 32 + rd then some (.fsub4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x6e20dc00 + rm * 65536 + rn * 32 + rd then some (.fmul4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x6e20fc00 + rm * 65536 + rn * 32 + rd then some (.fdiv4s (mkV rd) (mkV rn) (mkV rm))
  else if w = 0x6ea1f800 + rn * 32 + rd then some (.fsqrt4s (mkV rd) (mkV rn))
  else if w = 0x6ea0f800 + rn * 32 + rd then some (.fneg4s (mkV rd) (mkV rn))
  else if w = 0x3cc10400 + rn * 32 + rd then some (.ldrQPost16 (mkV rd) (mkX rn))
  else if w = 0x3c810400 + rn * 32 + rd then some (.strQPost16 (mkV rd) (mkX rn))
  else if w = 0xf1000400 + rn * 32 + rd then some (.subsX1 (mkX rd) (mkX rn))
  else none

def readWordAt (bs : List Byte) (off : Nat) : Option Nat :=
  match bs.drop off with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    some (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
  | _ => none

private def signExt19 (imm19 : Nat) : Int :=
  if imm19 < 262144 then (imm19 : Int) else (imm19 : Int) - 524288

def decodeTermAt (w off : Nat) : Option Term :=
  if w = 0xd65f03c0 then some .ret
  else if w / 0x1000000 = 0xb4 then
    let rt := field w 0 5
    let imm19 := field w 5 19
    let target : Int := (off : Int) + 4 * signExt19 imm19
    if 0 ≤ target then some (.cbz (mkX rt) target.toNat (off + 4)) else none
  else if w / 0x1000000 = 0x54 ∧ w % 32 = 1 then
    let imm19 := field w 5 19
    let target : Int := (off : Int) + 4 * signExt19 imm19
    if 0 ≤ target then some (.bne target.toNat (off + 4)) else none
  else none

def decodeBlockFuel : Nat → List Byte → Nat → Option (List Instr × Term)
  | 0, _, _ => none
  | fuel + 1, bs, off => do
    let w ← readWordAt bs off
    match decodeTermAt w off with
    | some t => some ([], t)
    | none =>
      let op ← decodeWord w
      let (ops, t) ← decodeBlockFuel fuel bs (off + 4)
      some (op :: ops, t)

def decodeAt (bs : List Byte) (off : Nat) : Option (List Instr × Term) :=
  decodeBlockFuel (bs.length + 1) bs off

def decodeBytes : List Byte → Option (List Instr)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest => do
    let w := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
    let op ← decodeWord w
    let more ← decodeBytes rest
    return op :: more
  | _ => none

/-- Architectural state. FPCR must have FIZ (bit 0), AH (bit 1), RMode
(bits 22 and 23) and FZ (bit 24) clear. -/
structure State where
  fpcr : QWord
  nearest : fpcr &&& 0x1c00003 = 0
  x : XReg → QWord
  v : VReg → Vec4
  mem : Memory
  zf : Bool := false

def State.setV (s : State) (r : VReg) (val : Vec4) : State :=
  { s with v := fun i => if i = r then val else s.v i }

def State.setX (s : State) (r : XReg) (val : QWord) : State :=
  { s with x := fun i => if i = r then val else s.x i }

def step (s : State) : Instr → State
  | .dup4s vd vn => s.setV vd (fun _ => s.v vn ⟨0, by decide⟩)
  | .movi4sZero vd => s.setV vd (fun _ => 0#32)
  | .ldrQ vt xn => s.setV vt (loadVec4 s.mem (s.x xn).toNat)
  | .ldrQ16 vt xn => s.setV vt (loadVec4 s.mem ((s.x xn).toNat + 16))
  | .strQ vt xn => { s with mem := storeVec4 s.mem (s.x xn).toNat (s.v vt) }
  | .strQ16 vt xn => { s with mem := storeVec4 s.mem ((s.x xn).toNat + 16) (s.v vt) }
  | .strQ32 vt xn => { s with mem := storeVec4 s.mem ((s.x xn).toNat + 32) (s.v vt) }
  | .strQ48 vt xn => { s with mem := storeVec4 s.mem ((s.x xn).toNat + 48) (s.v vt) }
  | .sdot4s vd vn vm => s.setV vd (fun i => sdotLane (s.v vd i) (s.v vn i) (s.v vm i))
  | .fabs4s vd vn => s.setV vd (fun i => fabs32 (s.v vn i))
  | .fcmgt4s vd vn vm => s.setV vd (fun i => fcmgt32 (s.v vn i) (s.v vm i))
  | .fcmge4s vd vn vm => s.setV vd (fun i => fcmge32 (s.v vn i) (s.v vm i))
  | .fcmlt4sZero vd vn => s.setV vd (fun i => fcmltZero32 (s.v vn i))
  | .and16b vd vn vm => s.setV vd (fun i => s.v vn i &&& s.v vm i)
  | .orr16b vd vn vm => s.setV vd (fun i => s.v vn i ||| s.v vm i)
  | .fmla4s vd vn vm => s.setV vd (fun i => fma32 (s.v vn i) (s.v vm i) (s.v vd i))
  | .fadd4s vd vn vm => s.setV vd (fun i => fadd32 (s.v vn i) (s.v vm i))
  | .fsub4s vd vn vm => s.setV vd (fun i => fsub32 (s.v vn i) (s.v vm i))
  | .fmul4s vd vn vm => s.setV vd (fun i => fmul32 (s.v vn i) (s.v vm i))
  | .fdiv4s vd vn vm => s.setV vd (fun i => fdiv32 (s.v vn i) (s.v vm i))
  | .fsqrt4s vd vn => s.setV vd (fun i => fsqrt32 (s.v vn i))
  | .fneg4s vd vn => s.setV vd (fun i => fneg32 (s.v vn i))
  | .ldrQPost16 vt xn =>
    let val := loadVec4 s.mem (s.x xn).toNat
    (s.setV vt val).setX xn (s.x xn + BitVec.ofNat 64 16)
  | .strQPost16 vt xn =>
    { s.setX xn (s.x xn + BitVec.ofNat 64 16) with
      mem := storeVec4 s.mem (s.x xn).toNat (s.v vt) }
  | .subsX1 xd xn =>
    let res := s.x xn - BitVec.ofNat 64 1
    { s.setX xd res with zf := (res == 0#64) }
  | .ret => s

def eval (s : State) (ops : List Instr) : State :=
  ops.foldl step s

/-- Small-step control-flow execution of decoded AArch64 machine code from byte offset `off`. -/
inductive Run (bs : List Byte) : Nat → State → State → Prop where
  | ret {off ops s} :
      decodeAt bs off = some (ops, .ret) →
      Run bs off s (eval s ops)
  | cbz {off ops xt t f s sFinal} :
      decodeAt bs off = some (ops, .cbz xt t f) →
      Run bs (if (eval s ops).x xt == 0#64 then t else f) (eval s ops) sFinal →
      Run bs off s sFinal
  | bne {off ops t f s sFinal} :
      decodeAt bs off = some (ops, .bne t f) →
      Run bs (if !(eval s ops).zf then t else f) (eval s ops) sFinal →
      Run bs off s sFinal

/-- A block holding only `ret` leaves the state unchanged. -/
theorem Run.done {bs : List Byte} {off : Nat} {s : State}
    (h : decodeAt bs off = some ([], .ret)) : Run bs off s s :=
  .ret h

end AsIf.AArch64.ISA
