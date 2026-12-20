import AsIf.Float.IEEE754
import AsIf.X86.Core

/-!
Reusable ARMv8-A (AArch64) + Advanced SIMD (NEON) formal ISA model in Lean 4.
Imports `AsIf.Float.IEEE754` and `AsIf.Ordered` verbatim — zero duplicated
floating-point definitions. Models 31× 64-bit GPRs (`X0..X30` + `SP`),
32× 128-bit NEON vector registers (`V0..V31`, viewed as 4×32-bit FP32 lanes),
byte-addressed little-endian memory, and fixed-width 32-bit instruction decoding.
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
  | fmla4s (vd vn vm : VReg)
  | ret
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
  else if w = 0x4e20cc00 + rm * 65536 + rn * 32 + rd then some (.fmla4s (mkV rd) (mkV rn) (mkV rm))
  else none

def decodeBytes : List Byte → Option (List Instr)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest => do
    let w := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
    let op ← decodeWord w
    let more ← decodeBytes rest
    return op :: more
  | _ => none

structure State where
  x : XReg → QWord
  v : VReg → Vec4
  mem : Memory

def State.setV (s : State) (r : VReg) (val : Vec4) : State :=
  { s with v := fun i => if i = r then val else s.v i }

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
  | .fmla4s vd vn vm => s.setV vd (fun i => fma32 (s.v vn i) (s.v vm i) (s.v vd i))
  | .ret => s

def eval (s : State) (ops : List Instr) : State :=
  ops.foldl step s

end AsIf.AArch64.ISA
