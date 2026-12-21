import AsIf.Float.IEEE754

/-!
The RV64GCV (RVV 1.0) subset used by the RISC-V leaves: 32 integer registers
with `x0` fixed at zero, 32 FP registers, 32 vector registers, mask values
kept in a separate bank, byte-addressed little-endian memory, and a decoder
for 32-bit words plus the compressed return.

`vlmax` counts binary32 lanes at LMUL=1 and is an arbitrary natural number,
so a theorem covers every VLEN its hypotheses allow. `vsetvli` takes the
largest legal length, `min AVL VLMAX`. The specification also permits
shorter lengths when `VLMAX < AVL < 2 * VLMAX`; `AsIf.RISCV.VectorLength`
treats those for three leaves.

Vector arithmetic uses the dynamic rounding mode. `frm` is part of the state
together with a proof that it is RNE (`State.nearest`), and no modeled
instruction writes it. Subnormals are kept and every arithmetic NaN result is
the canonical NaN, as the architecture requires.

Not modeled: faults, alignment, `vstart`, `vill`, tail and mask policy,
register groups, NaN boxing and exception flags. Lanes at or beyond `vl` are
total functions here and have no architectural meaning.
-/

namespace AsIf.RISCV.ISA

open AsIf AsIf.Fused AsIf.Ordered

abbrev Byte := BitVec 8
abbrev DWord := BitVec 32
abbrev QWord := BitVec 64
abbrev Reg := Fin 32
abbrev FReg := Fin 32
abbrev VReg := Fin 32
abbrev Memory := Nat → Byte

/-- RISC-V canonical quiet NaN for binary32 (`0x7fc00000`, RISC-V Unprivileged Spec §11.3). -/
def qnan32 : Nat := 0x7fc00000

def readD (m : Memory) (a : Nat) : DWord :=
  BitVec.ofNat 32 (
    (m a).toNat +
    256 * ((m (a + 1)).toNat +
    256 * ((m (a + 2)).toNat +
    256 * (m (a + 3)).toNat)))

/-- Store `vl` 32-bit lanes (`4 * vl` bytes) starting at `base` (`vse32.v`). -/
def storeVec32 (m : Memory) (base vl : Nat) (v : Nat → DWord) : Memory :=
  fun p =>
    if base ≤ p ∧ p < base + 4 * vl then
      let idx := (p - base) / 4
      let bo := (p - base) % 4
      BitVec.ofNat 8 ((v idx).toNat / 2 ^ (8 * bo))
    else m p

theorem readD_storeVec32_same (m : Memory) (base vl : Nat) (v : Nat → DWord)
    {i : Nat} (hi : i < vl) :
    readD (storeVec32 m base vl v) (base + 4 * i) = v i := by
  apply BitVec.eq_of_toNat_eq
  have hv : (v i).toNat < 2 ^ 32 := (v i).isLt
  have h0 : storeVec32 m base vl v (base + 4 * i) = BitVec.ofNat 8 (v i).toNat := by
    unfold storeVec32
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have hd : (base + 4 * i - base) / 4 = i := by omega
    have hm : (base + 4 * i - base) % 4 = 0 := by omega
    rw [hd, hm]; simp
  have h1 : storeVec32 m base vl v (base + 4 * i + 1) = BitVec.ofNat 8 ((v i).toNat / 256) := by
    unfold storeVec32
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have hd : (base + 4 * i + 1 - base) / 4 = i := by omega
    have hm : (base + 4 * i + 1 - base) % 4 = 1 := by omega
    rw [hd, hm]
  have h2 : storeVec32 m base vl v (base + 4 * i + 2) = BitVec.ofNat 8 ((v i).toNat / 65536) := by
    unfold storeVec32
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have hd : (base + 4 * i + 2 - base) / 4 = i := by omega
    have hm : (base + 4 * i + 2 - base) % 4 = 2 := by omega
    rw [hd, hm]
  have h3 : storeVec32 m base vl v (base + 4 * i + 3) = BitVec.ofNat 8 ((v i).toNat / 16777216) := by
    unfold storeVec32
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have hd : (base + 4 * i + 3 - base) / 4 = i := by omega
    have hm : (base + 4 * i + 3 - base) % 4 = 3 := by omega
    rw [hd, hm]
  simp only [readD, h0, h1, h2, h3, BitVec.toNat_ofNat]
  omega

theorem readD_storeVec32_disjoint (m : Memory) {a b vl : Nat} (v : Nat → DWord)
    (h : a + 4 * vl ≤ b ∨ b + 4 ≤ a) :
    readD (storeVec32 m a vl v) b = readD m b := by
  have h0 : ¬ (a ≤ b ∧ b < a + 4 * vl) := by omega
  have h1 : ¬ (a ≤ b + 1 ∧ b + 1 < a + 4 * vl) := by omega
  have h2 : ¬ (a ≤ b + 2 ∧ b + 2 < a + 4 * vl) := by omega
  have h3 : ¬ (a ≤ b + 3 ∧ b + 3 < a + 4 * vl) := by omega
  simp [readD, storeVec32, h0, h1, h2, h3]

theorem storeVec32_outside (m : Memory) {base vl p : Nat} (v : Nat → DWord)
    (hp : p < base ∨ base + 4 * vl ≤ p) :
    storeVec32 m base vl v p = m p := by
  have h : ¬ (base ≤ p ∧ p < base + 4 * vl) := by omega
  simp [storeVec32, h]

/-- Pack `n` bits `f 0, …, f (n-1)` into a natural number `< 2^n`. -/
def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => packBits f n + if f n then 2 ^ n else 0

private theorem packBits_lt (f : Nat → Bool) : ∀ n, packBits f n < 2 ^ n
  | 0 => by simp [packBits]
  | n + 1 => by
    have ih := packBits_lt f n
    simp only [packBits, Nat.pow_succ]
    split <;> omega

private theorem packBits_bit (f : Nat → Bool) : ∀ n k, k < n →
    (((packBits f n / 2 ^ k) % 2 = 1) ↔ f k = true)
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    simp only [packBits]
    by_cases hkn : k = n
    · subst hkn
      have hlt := packBits_lt f k
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      cases hfk : f k
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte, Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
          Nat.mod_eq_of_lt (by decide : 1 < 2)]
    · have hk' : k < n := by omega
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add, show k + (n - k) = n by omega]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have heven : 2 ∣ 2 ^ (n - k) := by
        obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
        rw [hm, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have ih := packBits_bit f n k hk'
      cases f n
      · simpa using ih
      · rw [ite_eq_left rfl, hpow, Nat.mul_comm (2 ^ k), Nat.add_mul_div_right _ _ hpos]
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.add_mul_mod_self_left]
        exact ih

/-- Pack `vl` mask bits into `⌈vl / 8⌉` bytes starting at `base` (`vsm.v`). -/
def packMaskByte (mask : Nat → Bool) (vl byteIdx : Nat) : Byte :=
  BitVec.ofNat 8 (packBits (fun j => decide (8 * byteIdx + j < vl) && mask (8 * byteIdx + j)) 8)

def maskBytes (vl : Nat) : Nat := (vl + 7) / 8

def storeMask (m : Memory) (base vl : Nat) (mask : Nat → Bool) : Memory :=
  fun p =>
    if base ≤ p ∧ p < base + maskBytes vl then
      packMaskByte mask vl (p - base)
    else m p

/-- Extract lane `i`'s bit from the packed mask stored at `base`. -/
def readMaskBit (m : Memory) (base i : Nat) : Bool :=
  decide (((m (base + i / 8)).toNat / 2 ^ (i % 8)) % 2 = 1)

theorem readMaskBit_storeMask_same (m : Memory) (base vl : Nat) (mask : Nat → Bool)
    {i : Nat} (hi : i < vl) :
    readMaskBit (storeMask m base vl mask) base i = mask i := by
  have hbyte : i / 8 < maskBytes vl := by unfold maskBytes; omega
  have hmem : storeMask m base vl mask (base + i / 8) = packMaskByte mask vl (i / 8) := by
    unfold storeMask
    rw [ite_eq_left ⟨by omega, by omega⟩, show base + i / 8 - base = i / 8 by omega]
  rw [readMaskBit, hmem, packMaskByte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (packBits_lt _ 8)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, packBits_bit _ 8 (i % 8) (Nat.mod_lt i (by decide))]
  have hre : 8 * (i / 8) + i % 8 = i := by omega
  rw [hre]
  simp [hi]

theorem readMaskBit_storeMask_disjoint (m : Memory) {a b vl : Nat} (mask : Nat → Bool)
    (h : a + maskBytes vl ≤ b ∨ b + maskBytes vl ≤ a) {i : Nat} (hi : i < vl) :
    readMaskBit (storeMask m a vl mask) b i = readMaskBit m b i := by
  have hbyte : i / 8 < maskBytes vl := by unfold maskBytes; omega
  have hne : ¬ (a ≤ b + i / 8 ∧ b + i / 8 < a + maskBytes vl) := by omega
  simp [readMaskBit, storeMask, hne]

/-- Exact FP32 RVV lane helpers grounded in `AsIf.Float.IEEE754` / `AsIf.Fused` / `AsIf.Ordered`. -/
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

/-- Signed 8-bit interpretation of the low byte of a `DWord` (`[-128, 127]`). -/
def s8OfWord (w : DWord) : Int :=
  let b := w.toNat % 256
  if b < 128 then (b : Int) else (b : Int) - 256

/-- Signed 16-bit interpretation of the low halfword of a `DWord` (`[-32768, 32767]`). -/
def s16OfWord (w : DWord) : Int :=
  let h := w.toNat % 65536
  if h < 32768 then (h : Int) else (h : Int) - 65536

/-- Signed 32-bit interpretation of a `DWord` (`[-2^31, 2^31 - 1]`). -/
def s32OfWord (w : DWord) : Int :=
  if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 32

/-- Sum `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- RISC-V RV64GCV + RVC instruction AST. -/
inductive Instr where
  | addi (rd rs1 : Reg) (imm : Int)
  | vsetvliE32M1 (rd rs1 : Reg)
  | vsetvliE8M2 (rd rs1 : Reg)
  | vsetvliE16M4 (rd rs1 : Reg)
  | vsetivliE32M1 (rd : Reg) (uimm : Nat)
  | vle8 (vd : VReg) (rs1 : Reg)
  | vle32 (vd : VReg) (rs1 : Reg)
  | vse32 (vs3 : VReg) (rs1 : Reg)
  | vwmulVv (vd vs2 vs1 : VReg)
  | vmvVi (vd : VReg) (simm : Int)
  | vwredsumVs (vd vs2 vs1 : VReg)
  | vmvXS (rd : Reg) (vs2 : VReg)
  | vfabs (vd vs : VReg)
  | vfneg (vd vs : VReg)
  | vfaddVv (vd vs2 vs1 : VReg)
  | vfsubVv (vd vs2 vs1 : VReg)
  | vfmulVv (vd vs2 vs1 : VReg)
  | vfdivVv (vd vs2 vs1 : VReg)
  | vfsqrtV (vd vs2 : VReg)
  | vmfltVf (vd vs2 : VReg) (fs1 : FReg)
  | vmfleVf (vd vs2 : VReg) (fs1 : FReg)
  | vmandMm (vd vs2 vs1 : VReg)
  | vfmvVf (vd : VReg) (fs1 : FReg)
  | vfmaccVv (vd vs1 vs2 : VReg)
  | fmvWX (fd : FReg) (rs1 : Reg)
  | vsm (vs3 : VReg) (rs1 : Reg)
  | ret
  deriving DecidableEq, Repr

private def field (w start width : Nat) : Nat := w / 2 ^ start % 2 ^ width
private def mkR (n : Nat) : Reg := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
private def mkF (n : Nat) : FReg := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
private def mkV (n : Nat) : VReg := ⟨n % 32, Nat.mod_lt _ (by decide)⟩

/-- Exact 32-bit RV64GCV instruction decoder. -/
def decodeWord32 (w : Nat) : Option Instr :=
  let op := field w 0 7
  let rd := field w 7 5
  let f3 := field w 12 3
  let rs1 := field w 15 5
  let rs2 := field w 20 5
  let vm := field w 25 1
  let f6 := field w 26 6
  -- addi rd, rs1, imm12 (op=0x13, f3=0)
  if op = 0x13 && f3 = 0 then
    let imm12 := field w 20 12
    let simm : Int := if imm12 < 2048 then (imm12 : Int) else (imm12 : Int) - 4096
    some (.addi (mkR rd) (mkR rs1) simm)
  -- vsetvli / vsetivli (op=0x57, f3=7)
  else if op = 0x57 && f3 = 7 && field w 20 12 = 0x0d0 then
    some (.vsetvliE32M1 (mkR rd) (mkR rs1))
  else if op = 0x57 && f3 = 7 && field w 20 12 = 0x0c1 then
    some (.vsetvliE8M2 (mkR rd) (mkR rs1))
  else if op = 0x57 && f3 = 7 && field w 20 12 = 0x0ca then
    some (.vsetvliE16M4 (mkR rd) (mkR rs1))
  else if op = 0x57 && f3 = 7 && field w 30 2 = 3 && field w 20 10 = 0x0d0 then
    some (.vsetivliE32M1 (mkR rd) rs1)
  -- vle8.v vd, (rs1) (unmasked unit-stride e8 load: op=0x07, f3=0, lumop=0, vm=1, mop=0, nf=0)
  else if op = 0x07 && f3 = 0 && rs2 = 0 && vm = 1 && f6 = 0 then
    some (.vle8 (mkV rd) (mkR rs1))
  -- vle32.v vd, (rs1) (unmasked unit-stride e32 load: op=0x07, f3=6, lumop=0, vm=1, mop=0, nf=0)
  else if op = 0x07 && f3 = 6 && rs2 = 0 && vm = 1 && f6 = 0 then
    some (.vle32 (mkV rd) (mkR rs1))
  -- vse32.v vs3, (rs1) (unmasked unit-stride e32 store: op=0x27, f3=6, sumop=0, vm=1, mop=0, nf=0)
  else if op = 0x27 && f3 = 6 && rs2 = 0 && vm = 1 && f6 = 0 then
    some (.vse32 (mkV rd) (mkR rs1))
  -- vsm.v vs3, (rs1) (mask store: op=0x27, f3=0, sumop=0x0b, vm=1, mop=0, nf=0)
  else if op = 0x27 && f3 = 0 && rs2 = 0x0b && vm = 1 && f6 = 0 then
    some (.vsm (mkV rd) (mkR rs1))
  -- fmv.w.x fd, rs1 (op=0x53, f7=0x78, rs2=0, f3=0)
  else if op = 0x53 && f3 = 0 && rs2 = 0 && field w 25 7 = 0x78 then
    some (.fmvWX (mkF rd) (mkR rs1))
  -- OPIVV (op=0x57, f3=0, vm=1): vwredsum.vs (f6=0x31)
  else if op = 0x57 && f3 = 0 && vm = 1 && f6 = 0x31 then
    some (.vwredsumVs (mkV rd) (mkV rs2) (mkV rs1))
  -- OPIVI (op=0x57, f3=3, vm=1): vmv.v.i (f6=0x17, vs2=0)
  else if op = 0x57 && f3 = 3 && vm = 1 && f6 = 0x17 && rs2 = 0 then
    let simm5 : Int := if rs1 < 16 then (rs1 : Int) else (rs1 : Int) - 32
    some (.vmvVi (mkV rd) simm5)
  -- OPFVV (op=0x57, f3=1, vm=1): vfadd/vfsub/vfneg/vfabs/vfmul/vfmacc
  else if op = 0x57 && f3 = 1 && vm = 1 then
    if f6 = 0x00 then some (.vfaddVv (mkV rd) (mkV rs2) (mkV rs1))
    else if f6 = 0x02 then some (.vfsubVv (mkV rd) (mkV rs2) (mkV rs1))
    else if f6 = 0x09 && rs1 = rs2 then some (.vfneg (mkV rd) (mkV rs2))
    else if f6 = 0x0a && rs1 = rs2 then some (.vfabs (mkV rd) (mkV rs2))
    else if f6 = 0x13 && rs1 = 0 then some (.vfsqrtV (mkV rd) (mkV rs2))
    else if f6 = 0x20 then some (.vfdivVv (mkV rd) (mkV rs2) (mkV rs1))
    else if f6 = 0x24 then some (.vfmulVv (mkV rd) (mkV rs2) (mkV rs1))
    else if f6 = 0x2c then some (.vfmaccVv (mkV rd) (mkV rs1) (mkV rs2))
    else none
  -- OPMVV (op=0x57, f3=2, vm=1): vmand.mm (f6=0x19), vwmul.vv (f6=0x3b), vmv.x.s (f6=0x10, rs1=0)
  else if op = 0x57 && f3 = 2 && vm = 1 then
    if f6 = 0x19 then some (.vmandMm (mkV rd) (mkV rs2) (mkV rs1))
    else if f6 = 0x3b then some (.vwmulVv (mkV rd) (mkV rs2) (mkV rs1))
    else if f6 = 0x10 && rs1 = 0 then some (.vmvXS (mkR rd) (mkV rs2))
    else none
  -- OPFVF (op=0x57, f3=5, vm=1): vfmv.v.f (f6=0x17, vs2=0), vmflt.vf (f6=0x1b), vmfle.vf (f6=0x19)
  else if op = 0x57 && f3 = 5 && vm = 1 then
    if f6 = 0x17 && rs2 = 0 then some (.vfmvVf (mkV rd) (mkF rs1))
    else if f6 = 0x1b then some (.vmfltVf (mkV rd) (mkV rs2) (mkF rs1))
    else if f6 = 0x19 then some (.vmfleVf (mkV rd) (mkV rs2) (mkF rs1))
    else none
  else none

/-- Decode mixed 16-bit RVC (`0x8082 = c.jr ra`) and 32-bit RV64GCV ELF `.text` bytes. -/
def decodeBytes : List Byte → Option (List Instr)
  | [] => some []
  | b0 :: b1 :: rest =>
    if b0.toNat % 4 ≠ 3 then
      -- 16-bit compressed RVC instruction
      let hw := b0.toNat + 256 * b1.toNat
      if hw = 0x8082 then do
        let more ← decodeBytes rest
        return .ret :: more
      else none
    else
      -- 32-bit standard RV64GCV instruction
      match rest with
      | b2 :: b3 :: tail => do
        let w := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
        let op ← decodeWord32 w
        let more ← decodeBytes tail
        return op :: more
      | _ => none
  | _ => none

/-- Architectural state for any `vlmax`. `frm` must be RNE. -/
structure State where
  frm : BitVec 3
  nearest : frm = 0
  vlmax : Nat
  vl : Nat
  x : Reg → QWord
  f : FReg → DWord
  v : VReg → Nat → DWord
  m : VReg → Nat → Bool
  mem : Memory

def State.readX (s : State) (r : Reg) : QWord :=
  if r.val = 0 then 0 else s.x r

def State.setX (s : State) (r : Reg) (val : QWord) : State :=
  if r.val = 0 then s else { s with x := fun i => if i = r then val else s.x i }

def State.setF (s : State) (r : FReg) (val : DWord) : State :=
  { s with f := fun i => if i = r then val else s.f i }

def State.setV (s : State) (r : VReg) (val : Nat → DWord) : State :=
  { s with v := fun i => if i = r then val else s.v i }

def State.setM (s : State) (r : VReg) (val : Nat → Bool) : State :=
  { s with m := fun i => if i = r then val else s.m i }

def step (s : State) : Instr → State
  | .addi rd rs1 imm =>
    s.setX rd (s.readX rs1 + BitVec.ofInt 64 imm)
  | .vsetvliE32M1 rd rs1 =>
    let newVl := min (s.readX rs1).toNat s.vlmax
    ({ s with vl := newVl }).setX rd (BitVec.ofNat 64 newVl)
  | .vsetvliE8M2 rd rs1 =>
    let newVl := min (s.readX rs1).toNat (8 * s.vlmax)
    ({ s with vl := newVl }).setX rd (BitVec.ofNat 64 newVl)
  | .vsetvliE16M4 rd rs1 =>
    let newVl := min (s.readX rs1).toNat (8 * s.vlmax)
    ({ s with vl := newVl }).setX rd (BitVec.ofNat 64 newVl)
  | .vsetivliE32M1 rd uimm =>
    let newVl := min uimm s.vlmax
    ({ s with vl := newVl }).setX rd (BitVec.ofNat 64 newVl)
  | .vle8 vd rs1 =>
    let base := (s.readX rs1).toNat
    s.setV vd (fun i => BitVec.ofNat 32 (s.mem (base + i)).toNat)
  | .vle32 vd rs1 =>
    let base := (s.readX rs1).toNat
    s.setV vd (fun i => readD s.mem (base + 4 * i))
  | .vse32 vs3 rs1 =>
    { s with mem := storeVec32 s.mem (s.readX rs1).toNat s.vl (s.v vs3) }
  | .vwmulVv vd vs2 vs1 =>
    s.setV vd (fun i =>
      let prod := s8OfWord (s.v vs2 i) * s8OfWord (s.v vs1 i)
      BitVec.ofNat 32 (BitVec.ofInt 16 prod).toNat)
  | .vmvVi vd simm =>
    s.setV vd (fun _ => BitVec.ofInt 32 simm)
  | .vwredsumVs vd vs2 vs1 =>
    let acc := s.v vs1 0 + BitVec.ofInt 32 (sumRange (fun i => s16OfWord (s.v vs2 i)) s.vl)
    s.setV vd (fun i => if i = 0 then acc else s.v vd i)
  | .vmvXS rd vs2 =>
    s.setX rd (BitVec.ofInt 64 (s32OfWord (s.v vs2 0)))
  | .vfabs vd vs => s.setV vd (fun i => fabs32 (s.v vs i))
  | .vfneg vd vs => s.setV vd (fun i => fneg32 (s.v vs i))
  | .vfaddVv vd vs2 vs1 => s.setV vd (fun i => fadd32 (s.v vs2 i) (s.v vs1 i))
  | .vfsubVv vd vs2 vs1 => s.setV vd (fun i => fsub32 (s.v vs2 i) (s.v vs1 i))
  | .vfmulVv vd vs2 vs1 => s.setV vd (fun i => fmul32 (s.v vs2 i) (s.v vs1 i))
  | .vfdivVv vd vs2 vs1 => s.setV vd (fun i => fdiv32 (s.v vs2 i) (s.v vs1 i))
  | .vfsqrtV vd vs2 => s.setV vd (fun i => fsqrt32 (s.v vs2 i))
  | .vmfltVf vd vs2 fs1 =>
    s.setM vd (fun i => Ordered.ordLt .binary32 (s.v vs2 i).toNat (s.f fs1).toNat)
  | .vmfleVf vd vs2 fs1 =>
    s.setM vd (fun i => Ordered.ordLe .binary32 (s.v vs2 i).toNat (s.f fs1).toNat)
  | .vmandMm vd vs2 vs1 =>
    s.setM vd (fun i => s.m vs2 i && s.m vs1 i)
  | .vfmvVf vd fs1 => s.setV vd (fun _ => s.f fs1)
  | .vfmaccVv vd vs1 vs2 =>
    s.setV vd (fun i => fma32 (s.v vs1 i) (s.v vs2 i) (s.v vd i))
  | .fmvWX fd rs1 =>
    s.setF fd (BitVec.ofNat 32 (s.readX rs1).toNat)
  | .vsm vs3 rs1 =>
    { s with mem := storeMask s.mem (s.readX rs1).toNat s.vl (s.m vs3) }
  | .ret => s

def eval (s : State) (ops : List Instr) : State :=
  ops.foldl step s

end AsIf.RISCV.ISA
