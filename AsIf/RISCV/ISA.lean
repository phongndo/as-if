import AsIf.Float.IEEE754

/-!
Reusable RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic (VLA) formal ISA model
in Lean 4. Imports `AsIf.Float.IEEE754` and `AsIf.Ordered` verbatim.

Models 32× 64-bit integer GPRs (`x0..x31`, `x0` hardwired to 0), 32× FP registers
(`f0..f31`), 32 vector registers (`v0..v31`) parameterized by an arbitrary hardware
`vlmax : Nat` and active vector length `vl : Nat` (so every proof holds
simultaneously across all RVV VLEN implementations: 128, 256, 512, 1024, …),
byte-addressed little-endian memory, and mixed 32-bit RV64GCV + 16-bit RVC
instruction decoding.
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

def fma32 (a b c : DWord) : DWord :=
  BitVec.ofNat 32 (Fused.fma .binary32 .nearest qnan32
    (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat))

/-- RISC-V RV64GCV + RVC instruction AST. -/
inductive Instr where
  | vsetvliE32M1 (rd rs1 : Reg)
  | vle32 (vd : VReg) (rs1 : Reg)
  | vfabs (vd vs : VReg)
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
  -- vsetvli rd, rs1, e32, m1, ta, ma (zimm = 0x0d0)
  if op = 0x57 && f3 = 7 && field w 20 12 = 0x0d0 then
    some (.vsetvliE32M1 (mkR rd) (mkR rs1))
  -- vle32.v vd, (rs1) (unmasked unit-stride e32 load: op=0x07, f3=6, lumop=0, vm=1, mop=0, nf=0)
  else if op = 0x07 && f3 = 6 && rs2 = 0 && vm = 1 && f6 = 0 then
    some (.vle32 (mkV rd) (mkR rs1))
  -- vsm.v vs3, (rs1) (mask store: op=0x27, f3=0, sumop=0x0b, vm=1, mop=0, nf=0)
  else if op = 0x27 && f3 = 0 && rs2 = 0x0b && vm = 1 && f6 = 0 then
    some (.vsm (mkV rd) (mkR rs1))
  -- fmv.w.x fd, rs1 (op=0x53, f7=0x78, rs2=0, f3=0)
  else if op = 0x53 && f3 = 0 && rs2 = 0 && field w 25 7 = 0x78 then
    some (.fmvWX (mkF rd) (mkR rs1))
  -- OPFVV (op=0x57, f3=1, vm=1): vfsgnjx.vv (vfabs when vs1=vs2), vfmacc.vv
  else if op = 0x57 && f3 = 1 && vm = 1 then
    if f6 = 0x0a && rs1 = rs2 then some (.vfabs (mkV rd) (mkV rs2))
    else if f6 = 0x2c then some (.vfmaccVv (mkV rd) (mkV rs1) (mkV rs2))
    else none
  -- OPMVV (op=0x57, f3=2, vm=1): vmand.mm (f6=0x19)
  else if op = 0x57 && f3 = 2 && vm = 1 && f6 = 0x19 then
    some (.vmandMm (mkV rd) (mkV rs2) (mkV rs1))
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

/-- Vector-Length-Agnostic RV64GCV architectural state parameterized by `vlmax`. -/
structure State where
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
  | .vsetvliE32M1 rd rs1 =>
    let newVl := min (s.readX rs1).toNat s.vlmax
    ({ s with vl := newVl }).setX rd (BitVec.ofNat 64 newVl)
  | .vle32 vd rs1 =>
    let base := (s.readX rs1).toNat
    s.setV vd (fun i => readD s.mem (base + 4 * i))
  | .vfabs vd vs => s.setV vd (fun i => fabs32 (s.v vs i))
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
