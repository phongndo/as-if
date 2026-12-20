import AsIf.RISCV.ISA
import AsIf.AArch64.QuantDotSDOT

/-!
End-to-end **Raw-ELF RISC-V RV64GCV (RVV 1.0) Vector-Length-Agnostic Machine-Code
Verification & 3-ISA Cross-Architecture Equivalence** (`AsIf.RISCV.QuantDotRVV`).

1. Decodes the exact 46-byte mixed RV64GCV + RVC ELF `.text` of
   `as_if_rvv_quantdot_block32` (`kernels/riscv/quantdot_rvv.S`) via
   `AsIf.RISCV.ISA.decodeBytes`.
2. Proves **`rvv_block32_exact_intDot`** for **EVERY RVV 1.0 hardware VLEN ≥ 128**
   (`s.vlmax ≥ 4`): executing the decoded 46 bytes computes exact `int16` products
   (`vwmul.vv`, bounded in `[-1024, 1024]`, zero wraparound) and exact `int32`
   widening reduction (`vwredsum.vs`, bounded in `[-32768, 32768]`, zero wraparound),
   returning `a0 = BitVec.ofInt 64 (AsIf.QuantDot.intDot qw qx)`.
3. Proves **`three_isa_quantdot_equiv`** (**3-ISA Raw-Binary Equivalence Theorem**):
   For every 32-element `Q4_0 × Q8_0` block `(qw, qx)`:
   - Decoded 46-byte **RISC-V RV64GCV RVV 1.0** ELF (`as_if_rvv_quantdot_block32`),
   - Decoded 36-byte **ARM64 NEON `SDOT`** Mach-O/ELF (`as_if_arm64_sdot_block32`), and
   - Decoded 47-byte **x86-64 AVX-512 VNNI `VPDPBUSD`** ELF (`AsIf.X86.QuantDot.bytes`)
   compute the **EXACT SAME SIGNED INTEGER**!
-/

namespace AsIf.RISCV.QuantDotRVV

open AsIf.RISCV.ISA AsIf.QuantDot

/-- Exact 46-byte `.text` of `as_if_rvv_quantdot_block32` (`kernels/riscv/quantdot_rvv.S`). -/
def bytes : List Byte :=
  [ 0x93, 0x02, 0x00, 0x02,
    0x57, 0xf0, 0x12, 0x0c,
    0x07, 0x01, 0x05, 0x02,
    0x07, 0x82, 0x05, 0x02,
    0x57, 0x24, 0x22, 0xee,
    0x57, 0xf0, 0x00, 0xcd,
    0x57, 0x30, 0x00, 0x5e,
    0x57, 0xf0, 0xa2, 0x0c,
    0x57, 0x00, 0x80, 0xc6,
    0x57, 0xf0, 0x00, 0xcd,
    0x57, 0x25, 0x00, 0x42,
    0x82, 0x80 ]

private abbrev r0  : Reg  := ⟨0, by decide⟩
private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v8  : VReg := ⟨8, by decide⟩

def ops : List Instr :=
  [ .addi t0 r0 32,
    .vsetvliE8M2 r0 t0,
    .vle8 v2 a0,
    .vle8 v4 a1,
    .vwmulVv v8 v2 v4,
    .vsetivliE32M1 r0 1,
    .vmvVi v0 0,
    .vsetvliE16M4 r0 t0,
    .vwredsumVs v0 v8 v0,
    .vsetivliE32M1 r0 1,
    .vmvXS a0 v0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

/-- Signed 8-bit integer value stored at memory byte `a` (`[-128, 127]`). -/
def memS8 (mem : Memory) (a : Nat) : Int :=
  let b := (mem a).toNat
  if b < 128 then (b : Int) else (b : Int) - 256

/-- Signed 64-bit two's-complement interpretation of a `QWord`. -/
def toInt64 (w : QWord) : Int :=
  if w.toNat < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 64

private theorem s8OfWord_ofByte (b : Byte) :
    s8OfWord (BitVec.ofNat 32 b.toNat) = if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256 := by
  have hb := b.isLt
  unfold s8OfWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.mod_eq_of_lt hb]

private theorem s16OfWord_ofInt16 {z : Int} (hlo : -32768 ≤ z) (hhi : z < 32768) :
    s16OfWord (BitVec.ofNat 32 (BitVec.ofInt 16 z).toNat) = z := by
  unfold s16OfWord
  have h16 := (BitVec.ofInt 16 z).isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (BitVec.ofInt 16 z).toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (BitVec.ofInt 16 z).toNat < 65536), BitVec.toNat_ofInt]
  have hmod : (z % ((2 ^ 16 : Nat) : Int)).toNat =
      if 0 ≤ z then z.toNat else (z + 65536).toNat := by
    split
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · have h1 : z % ((2 ^ 16 : Nat) : Int) = z + 65536 := by omega
      rw [h1]
  rw [hmod]
  dsimp only
  split <;> split <;> omega

private theorem s32OfWord_ofInt32 {z : Int} (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) :
    s32OfWord (BitVec.ofInt 32 z) = z := by
  unfold s32OfWord
  rw [BitVec.toNat_ofInt]
  have hmod : (z % ((2 ^ 32 : Nat) : Int)).toNat =
      if 0 ≤ z then z.toNat else (z + 2 ^ 32).toNat := by
    split
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · have h1 : z % ((2 ^ 32 : Nat) : Int) = z + 2 ^ 32 := by omega
      rw [h1]
  rw [hmod]
  split <;> split <;> omega

private theorem toInt64_ofInt64 {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    toInt64 (BitVec.ofInt 64 z) = z := by
  unfold toInt64
  rw [BitVec.toNat_ofInt]
  have hmod : (z % ((2 ^ 64 : Nat) : Int)).toNat =
      if 0 ≤ z then z.toNat else (z + 2 ^ 64).toNat := by
    split
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · have h1 : z % ((2 ^ 64 : Nat) : Int) = z + 2 ^ 64 := by omega
      rw [h1]
  rw [hmod]
  split <;> split <;> omega

private theorem mul_bound_s4_s8 {w x : Int} (hw1 : -8 ≤ w) (hw2 : w ≤ 7)
    (hx1 : -128 ≤ x) (hx2 : x ≤ 127) : -1024 ≤ w * x ∧ w * x ≤ 1024 := by
  have h1 : 0 ≤ (w + 8) * (x + 128) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (w + 8) * (127 - x) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (7 - w) * (x + 128) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (7 - w) * (127 - x) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (w + 8) * (x + 128) = w * x + 128 * w + 8 * x + 1024 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e2 : (w + 8) * (127 - x) = 127 * w - w * x + 1016 - 8 * x := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  have e3 : (7 - w) * (x + 128) = 7 * x + 896 - w * x - 128 * w := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have e4 : (7 - w) * (127 - x) = 889 - 7 * x - 127 * w + w * x := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

private theorem sumRange_congr {f g : Nat → Int} :
    ∀ n, (∀ i < n, f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_bound {f : Nat → Int} {B : Int} :
    ∀ n, (∀ i < n, -B ≤ f i ∧ f i ≤ B) → -(n : Int) * B ≤ sumRange f n ∧ sumRange f n ≤ (n : Int) * B
  | 0, _ => by simp [sumRange]
  | n + 1, h => by
    have ih := sumRange_bound n (fun i hi => h i (by omega))
    have hn := h n (by omega)
    simp only [sumRange]
    have h1 : -((n + 1 : Nat) : Int) * B = -(n : Int) * B - B := by
      push_cast; rw [Int.neg_add, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.one_mul]; omega
    have h2 : ((n + 1 : Nat) : Int) * B = (n : Int) * B + B := by
      push_cast; rw [Int.add_mul, Int.one_mul]
    omega

private theorem sumRange_eq_listSum (f : Nat → Int) :
    ∀ n, sumRange f n = ((List.finRange n).map fun k => f k.val).sum
  | 0 => rfl
  | n + 1 => by
    have ih := sumRange_eq_listSum f n
    have hfr : List.finRange (n + 1) =
        (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.length_finRange] at h1
        rw [List.getElem_finRange]
        by_cases hi : i < n
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_finRange]
          rfl
        · have hieq : i = n := by omega
          subst hieq
          rw [List.getElem_append_right (by simp)]
          simp
    rw [hfr, List.map_append, List.sum_append, List.map_map]
    simp only [List.map_singleton, List.sum_singleton, sumRange]
    rw [ih]
    rfl

/-- Exact symbolic output of return register `a0` after executing the 46-byte RVV 1.0 kernel
on any RVV hardware with `vlmax ≥ 4` (every RVV 1.0 `VLEN ≥ 128`). -/
theorem eval_a0 (s : State) (hvl : 4 ≤ s.vlmax) :
    let final := eval s ops
    let w := (s.x a0).toNat
    let x := (s.x a1).toNat
    final.x a0 = BitVec.ofInt 64 (s32OfWord (BitVec.ofInt 32 (sumRange (fun i =>
      s16OfWord (BitVec.ofNat 32 (BitVec.ofInt 16 (memS8 s.mem (w + i) * memS8 s.mem (x + i))).toNat)) 32))) := by
  dsimp only
  have hmin : min 32 (8 * s.vlmax) = 32 := Nat.min_eq_left (by omega)
  have he : (eval s ops).x a0 =
      BitVec.ofInt 64 (s32OfWord (0#32 + BitVec.ofInt 32 (sumRange (fun i =>
        s16OfWord (BitVec.ofNat 32
          (BitVec.ofInt 16 (s8OfWord (BitVec.ofNat 32 (s.mem ((s.x a0).toNat + i)).toNat) *
                            s8OfWord (BitVec.ofNat 32 (s.mem ((s.x a1).toNat + i)).toNat))).toNat))
        (min 32 (8 * s.vlmax))))) := by
    simp [ops, eval, step, State.readX, State.setX, State.setV,
          r0, t0, a0, a1, v0, v2, v4, v8]
  rw [he, hmin, BitVec.zero_add]
  congr 3
  apply sumRange_congr
  intro i _
  rw [s8OfWord_ofByte, s8OfWord_ofByte]
  rfl

/-- **End-to-End Vector-Length-Agnostic Raw-ELF RISC-V RVV 1.0 `Q4_0 × Q8_0` Theorem**:
For EVERY RVV 1.0 processor (`vlmax ≥ 4`, i.e., `VLEN ∈ {128, 256, 512, 1024, …}`),
decoding and executing the exact 46 ELF `.text` bytes of `as_if_rvv_quantdot_block32`
computes **EXACTLY `AsIf.QuantDot.intDot qw qx`** in `a0` with zero `int16` and zero `int32`
wraparound! -/
theorem rvv_block32_exact_intDot (s : State) (hvl : 4 ≤ s.vlmax)
    (qw : List Int) (hqw_len : qw.length = 32)
    (hqw_range : ∀ v ∈ qw, -8 ≤ v ∧ v ≤ 7)
    (hw_enc : ∀ k (hk : k < 32), memS8 s.mem ((s.x a0).toNat + k) = qw[k]'(by omega)) :
    let final := eval s ops
    let qx32 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x a1).toNat + k.val))
    toInt64 (final.x a0) = intDot qw qx32 := by
  intro final qx32
  let w := (s.x a0).toNat
  let x := (s.x a1).toNat
  let term : Nat → Int := fun k => memS8 s.mem (w + k) * memS8 s.mem (x + k)
  have hterm_bd : ∀ k < 32, -1024 ≤ term k ∧ term k ≤ 1024 := by
    intro k hk
    dsimp only [term]
    rw [hw_enc k hk]
    have hwb := hqw_range (qw[k]'(by omega)) (List.getElem_mem _)
    have hxb : -128 ≤ memS8 s.mem (x + k) ∧ memS8 s.mem (x + k) ≤ 127 := by
      dsimp only [memS8]; have := (s.mem (x + k)).isLt; split <;> omega
    exact mul_bound_s4_s8 hwb.1 hwb.2 hxb.1 hxb.2
  have hsum_eq : sumRange (fun i =>
      s16OfWord (BitVec.ofNat 32 (BitVec.ofInt 16 (term i)).toNat)) 32 = sumRange term 32 := by
    apply sumRange_congr
    intro i hi
    have hbd := hterm_bd i hi
    exact s16OfWord_ofInt16 (by omega) (by omega)
  have hsum_bd := sumRange_bound 32 hterm_bd
  have ha0 := eval_a0 s hvl
  dsimp only [final]
  rw [ha0]
  change toInt64 (BitVec.ofInt 64 (s32OfWord (BitVec.ofInt 32
    (sumRange (fun i => s16OfWord (BitVec.ofNat 32 (BitVec.ofInt 16 (term i)).toNat)) 32)))) = _
  rw [hsum_eq, s32OfWord_ofInt32 (by omega) (by omega), toInt64_ofInt64 (by omega) (by omega),
      sumRange_eq_listSum]
  have hqw_map : qw = (List.finRange 32).map (fun k => memS8 s.mem (w + k.val)) := by
    apply List.ext_getElem
    · simp [hqw_len]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      exact (hw_enc i (by omega)).symm
  have hqx_map : qx32 = (List.finRange 32).map (fun k => memS8 s.mem (x + k.val)) := by
    apply List.ext_getElem
    · simp [qx32]
    · intro i h1 h2
      simp only [qx32, List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
      rfl
  rw [hqw_map, hqx_map]
  have hdot_map : ∀ {α : Type} (l : List α) (f g : α → Int),
      intDot (l.map f) (l.map g) = (l.map fun a => f a * g a).sum := by
    intro α l f g
    induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.map_cons, intDot, List.sum_cons, ih]
  exact (hdot_map (List.finRange 32)
    (fun k => memS8 s.mem (w + k.val))
    (fun k => memS8 s.mem (x + k.val))).symm

/-- **3-ISA Raw-Binary Cross-Architecture Equivalence Theorem (`three_isa_quantdot_equiv`)**:
For EVERY 32-element `Q4_0 × Q8_0` block `(qw, qx)` and EVERY RVV 1.0 `VLEN ≥ 128`:
1. The decoded 46-byte **RISC-V RV64GCV RVV 1.0** ELF binary (`as_if_rvv_quantdot_block32`),
2. The decoded 36-byte **ARM64 NEON `SDOT`** Mach-O/ELF binary (`as_if_arm64_sdot_block32`), and
3. The decoded 47-byte **x86-64 AVX-512 VNNI `VPDPBUSD`** ELF binary (`AsIf.X86.QuantDot.bytes`)
all compute the **EXACT SAME SIGNED INTEGER** (`intDot qw qx`)! -/
theorem three_isa_quantdot_equiv
    (sRv : State) (hvl : 4 ≤ sRv.vlmax)
    (sArm : AsIf.AArch64.ISA.State)
    (memX86 : AsIf.X86.Memory) (wuX86 qxX86 base : Nat) (hbase : base + 8 ≤ 16)
    (qw : List Int) (hqw_len : qw.length = 32)
    (hqw_range : ∀ v ∈ qw, -8 ≤ v ∧ v ≤ 7)
    (hw_rv : ∀ k (hk : k < 32), memS8 sRv.mem ((sRv.x a0).toNat + k) = qw[k]'(by omega))
    (hw_arm : ∀ k (hk : k < 32),
      AsIf.AArch64.QuantDotSDOT.memS8 sArm.mem ((sArm.x ⟨0, by decide⟩).toNat + k) = qw[k]'(by omega))
    (hw_x86 : ∀ k (hk : k < 32),
      AsIf.X86.QuantDot.memU8 memX86 (wuX86 + 4 * base + k) = qw[k]'(by omega) + 8)
    (hx_rv_x86 : ∀ k (_hk : k < 32),
      memS8 sRv.mem ((sRv.x a1).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (qxX86 + 4 * base + k))
    (hx_arm_x86 : ∀ k (_hk : k < 32),
      AsIf.AArch64.QuantDotSDOT.memS8 sArm.mem ((sArm.x ⟨1, by decide⟩).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (qxX86 + 4 * base + k)) :
    let rvOut : Int := toInt64 ((eval sRv ops).x a0)
    let armOut : Int :=
      ((List.finRange 4).map fun j =>
        AsIf.AArch64.QuantDotSDOT.toInt32
          (AsIf.AArch64.ISA.readD (AsIf.AArch64.ISA.eval sArm AsIf.AArch64.QuantDotSDOT.ops).mem
            ((sArm.x ⟨2, by decide⟩).toNat + 4 * j.val))).sum
    let qx32 : List Int :=
      List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (qxX86 + 4 * base + k.val))
    let vnniOut : Int :=
      ((List.finRange 8).map fun j =>
        AsIf.X86.QuantDot.toInt32
          (AsIf.X86.QuantDot.vnniAcc memX86 wuX86 qxX86 1 ⟨base + j.val, by omega⟩)).sum -
        8 * intSum qx32
    rvOut = armOut ∧ armOut = vnniOut ∧ rvOut = intDot qw qx32 := by
  intro rvOut armOut qx32 vnniOut
  have hqx_rv : List.ofFn (fun k : Fin 32 => memS8 sRv.mem ((sRv.x a1).toNat + k.val)) = qx32 := by
    apply List.ext_getElem
    · simp [qx32]
    · intro i h1 h2
      simp only [qx32, List.getElem_ofFn]
      exact hx_rv_x86 i (by simp at h1; exact h1)
  have hrv := rvv_block32_exact_intDot sRv hvl qw hqw_len hqw_range hw_rv
  rw [hqx_rv] at hrv
  have harm_vnni := AsIf.AArch64.QuantDotSDOT.sdot_eq_vnni_block32
    sArm memX86 wuX86 qxX86 base hbase qw hqw_len hqw_range hw_arm hw_x86 hx_arm_x86
  have hx86 := AsIf.X86.QuantDot.vnni_block32_eq_signed_intDot
    memX86 wuX86 qxX86 base hbase qw hqw_len hqw_range hw_x86
  exact ⟨hrv.trans (hx86.symm.trans harm_vnni.symm), harm_vnni, hrv⟩

end AsIf.RISCV.QuantDotRVV
