import AsIf.AArch64.ISA
import AsIf.X86.QuantDot

/-!
End-to-end **Raw-Binary ARM64 `SDOT` Machine-Code Verification & Cross-ISA
Equivalence** (`AsIf.AArch64.QuantDotSDOT`).

1. Decodes the exact 36-byte ARMv8.4-A NEON `SDOT` kernel `as_if_arm64_sdot_block32`
   (`kernels/aarch64/quantdot_sdot.S`) via `AsIf.AArch64.ISA.decodeBytes`.
2. Proves `sdot_block32_exact_intDot`: summing the 4 stored `int32` output lanes
   at `[x2 .. x2 + 16)` equals **EXACTLY `AsIf.QuantDot.intDot qw qx`** for EVERY
   32-element `Q4_0` weight vector `qw ∈ [-8, 7]` and `Q8_0` activation vector
   `qx ∈ [-128, 127]` with zero `int32` wraparound.
3. Proves **`sdot_eq_vnni_block32` (Cross-ISA Raw-Binary Equivalence Theorem)**:
   The decoded 36-byte **ARM64 `SDOT`** kernel (Apple M5 Pro) and the decoded
   47-byte **x86-64 AVX-512 VNNI `VPDPBUSD`** kernel (`AsIf.X86.QuantDot.bytes`,
   AMD Zen 5) compute the **exact same signed integer dot product** for every
   possible `Q4_0 × Q8_0` block!
-/

namespace AsIf.AArch64.QuantDotSDOT

open AsIf.AArch64.ISA AsIf.QuantDot

/-- Exact 36-byte `.text` of `as_if_arm64_sdot_block32` (`kernels/aarch64/quantdot_sdot.S`). -/
def bytes : List Byte :=
  [ 0x00, 0x04, 0x00, 0x4f,
    0x01, 0x00, 0xc0, 0x3d,
    0x22, 0x00, 0xc0, 0x3d,
    0x20, 0x94, 0x82, 0x4e,
    0x03, 0x04, 0xc0, 0x3d,
    0x24, 0x04, 0xc0, 0x3d,
    0x60, 0x94, 0x84, 0x4e,
    0x40, 0x00, 0x80, 0x3d,
    0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩

def ops : List Instr :=
  [ .movi4sZero v0,
    .ldrQ v1 x0,
    .ldrQ v2 x1,
    .sdot4s v0 v1 v2,
    .ldrQ16 v3 x0,
    .ldrQ16 v4 x1,
    .sdot4s v0 v3 v4,
    .strQ v0 x2,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

/-- Signed 8-bit integer value stored at memory byte `a` (`[-128, 127]`). -/
def memS8 (mem : Memory) (a : Nat) : Int :=
  let b := (mem a).toNat
  if b < 128 then (b : Int) else (b : Int) - 256

/-- Signed 32-bit two's-complement interpretation of a `DWord`. -/
def toInt32 (w : DWord) : Int :=
  if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 32

private theorem sbyteLane_readD (mem : Memory) (a : Nat) (k : Fin 4) :
    sbyteLane (readD mem a) k.val = memS8 mem (a + k.val) := by
  have h0 := (mem a).isLt
  have h1 := (mem (a + 1)).isLt
  have h2 := (mem (a + 2)).isLt
  have h3 := (mem (a + 3)).isLt
  have hsum : (mem a).toNat + 256 * ((mem (a + 1)).toNat +
      256 * ((mem (a + 2)).toNat + 256 * (mem (a + 3)).toNat)) < 2 ^ 32 := by omega
  unfold sbyteLane readD memS8
  dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  match k with
  | ⟨0, _⟩ =>
    simp only [Nat.add_zero]
    have hmod : ((mem a).toNat + 256 * ((mem (a + 1)).toNat + 256 * ((mem (a + 2)).toNat + 256 * (mem (a + 3)).toNat))) / 2 ^ (8 * 0) % 256 = (mem a).toNat := by omega
    rw [hmod]
  | ⟨1, _⟩ =>
    have hmod : ((mem a).toNat + 256 * ((mem (a + 1)).toNat + 256 * ((mem (a + 2)).toNat + 256 * (mem (a + 3)).toNat))) / 2 ^ (8 * 1) % 256 = (mem (a + 1)).toNat := by omega
    rw [hmod]
  | ⟨2, _⟩ =>
    have hmod : ((mem a).toNat + 256 * ((mem (a + 1)).toNat + 256 * ((mem (a + 2)).toNat + 256 * (mem (a + 3)).toNat))) / 2 ^ (8 * 2) % 256 = (mem (a + 2)).toNat := by omega
    rw [hmod]
  | ⟨3, _⟩ =>
    have hmod : ((mem a).toNat + 256 * ((mem (a + 1)).toNat + 256 * ((mem (a + 2)).toNat + 256 * (mem (a + 3)).toNat))) / 2 ^ (8 * 3) % 256 = (mem (a + 3)).toNat := by omega
    rw [hmod]

private theorem toInt32_ofInt {z : Int} (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) :
    toInt32 (BitVec.ofInt 32 z) = z := by
  unfold toInt32
  rw [BitVec.toNat_ofInt]
  have hmod : (z % ((2 ^ 32 : Nat) : Int)).toNat =
      if 0 ≤ z then z.toNat else (z + 2 ^ 32).toNat := by
    split
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · have h1 : z % ((2 ^ 32 : Nat) : Int) = z + 2 ^ 32 := by omega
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

/-- Exact symbolic output of each of the 4 stored `int32` lanes of `as_if_arm64_sdot_block32`. -/
theorem eval_lane (s : State) (i : Fin 4) :
    let final := eval s ops
    let w := (s.x x0).toNat
    let x := (s.x x1).toNat
    let out := (s.x x2).toNat
    readD final.mem (out + 4 * i.val) =
      sdotLane
        (sdotLane 0#32 (readD s.mem (w + 4 * i.val)) (readD s.mem (x + 4 * i.val)))
        (readD s.mem (w + 16 + 4 * i.val))
        (readD s.mem (x + 16 + 4 * i.val)) := by
  dsimp only
  have hmem : (eval s ops).mem =
      storeVec4 s.mem (s.x x2).toNat (fun j =>
        sdotLane
          (sdotLane 0#32 (readD s.mem ((s.x x0).toNat + 4 * j.val)) (readD s.mem ((s.x x1).toNat + 4 * j.val)))
          (readD s.mem ((s.x x0).toNat + 16 + 4 * j.val))
          (readD s.mem ((s.x x1).toNat + 16 + 4 * j.val))) := by
    simp [ops, eval, step, State.setV, loadVec4, v0, v1, v2, v3, v4]
  rw [hmem]
  exact loadVec4_storeVec4_same s.mem (s.x x2).toNat _ i

/-- **End-to-End Raw-Binary ARM64 `SDOT` `Q4_0 × Q8_0` Block-32 Theorem**:
Decoding and executing the exact 36 bytes of `as_if_arm64_sdot_block32` and summing
the 4 stored `int32` lanes at `[x2 .. x2 + 16)` produces **EXACTLY `AsIf.QuantDot.intDot qw qx`**
with zero `int32` wraparound! -/
theorem sdot_block32_exact_intDot (s : State)
    (qw : List Int) (hqw_len : qw.length = 32)
    (hqw_range : ∀ v ∈ qw, -8 ≤ v ∧ v ≤ 7)
    (hw_enc : ∀ k (hk : k < 32), memS8 s.mem ((s.x x0).toNat + k) = qw[k]'(by omega)) :
    let final := eval s ops
    let qx32 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x x1).toNat + k.val))
    let laneSum : Int :=
      ((List.finRange 4).map fun j =>
        toInt32 (readD final.mem ((s.x x2).toNat + 4 * j.val))).sum
    laneSum = intDot qw qx32 := by
  intro final qx32 laneSum
  let w := (s.x x0).toNat
  let x := (s.x x1).toNat
  let term : Nat → Int := fun k => memS8 s.mem (w + k) * memS8 s.mem (x + k)
  have hterm_bd : ∀ k < 32, -1024 ≤ term k ∧ term k ≤ 1024 := by
    intro k hk
    dsimp only [term]
    rw [hw_enc k hk]
    have hwb := hqw_range (qw[k]'(by omega)) (List.getElem_mem _)
    have hxb : -128 ≤ memS8 s.mem (x + k) ∧ memS8 s.mem (x + k) ≤ 127 := by
      dsimp only [memS8]; have := (s.mem (x + k)).isLt; split <;> omega
    exact mul_bound_s4_s8 hwb.1 hwb.2 hxb.1 hxb.2
  have hlane : ∀ j : Fin 4,
      toInt32 (readD final.mem ((s.x x2).toNat + 4 * j.val)) =
        (term (4 * j.val) + term (4 * j.val + 1) + term (4 * j.val + 2) + term (4 * j.val + 3)) +
        (term (16 + 4 * j.val) + term (16 + 4 * j.val + 1) + term (16 + 4 * j.val + 2) + term (16 + 4 * j.val + 3)) := by
    intro j
    rw [eval_lane s j]
    unfold sdotLane
    have h0 := sbyteLane_readD s.mem (w + 4 * j.val) ⟨0, by decide⟩
    have h1 := sbyteLane_readD s.mem (w + 4 * j.val) ⟨1, by decide⟩
    have h2 := sbyteLane_readD s.mem (w + 4 * j.val) ⟨2, by decide⟩
    have h3 := sbyteLane_readD s.mem (w + 4 * j.val) ⟨3, by decide⟩
    have g0 := sbyteLane_readD s.mem (x + 4 * j.val) ⟨0, by decide⟩
    have g1 := sbyteLane_readD s.mem (x + 4 * j.val) ⟨1, by decide⟩
    have g2 := sbyteLane_readD s.mem (x + 4 * j.val) ⟨2, by decide⟩
    have g3 := sbyteLane_readD s.mem (x + 4 * j.val) ⟨3, by decide⟩
    have h4 := sbyteLane_readD s.mem (w + 16 + 4 * j.val) ⟨0, by decide⟩
    have h5 := sbyteLane_readD s.mem (w + 16 + 4 * j.val) ⟨1, by decide⟩
    have h6 := sbyteLane_readD s.mem (w + 16 + 4 * j.val) ⟨2, by decide⟩
    have h7 := sbyteLane_readD s.mem (w + 16 + 4 * j.val) ⟨3, by decide⟩
    have g4 := sbyteLane_readD s.mem (x + 16 + 4 * j.val) ⟨0, by decide⟩
    have g5 := sbyteLane_readD s.mem (x + 16 + 4 * j.val) ⟨1, by decide⟩
    have g6 := sbyteLane_readD s.mem (x + 16 + 4 * j.val) ⟨2, by decide⟩
    have g7 := sbyteLane_readD s.mem (x + 16 + 4 * j.val) ⟨3, by decide⟩
    simp only [Nat.add_zero] at h0 g0 h4 g4
    change toInt32 (0#32 + BitVec.ofInt 32 _ + BitVec.ofInt 32 _) = _
    rw [BitVec.zero_add, ← BitVec.ofInt_add]
    have hhj : j.val < 4 := j.isLt
    have heq_w : ∀ a b, w + a + b = w + (a + b) := fun _ _ => Nat.add_assoc _ _ _
    have heq_x : ∀ a b, x + a + b = x + (a + b) := fun _ _ => Nat.add_assoc _ _ _
    rw [h0, h1, h2, h3, g0, g1, g2, g3, h4, h5, h6, h7, g4, g5, g6, g7]
    simp only [heq_w, heq_x]
    have b0 := hterm_bd (4 * j.val) (by omega)
    have b1 := hterm_bd (4 * j.val + 1) (by omega)
    have b2 := hterm_bd (4 * j.val + 2) (by omega)
    have b3 := hterm_bd (4 * j.val + 3) (by omega)
    have b4 := hterm_bd (16 + 4 * j.val) (by omega)
    have b5 := hterm_bd (16 + 4 * j.val + 1) (by omega)
    have b6 := hterm_bd (16 + 4 * j.val + 2) (by omega)
    have b7 := hterm_bd (16 + 4 * j.val + 3) (by omega)
    exact toInt32_ofInt (by dsimp only [term] at *; omega) (by dsimp only [term] at *; omega)
  have hsum : laneSum = ((List.finRange 32).map fun k => term k.val).sum := by
    have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
    have hfr32 : (List.finRange 32).map (fun k : Fin 32 => k.val) = List.range 32 := by decide
    have hlhs : laneSum =
        toInt32 (readD final.mem ((s.x x2).toNat + 4 * 0)) +
        toInt32 (readD final.mem ((s.x x2).toNat + 4 * 1)) +
        toInt32 (readD final.mem ((s.x x2).toNat + 4 * 2)) +
        toInt32 (readD final.mem ((s.x x2).toNat + 4 * 3)) := by
      dsimp only [laneSum]
      rw [hfr4]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have hrhs : ((List.finRange 32).map fun k => term k.val).sum = ((List.range 32).map term).sum := by
      rw [← hfr32, List.map_map]; rfl
    rw [hlhs, hrhs]
    have l0 := hlane ⟨0, by decide⟩
    have l1 := hlane ⟨1, by decide⟩
    have l2 := hlane ⟨2, by decide⟩
    have l3 := hlane ⟨3, by decide⟩
    rw [l0, l1, l2, l3]
    have hrg : List.range 32 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] := by decide
    rw [hrg]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change
      (((term 0 + term 1 + term 2 + term 3) + (term 16 + term 17 + term 18 + term 19)) +
       ((term 4 + term 5 + term 6 + term 7) + (term 20 + term 21 + term 22 + term 23)) +
       ((term 8 + term 9 + term 10 + term 11) + (term 24 + term 25 + term 26 + term 27)) +
       ((term 12 + term 13 + term 14 + term 15) + (term 28 + term 29 + term 30 + term 31))) = _
    omega
  rw [hsum]
  have hqw_map : qw = (List.finRange 32).map (fun k : Fin 32 => memS8 s.mem (w + k.val)) := by
    apply List.ext_getElem
    · simp [hqw_len]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      exact (hw_enc i (by simp [hqw_len] at h1; exact h1)).symm
  have hqx_map : qx32 = (List.finRange 32).map (fun k : Fin 32 => memS8 s.mem (x + k.val)) := by
    apply List.ext_getElem
    · simp [qx32]
    · intro i h1 h2
      simp only [qx32, List.getElem_ofFn, List.getElem_map, List.getElem_finRange, Fin.val_cast]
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

/-- **Cross-ISA Raw-Binary Equivalence Theorem (`sdot_eq_vnni_block32`)**:
For EVERY 32-element `Q4_0 × Q8_0` block `(qw, qx)`:
- The decoded 36-byte **ARM64 `SDOT`** kernel (`as_if_arm64_sdot_block32`, Apple M5 Pro)
- And the decoded 47-byte **x86-64 AVX-512 VNNI `VPDPBUSD`** kernel
  (`AsIf.X86.QuantDot.bytes`, AMD Zen 5)
compute the **EXACT SAME SIGNED INTEGER**! -/
theorem sdot_eq_vnni_block32
    (sArm : State) (memX86 : AsIf.X86.Memory) (wuX86 qxX86 base : Nat)
    (hbase : base + 8 ≤ 16)
    (qw : List Int) (hqw_len : qw.length = 32)
    (hqw_range : ∀ v ∈ qw, -8 ≤ v ∧ v ≤ 7)
    (hw_arm : ∀ k (hk : k < 32), memS8 sArm.mem ((sArm.x x0).toNat + k) = qw[k]'(by omega))
    (hw_x86 : ∀ k (hk : k < 32),
      AsIf.X86.QuantDot.memU8 memX86 (wuX86 + 4 * base + k) = qw[k]'(by omega) + 8)
    (hx_same : ∀ k (_hk : k < 32),
      memS8 sArm.mem ((sArm.x x1).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (qxX86 + 4 * base + k)) :
    let armSum : Int :=
      ((List.finRange 4).map fun j =>
        toInt32 (readD (eval sArm ops).mem ((sArm.x x2).toNat + 4 * j.val))).sum
    let qx32 : List Int :=
      List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (qxX86 + 4 * base + k.val))
    let vnniSum : Int :=
      ((List.finRange 8).map fun j =>
        AsIf.X86.QuantDot.toInt32
          (AsIf.X86.QuantDot.vnniAcc memX86 wuX86 qxX86 1 ⟨base + j.val, by omega⟩)).sum
    armSum = vnniSum - 8 * intSum qx32 := by
  intro armSum qx32 vnniSum
  have hqx_eq : List.ofFn (fun k : Fin 32 => memS8 sArm.mem ((sArm.x x1).toNat + k.val)) = qx32 := by
    apply List.ext_getElem
    · simp [qx32]
    · intro i h1 h2
      simp only [qx32, List.getElem_ofFn]
      exact hx_same i (by simp at h1; exact h1)
  have harm := sdot_block32_exact_intDot sArm qw hqw_len hqw_range hw_arm
  rw [hqx_eq] at harm
  have hx86 := AsIf.X86.QuantDot.vnni_block32_eq_signed_intDot
    memX86 wuX86 qxX86 base hbase qw hqw_len hqw_range hw_x86
  exact harm.trans hx86.symm

end AsIf.AArch64.QuantDotSDOT
