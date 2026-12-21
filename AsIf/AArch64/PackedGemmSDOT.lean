import AsIf.AArch64.QuantDotSDOT
import AsIf.X86.PackedGemmVNNI

/-!
The product of two weight rows and two activation vectors of 32 bytes
`as_if_arm64_sdot_gemm_2x2_block32` from `kernels/aarch64/packed_gemm_sdot.S`,
decoded from its 100 bytes. The four outputs equal those of the single-pair
kernel in `QuantDotSDOT`, and their lane sums are the integer dot products for
4-bit weights. The last theorem relates them to the accumulator of the x86
kernel.
-/

namespace AsIf.AArch64.PackedGemmSDOT

open AsIf.AArch64.ISA AsIf.AArch64.QuantDotSDOT AsIf.QuantDot

/-- Exact 100-byte `.text` of `as_if_arm64_sdot_gemm_2x2_block32`
(`kernels/aarch64/packed_gemm_sdot.S`). -/
def bytes : List Byte :=
  [ 0x00, 0x04, 0x00, 0x4f,
    0x01, 0x04, 0x00, 0x4f,
    0x02, 0x04, 0x00, 0x4f,
    0x03, 0x04, 0x00, 0x4f,
    0x04, 0x00, 0xc0, 0x3d,
    0x25, 0x00, 0xc0, 0x3d,
    0x46, 0x00, 0xc0, 0x3d,
    0x67, 0x00, 0xc0, 0x3d,
    0x80, 0x94, 0x86, 0x4e,
    0x81, 0x94, 0x87, 0x4e,
    0xa2, 0x94, 0x86, 0x4e,
    0xa3, 0x94, 0x87, 0x4e,
    0x04, 0x04, 0xc0, 0x3d,
    0x25, 0x04, 0xc0, 0x3d,
    0x46, 0x04, 0xc0, 0x3d,
    0x67, 0x04, 0xc0, 0x3d,
    0x80, 0x94, 0x86, 0x4e,
    0x81, 0x94, 0x87, 0x4e,
    0xa2, 0x94, 0x86, 0x4e,
    0xa3, 0x94, 0x87, 0x4e,
    0x80, 0x00, 0x80, 0x3d,
    0x81, 0x04, 0x80, 0x3d,
    0x82, 0x08, 0x80, 0x3d,
    0x83, 0x0c, 0x80, 0x3d,
    0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev x4 : XReg := ⟨4, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩
private abbrev v7 : VReg := ⟨7, by decide⟩

def ops : List Instr :=
  [ .movi4sZero v0,
    .movi4sZero v1,
    .movi4sZero v2,
    .movi4sZero v3,
    .ldrQ v4 x0,
    .ldrQ v5 x1,
    .ldrQ v6 x2,
    .ldrQ v7 x3,
    .sdot4s v0 v4 v6,
    .sdot4s v1 v4 v7,
    .sdot4s v2 v5 v6,
    .sdot4s v3 v5 v7,
    .ldrQ16 v4 x0,
    .ldrQ16 v5 x1,
    .ldrQ16 v6 x2,
    .ldrQ16 v7 x3,
    .sdot4s v0 v4 v6,
    .sdot4s v1 v4 v7,
    .sdot4s v2 v5 v6,
    .sdot4s v3 v5 v7,
    .strQ   v0 x4,
    .strQ16 v1 x4,
    .strQ32 v2 x4,
    .strQ48 v3 x4,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

/-- Two `SDOT` steps over one pair of 32-byte vectors. -/
def sdotPairVec (mem : Memory) (wAddr xAddr : Nat) : Vec4 :=
  fun j =>
    sdotLane
      (sdotLane 0#32 (readD mem (wAddr + 4 * j.val)) (readD mem (xAddr + 4 * j.val)))
      (readD mem (wAddr + 16 + 4 * j.val))
      (readD mem (xAddr + 16 + 4 * j.val))

private theorem eval_mem_eq (s : State) :
    (eval s ops).mem =
      let m0 := storeVec4 s.mem (s.x x4).toNat (sdotPairVec s.mem (s.x x0).toNat (s.x x2).toNat)
      let m1 := storeVec4 m0 ((s.x x4).toNat + 16) (sdotPairVec s.mem (s.x x0).toNat (s.x x3).toNat)
      let m2 := storeVec4 m1 ((s.x x4).toNat + 32) (sdotPairVec s.mem (s.x x1).toNat (s.x x2).toNat)
      storeVec4 m2 ((s.x x4).toNat + 48) (sdotPairVec s.mem (s.x x1).toNat (s.x x3).toNat) := by
  simp [ops, eval, step, State.setV, loadVec4, v0, v1, v2, v3, v4, v5, v6, v7]
  rfl

/-- The four stored vectors. -/
theorem eval_tiles (s : State) (i : Fin 4) :
    let final := eval s ops
    let out := (s.x x4).toNat
    readD final.mem (out + 4 * i.val)      = sdotPairVec s.mem (s.x x0).toNat (s.x x2).toNat i ∧
    readD final.mem (out + 16 + 4 * i.val) = sdotPairVec s.mem (s.x x0).toNat (s.x x3).toNat i ∧
    readD final.mem (out + 32 + 4 * i.val) = sdotPairVec s.mem (s.x x1).toNat (s.x x2).toNat i ∧
    readD final.mem (out + 48 + 4 * i.val) = sdotPairVec s.mem (s.x x1).toNat (s.x x3).toNat i := by
  dsimp only
  rw [eval_mem_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change loadVec4 (storeVec4 (storeVec4 (storeVec4 (storeVec4 s.mem _ _) _ _) _ _) _ _) (s.x x4).toNat i = _
    rw [loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]
  · change loadVec4 (storeVec4 (storeVec4 (storeVec4 (storeVec4 s.mem _ _) _ _) _ _) _ _) ((s.x x4).toNat + 16) i = _
    rw [loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]
  · change loadVec4 (storeVec4 (storeVec4 (storeVec4 (storeVec4 s.mem _ _) _ _) _ _) _ _) ((s.x x4).toNat + 32) i = _
    rw [loadVec4_storeVec4_disjoint _ _ (by omega),
        loadVec4_storeVec4_same]
  · change loadVec4 (storeVec4 (storeVec4 (storeVec4 (storeVec4 s.mem _ _) _ _) _ _) _ _) ((s.x x4).toNat + 48) i = _
    rw [loadVec4_storeVec4_same]

/-- The state with the three pointers of a single-pair call. -/
private def mkSingleState (s : State) (wPtr xPtr outPtr : QWord) : State :=
  { s with x := fun r =>
      if r = x0 then wPtr
      else if r = x1 then xPtr
      else if r = x2 then outPtr
      else s.x r }

/-- Each stored lane equals the lane that the single-pair kernel stores for the
same row and vector. -/
theorem sdot_gemm_2x2_batch_invariant (s : State) (i : Fin 4) :
    let final := eval s ops
    let out := (s.x x4).toNat
    let s00 := mkSingleState s (s.x x0) (s.x x2) (s.x x4)
    let s01 := mkSingleState s (s.x x0) (s.x x3) (s.x x4)
    let s10 := mkSingleState s (s.x x1) (s.x x2) (s.x x4)
    let s11 := mkSingleState s (s.x x1) (s.x x3) (s.x x4)
    readD final.mem (out + 4 * i.val)      = readD (eval s00 QuantDotSDOT.ops).mem (out + 4 * i.val) ∧
    readD final.mem (out + 16 + 4 * i.val) = readD (eval s01 QuantDotSDOT.ops).mem (out + 4 * i.val) ∧
    readD final.mem (out + 32 + 4 * i.val) = readD (eval s10 QuantDotSDOT.ops).mem (out + 4 * i.val) ∧
    readD final.mem (out + 48 + 4 * i.val) = readD (eval s11 QuantDotSDOT.ops).mem (out + 4 * i.val) := by
  dsimp only
  have h := eval_tiles s i
  have h00 := QuantDotSDOT.eval_lane (mkSingleState s (s.x x0) (s.x x2) (s.x x4)) i
  have h01 := QuantDotSDOT.eval_lane (mkSingleState s (s.x x0) (s.x x3) (s.x x4)) i
  have h10 := QuantDotSDOT.eval_lane (mkSingleState s (s.x x1) (s.x x2) (s.x x4)) i
  have h11 := QuantDotSDOT.eval_lane (mkSingleState s (s.x x1) (s.x x3) (s.x x4)) i
  simp only [mkSingleState, x0, x1, x2, ↓reduceIte,
    show (⟨2, by decide⟩ : XReg) ≠ ⟨0, by decide⟩ by decide,
    show (⟨2, by decide⟩ : XReg) ≠ ⟨1, by decide⟩ by decide] at h00 h01 h10 h11
  exact ⟨h.1.trans h00.symm, h.2.1.trans h01.symm, h.2.2.1.trans h10.symm, h.2.2.2.trans h11.symm⟩

/-- Sum of the 4 stored `int32` lanes at byte offset `base`. -/
def tileSum (mem : Memory) (base : Nat) : Int :=
  ((List.finRange 4).map fun j => toInt32 (readD mem (base + 4 * j.val))).sum

/-- The lane sum of each output is the integer dot product of its row and vector,
for weights in `[-8, 7]` and any signed bytes. -/
theorem sdot_gemm_2x2_exact_intDots (s : State)
    (qw0 qw1 : List Int) (hqw0_len : qw0.length = 32) (hqw1_len : qw1.length = 32)
    (hqw0_rng : ∀ v ∈ qw0, -8 ≤ v ∧ v ≤ 7) (hqw1_rng : ∀ v ∈ qw1, -8 ≤ v ∧ v ≤ 7)
    (hw0_enc : ∀ k (hk : k < 32), memS8 s.mem ((s.x x0).toNat + k) = qw0[k]'(by omega))
    (hw1_enc : ∀ k (hk : k < 32), memS8 s.mem ((s.x x1).toNat + k) = qw1[k]'(by omega)) :
    let final := eval s ops
    let out := (s.x x4).toNat
    let qx0 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x x2).toNat + k.val))
    let qx1 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x x3).toNat + k.val))
    tileSum final.mem out        = intDot qw0 qx0 ∧
    tileSum final.mem (out + 16) = intDot qw0 qx1 ∧
    tileSum final.mem (out + 32) = intDot qw1 qx0 ∧
    tileSum final.mem (out + 48) = intDot qw1 qx1 := by
  dsimp only [tileSum]
  have hbi : ∀ j : Fin 4,
      readD (eval s ops).mem ((s.x x4).toNat + 4 * j.val) =
        readD (eval (mkSingleState s (s.x x0) (s.x x2) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val) ∧
      readD (eval s ops).mem ((s.x x4).toNat + 16 + 4 * j.val) =
        readD (eval (mkSingleState s (s.x x0) (s.x x3) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val) ∧
      readD (eval s ops).mem ((s.x x4).toNat + 32 + 4 * j.val) =
        readD (eval (mkSingleState s (s.x x1) (s.x x2) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val) ∧
      readD (eval s ops).mem ((s.x x4).toNat + 48 + 4 * j.val) =
        readD (eval (mkSingleState s (s.x x1) (s.x x3) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val) :=
    fun j => sdot_gemm_2x2_batch_invariant s j
  have h00 := QuantDotSDOT.sdot_block32_exact_intDot
    (mkSingleState s (s.x x0) (s.x x2) (s.x x4)) qw0 hqw0_len hqw0_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw0_enc k hk)
  have h01 := QuantDotSDOT.sdot_block32_exact_intDot
    (mkSingleState s (s.x x0) (s.x x3) (s.x x4)) qw0 hqw0_len hqw0_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw0_enc k hk)
  have h10 := QuantDotSDOT.sdot_block32_exact_intDot
    (mkSingleState s (s.x x1) (s.x x2) (s.x x4)) qw1 hqw1_len hqw1_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw1_enc k hk)
  have h11 := QuantDotSDOT.sdot_block32_exact_intDot
    (mkSingleState s (s.x x1) (s.x x3) (s.x x4)) qw1 hqw1_len hqw1_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw1_enc k hk)
  simp only [mkSingleState, x0, x1, x2, ↓reduceIte,
    show (⟨2, by decide⟩ : XReg) ≠ ⟨0, by decide⟩ by decide,
    show (⟨2, by decide⟩ : XReg) ≠ ⟨1, by decide⟩ by decide] at h00 h01 h10 h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval s ops).mem ((s.x x4).toNat + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState s (s.x x0) (s.x x2) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).1
    rw [hm]; exact h00
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval s ops).mem ((s.x x4).toNat + 16 + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState s (s.x x0) (s.x x3) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).2.1
    rw [hm]; exact h01
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval s ops).mem ((s.x x4).toNat + 32 + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState s (s.x x1) (s.x x2) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).2.2.1
    rw [hm]; exact h10
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval s ops).mem ((s.x x4).toNat + 48 + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState s (s.x x1) (s.x x3) (s.x x4)) QuantDotSDOT.ops).mem ((s.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).2.2.2
    rw [hm]; exact h11

/-- For the same weights and activations, each output sum equals the one computed
from `vnniAcc`. The x86 side is the accumulator, which
`PackedGemmVNNI.vnni_gemm_2x2_loop_correct` connects to the code. -/
theorem sdot_gemm_2x2_eq_vnni_gemm_2x2
    (sArm : State) (memX86 : AsIf.X86.Memory) (w0X w1X x0X x1X base : Nat)
    (hbase : base + 8 ≤ 16)
    (qw0 qw1 : List Int) (hqw0_len : qw0.length = 32) (hqw1_len : qw1.length = 32)
    (hqw0_rng : ∀ v ∈ qw0, -8 ≤ v ∧ v ≤ 7) (hqw1_rng : ∀ v ∈ qw1, -8 ≤ v ∧ v ≤ 7)
    (hw0_arm : ∀ k (hk : k < 32), memS8 sArm.mem ((sArm.x x0).toNat + k) = qw0[k]'(by omega))
    (hw1_arm : ∀ k (hk : k < 32), memS8 sArm.mem ((sArm.x x1).toNat + k) = qw1[k]'(by omega))
    (hw0_x86 : ∀ k (hk : k < 32),
      AsIf.X86.QuantDot.memU8 memX86 (w0X + 4 * base + k) = qw0[k]'(by omega) + 8)
    (hw1_x86 : ∀ k (hk : k < 32),
      AsIf.X86.QuantDot.memU8 memX86 (w1X + 4 * base + k) = qw1[k]'(by omega) + 8)
    (hx0_same : ∀ k (_hk : k < 32),
      memS8 sArm.mem ((sArm.x x2).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (x0X + 4 * base + k))
    (hx1_same : ∀ k (_hk : k < 32),
      memS8 sArm.mem ((sArm.x x3).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (x1X + 4 * base + k)) :
    let final := eval sArm ops
    let out := (sArm.x x4).toNat
    let qx0 : List Int :=
      List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (x0X + 4 * base + k.val))
    let qx1 : List Int :=
      List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (x1X + 4 * base + k.val))
    let vnniTile (wPtr xPtr : Nat) (qx : List Int) : Int :=
      ((List.finRange 8).map fun j =>
        AsIf.X86.QuantDot.toInt32
          (AsIf.X86.QuantDot.vnniAcc memX86 wPtr xPtr 1 ⟨base + j.val, by omega⟩)).sum -
        8 * intSum qx
    tileSum final.mem out        = vnniTile w0X x0X qx0 ∧
    tileSum final.mem (out + 16) = vnniTile w0X x1X qx1 ∧
    tileSum final.mem (out + 32) = vnniTile w1X x0X qx0 ∧
    tileSum final.mem (out + 48) = vnniTile w1X x1X qx1 := by
  dsimp only
  have hbi : ∀ j : Fin 4,
      readD (eval sArm ops).mem ((sArm.x x4).toNat + 4 * j.val) =
        readD (eval (mkSingleState sArm (sArm.x x0) (sArm.x x2) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val) ∧
      readD (eval sArm ops).mem ((sArm.x x4).toNat + 16 + 4 * j.val) =
        readD (eval (mkSingleState sArm (sArm.x x0) (sArm.x x3) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val) ∧
      readD (eval sArm ops).mem ((sArm.x x4).toNat + 32 + 4 * j.val) =
        readD (eval (mkSingleState sArm (sArm.x x1) (sArm.x x2) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val) ∧
      readD (eval sArm ops).mem ((sArm.x x4).toNat + 48 + 4 * j.val) =
        readD (eval (mkSingleState sArm (sArm.x x1) (sArm.x x3) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val) :=
    fun j => sdot_gemm_2x2_batch_invariant sArm j
  have h00 := QuantDotSDOT.sdot_eq_vnni_block32
    (mkSingleState sArm (sArm.x x0) (sArm.x x2) (sArm.x x4)) memX86 w0X x0X base hbase
    qw0 hqw0_len hqw0_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw0_arm k hk)
    hw0_x86
    (by intro k hk; simpa [mkSingleState, x0, x1] using hx0_same k hk)
  have h01 := QuantDotSDOT.sdot_eq_vnni_block32
    (mkSingleState sArm (sArm.x x0) (sArm.x x3) (sArm.x x4)) memX86 w0X x1X base hbase
    qw0 hqw0_len hqw0_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw0_arm k hk)
    hw0_x86
    (by intro k hk; simpa [mkSingleState, x0, x1] using hx1_same k hk)
  have h10 := QuantDotSDOT.sdot_eq_vnni_block32
    (mkSingleState sArm (sArm.x x1) (sArm.x x2) (sArm.x x4)) memX86 w1X x0X base hbase
    qw1 hqw1_len hqw1_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw1_arm k hk)
    hw1_x86
    (by intro k hk; simpa [mkSingleState, x0, x1] using hx0_same k hk)
  have h11 := QuantDotSDOT.sdot_eq_vnni_block32
    (mkSingleState sArm (sArm.x x1) (sArm.x x3) (sArm.x x4)) memX86 w1X x1X base hbase
    qw1 hqw1_len hqw1_rng
    (by intro k hk; simpa [mkSingleState, x0] using hw1_arm k hk)
    hw1_x86
    (by intro k hk; simpa [mkSingleState, x0, x1] using hx1_same k hk)
  simp only [mkSingleState, x0, x1, x2, ↓reduceIte,
    show (⟨2, by decide⟩ : XReg) ≠ ⟨0, by decide⟩ by decide,
    show (⟨2, by decide⟩ : XReg) ≠ ⟨1, by decide⟩ by decide] at h00 h01 h10 h11
  dsimp only [tileSum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval sArm ops).mem ((sArm.x x4).toNat + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState sArm (sArm.x x0) (sArm.x x2) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).1
    rw [hm]; exact h00
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval sArm ops).mem ((sArm.x x4).toNat + 16 + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState sArm (sArm.x x0) (sArm.x x3) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).2.1
    rw [hm]; exact h01
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval sArm ops).mem ((sArm.x x4).toNat + 32 + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState sArm (sArm.x x1) (sArm.x x2) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).2.2.1
    rw [hm]; exact h10
  · have hm : (List.finRange 4).map (fun j => toInt32 (readD (eval sArm ops).mem ((sArm.x x4).toNat + 48 + 4 * j.val))) =
        (List.finRange 4).map (fun j => toInt32 (readD (eval (mkSingleState sArm (sArm.x x1) (sArm.x x3) (sArm.x x4)) QuantDotSDOT.ops).mem ((sArm.x x4).toNat + 4 * j.val))) :=
      List.map_congr_left fun j _ => congrArg toInt32 (hbi j).2.2.2
    rw [hm]; exact h11

end AsIf.AArch64.PackedGemmSDOT
