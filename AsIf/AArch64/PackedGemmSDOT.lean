import AsIf.AArch64.QuantDotSDOT
import AsIf.X86.PackedGemmVNNI

/-!
End-to-end **Raw-Binary ARM64 `SDOT` 2×2 Register-Tiled GEMM Proof & Multi-ISA
Cross-Binary Batch-Invariance Theorem** (`AsIf.AArch64.PackedGemmSDOT`).

1. Decodes the exact 100-byte ARMv8.4-A NEON `SDOT` 2-row × 2-token register-tiled
   GEMM microkernel `as_if_arm64_sdot_gemm_2x2_block32`
   (`kernels/aarch64/packed_gemm_sdot.S`) via `AsIf.AArch64.ISA.decodeBytes`.
2. Proves **`sdot_gemm_2x2_batch_invariant`** (Raw-Binary ARM64 `B=2` Batch-Invariance):
   Every one of the 4 stored 16-byte output tiles `(c00, c01, c10, c11)` computed by
   sharing weight loads `q4 = w0`, `q5 = w1` across tokens `q6 = x0`, `q7 = x1` is
   **BIT-FOR-BIT IDENTICAL** (all 4×4 `int32` lanes!) to running the decoded 36-byte
   `B=1` kernel `AsIf.AArch64.QuantDotSDOT.ops` independently on each `(row, token)` pair.
3. Proves **`sdot_gemm_2x2_exact_intDots`**: Summing the 4 `int32` lanes of each
   stored tile equals **EXACTLY `AsIf.QuantDot.intDot qw_r qx_t`** for all
   `qw_r ∈ [-8, 7]^32` and `qx_t ∈ [-128, 127]^32` with zero `int32` wraparound.
4. Proves **`sdot_gemm_2x2_eq_vnni_gemm_2x2`** (Multi-ISA Cross-Binary 2×2 GEMM
   Equivalence): The decoded 100-byte **Apple M5 Pro ARM64 `SDOT` 2×2 GEMM** and
   the decoded 118-byte **AMD Zen 5 x86-64 AVX-512 VNNI `VPDPBUSD` 2×2 GEMM**
   (`AsIf.X86.PackedGemmVNNI`) compute the exact same 4-tile matrix product on every
   2×2 `Q4_0 × Q8_0` block!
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

/-- Canonical 2-step `SDOT` lane expression for a single 32-element pair `(wAddr, xAddr)`. -/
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

/-- Exact symbolic output of all 4 stored 16-byte tiles `(c00, c01, c10, c11)`. -/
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

/-- Helper constructing a `B=1` single-block state with `(x0 := w, x1 := x, x2 := out)`. -/
private def mkSingleState (s : State) (wPtr xPtr outPtr : QWord) : State :=
  { s with x := fun r =>
      if r = x0 then wPtr
      else if r = x1 then xPtr
      else if r = x2 then outPtr
      else s.x r }

/-- **Raw-Binary ARM64 `B=2` Batch-Invariance Theorem**:
Every lane `i : Fin 4` of every tile `(c00, c01, c10, c11)` stored by the decoded
100-byte register-tiled 2×2 `SDOT` GEMM kernel is **BIT-FOR-BIT IDENTICAL** to
calling the decoded 36-byte `B=1` `as_if_arm64_sdot_block32` kernel independently! -/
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

/-- **End-to-End Raw-Binary ARM64 `SDOT` 2×2 Exact `intDot` Theorem**:
Summing each of the 4 stored 16-byte output tiles of `as_if_arm64_sdot_gemm_2x2_block32`
equals **EXACTLY** the 4 mathematical integer dot products `(intDot qw_r qx_t)` with zero
`int32` wraparound! -/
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

/-- **Multi-ISA Cross-Binary 2×2 Tiled GEMM Equivalence Theorem**:
The decoded 100-byte **Apple M5 Pro ARM64 `SDOT` 2×2 GEMM** (`AsIf.AArch64.PackedGemmSDOT.bytes`)
and the decoded 118-byte **AMD Zen 5 x86-64 AVX-512 VNNI 2×2 GEMM** (`AsIf.X86.PackedGemmVNNI.bytes`,
whose 4 stored ZMM tiles equal `vnniAcc` via `vnni_gemm_2x2_batch_invariant`) compute the
**EXACT SAME 4-TILE MATRIX PRODUCT** `(c00, c01, c10, c11)` on EVERY 2×2 `Q4_0 × Q8_0` block! -/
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
