import AsIf.RISCV.QuantDotRVV
import AsIf.AArch64.PackedGemmSDOT

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 2×2 Register-Tiled Quantized GEMM Verification**
(`AsIf.RISCV.PackedGemmRVV`) + **6th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512 VNNI (118 B) == ARM64 NEON SDOT (100 B) == RISC-V RVV 1.0 (126 B)`**

1. Decodes all 126 raw ELF `.text` bytes of `as_if_rvv_gemm_2x2_block32`
   (`kernels/riscv/packed_gemm_rvv.S`, SHA-256 `5325cd84e5247321...`) via
   `AsIf.RISCV.ISA.decodeBytes` (`decode_ok`).
2. Proves Vector-Length-Agnostic correctness for **EVERY RVV 1.0 `VLEN ≥ 128`**
   (`s.vlmax ≥ 4`):
   - `rvv_gemm_2x2_batch_invariant`: each of the 4 stored `int32` output cells
     `out[0..3]` equals the single-vector `QuantDotRVV` dot product (zero cross-row
     or cross-token interference!).
   - `rvv_gemm_2x2_exact_intDots`: all 4 cells equal exact mathematical
     `AsIf.QuantDot.intDot` (`w0·x0`, `w0·x1`, `w1·x0`, `w1·x1`) with zero `int16`
     or `int32` wraparound, and memory outside `[out, out + 16)` is untouched!
   - **`three_isa_packed_gemm_2x2_equiv`**: proves all 4 matrix cells computed by
     the decoded 126-byte **RISC-V RVV 1.0**, 100-byte **ARM64 `SDOT`**, and
     118-byte **x86-64 AVX-512 VNNI** binaries are **IDENTICAL**!
-/

namespace AsIf.RISCV.PackedGemmRVV

open AsIf.RISCV.ISA AsIf.RISCV.QuantDotRVV AsIf.QuantDot

/-- Exact 126-byte `.text` of `as_if_rvv_gemm_2x2_block32` (`build/packed_gemm_rvv-riscv64.o`). -/
def bytes : List Byte :=
  [ 0x93, 0x02, 0x00, 0x02, 0x57, 0xf0, 0x12, 0x0c, 0x07, 0x01, 0x05, 0x02,
    0x07, 0x82, 0x05, 0x02, 0x07, 0x03, 0x06, 0x02, 0x07, 0x84, 0x06, 0x02,
    0x57, 0x26, 0x23, 0xee, 0x57, 0x28, 0x24, 0xee, 0x57, 0x2a, 0x43, 0xee,
    0x57, 0x2c, 0x44, 0xee, 0x57, 0xf0, 0x00, 0xcd, 0xd7, 0x30, 0x00, 0x5e,
    0x13, 0x03, 0x47, 0x00, 0x93, 0x03, 0x87, 0x00, 0x13, 0x0e, 0xc7, 0x00,
    0x57, 0xf0, 0xa2, 0x0c, 0x57, 0x80, 0xc0, 0xc6, 0x57, 0xf0, 0x00, 0xcd,
    0x27, 0x60, 0x07, 0x02, 0x57, 0xf0, 0xa2, 0x0c, 0x57, 0x80, 0x00, 0xc7,
    0x57, 0xf0, 0x00, 0xcd, 0x27, 0x60, 0x03, 0x02, 0x57, 0xf0, 0xa2, 0x0c,
    0x57, 0x80, 0x40, 0xc7, 0x57, 0xf0, 0x00, 0xcd, 0x27, 0xe0, 0x03, 0x02,
    0x57, 0xf0, 0xa2, 0x0c, 0x57, 0x80, 0x80, 0xc7, 0x57, 0xf0, 0x00, 0xcd,
    0x27, 0x60, 0x0e, 0x02, 0x82, 0x80 ]

private abbrev r0  : Reg  := ⟨0, by decide⟩
private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev t1  : Reg  := ⟨6, by decide⟩
private abbrev t2  : Reg  := ⟨7, by decide⟩
private abbrev t3  : Reg  := ⟨28, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev a4  : Reg  := ⟨14, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v6  : VReg := ⟨6, by decide⟩
private abbrev v8  : VReg := ⟨8, by decide⟩
private abbrev v12 : VReg := ⟨12, by decide⟩
private abbrev v16 : VReg := ⟨16, by decide⟩
private abbrev v20 : VReg := ⟨20, by decide⟩
private abbrev v24 : VReg := ⟨24, by decide⟩

def ops : List Instr :=
  [ .addi t0 r0 32,
    .vsetvliE8M2 r0 t0,
    .vle8 v2 a0,
    .vle8 v4 a1,
    .vle8 v6 a2,
    .vle8 v8 a3,
    .vwmulVv v12 v2 v6,
    .vwmulVv v16 v2 v8,
    .vwmulVv v20 v4 v6,
    .vwmulVv v24 v4 v8,
    .vsetivliE32M1 r0 1,
    .vmvVi v1 0,
    .addi t1 a4 4,
    .addi t2 a4 8,
    .addi t3 a4 12,
    .vsetvliE16M4 r0 t0,
    .vwredsumVs v0 v12 v1,
    .vsetivliE32M1 r0 1,
    .vse32 v0 a4,
    .vsetvliE16M4 r0 t0,
    .vwredsumVs v0 v16 v1,
    .vsetivliE32M1 r0 1,
    .vse32 v0 t1,
    .vsetvliE16M4 r0 t0,
    .vwredsumVs v0 v20 v1,
    .vsetivliE32M1 r0 1,
    .vse32 v0 t2,
    .vsetvliE16M4 r0 t0,
    .vwredsumVs v0 v24 v1,
    .vsetivliE32M1 r0 1,
    .vse32 v0 t3,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

/-- Construct the single-vector `QuantDotRVV` state for one `(w, x)` pair. -/
def mkSingleState (s : State) (pw px : QWord) : State :=
  { s with x := fun r => if r = a0 then pw else if r = a1 then px else s.x r }

private def vwmulLane (mem : Memory) (pw px : Nat) (i : Nat) : DWord :=
  BitVec.ofNat 32 (BitVec.ofInt 16 (memS8 mem (pw + i) * memS8 mem (px + i))).toNat

private def cellSum32 (mem : Memory) (pw px : Nat) : DWord :=
  BitVec.ofInt 32 (sumRange (fun i => s16OfWord (vwmulLane mem pw px i)) 32)

private theorem s8OfWord_ofByte (b : Byte) :
    s8OfWord (BitVec.ofNat 32 b.toNat) = if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256 := by
  have hb := b.isLt
  unfold s8OfWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.mod_eq_of_lt hb]

private theorem add_imm_toNat (a : QWord) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofInt 64 k).toNat = a.toNat + k := by
  have hbi : BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.emod_eq_of_lt (by omega) (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rw [hbi, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt h]

private def opsPrep : List Instr :=
  [ .addi t0 r0 32,
    .vsetvliE8M2 r0 t0,
    .vle8 v2 a0,
    .vle8 v4 a1,
    .vle8 v6 a2,
    .vle8 v8 a3,
    .vwmulVv v12 v2 v6,
    .vwmulVv v16 v2 v8,
    .vwmulVv v20 v4 v6,
    .vwmulVv v24 v4 v8,
    .vsetivliE32M1 r0 1,
    .vmvVi v1 0,
    .addi t1 a4 4,
    .addi t2 a4 8,
    .addi t3 a4 12 ]

private def opsRedStore (vs : VReg) (addr : Reg) : List Instr :=
  [ .vsetvliE16M4 r0 t0,
    .vwredsumVs v0 vs v1,
    .vsetivliE32M1 r0 1,
    .vse32 v0 addr ]

private theorem ops_split :
    ops = opsPrep ++ (opsRedStore v12 a4 ++ (opsRedStore v16 t1 ++
          (opsRedStore v20 t2 ++ (opsRedStore v24 t3 ++ [.ret])))) := rfl

private theorem eval_append (s : State) (l1 l2 : List Instr) :
    eval s (l1 ++ l2) = eval (eval s l1) l2 := by
  induction l1 generalizing s with
  | nil => rfl
  | cons o os ih => exact ih (step s o)

private theorem s8OfWord_setWidth (b : Byte) :
    s8OfWord (BitVec.setWidth 32 b) = memS8 (fun _ => b) 0 := by
  have : BitVec.setWidth 32 b = BitVec.ofNat 32 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 32))]
  rw [this]; exact s8OfWord_ofByte b

private theorem eval_opsPrep (s : State) (hvl : 4 ≤ s.vlmax)
    (hout : (s.x a4).toNat + 16 < 2 ^ 64) :
    let st := eval s opsPrep
    st.mem = s.mem ∧
    st.vlmax = s.vlmax ∧
    st.x t0 = 32#64 ∧
    st.x a4 = s.x a4 ∧
    (st.x t1).toNat = (s.x a4).toNat + 4 ∧
    (st.x t2).toNat = (s.x a4).toNat + 8 ∧
    (st.x t3).toNat = (s.x a4).toNat + 12 ∧
    st.v v1 0 = 0#32 ∧
    (∀ i, st.v v12 i = vwmulLane s.mem (s.x a0).toNat (s.x a2).toNat i) ∧
    (∀ i, st.v v16 i = vwmulLane s.mem (s.x a0).toNat (s.x a3).toNat i) ∧
    (∀ i, st.v v20 i = vwmulLane s.mem (s.x a1).toNat (s.x a2).toNat i) ∧
    (∀ i, st.v v24 i = vwmulLane s.mem (s.x a1).toNat (s.x a3).toNat i) := by
  dsimp only
  have hmin32 : min 32 (8 * s.vlmax) = 32 := Nat.min_eq_left (by omega)
  have hmin1  : min 1 s.vlmax = 1 := Nat.min_eq_left (by omega)
  have hout14 : (s.x 14).toNat + 16 < 2 ^ 64 := hout
  have h4  : ((s.x 14).toNat + 4)  % 18446744073709551616 = (s.x 14).toNat + 4  := Nat.mod_eq_of_lt (by omega)
  have h8  : ((s.x 14).toNat + 8)  % 18446744073709551616 = (s.x 14).toNat + 8  := Nat.mod_eq_of_lt (by omega)
  have h12 : ((s.x 14).toNat + 12) % 18446744073709551616 = (s.x 14).toNat + 12 := Nat.mod_eq_of_lt (by omega)
  have hlane : ∀ pw px i,
      BitVec.ofNat 32 (s8OfWord (BitVec.setWidth 32 (s.mem (pw + i))) *
        s8OfWord (BitVec.setWidth 32 (s.mem (px + i))) % 65536).toNat =
      vwmulLane s.mem pw px i := by
    intro pw px i
    unfold vwmulLane
    have h1 := s8OfWord_setWidth (s.mem (pw + i))
    have h2 := s8OfWord_setWidth (s.mem (px + i))
    change s8OfWord (BitVec.setWidth 32 (s.mem (pw + i))) = memS8 s.mem (pw + i) at h1
    change s8OfWord (BitVec.setWidth 32 (s.mem (px + i))) = memS8 s.mem (px + i) at h2
    rw [h1, h2, BitVec.toNat_ofInt]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [opsPrep, eval, step, State.setX, State.setV]
  · simp [opsPrep, eval, step, State.setX, State.setV]
  · simp [opsPrep, eval, step, State.readX, State.setX, State.setV, r0, t0, t1, t2, t3]
  · simp [opsPrep, eval, step, State.setX, State.setV, a4, t0, t1, t2, t3]
  · simp [opsPrep, eval, step, State.readX, State.setX, State.setV, a4, t0, t1, t2, t3, h4]
  · simp [opsPrep, eval, step, State.readX, State.setX, State.setV, a4, t0, t1, t2, t3, h8]
  · simp [opsPrep, eval, step, State.readX, State.setX, State.setV, a4, t0, t1, t2, t3, h12]
  · simp [opsPrep, eval, step, State.setX, State.setV, v1, hmin1]
  · intro i; simp [opsPrep, eval, step, State.readX, State.setX, State.setV,
      r0, t0, a0, a1, a2, a3, v1, v2, v4, v6, v8, v12, v16, v20, v24, hmin32, hlane]
  · intro i; simp [opsPrep, eval, step, State.readX, State.setX, State.setV,
      r0, t0, a0, a1, a2, a3, v1, v2, v4, v6, v8, v12, v16, v20, v24, hmin32, hlane]
  · intro i; simp [opsPrep, eval, step, State.readX, State.setX, State.setV,
      r0, t0, a0, a1, a2, a3, v1, v2, v4, v6, v8, v12, v16, v20, v24, hmin32, hlane]
  · intro i; simp [opsPrep, eval, step, State.readX, State.setX, State.setV,
      r0, t0, a0, a1, a2, a3, v1, v2, v4, v6, v8, v12, v16, v20, v24, hmin32, hlane]

private theorem eval_opsRedStore (st : State) (vs : VReg) (addr : Reg)
    (hvl : 4 ≤ st.vlmax) (ht0 : st.x t0 = 32#64) (hv1 : st.v v1 0 = 0#32)
    (haddr : addr.val ≠ 0)
    (pw px : Nat) (mem0 : Memory) (hlanes : ∀ i, st.v vs i = vwmulLane mem0 pw px i) :
    let st' := eval st (opsRedStore vs addr)
    st'.mem = storeVec32 st.mem (st.x addr).toNat 1
      (fun i => if i = 0 then cellSum32 mem0 pw px else st.v v0 i) ∧
    st'.vlmax = st.vlmax ∧
    st'.x = st.x ∧
    st'.v v1 0 = 0#32 ∧
    (∀ vr : VReg, vr ≠ v0 → st'.v vr = st.v vr) := by
  dsimp only
  have hmin32 : min 32 (8 * st.vlmax) = 32 := Nat.min_eq_left (by omega)
  have hmin1  : min 1 st.vlmax = 1 := Nat.min_eq_left (by omega)
  have hr0 : r0.val = 0 := rfl
  have ht0v : t0.val ≠ 0 := by decide
  have hv10 : v1 ≠ v0 := by decide
  have hread_t0 : st.readX t0 = 32#64 := by
    unfold State.readX; rw [ite_eq_right ht0v, ht0]
  have hset_r0 : ∀ (s1 : State) (w : QWord), s1.setX r0 w = s1 := by
    intro s1 w; unfold State.setX; rw [ite_eq_left hr0]
  have hsum : sumRange (fun i => s16OfWord (st.v vs i)) 32 =
      sumRange (fun i => s16OfWord (vwmulLane mem0 pw px i)) 32 :=
    congrArg (fun f => sumRange f 32) (funext fun i => congrArg s16OfWord (hlanes i))
  have hcell : st.v v1 0 + BitVec.ofInt 32
      (sumRange (fun i => s16OfWord (st.v vs i)) (min 32 (8 * st.vlmax))) =
      cellSum32 mem0 pw px := by
    rw [hmin32, hv1, BitVec.zero_add, hsum]; rfl
  have h32 : (32#64).toNat = 32 := by simp
  let vNew : VReg → Nat → DWord :=
    fun r => if r = v0 then (fun i => if i = 0 then cellSum32 mem0 pw px else st.v v0 i) else st.v r
  have hstep1 : step st (.vsetvliE16M4 r0 t0) = ({ st with vl := min 32 (8 * st.vlmax) } : State) := by
    simp only [step, hread_t0, h32, hset_r0]
  have hstep2 : step ({ st with vl := min 32 (8 * st.vlmax) } : State) (.vwredsumVs v0 vs v1) =
      ({ st with vl := min 32 (8 * st.vlmax), v := vNew } : State) := by
    simp only [step, hcell, State.setV, vNew]
  have hstep3 : step ({ st with vl := min 32 (8 * st.vlmax), v := vNew } : State) (.vsetivliE32M1 r0 1) =
      ({ st with vl := 1, v := vNew } : State) := by
    simp only [step, hmin1, hset_r0]
  let memNew : Memory :=
    storeVec32 st.mem (st.x addr).toNat 1 (fun i => if i = 0 then cellSum32 mem0 pw px else st.v v0 i)
  have hstep : eval st (opsRedStore vs addr) = ({ st with vl := 1, v := vNew, mem := memNew } : State) := by
    simp only [opsRedStore, eval, List.foldl, hstep1, hstep2, hstep3]
    simp only [step]
    have hrx : ({ st with vl := 1, v := vNew } : State).readX addr = st.x addr := by
      unfold State.readX; exact ite_eq_right haddr
    have hv0 : vNew v0 = fun i => if i = 0 then cellSum32 mem0 pw px else st.v v0 i := by
      simp [vNew]
    rw [hrx, hv0]
  rw [hstep]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only [vNew]; rw [ite_eq_right hv10]; exact hv1
  · intro vr hvr; dsimp only [vNew]; rw [ite_eq_right hvr]

private theorem eval_cells (s : State) (hvl : 4 ≤ s.vlmax)
    (hout : (s.x a4).toNat + 16 < 2 ^ 64) :
    let final := eval s ops
    let pOut := (s.x a4).toNat
    readD final.mem pOut        = cellSum32 s.mem (s.x a0).toNat (s.x a2).toNat ∧
    readD final.mem (pOut + 4)  = cellSum32 s.mem (s.x a0).toNat (s.x a3).toNat ∧
    readD final.mem (pOut + 8)  = cellSum32 s.mem (s.x a1).toNat (s.x a2).toNat ∧
    readD final.mem (pOut + 12) = cellSum32 s.mem (s.x a1).toNat (s.x a3).toNat ∧
    (∀ p : Nat, (p < pOut ∨ pOut + 16 ≤ p) → final.mem p = s.mem p) := by
  dsimp only
  rw [ops_split, eval_append, eval_append, eval_append, eval_append, eval_append]
  have ⟨hpmem, hpvl, hpt0, hpa4, hpt1, hpt2, hpt3, hpv1, hp12, hp16, hp20, hp24⟩ :=
    eval_opsPrep s hvl hout
  generalize hst0 : eval s opsPrep = st0 at hpmem hpvl hpt0 hpa4 hpt1 hpt2 hpt3 hpv1 hp12 hp16 hp20 hp24 ⊢
  have ⟨hm1, hvl1, hx1, hv1_1, hvo1⟩ := eval_opsRedStore st0 v12 a4 (by omega) hpt0 hpv1
    (by decide) (s.x a0).toNat (s.x a2).toNat s.mem hp12
  generalize hst1 : eval st0 (opsRedStore v12 a4) = st1 at hm1 hvl1 hx1 hv1_1 hvo1 ⊢
  have ⟨hm2, hvl2, hx2, hv1_2, hvo2⟩ := eval_opsRedStore st1 v16 t1 (by omega) (by rw [hx1]; exact hpt0) hv1_1
    (by decide) (s.x a0).toNat (s.x a3).toNat s.mem (fun i => by rw [hvo1 v16 (by decide)]; exact hp16 i)
  generalize hst2 : eval st1 (opsRedStore v16 t1) = st2 at hm2 hvl2 hx2 hv1_2 hvo2 ⊢
  have ⟨hm3, hvl3, hx3, hv1_3, hvo3⟩ := eval_opsRedStore st2 v20 t2 (by omega) (by rw [hx2, hx1]; exact hpt0) hv1_2
    (by decide) (s.x a1).toNat (s.x a2).toNat s.mem
    (fun i => by rw [hvo2 v20 (by decide), hvo1 v20 (by decide)]; exact hp20 i)
  generalize hst3 : eval st2 (opsRedStore v20 t2) = st3 at hm3 hvl3 hx3 hv1_3 hvo3 ⊢
  have ⟨hm4, _, _, _, _⟩ := eval_opsRedStore st3 v24 t3 (by omega) (by rw [hx3, hx2, hx1]; exact hpt0) hv1_3
    (by decide) (s.x a1).toNat (s.x a3).toNat s.mem
    (fun i => by rw [hvo3 v24 (by decide), hvo2 v24 (by decide), hvo1 v24 (by decide)]; exact hp24 i)
  have hret : (eval (eval st3 (opsRedStore v24 t3)) [.ret]).mem = (eval st3 (opsRedStore v24 t3)).mem := rfl
  rw [hret, hm4, hm3, hm2, hm1, hpmem, hx3, hx2, hx1, hpa4, hpt1, hpt2, hpt3]
  have hread0 : ∀ (m : Memory) (base : Nat) (val : DWord) (rest : Nat → DWord),
      readD (storeVec32 m base 1 (fun i => if i = 0 then val else rest i)) base = val := by
    intro m base val rest
    have h := readD_storeVec32_same m base 1 (fun i => if i = 0 then val else rest i) (i := 0) (by decide)
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [readD_storeVec32_disjoint _ _ (by omega), readD_storeVec32_disjoint _ _ (by omega),
        readD_storeVec32_disjoint _ _ (by omega)]
    exact hread0 _ _ _ _
  · rw [readD_storeVec32_disjoint _ _ (by omega), readD_storeVec32_disjoint _ _ (by omega)]
    exact hread0 _ _ _ _
  · rw [readD_storeVec32_disjoint _ _ (by omega)]
    exact hread0 _ _ _ _
  · exact hread0 _ _ _ _
  · intro p hp
    rw [storeVec32_outside _ _ (by omega), storeVec32_outside _ _ (by omega),
        storeVec32_outside _ _ (by omega), storeVec32_outside _ _ (by omega)]

/-- **Raw-ELF RISC-V RVV 1.0 2×2 Batch-Invariance Theorem**:
Every one of the 4 stored 32-bit cells `out[0..3]` sign-extended to 64 bits equals
executing the single-vector `QuantDotRVV` kernel (`as_if_rvv_quantdot_block32`) on
that cell's `(w_r, x_t)` pair alone — proving zero cross-row or cross-token drift! -/
theorem rvv_gemm_2x2_batch_invariant (s : State) (hvl : 4 ≤ s.vlmax)
    (hout : (s.x a4).toNat + 16 < 2 ^ 64) :
    let final := eval s ops
    let pOut := (s.x a4).toNat
    BitVec.ofInt 64 (s32OfWord (readD final.mem pOut))        = (eval (mkSingleState s (s.x a0) (s.x a2)) QuantDotRVV.ops).x a0 ∧
    BitVec.ofInt 64 (s32OfWord (readD final.mem (pOut + 4)))  = (eval (mkSingleState s (s.x a0) (s.x a3)) QuantDotRVV.ops).x a0 ∧
    BitVec.ofInt 64 (s32OfWord (readD final.mem (pOut + 8)))  = (eval (mkSingleState s (s.x a1) (s.x a2)) QuantDotRVV.ops).x a0 ∧
    BitVec.ofInt 64 (s32OfWord (readD final.mem (pOut + 12))) = (eval (mkSingleState s (s.x a1) (s.x a3)) QuantDotRVV.ops).x a0 := by
  dsimp only
  have ⟨hc00, hc01, hc10, hc11, _⟩ := eval_cells s hvl hout
  have h00 := QuantDotRVV.eval_a0 (mkSingleState s (s.x a0) (s.x a2)) hvl
  have h01 := QuantDotRVV.eval_a0 (mkSingleState s (s.x a0) (s.x a3)) hvl
  have h10 := QuantDotRVV.eval_a0 (mkSingleState s (s.x a1) (s.x a2)) hvl
  have h11 := QuantDotRVV.eval_a0 (mkSingleState s (s.x a1) (s.x a3)) hvl
  change (eval (mkSingleState s (s.x a0) (s.x a2)) QuantDotRVV.ops).x a0 =
    BitVec.ofInt 64 (s32OfWord (cellSum32 s.mem (s.x a0).toNat (s.x a2).toNat)) at h00
  change (eval (mkSingleState s (s.x a0) (s.x a3)) QuantDotRVV.ops).x a0 =
    BitVec.ofInt 64 (s32OfWord (cellSum32 s.mem (s.x a0).toNat (s.x a3).toNat)) at h01
  change (eval (mkSingleState s (s.x a1) (s.x a2)) QuantDotRVV.ops).x a0 =
    BitVec.ofInt 64 (s32OfWord (cellSum32 s.mem (s.x a1).toNat (s.x a2).toNat)) at h10
  change (eval (mkSingleState s (s.x a1) (s.x a3)) QuantDotRVV.ops).x a0 =
    BitVec.ofInt 64 (s32OfWord (cellSum32 s.mem (s.x a1).toNat (s.x a3).toNat)) at h11
  rw [hc00, hc01, hc10, hc11, h00, h01, h10, h11]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **End-to-End VLA Raw-ELF RISC-V RVV 1.0 2×2 Exact `intDot` Theorem**:
For EVERY RVV 1.0 processor (`VLEN ≥ 128`), executing all 126 decoded ELF bytes
stores the 4 exact signed mathematical integer dot products in `out[0..3]` with
zero `int16`/`int32` wraparound and full memory frame isolation outside `[out, out + 16)`. -/
theorem rvv_gemm_2x2_exact_intDots (s : State) (hvl : 4 ≤ s.vlmax)
    (hout : (s.x a4).toNat + 16 < 2 ^ 64)
    (qw0 qw1 : List Int) (hqw0_len : qw0.length = 32) (hqw1_len : qw1.length = 32)
    (hqw0_rng : ∀ v ∈ qw0, -8 ≤ v ∧ v ≤ 7) (hqw1_rng : ∀ v ∈ qw1, -8 ≤ v ∧ v ≤ 7)
    (hw0_enc : ∀ k (hk : k < 32), memS8 s.mem ((s.x a0).toNat + k) = qw0[k]'(by omega))
    (hw1_enc : ∀ k (hk : k < 32), memS8 s.mem ((s.x a1).toNat + k) = qw1[k]'(by omega)) :
    let final := eval s ops
    let pOut := (s.x a4).toNat
    let qx0 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x a2).toNat + k.val))
    let qx1 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x a3).toNat + k.val))
    s32OfWord (readD final.mem pOut)        = intDot qw0 qx0 ∧
    s32OfWord (readD final.mem (pOut + 4))  = intDot qw0 qx1 ∧
    s32OfWord (readD final.mem (pOut + 8))  = intDot qw1 qx0 ∧
    s32OfWord (readD final.mem (pOut + 12)) = intDot qw1 qx1 ∧
    (∀ p : Nat, (p < pOut ∨ pOut + 16 ≤ p) → final.mem p = s.mem p) := by
  dsimp only
  let qx0 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x a2).toNat + k.val))
  let qx1 : List Int := List.ofFn (fun k : Fin 32 => memS8 s.mem ((s.x a3).toNat + k.val))
  have hbi := rvv_gemm_2x2_batch_invariant s hvl hout
  have ⟨_, _, _, _, hframe⟩ := eval_cells s hvl hout
  have h00 := QuantDotRVV.rvv_block32_exact_intDot (mkSingleState s (s.x a0) (s.x a2)) hvl
    qw0 hqw0_len hqw0_rng (fun k hk => hw0_enc k hk)
  have h01 := QuantDotRVV.rvv_block32_exact_intDot (mkSingleState s (s.x a0) (s.x a3)) hvl
    qw0 hqw0_len hqw0_rng (fun k hk => hw0_enc k hk)
  have h10 := QuantDotRVV.rvv_block32_exact_intDot (mkSingleState s (s.x a1) (s.x a2)) hvl
    qw1 hqw1_len hqw1_rng (fun k hk => hw1_enc k hk)
  have h11 := QuantDotRVV.rvv_block32_exact_intDot (mkSingleState s (s.x a1) (s.x a3)) hvl
    qw1 hqw1_len hqw1_rng (fun k hk => hw1_enc k hk)
  change toInt64 ((eval (mkSingleState s (s.x a0) (s.x a2)) QuantDotRVV.ops).x a0) = intDot qw0 qx0 at h00
  change toInt64 ((eval (mkSingleState s (s.x a0) (s.x a3)) QuantDotRVV.ops).x a0) = intDot qw0 qx1 at h01
  change toInt64 ((eval (mkSingleState s (s.x a1) (s.x a2)) QuantDotRVV.ops).x a0) = intDot qw1 qx0 at h10
  change toInt64 ((eval (mkSingleState s (s.x a1) (s.x a3)) QuantDotRVV.ops).x a0) = intDot qw1 qx1 at h11
  have hs32_to64 : ∀ w : DWord, toInt64 (BitVec.ofInt 64 (s32OfWord w)) = s32OfWord w := by
    intro w
    have hw : -(2 ^ 31 : Int) ≤ s32OfWord w ∧ s32OfWord w < 2 ^ 31 := by
      unfold s32OfWord; have := w.isLt; split <;> omega
    unfold toInt64
    rw [BitVec.toNat_ofInt]
    have hmod : (s32OfWord w % ((2 ^ 64 : Nat) : Int)).toNat =
        if 0 ≤ s32OfWord w then (s32OfWord w).toNat else (s32OfWord w + 2 ^ 64).toNat := by
      split
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      · have h1 : s32OfWord w % ((2 ^ 64 : Nat) : Int) = s32OfWord w + 2 ^ 64 := by omega
        rw [h1]
    rw [hmod]
    split <;> split <;> omega
  refine ⟨?_, ?_, ?_, ?_, hframe⟩
  · rw [← hs32_to64, hbi.1]; exact h00
  · rw [← hs32_to64, hbi.2.1]; exact h01
  · rw [← hs32_to64, hbi.2.2.1]; exact h10
  · rw [← hs32_to64, hbi.2.2.2]; exact h11

/-- **6th 3-ISA Raw-ELF Equivalence Theorem (`PackedGemm` 2×2 Quantized GEMM)**:
For EVERY 2×2 `Q4_0 × Q8_0` block `(qw0, qw1, qx0, qx1)` and EVERY RVV `VLEN ≥ 128`:
  - Decoded 126-byte **RISC-V RV64GCV RVV 1.0** ELF (`as_if_rvv_gemm_2x2_block32`),
  - Decoded 100-byte **ARM64 NEON `SDOT`** Mach-O/ELF (`as_if_arm64_sdot_gemm_2x2_block32`), and
  - Decoded 118-byte **x86-64 AVX-512 VNNI** ELF (`as_if_vnni_gemm_2x2_loop`)
compute the **EXACT SAME 4-TILE MATRIX PRODUCT** `(c00, c01, c10, c11)`! -/
theorem three_isa_packed_gemm_2x2_equiv
    (sRv : State) (hvl : 4 ≤ sRv.vlmax) (hout : (sRv.x a4).toNat + 16 < 2 ^ 64)
    (sArm : AsIf.AArch64.ISA.State)
    (memX86 : AsIf.X86.Memory) (w0X w1X x0X x1X base : Nat) (hbase : base + 8 ≤ 16)
    (qw0 qw1 : List Int) (hqw0_len : qw0.length = 32) (hqw1_len : qw1.length = 32)
    (hqw0_rng : ∀ v ∈ qw0, -8 ≤ v ∧ v ≤ 7) (hqw1_rng : ∀ v ∈ qw1, -8 ≤ v ∧ v ≤ 7)
    (hw0_rv : ∀ k (hk : k < 32), memS8 sRv.mem ((sRv.x a0).toNat + k) = qw0[k]'(by omega))
    (hw1_rv : ∀ k (hk : k < 32), memS8 sRv.mem ((sRv.x a1).toNat + k) = qw1[k]'(by omega))
    (hw0_arm : ∀ k (hk : k < 32),
      AsIf.AArch64.QuantDotSDOT.memS8 sArm.mem ((sArm.x ⟨0, by decide⟩).toNat + k) = qw0[k]'(by omega))
    (hw1_arm : ∀ k (hk : k < 32),
      AsIf.AArch64.QuantDotSDOT.memS8 sArm.mem ((sArm.x ⟨1, by decide⟩).toNat + k) = qw1[k]'(by omega))
    (hw0_x86 : ∀ k (hk : k < 32),
      AsIf.X86.QuantDot.memU8 memX86 (w0X + 4 * base + k) = qw0[k]'(by omega) + 8)
    (hw1_x86 : ∀ k (hk : k < 32),
      AsIf.X86.QuantDot.memU8 memX86 (w1X + 4 * base + k) = qw1[k]'(by omega) + 8)
    (hx0_rv_x86 : ∀ k (_hk : k < 32),
      memS8 sRv.mem ((sRv.x a2).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (x0X + 4 * base + k))
    (hx1_rv_x86 : ∀ k (_hk : k < 32),
      memS8 sRv.mem ((sRv.x a3).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (x1X + 4 * base + k))
    (hx0_arm_x86 : ∀ k (_hk : k < 32),
      AsIf.AArch64.QuantDotSDOT.memS8 sArm.mem ((sArm.x ⟨2, by decide⟩).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (x0X + 4 * base + k))
    (hx1_arm_x86 : ∀ k (_hk : k < 32),
      AsIf.AArch64.QuantDotSDOT.memS8 sArm.mem ((sArm.x ⟨3, by decide⟩).toNat + k) =
      AsIf.X86.QuantDot.memS8 memX86 (x1X + 4 * base + k)) :
    let rvMem := (eval sRv ops).mem
    let rvOut := (sRv.x a4).toNat
    let armMem := (AsIf.AArch64.ISA.eval sArm AsIf.AArch64.PackedGemmSDOT.ops).mem
    let armOut := (sArm.x ⟨4, by decide⟩).toNat
    let qx0 : List Int := List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (x0X + 4 * base + k.val))
    let qx1 : List Int := List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (x1X + 4 * base + k.val))
    let vnniCell (w x : Nat) (qx : List Int) : Int :=
      ((List.finRange 8).map fun j =>
        AsIf.X86.QuantDot.toInt32
          (AsIf.X86.QuantDot.vnniAcc memX86 w x 1 ⟨base + j.val, by omega⟩)).sum - 8 * intSum qx
    (s32OfWord (readD rvMem rvOut)        = AsIf.AArch64.PackedGemmSDOT.tileSum armMem armOut        ∧
     AsIf.AArch64.PackedGemmSDOT.tileSum armMem armOut        = vnniCell w0X x0X qx0) ∧
    (s32OfWord (readD rvMem (rvOut + 4))  = AsIf.AArch64.PackedGemmSDOT.tileSum armMem (armOut + 16) ∧
     AsIf.AArch64.PackedGemmSDOT.tileSum armMem (armOut + 16) = vnniCell w0X x1X qx1) ∧
    (s32OfWord (readD rvMem (rvOut + 8))  = AsIf.AArch64.PackedGemmSDOT.tileSum armMem (armOut + 32) ∧
     AsIf.AArch64.PackedGemmSDOT.tileSum armMem (armOut + 32) = vnniCell w1X x0X qx0) ∧
    (s32OfWord (readD rvMem (rvOut + 12)) = AsIf.AArch64.PackedGemmSDOT.tileSum armMem (armOut + 48) ∧
     AsIf.AArch64.PackedGemmSDOT.tileSum armMem (armOut + 48) = vnniCell w1X x1X qx1) := by
  dsimp only
  have hrv := rvv_gemm_2x2_exact_intDots sRv hvl hout qw0 qw1 hqw0_len hqw1_len hqw0_rng hqw1_rng hw0_rv hw1_rv
  have harm := AsIf.AArch64.PackedGemmSDOT.sdot_gemm_2x2_eq_vnni_gemm_2x2
    sArm memX86 w0X w1X x0X x1X base hbase qw0 qw1 hqw0_len hqw1_len hqw0_rng hqw1_rng
    hw0_arm hw1_arm hw0_x86 hw1_x86 hx0_arm_x86 hx1_arm_x86
  have hqx0 : List.ofFn (fun k : Fin 32 => memS8 sRv.mem ((sRv.x a2).toNat + k.val)) =
      List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (x0X + 4 * base + k.val)) := by
    apply List.ext_getElem; · simp
    intro i h1 _; simp only [List.getElem_ofFn]; exact hx0_rv_x86 i (by simp at h1; exact h1)
  have hqx1 : List.ofFn (fun k : Fin 32 => memS8 sRv.mem ((sRv.x a3).toNat + k.val)) =
      List.ofFn (fun k : Fin 32 => AsIf.X86.QuantDot.memS8 memX86 (x1X + 4 * base + k.val)) := by
    apply List.ext_getElem; · simp
    intro i h1 _; simp only [List.getElem_ofFn]; exact hx1_rv_x86 i (by simp at h1; exact h1)
  rw [hqx0, hqx1] at hrv
  have hx00 := AsIf.X86.QuantDot.vnni_block32_eq_signed_intDot memX86 w0X x0X base hbase qw0 hqw0_len hqw0_rng hw0_x86
  have hx01 := AsIf.X86.QuantDot.vnni_block32_eq_signed_intDot memX86 w0X x1X base hbase qw0 hqw0_len hqw0_rng hw0_x86
  have hx10 := AsIf.X86.QuantDot.vnni_block32_eq_signed_intDot memX86 w1X x0X base hbase qw1 hqw1_len hqw1_rng hw1_x86
  have hx11 := AsIf.X86.QuantDot.vnni_block32_eq_signed_intDot memX86 w1X x1X base hbase qw1 hqw1_len hqw1_rng hw1_x86
  exact ⟨⟨hrv.1.trans (hx00.symm.trans harm.1.symm), harm.1⟩,
         ⟨hrv.2.1.trans (hx01.symm.trans harm.2.1.symm), harm.2.1⟩,
         ⟨hrv.2.2.1.trans (hx10.symm.trans harm.2.2.1.symm), harm.2.2.1⟩,
         ⟨hrv.2.2.2.1.trans (hx11.symm.trans harm.2.2.2.symm), harm.2.2.2⟩⟩

end AsIf.RISCV.PackedGemmRVV
