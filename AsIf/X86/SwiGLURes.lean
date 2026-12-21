import AsIf.X86.ISA.Semantics

/-!
Gated residual `res + gate * up`, on 16 lanes: the 40 bytes of
`as_if_swiglu_res16_avx512` (`kernels/x86_64/swiglu_res.S`).

Under the access and disjointness hypotheses of `swiglu_res16_avx512_correct`,
the decoded bytes return under the System V contract, change memory only in
the output buffers and give the stated value in every lane.

`swiglu_res_fma_counterexample` records one input where contracting to an FMA
changes the result.
-/

namespace AsIf.X86.SwiGLURes

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 40-byte `.text` section of `as_if_swiglu_res16_avx512`
(`build/swiglu_res-x86_64.o`,
SHA-256 `cbb820b551274e31d12825f4cc0cef03c244f676600b09fea62d74c7670fba67`). -/
def bytesSwiGLURes16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xca,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vmovLoad32 z2 k0 false (addrOf rdx),
    .vfp32 .mul z1 k0 false z1 (.reg z2),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_swiglu_res16_avx512`. -/
theorem decode_swiglu_res16 : decodeAt bytesSwiGLURes16 0 = some (ops, .ret) := by decide +kernel

/-- `res + gate * up`, each operation rounded. -/
def swigluResLaneX86 (res gate up : DWord) : DWord :=
  add32 res (mul32 gate up)

/-- With `gate = up = 1 + 2^-22` and `res = -1`, fusing the product changes the last
bit. -/
theorem swiglu_res_fma_counterexample :
    let res  : DWord := BitVec.ofNat 32 0xbf800000
    let gate : DWord := BitVec.ofNat 32 0x3f800002
    let up   : DWord := BitVec.ofNat 32 0x3f800002
    swigluResLaneX86 res gate up = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 gate up res = BitVec.ofNat 32 0x35000001 ∧
    swigluResLaneX86 res gate up ≠ fmadd32 gate up res := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let out : ZVal := fun i =>
      swigluResLaneX86
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, swigluResLaneX86,
    k0, z0, z1, z2, rdi, rsi, rdx]

/-- Modeled execution of the 40 bytes of `as_if_swiglu_res16_avx512`: return
contract, memory frame and the value in every lane. -/
theorem swiglu_res16_avx512_correct {p : Permissions} {s : Machine}
    (hpr_r  : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpr_w  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpg    : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpu    : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesSwiGLURes16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          swigluResLaneX86
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hpr_r i, fun i _ => hpg i, fun i _ => hpu i,
      trivial, trivial, fun i _ => hpr_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_swiglu_res16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
  · intro a hnd
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.SwiGLURes
