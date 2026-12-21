import AsIf.X86.ISA.Semantics

/-!
AdamW parameter update with decoupled weight decay, `wd * w - lr * step`, on
16 lanes: the 52 bytes of `as_if_adamw_weight_update16_avx512`
(`kernels/x86_64/adamw_weight_update.S`).

Under the access and disjointness hypotheses of
`adamw_weight_update16_avx512_correct`, the decoded bytes return under the
System V contract, change memory only in the output buffers and give the
stated value in every lane.

`adamw_weight_update_fma_counterexample` records one input where contracting
to an FMA changes the result.
-/

namespace AsIf.X86.AdamWWeightUpdate

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 52-byte `.text` section of `as_if_adamw_weight_update16_avx512`
(`build/adamw_weight_update-x86_64.o`,
SHA-256 `1f2f688099c3498e389eb51f67b62d3705277ed27004bc70dcede8ebad0031ca`). -/
def bytesAdamWUpdate16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vbcst32Reg z3 k0 false z1,
    .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vfp32 .mul z0 k0 false z2 (.reg z0),
    .vfp32 .mul z1 k0 false z3 (.reg z1),
    .vfp32 .sub z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 52 bytes of `as_if_adamw_weight_update16_avx512`. -/
theorem decode_adamw_update16 : decodeAt bytesAdamWUpdate16 0 = some (ops, .ret) := by decide +kernel

/-- `wdScale * w - lrHat * step`, each operation rounded. -/
def adamwUpdateLaneX86 (wdScale lrHat w step : DWord) : DWord :=
  sub32 (mul32 wdScale w) (mul32 lrHat step)

/-- With `wdScale = w = 1 + 2^-22` and `lrHat = step = 1`, fusing `wdScale * w`
changes the last bit. -/
theorem adamw_weight_update_fma_counterexample :
    let wdScale : DWord := BitVec.ofNat 32 0x3f800002
    let w       : DWord := BitVec.ofNat 32 0x3f800002
    let lrHat   : DWord := BitVec.ofNat 32 0x3f800000
    let st      : DWord := BitVec.ofNat 32 0x3f800000
    let negSt   : DWord := BitVec.ofNat 32 ((mul32 lrHat st).toNat ^^^ 0x80000000)
    adamwUpdateLaneX86 wdScale lrHat w st = BitVec.ofNat 32 0x35000000 ∧
    fmadd32 wdScale w negSt = BitVec.ofNat 32 0x35000001 ∧
    adamwUpdateLaneX86 wdScale lrHat w st ≠ fmadd32 wdScale w negSt := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let wdScale : DWord := s.zmm z0 ⟨0, by decide⟩
    let lrHat   : DWord := s.zmm z1 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      adamwUpdateLaneX86 wdScale lrHat
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, adamwUpdateLaneX86,
    k0, z0, z1, z2, z3, rdi, rsi]

/-- Modeled execution of the 52 bytes of `as_if_adamw_weight_update16_avx512`:
return contract, memory frame and the value in every lane. -/
theorem adamw_weight_update16_avx512_correct {p : Permissions} {s : Machine}
    (hpw_r  : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpw_w  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpst   : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesAdamWUpdate16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          adamwUpdateLaneX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hpw_r i, fun i _ => hpst i,
      trivial, trivial, trivial, fun i _ => hpw_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_adamw_update16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
  · intro a hnd
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.AdamWWeightUpdate
