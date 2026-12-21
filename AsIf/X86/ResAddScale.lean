import AsIf.X86.ISA.Semantics

/-!
Residual add followed by a scale, `r + x` and `(r + x) * s`, on 16 lanes: the
46 bytes of `as_if_res_add_scale16_avx512` (`kernels/x86_64/res_add_scale.S`).

Under the access and disjointness hypotheses of
`res_add_scale16_avx512_correct`, the decoded bytes return under the System V
contract, change memory only in the output buffers and give the stated value
in every lane.

`res_add_scale_distributive_refutation` records one input where distributing
the scale changes the result.
-/

namespace AsIf.X86.ResAddScale

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 46-byte `.text` section of `as_if_res_add_scale16_avx512`
(`build/res_add_scale-x86_64.o`,
SHA-256 `bba2e541c3c14099187e73eec786c88bbfcb5014f915fd8f81f68110ae91130f`). -/
def bytesResAddScale16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rsi) k0 z0,
    .vfp32 .mul z0 k0 false z0 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 46 bytes of `as_if_res_add_scale16_avx512`. -/
theorem decode_res_add_scale16 : decodeAt bytesResAddScale16 0 = some (ops, .ret) := by
  decide +kernel

/-- `(r + x, (r + x) * s)`, each operation rounded. -/
def resAddScaleX86 (s r x : DWord) : DWord × DWord :=
  let r' := add32 r x
  (r', mul32 r' s)

/-- With `r = 1`, `x = 1 + 2^-23` and `s = 3`, `(r + x) * s` is 6 and
`r * s + x * s` is the next binary32 value. -/
theorem res_add_scale_distributive_refutation :
    let r : DWord := BitVec.ofNat 32 0x3f800000
    let x : DWord := BitVec.ofNat 32 0x3f800001
    let s : DWord := BitVec.ofNat 32 0x40400000
    let canonical   := (resAddScaleX86 s r x).2
    let distributed := add32 (mul32 r s) (mul32 x s)
    canonical = BitVec.ofNat 32 0x40c00000 ∧
    distributed = BitVec.ofNat 32 0x40c00001 ∧
    canonical ≠ distributed := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let sc : DWord := s.zmm z0 ⟨0, by decide⟩
    let vR : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vX : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let outR : ZVal := fun i => (resAddScaleX86 sc (vR i) (vX i)).1
    let outY : ZVal := fun i => (resAddScaleX86 sc (vR i) (vX i)).2
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rsi).toNat outR) (s.reg rdi).toNat outY := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, resAddScaleX86,
    k0, z0, z1, z2, rdi, rsi, rdx]

private theorem readD_writeZMM_disjoint (m : Memory) {base a : Nat} (v : ZVal)
    (h : base + 64 ≤ a ∨ a + 4 ≤ base) :
    readD (writeZMM m base v) a = readD m a :=
  congrArg (BitVec.ofNat 32) (readLE_writeZMM_disjoint h)

/-- Modeled execution of the 46 bytes of `as_if_res_add_scale16_avx512`:
return contract, memory frame and the value in every lane. -/
theorem res_add_scale16_avx512_correct {p : Permissions} {s : Machine}
    (hp_y   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_rr  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_rw  : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_x   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd01   : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd0s   : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd1s   : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesResAddScale16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
            ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
            t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let pair := resAddScaleX86 (s.zmm z0 ⟨0, by decide⟩)
          (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) = pair.1 ∧
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) = pair.2) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hp_rr i, fun i _ => hp_x i,
      trivial, fun i _ => hp_rw i, trivial, fun i _ => hp_y i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_res_add_scale16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd0s, readLE_writeZMM_disjoint hd1s]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
  · intro a hna0 hna1
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    have hi : i.val < 16 := i.isLt
    refine ⟨?_, ?_⟩
    · change readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint _ _ (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]

end AsIf.X86.ResAddScale
