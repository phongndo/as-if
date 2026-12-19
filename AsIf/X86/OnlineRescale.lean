import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.OnlineSoftmax

/-!
End-to-end ELF machine-code verification of `as_if_online_rescale_add16`
(`kernels/x86_64/online_rescale.S`, 40 bytes, AVX-512 `VSCALEFPS` + `VADDPS`).

Directly decodes the exact 40-byte ELF `.text` sequence via `AsIf.X86.ISA.decodeAt`
and proves:
1. Unique terminating execution (`ISA.Run`) obeying the System V AMD64 ABI
   callee-saved register and stack-return contract (`Core.Returns`).
2. Exact 64-byte memory frame preservation (ONLY `acc[0..15]` is written).
3. Exact lane semantics across all 16 binary32 lanes `i : Fin 16`:
   `acc'[i] = IEEE754.fadd .binary32 .rn nan (scaleDown .binary32 acc[i] s) tile[i]`
   whenever `neg_delta` encodes the negative integer `-s` and `acc[i]` stays normal
   under `2^(-s)`.
4. **2-Pass Equivalence Corollary**:
   Shifting the machine-code output of `as_if_online_rescale_add16` by any subsequent
   power-of-two shift `2^(-d)` produces the **exact same 16-lane IEEE-754 bit vector**
   as 2-pass global FlashAttention (`fadd (scaleDown acc (s + d)) (scaleDown tile d)`).
-/

namespace AsIf.X86.OnlineRescale

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Grid AsIf.Format AsIf.IEEE754 AsIf.OnlineSoftmax

/-- Exact 40-byte `.text` section of `as_if_online_rescale_add16`
(`build/online_rescale-x86_64.o`), pinned by `tools/check_text.py`. -/
def bytesRescale16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf2, 0x7d, 0x48, 0x2c, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vscalef32 .rn z0 k0 false z0 (.reg z2),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_online_rescale_add16`. -/
theorem decode_rescale16 : decodeAt bytesRescale16 0 = some (ops, .ret) := by decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem add32_eq_ieee (a b : DWord) :
    (add32 a b).toNat =
      IEEE754.fadd .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat := by
  have hlt : IEEE754.fadd .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat < 2 ^ 32 := by
    unfold IEEE754.fadd
    cases (IEEE754.addExact .rn (Fused.read .binary32 a.toNat) (Fused.read .binary32 b.toNat)).scale
        Format.binary32.q with
    | nan =>
      simp only [IEEE754.writeMode]
      unfold nan2
      split
      · unfold quietNaN qbit32
        exact Nat.or_lt_two_pow (n := 32) a.isLt (by decide)
      · split
        · unfold quietNaN qbit32
          exact Nat.or_lt_two_pow (n := 32) b.isLt (by decide)
        · decide
    | infinity s =>
      simp only [IEEE754.writeMode]
      cases s <;> decide
    | finite v z =>
      simp only [IEEE754.writeMode, Format.pack]
      have hd : 0 < 2 ^ Format.binary32.q := Nat.pow_pos (by decide)
      have hbd := IEEE754.roundMag_bound .binary32 .rn (Fused.negative v z) hd v.natAbs
      have hinf : Format.binary32.inf = 0x7f800000 := rfl
      have hsign : Format.binary32.sign = 0x80000000 := rfl
      cases hneg : Fused.negative v z
      · rw [hneg] at hbd; simp; omega
      · rw [hneg] at hbd; simp; omega
  have hdef : add32 a b =
      BitVec.ofNat 32 (IEEE754.fadd .binary32 .rn (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat) := by
    unfold add32 FloatOps.fadd IEEE754.fadd IEEE754.writeMode IEEE754.addExact Fused.write
    cases h1 : Fused.read .binary32 a.toNat <;> cases h2 : Fused.read .binary32 b.toNat <;>
      simp [Fused.Exact.add, Fused.Exact.scale, Fused.magnitude, IEEE754.roundMag]
    rename_i s1 s2; cases s1 <;> cases s2 <;> rfl
  rw [hdef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem scalef32_eq_scaleDown {a b : DWord} {s : Nat}
    (ha_norm : Format.binary32.n + s * Format.binary32.n ≤ a.toNat % Format.binary32.sign)
    (ha_fin : a.toNat % Format.binary32.sign < Format.binary32.inf)
    (hb_neg : Format.binary32.sign ≤ b.toNat)
    (hb_fin : b.toNat % Format.binary32.sign < Format.binary32.inf)
    (hb_val : value Format.binary32.n (b.toNat % Format.binary32.sign) = s * 2 ^ Format.binary32.q)
    (hs_span : (s : Int) ≤ 2 * (Format.binary32.q : Int) + 64) :
    (scalef32 .rn a b).toNat = scaleDown .binary32 a.toNat s := by
  unfold scalef32
  rw [scalef_neg_int_eq_scaleDown .binary32 .rn _ ha_norm ha_fin hb_neg hb_fin hb_val hs_span]
  have hlt : scaleDown .binary32 a.toNat s < 2 ^ 32 := by
    unfold scaleDown Format.pack
    have hinf : Format.binary32.inf = 0x7f800000 := rfl
    have hsign : Format.binary32.sign = 0x80000000 := rfl
    cases decide (Format.binary32.sign ≤ a.toNat) <;> simp <;> omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let b0 := s.zmm z0 ⟨0, by decide⟩
    let acc : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let tile : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let outZ : ZVal := fun i => add32 (scalef32 .rn (acc i) b0) (tile i)
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat outZ := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    ZVal.broadcast32, fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, k0, z0, z1, z2, rdi, rsi]

/-- **End-to-End Machine-Code Theorem for `as_if_online_rescale_add16` (40 B ELF `.text`)**:
Executing the exact decoded Zen 5 AVX-512 ELF bytes on any valid read/write buffers
`(acc, tile)` and negative integer exponent shift `neg_delta = -s` in `xmm0`:
1. Terminates cleanly obeying the System V AMD64 ABI (`Core.Returns`).
2. Writes ONLY the 64-byte `acc` buffer (all other memory preserved).
3. For EVERY lane `i : Fin 16` whose `acc[i]` stays normal under `2^(-s)`:
   `acc'[i] = IEEE754.fadd .binary32 .rn nan (scaleDown .binary32 acc[i] s) tile[i]`,
   and for any subsequent power-of-two shift `d` keeping intermediates normal,
   `scaleDown acc'[i] d = fadd (scaleDown acc[i] (s + d)) (scaleDown tile[i] d)`
   — **bit-for-bit identical to 2-pass global FlashAttention!** -/
theorem rescale_add16_correct {p : Permissions} {s : Machine}
    (sShift : Nat)
    (hpacc_r : ∀ i : Fin 16, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpacc_w : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hptile : ∀ i : Fin 16, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hb_neg : Format.binary32.sign ≤ (s.zmm z0 ⟨0, by decide⟩).toNat)
    (hb_fin : (s.zmm z0 ⟨0, by decide⟩).toNat % Format.binary32.sign < Format.binary32.inf)
    (hb_val : value Format.binary32.n ((s.zmm z0 ⟨0, by decide⟩).toNat % Format.binary32.sign) =
              sShift * 2 ^ Format.binary32.q)
    (hs_span : (sShift : Int) ≤ 2 * (Format.binary32.q : Int) + 64) :
    ∃ t, ISA.Run p bytesRescale16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) → t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let acc_i := readD s.mem ((s.reg rdi).toNat + 4 * i.val)
        let tile_i := readD s.mem ((s.reg rsi).toNat + 4 * i.val)
        let out_i := readD t.mem ((s.reg rdi).toNat + 4 * i.val)
        Format.binary32.n + sShift * Format.binary32.n ≤ acc_i.toNat % Format.binary32.sign →
        acc_i.toNat % Format.binary32.sign < Format.binary32.inf →
        out_i.toNat =
          IEEE754.fadd .binary32 .rn
            (nan2 .binary32 qbit32 qnan32 (scaleDown .binary32 acc_i.toNat sShift) tile_i.toNat)
            (scaleDown .binary32 acc_i.toNat sShift) tile_i.toNat ∧
        (∀ d : Nat,
          Format.binary32.n + (sShift + d) * Format.binary32.n ≤ acc_i.toNat % Format.binary32.sign →
          Format.binary32.n + d * Format.binary32.n ≤ tile_i.toNat % Format.binary32.sign →
          tile_i.toNat % Format.binary32.sign < Format.binary32.inf →
          Format.binary32.n + d * Format.binary32.n ≤ out_i.toNat % Format.binary32.sign →
          out_i.toNat % Format.binary32.sign < Format.binary32.last →
          scaleDown .binary32 out_i.toNat d =
            IEEE754.fadd .binary32 .rn
              (nan2 .binary32 qbit32 qnan32 (scaleDown .binary32 acc_i.toNat sShift) tile_i.toNat)
              (scaleDown .binary32 acc_i.toNat (sShift + d))
              (scaleDown .binary32 tile_i.toNat d))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hpacc_r i, fun i _ => hptile i, trivial, trivial,
      fun i _ => hpacc_w i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_rescale16 hsafe hstk', ?_, ?_, ?_⟩
  · -- System V AMD64 ABI return contract (`Core.Returns`)
    have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · -- Exact 64-byte memory frame preservation
    intro a hna
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · -- Per-lane exact IEEE-754 & 2-pass FlashAttention equivalence!
    intro i acc_i tile_i out_i ha_norm ha_fin
    have hout : out_i = add32 (scalef32 .rn acc_i (s.zmm z0 ⟨0, by decide⟩)) tile_i := by
      change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]
    have hsc := scalef32_eq_scaleDown (a := acc_i) (b := s.zmm z0 ⟨0, by decide⟩)
      ha_norm ha_fin hb_neg hb_fin hb_val hs_span
    have hout_nat : out_i.toNat =
        IEEE754.fadd .binary32 .rn
          (nan2 .binary32 qbit32 qnan32 (scaleDown .binary32 acc_i.toNat sShift) tile_i.toNat)
          (scaleDown .binary32 acc_i.toNat sShift) tile_i.toNat := by
      rw [hout, add32_eq_ieee, hsc]
    refine ⟨hout_nat, ?_⟩
    intro d ha_norm2 ht_norm ht_fin hout_norm hout_fin
    have hsc_bounds : Format.binary32.n + d * Format.binary32.n ≤
        scaleDown .binary32 acc_i.toNat sShift % Format.binary32.sign ∧
        scaleDown .binary32 acc_i.toNat sShift % Format.binary32.sign < Format.binary32.inf := by
      have hlt_s : acc_i.toNat % Format.binary32.sign - sShift * Format.binary32.n <
          Format.binary32.sign :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans ha_fin Format.binary32.room)
      unfold scaleDown
      rw [(Format.packed (f := .binary32) (decide (Format.binary32.sign ≤ acc_i.toNat)) hlt_s).1]
      have hadd : (sShift + d) * Format.binary32.n =
          sShift * Format.binary32.n + d * Format.binary32.n := Nat.add_mul ..
      omega
    rw [hout_nat] at hout_norm hout_fin ⊢
    rw [fadd_scaleDown_distrib .binary32 (by decide) .rn _ hsc_bounds.1 hsc_bounds.2
          ht_norm ht_fin hout_norm hout_fin]
    rw [scaleDown_add .binary32 ha_fin]

end AsIf.X86.OnlineRescale
