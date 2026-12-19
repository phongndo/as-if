import AsIf.X86.HypotBlock

/-!
End-to-end machine-code verification of the full 2×-unrolled AVX-512 row loop
`as_if_hypotf_lt_row` (456 bytes, `kernels/x86_64/hypot_lt.S`).

Proved directly from raw ELF `.text` bytes in `AsIf.X86.ISA` using a loop
invariant over `ISA.Run` and strong induction on `n_blocks - idx`:
- Arbitrary `n_blocks < 2⁴⁸` (including `0`, odd/even counts, tail block).
- Explicit read/write/stack permission safety across all `16 * n_blocks` lanes
  and compact ambiguity log writes `amb_log[0 .. rax)`.
- System V AMD64 ABI return contract (`Core.Returns`: RSP, RIP, MXCSR, and all
  callee-saved GPRs preserved).
- Exact memory frame: only `out_res[0 .. 2*n_blocks)` and `amb_log[0 .. 8*rax)`
  are modified.
- Soundness of every block `b < n_blocks` and every lane `i < 16`: either
  `amb_log` contains an entry `(b << 16) | mask` with bit `i` set (and every
  log entry has `entry >> 16 < n_blocks`, with `rax ≤ n_blocks`), OR bit `i` of
  `out_res[b]` equals exact IEEE-754 `RN(√(x² + y²)) < r`.
-/

namespace AsIf.X86.HypotLoop

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Hypot AsIf.HypotCompare AsIf.X86.HypotBlock

/-- Exact 456-byte `.text` of `as_if_hypotf_lt_row`. -/
def bytesRow32 : Code :=
  [ 0xb8, 0xff, 0xff, 0xff, 0x7f, 0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xe8, 0x62, 0xf2, 0x7d, 0x48, 0x18,
    0xc0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xc9, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd2, 0x62, 0xf1, 0x4c,
    0x48, 0x57, 0xf6, 0x31, 0xc0, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0x96, 0x01, 0x00, 0x00, 0x45, 0x31,
    0xc9, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x1f, 0x44, 0x00, 0x00,
    0x4d, 0x8d, 0x51, 0x02, 0x4d, 0x39, 0xc2, 0x0f, 0x87, 0xfc, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xcb,
    0x49, 0xc1, 0xe3, 0x06, 0x62, 0xb1, 0x7c, 0x48, 0x10, 0x1c, 0x1f, 0x62, 0xb1, 0x7c, 0x48, 0x10,
    0x24, 0x1e, 0x62, 0x31, 0x7c, 0x48, 0x10, 0x6c, 0x1f, 0x01, 0x62, 0x31, 0x7c, 0x48, 0x10, 0x74,
    0x1e, 0x01, 0x62, 0xf1, 0x65, 0x48, 0xdb, 0xfd, 0x62, 0x71, 0x5d, 0x48, 0xdb, 0xc5, 0x62, 0xe1,
    0x15, 0x48, 0xdb, 0xcd, 0x62, 0xe1, 0x0d, 0x48, 0xdb, 0xd5, 0x62, 0x71, 0x7c, 0x48, 0x28, 0xc9,
    0x62, 0xe1, 0x7c, 0x48, 0x28, 0xd9, 0x62, 0xf1, 0x44, 0x48, 0xc2, 0xc8, 0x11, 0x62, 0xf1, 0x74,
    0x40, 0xc2, 0xe0, 0x11, 0x62, 0xf1, 0x3c, 0x49, 0xc2, 0xc8, 0x11, 0x62, 0xf1, 0x6c, 0x44, 0xc2,
    0xe0, 0x11, 0x62, 0x72, 0x65, 0x48, 0xb8, 0xcb, 0x62, 0xc2, 0x15, 0x48, 0xb8, 0xdd, 0x62, 0x72,
    0x5d, 0x48, 0xb8, 0xcc, 0x62, 0xc2, 0x0d, 0x48, 0xb8, 0xde, 0x62, 0xf1, 0x35, 0x48, 0xdb, 0xfd,
    0x62, 0xe1, 0x65, 0x40, 0xdb, 0xcd, 0x62, 0xf1, 0x44, 0x49, 0xc2, 0xd2, 0x12, 0x62, 0xf1, 0x74,
    0x44, 0xc2, 0xea, 0x12, 0x62, 0xf1, 0x34, 0x49, 0xc2, 0xde, 0x11, 0x62, 0xf1, 0x64, 0x44, 0xc2,
    0xf6, 0x11, 0xc4, 0xa1, 0x78, 0x91, 0x1c, 0x4a, 0xc4, 0xa1, 0x78, 0x91, 0x74, 0x4a, 0x02, 0xc5,
    0xd4, 0x45, 0xc2, 0xc5, 0xf8, 0x98, 0xc0, 0x75, 0x09, 0x49, 0x83, 0xc1, 0x02, 0xe9, 0x2e, 0xff,
    0xff, 0xff, 0xc5, 0x78, 0x93, 0xd2, 0x45, 0x85, 0xd2, 0x74, 0x11, 0x4d, 0x89, 0xcb, 0x49, 0xc1,
    0xe3, 0x10, 0x4d, 0x09, 0xd3, 0x4c, 0x89, 0x1c, 0xc1, 0x48, 0xff, 0xc0, 0xc5, 0x78, 0x93, 0xd5,
    0x45, 0x85, 0xd2, 0x74, 0xd4, 0x4d, 0x8d, 0x59, 0x01, 0x49, 0xc1, 0xe3, 0x10, 0x4d, 0x09, 0xd3,
    0x4c, 0x89, 0x1c, 0xc1, 0x48, 0xff, 0xc0, 0xeb, 0xc0, 0x4d, 0x39, 0xc1, 0x73, 0x76, 0x4d, 0x89,
    0xcb, 0x49, 0xc1, 0xe3, 0x06, 0x62, 0xb1, 0x7c, 0x48, 0x10, 0x1c, 0x1f, 0x62, 0xb1, 0x7c, 0x48,
    0x10, 0x24, 0x1e, 0x62, 0xf1, 0x65, 0x48, 0xdb, 0xfd, 0x62, 0x71, 0x5d, 0x48, 0xdb, 0xc5, 0x62,
    0x71, 0x7c, 0x48, 0x28, 0xc9, 0x62, 0xf1, 0x44, 0x48, 0xc2, 0xc8, 0x11, 0x62, 0xf1, 0x3c, 0x49,
    0xc2, 0xc8, 0x11, 0x62, 0x72, 0x65, 0x48, 0xb8, 0xcb, 0x62, 0x72, 0x5d, 0x48, 0xb8, 0xcc, 0x62,
    0xf1, 0x35, 0x48, 0xdb, 0xfd, 0x62, 0xf1, 0x44, 0x49, 0xc2, 0xd2, 0x12, 0x62, 0xf1, 0x34, 0x49,
    0xc2, 0xde, 0x11, 0xc4, 0xa1, 0x78, 0x91, 0x1c, 0x4a, 0xc5, 0xf8, 0x98, 0xd2, 0x74, 0x15, 0xc5,
    0x78, 0x93, 0xd2, 0x4d, 0x89, 0xcb, 0x49, 0xc1, 0xe3, 0x10, 0x4d, 0x09, 0xd3, 0x4c, 0x89, 0x1c,
    0xc1, 0x48, 0xff, 0xc0, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev r8  : Reg := 8
private abbrev r9  : Reg := 9
private abbrev r10 : Reg := 10
private abbrev r11 : Reg := 11
private abbrev r12 : Reg := 12
private abbrev r13 : Reg := 13
private abbrev r14 : Reg := 14
private abbrev r15 : Reg := 15
private abbrev z0  : ZReg := ⟨0, by decide⟩
private abbrev z1  : ZReg := ⟨1, by decide⟩
private abbrev z2  : ZReg := ⟨2, by decide⟩
private abbrev z3  : ZReg := ⟨3, by decide⟩
private abbrev z4  : ZReg := ⟨4, by decide⟩
private abbrev z5  : ZReg := ⟨5, by decide⟩
private abbrev z6  : ZReg := ⟨6, by decide⟩
private abbrev z7  : ZReg := ⟨7, by decide⟩
private abbrev z8  : ZReg := ⟨8, by decide⟩
private abbrev z9  : ZReg := ⟨9, by decide⟩
private abbrev z13 : ZReg := ⟨13, by decide⟩
private abbrev z14 : ZReg := ⟨14, by decide⟩
private abbrev z17 : ZReg := ⟨17, by decide⟩
private abbrev z18 : ZReg := ⟨18, by decide⟩
private abbrev z19 : ZReg := ⟨19, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private abbrev k1 : KReg := ⟨1, by decide⟩
private abbrev k2 : KReg := ⟨2, by decide⟩
private abbrev k3 : KReg := ⟨3, by decide⟩
private abbrev k4 : KReg := ⟨4, by decide⟩
private abbrev k5 : KReg := ⟨5, by decide⟩
private abbrev k6 : KReg := ⟨6, by decide⟩

private def ops_0 : List Instr :=
  [ .movImm32 rax (BitVec.ofNat 32 0x7fffffff),
    .vpbcast32GPR z5 k0 false rax,
    .vbcst32Reg z0 k0 false z0,
    .vbcst32Reg z1 k0 false z1,
    .vbcst32Reg z2 k0 false z2,
    .vfp32 .bxor z6 k0 false z6 (.reg z6),
    .xor32 rax rax,
    .test64 r8 r8 ]

private def ops_46 : List Instr :=
  [ .xor32 r9 r9, .nop, .nop,
    .lea r10 ⟨some r9, none, 2⟩,
    .cmp64 r10 r8 ]

private def ops_64 : List Instr :=
  [ .lea r10 ⟨some r9, none, 2⟩,
    .cmp64 r10 r8 ]

private def ops_77 : List Instr :=
  [ .mov64 r11 r9,
    .shlImm64 r11 6,
    .vmovLoad32 z3 k0 false ⟨some rdi, some (r11, 1), 0⟩,
    .vmovLoad32 z4 k0 false ⟨some rsi, some (r11, 1), 0⟩,
    .vmovLoad32 z13 k0 false ⟨some rdi, some (r11, 1), 64⟩,
    .vmovLoad32 z14 k0 false ⟨some rsi, some (r11, 1), 64⟩,
    .vint32 .band z7 k0 false z3 (.reg z5),
    .vint32 .band z8 k0 false z4 (.reg z5),
    .vint32 .band z17 k0 false z13 (.reg z5),
    .vint32 .band z18 k0 false z14 (.reg z5),
    .vmovReg32 z9 k0 false z1,
    .vmovReg32 z19 k0 false z1,
    .vcmp32 k1 k0 z7 (.reg z0) 17,
    .vcmp32 k4 k0 z17 (.reg z0) 17,
    .vcmp32 k1 k1 z8 (.reg z0) 17,
    .vcmp32 k4 k4 z18 (.reg z0) 17,
    .vfma32 .fmadd231 z9 k0 false z3 (.reg z3),
    .vfma32 .fmadd231 z19 k0 false z13 (.reg z13),
    .vfma32 .fmadd231 z9 k0 false z4 (.reg z4),
    .vfma32 .fmadd231 z19 k0 false z14 (.reg z14),
    .vint32 .band z7 k0 false z9 (.reg z5),
    .vint32 .band z17 k0 false z19 (.reg z5),
    .vcmp32 k2 k1 z7 (.reg z2) 18,
    .vcmp32 k5 k4 z17 (.reg z2) 18,
    .vcmp32 k3 k1 z9 (.reg z6) 17,
    .vcmp32 k6 k4 z19 (.reg z6) 17,
    .kmovWStore ⟨some rdx, some (r9, 2), 0⟩ k3,
    .kmovWStore ⟨some rdx, some (r9, 2), 2⟩ k6,
    .kbinW .kor k0 k5 k2,
    .kortestW k0 k0 ]

private def ops_265 : List Instr := [ .addImm64 r9 (BitVec.ofNat 64 2) ]
private def ops_274 : List Instr := [ .kmovWToGPR r10 k2, .test32 r10 r10 ]
private def ops_283 : List Instr :=
  [ .mov64 r11 r9, .shlImm64 r11 16, .or64 r11 r10,
    .store64 ⟨some rcx, some (rax, 8), 0⟩ r11, .inc64 rax,
    .kmovWToGPR r10 k5, .test32 r10 r10 ]
private def ops_300 : List Instr := [ .kmovWToGPR r10 k5, .test32 r10 r10 ]
private def ops_309 : List Instr :=
  [ .lea r11 ⟨some r9, none, 1⟩, .shlImm64 r11 16, .or64 r11 r10,
    .store64 ⟨some rcx, some (rax, 8), 0⟩ r11, .inc64 rax ]
private def ops_329 : List Instr := [ .cmp64 r9 r8 ]
private def ops_334 : List Instr :=
  [ .mov64 r11 r9,
    .shlImm64 r11 6,
    .vmovLoad32 z3 k0 false ⟨some rdi, some (r11, 1), 0⟩,
    .vmovLoad32 z4 k0 false ⟨some rsi, some (r11, 1), 0⟩,
    .vint32 .band z7 k0 false z3 (.reg z5),
    .vint32 .band z8 k0 false z4 (.reg z5),
    .vmovReg32 z9 k0 false z1,
    .vcmp32 k1 k0 z7 (.reg z0) 17,
    .vcmp32 k1 k1 z8 (.reg z0) 17,
    .vfma32 .fmadd231 z9 k0 false z3 (.reg z3),
    .vfma32 .fmadd231 z9 k0 false z4 (.reg z4),
    .vint32 .band z7 k0 false z9 (.reg z5),
    .vcmp32 k2 k1 z7 (.reg z2) 18,
    .vcmp32 k3 k1 z9 (.reg z6) 17,
    .kmovWStore ⟨some rdx, some (r9, 2), 0⟩ k3,
    .kortestW k2 k2 ]
private def ops_431 : List Instr :=
  [ .kmovWToGPR r10 k2, .mov64 r11 r9, .shlImm64 r11 16, .or64 r11 r10,
    .store64 ⟨some rcx, some (rax, 8), 0⟩ r11, .inc64 rax, .vzeroupper ]
private def ops_452 : List Instr := [ .vzeroupper ]

/-- Kernel-checked decoding of every basic block in the 456-byte ELF `.text`. -/
theorem decode_0   : decodeAt bytesRow32 0   = some (ops_0,   .jcc .z 452 46)  := by decide +kernel
theorem decode_46  : decodeAt bytesRow32 46  = some (ops_46,  .jcc .a 329 77)  := by decide +kernel
theorem decode_64  : decodeAt bytesRow32 64  = some (ops_64,  .jcc .a 329 77)  := by decide +kernel
theorem decode_77  : decodeAt bytesRow32 77  = some (ops_77,  .jcc .nz 274 265) := by decide +kernel
theorem decode_265 : decodeAt bytesRow32 265 = some (ops_265, .jmp 64)        := by decide +kernel
theorem decode_274 : decodeAt bytesRow32 274 = some (ops_274, .jcc .z 300 283) := by decide +kernel
theorem decode_283 : decodeAt bytesRow32 283 = some (ops_283, .jcc .z 265 309) := by decide +kernel
theorem decode_300 : decodeAt bytesRow32 300 = some (ops_300, .jcc .z 265 309) := by decide +kernel
theorem decode_309 : decodeAt bytesRow32 309 = some (ops_309, .jmp 265)       := by decide +kernel
theorem decode_329 : decodeAt bytesRow32 329 = some (ops_329, .jcc .ae 452 334) := by decide +kernel
theorem decode_334 : decodeAt bytesRow32 334 = some (ops_334, .jcc .z 452 431) := by decide +kernel
theorem decode_431 : decodeAt bytesRow32 431 = some (ops_431, .ret)           := by decide +kernel
theorem decode_452 : decodeAt bytesRow32 452 = some (ops_452, .ret)           := by decide +kernel

/-! ### Bit-level & Mask Helpers -/

private theorem buildMask16_lt (f : Fin 16 → Bool) : (buildMask16 f).toNat < 65536 := by
  have hfold : ∀ (l : List (Fin 16)) (acc : KVal), acc.toNat < 65536 →
      (l.foldl (fun a x => if f x then a ||| (BitVec.ofNat 64 1 <<< x.val) else a) acc).toNat < 65536 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split
      · rw [BitVec.toNat_or]
        have hsh : (BitVec.ofNat 64 1 <<< x.val).toNat < 65536 := by
          have hx := x.isLt
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          have hlt : 1 <<< x.val < 65536 := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact Nat.pow_lt_pow_right (by decide) hx
          rw [show 1 % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (by omega : 1 <<< x.val < 2 ^ 64)]
          exact hlt
        exact Nat.or_lt_two_pow (n := 16) h hsh
      · exact h
  exact hfold (List.finRange 16) 0 (by decide)

private theorem buildMask16_and_ffff (f : Fin 16 → Bool) :
    buildMask16 f &&& BitVec.ofNat 64 0xffff = buildMask16 f := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change (buildMask16 f).toNat &&& (2 ^ 16 - 1) = (buildMask16 f).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (buildMask16_lt f)]

private theorem buildMask16_eq_zero_bit {f : Fin 16 → Bool} (hz : (buildMask16 f).toNat = 0)
    (i : Fin 16) : f i = false := by
  have hb := buildMask16_bit f i
  have h0 : buildMask16 f = 0 := BitVec.eq_of_toNat_eq hz
  rw [h0] at hb
  simpa using hb.symm

private theorem mul_two_pow_or_eq_add : ∀ n a b : Nat, b < 2 ^ n →
    (a * 2 ^ n) ||| b = a * 2 ^ n + b := by
  intro n
  induction n with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ n ih =>
    intro a b hb
    have hdiv : b / 2 < 2 ^ n := by rw [Nat.pow_succ] at hb; omega
    have hl : a * 2 ^ (n + 1) = 2 * (a * 2 ^ n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    have hr : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    have hbit : ∀ j, ((a * 2 ^ (n + 1)) ||| b).testBit j = (a * 2 ^ (n + 1) + b).testBit j := by
      intro j
      cases j with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hl]
        have h1 : (2 * (a * 2 ^ n)) % 2 = 0 := by omega
        have h2 : (2 * (a * 2 ^ n) + b) % 2 = b % 2 := by omega
        rw [h1, h2]; simp
      | succ j =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_or]
        have h1 : (a * 2 ^ (n + 1)) / 2 = a * 2 ^ n := by rw [hl]; omega
        have h2 : (a * 2 ^ (n + 1) + b) / 2 = a * 2 ^ n + b / 2 := by rw [hl]; omega
        rw [h1, h2, ih a (b / 2) hdiv]
    exact Nat.eq_of_testBit_eq hbit

private theorem packLog_div {b : Nat} (hb : b < 2 ^ 48) {k : KVal} (hk : k.toNat < 65536) :
    ((BitVec.ofNat 64 b <<< 16) ||| k).toNat / 65536 = b := by
  have hsh : (BitVec.ofNat 64 b <<< 16).toNat = b * 2 ^ 16 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b * 2 ^ 16 < 2 ^ 64)]
  rw [BitVec.toNat_or, hsh, mul_two_pow_or_eq_add 16 b k.toNat hk]
  omega

private theorem packLog_lsb {b : Nat} {k : KVal} (i : Fin 16) :
    ((BitVec.ofNat 64 b <<< 16) ||| k).getLsbD i.val = k.getLsbD i.val := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show i.val < 16 from i.isLt,
    decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]

private theorem test32_zf_iff {v : KVal} (hv : v.toNat < 65536) :
    ((v.setWidth 32 &&& v.setWidth 32) == 0) = decide (v.toNat = 0) := by
  rw [BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at ht
    rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
    exact ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [h]

private theorem korw_zero_iff {a b : KVal} (ha : a.toNat < 65536) (hb : b.toNat < 65536) :
    ((maskBin .kor 16 a b).toNat % 65536 == 0) =
      decide (a.toNat = 0 ∧ b.toNat = 0) := by
  have hor_lt : (a ||| b).toNat < 65536 := by
    rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (n := 16) ha hb
  have hmb : maskBin .kor 16 a b = a ||| b := by
    apply BitVec.eq_of_toNat_eq
    simp only [maskBin, BitVec.toNat_and, BitVec.toNat_ofNat]
    change (a ||| b).toNat &&& (2 ^ 16 - 1) = (a ||| b).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hor_lt]
  rw [hmb, Nat.mod_eq_of_lt hor_lt]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.toNat_or, Nat.or_eq_zero_iff]

/-! ### Row Environment, Per-Block Soundness, and Loop Invariant -/

/-- Exact specification of a completed block `b`: every lane `i < 16` is either
recorded in `amb_log[0 .. logLen)` with block index `b` and bit `i` set, OR
bit `i` of `out_res[b]` already equals exact IEEE-754 `hypotf(x, y) < r`. -/
def BlockSound (s0 : Machine) (m : Memory) (logLen r b : Nat) : Prop :=
  let resMask := BitVec.ofNat 16 (readLE m ((s0.reg rdx).toNat + 2 * b) 2)
  ∀ i : Fin 16,
    (∃ k < logLen,
      let entry := readQ m ((s0.reg rcx).toNat + 8 * k)
      entry.toNat / 65536 = b ∧ entry.getLsbD i.val = true) ∨
    resMask.getLsbD i.val =
      ordLt .binary32
        (hypot .binary32 qnan32
          (readD s0.mem ((s0.reg rdi).toNat + 64 * b + 4 * i.val)).toNat
          (readD s0.mem ((s0.reg rsi).toNat + 64 * b + 4 * i.val)).toNat) r

/-- Fixed environment (guard parameters, permissions, non-aliasing, no wraparound)
for a call to `as_if_hypotf_lt_row`. -/
structure RowEnv (p : Permissions) (s0 : Machine) (n r cut cap dcap eps : Nat) : Prop where
  gp : GuardParams .binary32 r cut cap dcap eps
  hn_lt : n < 2 ^ 48
  hr8 : s0.reg r8 = BitVec.ofNat 64 n
  hx_wrap : (s0.reg rdi).toNat + 64 * n < 2 ^ 64
  hy_wrap : (s0.reg rsi).toNat + 64 * n < 2 ^ 64
  hres_wrap : (s0.reg rdx).toNat + 2 * n < 2 ^ 64
  hlog_wrap : (s0.reg rcx).toNat + 8 * n < 2 ^ 64
  hpx : ∀ b < n, ∀ i : Fin 16, p.read ((s0.reg rdi).toNat + 64 * b + 4 * i.val) 4
  hpy : ∀ b < n, ∀ i : Fin 16, p.read ((s0.reg rsi).toNat + 64 * b + 4 * i.val) 4
  hpres : ∀ b < n, p.write ((s0.reg rdx).toNat + 2 * b) 2
  hplog : ∀ k < n, p.write ((s0.reg rcx).toNat + 8 * k) 8
  hpstk : p.stack (s0.reg rsp).toNat
  hdisj_res_x : (s0.reg rdx).toNat + 2 * n ≤ (s0.reg rdi).toNat ∨ (s0.reg rdi).toNat + 64 * n ≤ (s0.reg rdx).toNat
  hdisj_res_y : (s0.reg rdx).toNat + 2 * n ≤ (s0.reg rsi).toNat ∨ (s0.reg rsi).toNat + 64 * n ≤ (s0.reg rdx).toNat
  hdisj_log_x : (s0.reg rcx).toNat + 8 * n ≤ (s0.reg rdi).toNat ∨ (s0.reg rdi).toNat + 64 * n ≤ (s0.reg rcx).toNat
  hdisj_log_y : (s0.reg rcx).toNat + 8 * n ≤ (s0.reg rsi).toNat ∨ (s0.reg rsi).toNat + 64 * n ≤ (s0.reg rcx).toNat
  hdisj_res_log : (s0.reg rdx).toNat + 2 * n ≤ (s0.reg rcx).toNat ∨ (s0.reg rcx).toNat + 8 * n ≤ (s0.reg rdx).toNat
  hdisj_res_stk : (s0.reg rdx).toNat + 2 * n ≤ (s0.reg rsp).toNat ∨ (s0.reg rsp).toNat + 8 ≤ (s0.reg rdx).toNat
  hdisj_log_stk : (s0.reg rcx).toNat + 8 * n ≤ (s0.reg rsp).toNat ∨ (s0.reg rsp).toNat + 8 ≤ (s0.reg rcx).toNat

/-- Loop invariant holding at `pc = 64` (loop header) and `pc = 329` (tail check). -/
structure LoopInv {p s0 n r cut cap dcap eps}
    (env : RowEnv p s0 n r cut cap dcap eps) (idx logLen : Nat) (s : Machine) : Prop where
  hidx : idx ≤ n
  hlog : logLen ≤ idx
  hrdi : s.reg rdi = s0.reg rdi
  hrsi : s.reg rsi = s0.reg rsi
  hrdx : s.reg rdx = s0.reg rdx
  hrcx : s.reg rcx = s0.reg rcx
  hr8  : s.reg r8  = BitVec.ofNat 64 n
  hr9  : s.reg r9  = BitVec.ofNat 64 idx
  hrax : s.reg rax = BitVec.ofNat 64 logLen
  hcal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s.reg reg = s0.reg reg
  hmxcsr : s.mxcsr = s0.mxcsr
  hz0 : s.zmm z0 = ZVal.broadcast32 (BitVec.ofNat 32 r)
  hz1 : s.zmm z1 = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut))
  hz2 : s.zmm z2 = ZVal.broadcast32 (BitVec.ofNat 32 eps)
  hz5 : s.zmm z5 = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff)
  hz6 : s.zmm z6 = ZVal.broadcast32 0
  hframe : ∀ a,
    ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
    ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) →
    s.mem a = s0.mem a
  hblocks : ∀ b < idx, BlockSound s0 s.mem logLen r b
  hlog_lt : ∀ k < logLen, (readQ s.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx

/-- Lightweight state ready to execute `pc = 452` (`vzeroupper; ret`). -/
structure RetReady {p s0 n r cut cap dcap eps}
    (env : RowEnv p s0 n r cut cap dcap eps) (logLen : Nat) (s : Machine) : Prop where
  hlog : logLen ≤ n
  hrax : s.reg rax = BitVec.ofNat 64 logLen
  hcal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s.reg reg = s0.reg reg
  hmxcsr : s.mxcsr = s0.mxcsr
  hframe : ∀ a,
    ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
    ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) →
    s.mem a = s0.mem a
  hblocks : ∀ b < n, BlockSound s0 s.mem logLen r b
  hlog_lt : ∀ k < logLen, (readQ s.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < n

/-- Final postcondition of `as_if_hypotf_lt_row`. -/
def RowPost (s0 : Machine) (n r : Nat) (t : Machine) : Prop :=
  Returns s0.toCore t.toCore ∧
  (t.reg rax).toNat ≤ n ∧
  (∀ a, ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
        ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * (t.reg rax).toNat) →
        t.mem a = s0.mem a) ∧
  (∀ b < n, BlockSound s0 t.mem (t.reg rax).toNat r b) ∧
  (∀ k < (t.reg rax).toNat, (readQ t.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < n)

/-! ### Reusable Frame & Address Helpers -/

private theorem readLE_eq_of_mem_eq {m1 m2 : Memory} {a len : Nat}
    (h : ∀ x, a ≤ x → x < a + len → m1 x = m2 x) :
    readLE m1 a len = readLE m2 a len := by
  induction len generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [readLE]
    rw [h a (Nat.le_refl a) (by omega), ih (fun x h1 h2 => h x (by omega) (by omega))]

private theorem readD_x_eq {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (inv : LoopInv env idx logLen s)
    {b : Nat} (hb : b < n) (i : Fin 16) :
    readD s.mem ((s0.reg rdi).toNat + 64 * b + 4 * i.val) =
      readD s0.mem ((s0.reg rdi).toNat + 64 * b + 4 * i.val) := by
  simp only [readD]
  congr 1
  apply readLE_eq_of_mem_eq
  intro x h1 h2
  have := env.hdisj_res_x; have := env.hdisj_log_x; have := inv.hidx; have := inv.hlog
  exact inv.hframe x (by omega) (by omega)

private theorem readD_y_eq {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (inv : LoopInv env idx logLen s)
    {b : Nat} (hb : b < n) (i : Fin 16) :
    readD s.mem ((s0.reg rsi).toNat + 64 * b + 4 * i.val) =
      readD s0.mem ((s0.reg rsi).toNat + 64 * b + 4 * i.val) := by
  simp only [readD]
  congr 1
  apply readLE_eq_of_mem_eq
  intro x h1 h2
  have := env.hdisj_res_y; have := env.hdisj_log_y; have := inv.hidx; have := inv.hlog
  exact inv.hframe x (by omega) (by omega)

private theorem readLE_stk_eq_of_frame {p s0 n r cut cap dcap eps logLen}
    (env : RowEnv p s0 n r cut cap dcap eps) {m : Memory} (hlog : logLen ≤ n)
    (hframe : ∀ a, ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
      ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) → m a = s0.mem a) :
    readLE m (s0.reg rsp).toNat 8 = readLE s0.mem (s0.reg rsp).toNat 8 := by
  apply readLE_eq_of_mem_eq
  intro x h1 h2
  have := env.hdisj_res_stk; have := env.hdisj_log_stk
  exact hframe x (by omega) (by omega)

private theorem returns_of_ready {p s0 n r cut cap dcap eps logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (rr : RetReady env logLen s) :
    Returns s0.toCore s.toCore.ret := by
  have hrsp : s.reg rsp = s0.reg rsp := rr.hcal rsp (by decide)
  have hmem_stk := readLE_stk_eq_of_frame env rr.hlog rr.hframe
  refine ⟨?_, ?_, rr.hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Core.ret, Core.write, hrsp]
  · simp [Core.ret, Core.write, hrsp, hmem_stk]
  · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, rr.hcal rbx (by decide)]
  · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, rr.hcal rbp (by decide)]
  · simp [Core.ret, Core.write, show r12 ≠ rsp by decide, rr.hcal r12 (by decide)]
  · simp [Core.ret, Core.write, show r13 ≠ rsp by decide, rr.hcal r13 (by decide)]
  · simp [Core.ret, Core.write, show r14 ≠ rsp by decide, rr.hcal r14 (by decide)]
  · simp [Core.ret, Core.write, show r15 ≠ rsp by decide, rr.hcal r15 (by decide)]

private theorem rowPost_of_ready {p s0 n r cut cap dcap eps logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (rr : RetReady env logLen s) :
    RowPost s0 n r { s with toCore := s.toCore.ret } := by
  have hrax_val : (({ s with toCore := s.toCore.ret } : Machine).reg rax).toNat = logLen := by
    dsimp only [Core.ret, Core.write]
    rw [ite_eq_right (by decide : rax ≠ rsp), rr.hrax, BitVec.toNat_ofNat]
    have := env.hn_lt; have := rr.hlog
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨returns_of_ready rr, ?_, ?_, ?_, ?_⟩
  · rw [hrax_val]; exact rr.hlog
  · intro a hnr hnl; rw [hrax_val] at hnl; exact rr.hframe a hnr hnl
  · intro b hb; rw [hrax_val]; exact rr.hblocks b hb
  · intro k hk; rw [hrax_val] at hk; exact rr.hlog_lt k hk

private theorem run_452 {p s0 n r cut cap dcap eps logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (rr : RetReady env logLen s) :
    ∃ t, ISA.Run p bytesRow32 452 s t ∧ RowPost s0 n r t := by
  have hsafe : Safe p s ops_452 := by simp [ops_452, Safe, Allowed]
  have rr' : RetReady env logLen (eval s ops_452) :=
    ⟨rr.hlog, rr.hrax, rr.hcal, rr.hmxcsr, rr.hframe, rr.hblocks, rr.hlog_lt⟩
  have hstk : p.stack ((eval s ops_452).reg rsp).toNat := by
    rw [rr'.hcal rsp (by decide)]; exact env.hpstk
  exact ⟨{ eval s ops_452 with toCore := (eval s ops_452).toCore.ret },
    ISA.Run.ret decode_452 hsafe hstk, rowPost_of_ready rr'⟩

private def blockResMask (s0 : Machine) (r cut b : Nat) : KVal :=
  let m32 := BitVec.ofNat 32 0x7fffffff
  let negCut := BitVec.ofNat 32 (Format.binary32.pack true cut)
  buildMask16 fun i =>
    let xi := readD s0.mem ((s0.reg rdi).toNat + 64 * b + 4 * i.val)
    let yi := readD s0.mem ((s0.reg rsi).toNat + 64 * b + 4 * i.val)
    let inBox := cmp32 17 (xi &&& m32) (BitVec.ofNat 32 r) && cmp32 17 (yi &&& m32) (BitVec.ofNat 32 r)
    inBox && cmp32 17 (fmadd32 yi yi (fmadd32 xi xi negCut)) 0

private def blockAmbMask (s0 : Machine) (r cut eps b : Nat) : KVal :=
  let m32 := BitVec.ofNat 32 0x7fffffff
  let negCut := BitVec.ofNat 32 (Format.binary32.pack true cut)
  buildMask16 fun i =>
    let xi := readD s0.mem ((s0.reg rdi).toNat + 64 * b + 4 * i.val)
    let yi := readD s0.mem ((s0.reg rsi).toNat + 64 * b + 4 * i.val)
    let inBox := cmp32 17 (xi &&& m32) (BitVec.ofNat 32 r) && cmp32 17 (yi &&& m32) (BitVec.ofNat 32 r)
    let d := fmadd32 yi yi (fmadd32 xi xi negCut)
    inBox && cmp32 18 (d &&& m32) (BitVec.ofNat 32 eps)

private theorem blockAmbMask_lt (s0 : Machine) (r cut eps b : Nat) :
    (blockAmbMask s0 r cut eps b).toNat < 65536 := buildMask16_lt _

private theorem blockAmbMask_and_ffff (s0 : Machine) (r cut eps b : Nat) :
    blockAmbMask s0 r cut eps b &&& BitVec.ofNat 64 0xffff = blockAmbMask s0 r cut eps b :=
  buildMask16_and_ffff _

private theorem blockSound_of_unambig {p s0 n r cut cap dcap eps}
    (env : RowEnv p s0 n r cut cap dcap eps) {m : Memory} {logLen b : Nat}
    (hres : BitVec.ofNat 16 (readLE m ((s0.reg rdx).toNat + 2 * b) 2) = (blockResMask s0 r cut b).setWidth 16)
    (hcov : ∀ i : Fin 16, (blockAmbMask s0 r cut eps b).getLsbD i.val = true →
      ∃ k < logLen, let entry := readQ m ((s0.reg rcx).toNat + 8 * k)
        entry.toNat / 65536 = b ∧ entry.getLsbD i.val = true) :
    BlockSound s0 m logLen r b := by
  intro i
  by_cases ha : (blockAmbMask s0 r cut eps b).getLsbD i.val = true
  · exact Or.inl (hcov i ha)
  · right
    have haf : (blockAmbMask s0 r cut eps b).getLsbD i.val = false := Bool.eq_false_iff.mpr ha
    rw [blockAmbMask, buildMask16_bit] at haf
    change (BitVec.ofNat 16 (readLE m ((s0.reg rdx).toNat + 2 * b) 2)).getLsbD i.val = _
    rw [hres]
    simp only [BitVec.getLsbD_setWidth, show i.val < 16 from i.isLt, decide_true, Bool.true_and,
      blockResMask, buildMask16_bit]
    exact lane32_sound env.gp _ _ haf

private theorem blockSound_mono_writeU16 {s0 : Machine} {m : Memory} {logLen r b addr : Nat} {v : BitVec 16}
    (hb : BlockSound s0 m logLen r b)
    (hdisj_res : addr + 2 ≤ (s0.reg rdx).toNat + 2 * b ∨ (s0.reg rdx).toNat + 2 * b + 2 ≤ addr)
    (hdisj_log : ∀ k < logLen, addr + 2 ≤ (s0.reg rcx).toNat + 8 * k ∨ (s0.reg rcx).toNat + 8 * k + 8 ≤ addr) :
    BlockSound s0 (writeU16 m addr v) logLen r b := by
  intro i
  rcases hb i with ⟨k, hk, hdiv, hbit⟩ | hok
  · left
    refine ⟨k, hk, ?_, ?_⟩
    · simp only [readQ, writeU16, readLE_writeLE_disjoint (hdisj_log k hk)]; exact hdiv
    · simp only [readQ, writeU16, readLE_writeLE_disjoint (hdisj_log k hk)]; exact hbit
  · right
    change (BitVec.ofNat 16 (readLE (writeU16 m addr v) ((s0.reg rdx).toNat + 2 * b) 2)).getLsbD i.val = _
    rw [writeU16, readLE_writeLE_disjoint hdisj_res]
    exact hok

private theorem blockSound_mono_writeQ {s0 : Machine} {m : Memory} {logLen r b : Nat} {v : QWord}
    (hb : BlockSound s0 m logLen r b)
    (hdisj_res : (s0.reg rcx).toNat + 8 * logLen + 8 ≤ (s0.reg rdx).toNat + 2 * b ∨
                 (s0.reg rdx).toNat + 2 * b + 2 ≤ (s0.reg rcx).toNat + 8 * logLen) :
    BlockSound s0 (writeQ m ((s0.reg rcx).toNat + 8 * logLen) v) (logLen + 1) r b := by
  intro i
  rcases hb i with ⟨k, hk, hdiv, hbit⟩ | hok
  · left
    refine ⟨k, by omega, ?_, ?_⟩
    · simp only [readQ, writeQ, readLE_writeLE_disjoint (by omega :
        (s0.reg rcx).toNat + 8 * logLen + 8 ≤ (s0.reg rcx).toNat + 8 * k ∨
        (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rcx).toNat + 8 * logLen)]
      exact hdiv
    · simp only [readQ, writeQ, readLE_writeLE_disjoint (by omega :
        (s0.reg rcx).toNat + 8 * logLen + 8 ≤ (s0.reg rcx).toNat + 8 * k ∨
        (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rcx).toNat + 8 * logLen)]
      exact hbit
  · right
    change (BitVec.ofNat 16 (readLE (writeQ m ((s0.reg rcx).toNat + 8 * logLen) v)
      ((s0.reg rdx).toNat + 2 * b) 2)).getLsbD i.val = _
    rw [writeQ, readLE_writeLE_disjoint hdisj_res]
    exact hok

/-! ### Address Arithmetic Helpers -/

private theorem addr_shl6 {base : QWord} {idx : Nat}
    (hidx : idx < 2 ^ 48) (hwrap : base.toNat + 64 * idx < 2 ^ 64) :
    (base + (BitVec.ofNat 64 idx <<< 6) * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).toNat =
      base.toNat + 64 * idx := by
  have h1 : (BitVec.ofNat 64 idx <<< 6).toNat = 64 * idx := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx * 2 ^ 6 < 2 ^ 64)]
    omega
  simp only [BitVec.mul_one, BitVec.toNat_add, h1, show (BitVec.ofInt 64 0).toNat = 0 by decide,
    Nat.add_zero]
  rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt hwrap]

private theorem addr_shl6_64 {base : QWord} {idx : Nat}
    (hidx : idx < 2 ^ 48) (hwrap : base.toNat + 64 * (idx + 1) < 2 ^ 64) :
    (base + (BitVec.ofNat 64 idx <<< 6) * BitVec.ofNat 64 1 + BitVec.ofInt 64 64).toNat =
      base.toNat + 64 * (idx + 1) := by
  have h1 : (BitVec.ofNat 64 idx <<< 6).toNat = 64 * idx := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx * 2 ^ 6 < 2 ^ 64)]
    omega
  simp only [BitVec.mul_one, BitVec.toNat_add, h1, show (BitVec.ofInt 64 64).toNat = 64 by decide]
  rw [Nat.mod_eq_of_lt (by omega : base.toNat + 64 * idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 64 * idx + 64 < 2 ^ 64)]
  omega

private theorem addr_scale2 {base : QWord} {idx : Nat}
    (hidx : idx < 2 ^ 48) (hwrap : base.toNat + 2 * idx < 2 ^ 64) :
    (base + BitVec.ofNat 64 idx * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).toNat =
      base.toNat + 2 * idx := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 0).toNat = 0 by decide, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + idx * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + idx * 2 < 2 ^ 64)]
  omega

private theorem addr_scale2_2 {base : QWord} {idx : Nat}
    (hidx : idx < 2 ^ 48) (hwrap : base.toNat + 2 * (idx + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 idx * BitVec.ofNat 64 2 + BitVec.ofInt 64 2).toNat =
      base.toNat + 2 * (idx + 1) := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 2).toNat = 2 by decide]
  rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + idx * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + idx * 2 + 2 < 2 ^ 64)]
  omega

private theorem addr_scale8 {base : QWord} {k : Nat}
    (hk : k < 2 ^ 48) (hwrap : base.toNat + 8 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 k * BitVec.ofNat 64 8 + BitVec.ofInt 64 0).toNat =
      base.toNat + 8 * k := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 0).toNat = 0 by decide, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + k * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + k * 8 < 2 ^ 64)]
  omega

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem shl6_cond : (6 = 0) = False := by decide
private theorem shl6_val : 6 % 64 = 6 := rfl
private theorem shl16_cond : (16 = 0) = False := by decide
private theorem shl16_val : 16 % 64 = 16 := rfl

private theorem eval_shl6_addr {base : QWord} {idx : Nat}
    (hidx : idx < 2 ^ 48) (hwrap : base.toNat + 64 * idx < 2 ^ 64) :
    (base.toNat + (idx % 2 ^ 64) <<< 6) % 2 ^ 64 = base.toNat + 64 * idx := by
  rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : base.toNat + idx * 2 ^ 6 < 2 ^ 64)]; omega

private theorem eval_shl6_64_addr {base : QWord} {idx : Nat}
    (hwrap : base.toNat + 64 * (idx + 1) < 2 ^ 64) :
    (base.toNat + 64 * idx + 64) % 2 ^ 64 = base.toNat + 64 * (idx + 1) := by
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem eval_scale2_addr {base : QWord} {idx : Nat}
    (hwrap : base.toNat + 2 * idx < 2 ^ 64) :
    (base.toNat + idx * 2) % 2 ^ 64 = base.toNat + 2 * idx := by
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem eval_scale2_2_addr {base : QWord} {idx : Nat}
    (hwrap : base.toNat + 2 * (idx + 1) < 2 ^ 64) :
    (base.toNat + 2 * idx + 2) % 2 ^ 64 = base.toNat + 2 * (idx + 1) := by
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem eval_scale8_addr {base : QWord} {k : Nat}
    (hwrap : base.toNat + 8 * k < 2 ^ 64) :
    (base.toNat + k * 8) % 2 ^ 64 = base.toNat + 8 * k := by
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem applyMask32_0 (km : KReg → KVal) (z : Bool) (old new : ZVal) :
    applyMask32 km 0 z old new = new := by
  funext i; simp [applyMask32, maskActive]

private theorem zreg_eq_iff (a b : ZReg) : a = b ↔ a.val = b.val := Fin.ext_iff
private theorem kreg_eq_iff (a b : KReg) : a = b ↔ a.val = b.val := Fin.ext_iff
private theorem nat_beq_zero (a : Nat) : (a == 0) = decide (a = 0) := by cases a <;> rfl

/-! ### Tail Execution (`pc = 329`) -/

private theorem eval_ops334_summary {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (inv : LoopInv env idx logLen s)
    (hidx_lt : idx < n) :
    let e := eval s ops_334
    let res0 := blockResMask s0 r cut idx
    let amb0 := blockAmbMask s0 r cut eps idx
    Safe p s ops_334 ∧
    (∀ reg : Reg, reg ≠ r11 → e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.k k2 = amb0 ∧
    e.zf = decide (amb0.toNat = 0) ∧
    e.mem = writeU16 s.mem ((s0.reg rdx).toNat + 2 * idx) (res0.setWidth 16) := by
  have hidx48 : idx < 2 ^ 48 := Nat.lt_trans hidx_lt env.hn_lt
  have hax := addr_shl6 (base := s0.reg rdi) hidx48 (by have := env.hx_wrap; omega)
  have hay := addr_shl6 (base := s0.reg rsi) hidx48 (by have := env.hy_wrap; omega)
  have har := addr_scale2 (base := s0.reg rdx) hidx48 (by have := env.hres_wrap; omega)
  have hax' := eval_shl6_addr (base := s0.reg rdi) hidx48 (by have := env.hx_wrap; omega)
  have hay' := eval_shl6_addr (base := s0.reg rsi) hidx48 (by have := env.hy_wrap; omega)
  have har' := eval_scale2_addr (base := s0.reg rdx) (idx := idx) (by have := env.hres_wrap; omega)
  have hrdi : s.reg rdi = s0.reg rdi := inv.hrdi
  have hrsi : s.reg rsi = s0.reg rsi := inv.hrsi
  have hrdx : s.reg rdx = s0.reg rdx := inv.hrdx
  have hr9  : s.reg r9  = BitVec.ofNat 64 idx := inv.hr9
  have hz0  : s.zmm 0  = ZVal.broadcast32 (BitVec.ofNat 32 r) := inv.hz0
  have hz1  : s.zmm 1  = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut)) := inv.hz1
  have hz2  : s.zmm z2  = ZVal.broadcast32 (BitVec.ofNat 32 eps) := inv.hz2
  have hz5  : s.zmm z5  = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff) := inv.hz5
  have hz6  : s.zmm z6  = ZVal.broadcast32 0 := inv.hz6
  have hrx  := readD_x_eq inv hidx_lt
  have hry  := readD_y_eq inv hidx_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ops_334, Safe, Allowed, AllowedSrc, evalAddr, step, maskActive,
      shl6_val, shl6_cond, ↓reduceIte,
      putGPR_reg, putZMM_reg, putK_reg, putFlags_reg,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide, show rdx ≠ r11 by decide,
      show r9 ≠ r11 by decide, hrdi, hrsi, hrdx, hr9, hax, hay, har]
    exact ⟨trivial, trivial, fun i _ => env.hpx idx hidx_lt i, fun i _ => env.hpy idx hidx_lt i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      env.hpres idx hidx_lt, trivial, trivial⟩
  · intro reg hne; simp [ops_334, eval, step, hne]
  · simp [ops_334, eval, step]
  · simp [ops_334, eval, step, evalAddr, evalVecSrc, applyMask32_0, maskActive, zreg_eq_iff, kreg_eq_iff,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide,
      hrdi, hrsi, hr9, hz0, hz1, hz2, hz5, ZVal.broadcast32, fma32Lane, intVec32, buildMask16_bit,
      hax', hay', hrx, hry, blockAmbMask]
  · simp [ops_334, eval, step, evalAddr, evalVecSrc, applyMask32_0, maskActive, zreg_eq_iff, kreg_eq_iff,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide,
      hrdi, hrsi, hr9, hz0, hz1, hz2, hz5, ZVal.broadcast32, fma32Lane, intVec32, buildMask16_bit,
      hax', hay', hrx, hry, show ∀ f, (buildMask16 f).toNat % 65536 = (buildMask16 f).toNat from
        fun f => Nat.mod_eq_of_lt (buildMask16_lt f), nat_beq_zero, blockAmbMask]
    rfl
  · simp [ops_334, eval, step, evalAddr, evalVecSrc, applyMask32_0, maskActive, zreg_eq_iff, kreg_eq_iff,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide, show rdx ≠ r11 by decide, show r9 ≠ r11 by decide,
      hrdi, hrsi, hrdx, hr9, hz0, hz1, hz5, hz6, ZVal.broadcast32, fma32Lane, intVec32, buildMask16_bit,
      hax', hay', har', hrx, hry, blockResMask]

private theorem tail_run {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (inv : LoopInv env idx logLen s)
    (hrem : n < idx + 2) :
    ∃ t, ISA.Run p bytesRow32 329 s t ∧ RowPost s0 n r t := by
  have hsafe329 : Safe p s ops_329 := by simp [ops_329, Safe, Allowed]
  have he329 : eval s ops_329 =
      s.putFlags (decide ((s.reg r9).toNat < (s.reg r8).toNat))
        ((s.reg r9 - s.reg r8) == 0) (s.reg r9 - s.reg r8).msb
        (((s.reg r9).msb != (s.reg r8).msb) && ((s.reg r9 - s.reg r8).msb != (s.reg r9).msb))
        (parity8 (s.reg r9 - s.reg r8).toNat) := rfl
  have hcf : (eval s ops_329).cf = decide (idx < n) := by
    rw [he329, putFlags_cf, inv.hr9, inv.hr8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := env.hn_lt; have := inv.hidx
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have inv329 : LoopInv env idx logLen (eval s ops_329) :=
    ⟨inv.hidx, inv.hlog, inv.hrdi, inv.hrsi, inv.hrdx, inv.hrcx, inv.hr8, inv.hr9, inv.hrax,
      inv.hcal, inv.hmxcsr, inv.hz0, inv.hz1, inv.hz2, inv.hz5, inv.hz6, inv.hframe, inv.hblocks, inv.hlog_lt⟩
  by_cases hdone : idx = n
  · subst hdone
    have ht : taken (eval s ops_329) .ae = true := by simp [taken, hcf]
    have rr : RetReady env logLen (eval s ops_329) :=
      ⟨inv329.hlog, inv329.hrax, inv329.hcal, inv329.hmxcsr, inv329.hframe, inv329.hblocks, inv329.hlog_lt⟩
    obtain ⟨t, hrun, hpost⟩ := run_452 rr
    exact ⟨t, ISA.Run.jcc decode_329 hsafe329 (by rw [ht]; exact hrun), hpost⟩
  · have hidx_lt : idx < n := by have := inv.hidx; omega
    have hn_eq : n = idx + 1 := by omega
    have hf : taken (eval s ops_329) .ae = false := by simp [taken, hcf, hidx_lt]
    have ⟨hsafe334, hreg334, hmx334, hk2, hzf, hmem334⟩ := eval_ops334_summary inv329 hidx_lt
    let s1 := eval (eval s ops_329) ops_334
    have hs1_cal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s1.reg reg = s0.reg reg := by
      intro reg hr
      have hne : reg ≠ r11 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change (eval (eval s ops_329) ops_334).reg reg = s0.reg reg
      rw [hreg334 reg hne]; exact inv329.hcal reg hr
    have hs1_frame : ∀ a,
        ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
        ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) →
        s1.mem a = s0.mem a := by
      intro a hnr hnl
      change (eval (eval s ops_329) ops_334).mem a = s0.mem a
      rw [hmem334, writeU16, writeLE_ne (by omega)]
      exact inv329.hframe a hnr hnl
    have hblocks_prev : ∀ b < idx, BlockSound s0 s1.mem logLen r b := by
      intro b hb
      change BlockSound s0 (eval (eval s ops_329) ops_334).mem logLen r b
      rw [hmem334]
      have := env.hdisj_res_log; have := inv.hlog
      exact blockSound_mono_writeU16 (inv329.hblocks b hb) (by omega) (fun k hk => by omega)
    have hlog_prev : ∀ k < logLen, (readQ s1.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < n := by
      intro k hk
      change (readQ (eval (eval s ops_329) ops_334).mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < n
      rw [hmem334]
      have := env.hdisj_res_log; have := inv.hlog
      simp only [readQ, writeU16, readLE_writeLE_disjoint (by omega :
        (s0.reg rdx).toNat + 2 * idx + 2 ≤ (s0.reg rcx).toNat + 8 * k ∨
        (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rdx).toNat + 2 * idx)]
      exact Nat.lt_trans (inv329.hlog_lt k hk) hidx_lt
    have hres_idx : BitVec.ofNat 16 (readLE s1.mem ((s0.reg rdx).toNat + 2 * idx) 2) =
        (blockResMask s0 r cut idx).setWidth 16 := by
      change BitVec.ofNat 16 (readLE (eval (eval s ops_329) ops_334).mem ((s0.reg rdx).toNat + 2 * idx) 2) = _
      rw [hmem334, readU16_writeU16_same]
    by_cases hamb0 : (blockAmbMask s0 r cut eps idx).toNat = 0
    · -- Tail fast path: `je 452`
      have htz : taken s1 .z = true := by
        change (eval (eval s ops_329) ops_334).zf = true; rw [hzf]; simp [hamb0]
      have hblk_idx : BlockSound s0 s1.mem logLen r idx :=
        blockSound_of_unambig env hres_idx (fun i hi => by
          rw [blockAmbMask, buildMask16_bit] at hi
          exact absurd hi (by rw [buildMask16_eq_zero_bit hamb0 i]; decide))
      have rr : RetReady env logLen s1 := by
        refine ⟨by have := inv.hlog; omega, ?_, hs1_cal, ?_, hs1_frame, ?_, hlog_prev⟩
        · change (eval (eval s ops_329) ops_334).reg rax = _; rw [hreg334 rax (by decide)]; exact inv329.hrax
        · change (eval (eval s ops_329) ops_334).mxcsr = _; rw [hmx334]; exact inv329.hmxcsr
        · intro b hb; by_cases hbi : b = idx
          · subst hbi; exact hblk_idx
          · exact hblocks_prev b (by omega)
      obtain ⟨t, hrun452, hpost⟩ := run_452 rr
      exact ⟨t, ISA.Run.jcc decode_329 hsafe329 (by
        rw [hf]; exact ISA.Run.jcc decode_334 hsafe334 (by rw [htz]; exact hrun452)), hpost⟩
    · -- Tail slow path: `431` (log entry + `vzeroupper` + `ret`)
      have htz : taken s1 .z = false := by
        change (eval (eval s ops_329) ops_334).zf = false; rw [hzf]; simp [hamb0]
      have hlog_lt_n : logLen < n := by have := inv.hlog; omega
      have hlog48 : logLen < 2 ^ 48 := Nat.lt_trans hlog_lt_n env.hn_lt
      have halog := addr_scale8 (base := s0.reg rcx) hlog48 (by have := env.hlog_wrap; omega)
      have halog' := eval_scale8_addr (base := s0.reg rcx) (k := logLen) (by have := env.hlog_wrap; omega)
      have hs1_rcx : s1.reg rcx = s0.reg rcx := by
        change (eval (eval s ops_329) ops_334).reg rcx = _; rw [hreg334 rcx (by decide)]; exact inv329.hrcx
      have hs1_rax : s1.reg rax = BitVec.ofNat 64 logLen := by
        change (eval (eval s ops_329) ops_334).reg rax = _; rw [hreg334 rax (by decide)]; exact inv329.hrax
      have hs1_r9 : s1.reg r9 = BitVec.ofNat 64 idx := by
        change (eval (eval s ops_329) ops_334).reg r9 = _; rw [hreg334 r9 (by decide)]; exact inv329.hr9
      have hs1_k2 : s1.k k2 = blockAmbMask s0 r cut eps idx := hk2
      have hsafe431 : Safe p s1 ops_431 := by
        simp only [ops_431, Safe, Allowed, evalAddr, step, shl16_val, shl16_cond, ↓reduceIte,
          putGPR_reg, putFlags_reg,
          show rcx ≠ r11 by decide, show rcx ≠ r10 by decide, show rax ≠ r11 by decide,
          show rax ≠ r10 by decide, hs1_rcx, hs1_rax, halog]
        exact ⟨trivial, trivial, trivial, trivial, env.hplog logLen hlog_lt_n, trivial, trivial, trivial⟩
      let entry : QWord := (BitVec.ofNat 64 idx <<< 16) ||| blockAmbMask s0 r cut eps idx
      have he431_mem : (eval s1 ops_431).mem = writeQ s1.mem ((s0.reg rcx).toNat + 8 * logLen) entry := by
        simp [ops_431, eval, step, evalAddr,
          show rcx ≠ r11 by decide, show rcx ≠ r10 by decide, show rax ≠ r11 by decide,
          show rax ≠ r10 by decide, show r9 ≠ r10 by decide, show r10 ≠ r11 by decide,
          hs1_rcx, hs1_rax, hs1_r9, hs1_k2, halog', blockAmbMask, buildMask16_and_ffff, entry]
      have he431_rax : (eval s1 ops_431).reg rax = BitVec.ofNat 64 (logLen + 1) := by
        simp only [ops_431, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
          putGPR_reg, putMem_reg, putFlags_reg, vzeroupper_reg,
          show rax ≠ r11 by decide, show rax ≠ r10 by decide, ↓reduceIte, hs1_rax]
        exact bv_ofNat_add logLen 1
      have he431_cal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] →
          (eval s1 ops_431).reg reg = s0.reg reg := by
        intro reg hr
        have hne : reg ≠ rax ∧ reg ≠ r10 ∧ reg ≠ r11 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp only [ops_431, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
          putGPR_reg, putMem_reg, putFlags_reg, vzeroupper_reg, hne.1, hne.2.1, hne.2.2, ↓reduceIte]
        exact hs1_cal reg hr
      have he431_mxcsr : (eval s1 ops_431).mxcsr = s0.mxcsr := by
        simp only [ops_431, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
          putGPR_mxcsr, putMem_mxcsr, putFlags_mxcsr, vzeroupper_mxcsr, ↓reduceIte]
        change (eval (eval s ops_329) ops_334).mxcsr = _; rw [hmx334]; exact inv329.hmxcsr
      have he431_frame : ∀ a,
          ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
          ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * (logLen + 1)) →
          (eval s1 ops_431).mem a = s0.mem a := by
        intro a hnr hnl
        rw [he431_mem, writeQ, writeLE_ne (by omega)]
        exact hs1_frame a hnr (by omega)
      have he431_blocks : ∀ b < n, BlockSound s0 (eval s1 ops_431).mem (logLen + 1) r b := by
        intro b hb
        rw [he431_mem]
        have hdisj := env.hdisj_res_log
        by_cases hbi : b = idx
        · subst hbi
          apply blockSound_of_unambig env
          · rw [writeQ, readLE_writeLE_disjoint (by omega)]; exact hres_idx
          · intro i hi
            refine ⟨logLen, Nat.lt_succ_self logLen, ?_, ?_⟩
            · rw [readQ_writeQ_same]
              exact packLog_div (Nat.lt_trans hidx_lt env.hn_lt) (buildMask16_lt _)
            · rw [readQ_writeQ_same, packLog_lsb]; exact hi
        · exact blockSound_mono_writeQ (hblocks_prev b (by omega)) (by omega)
      have he431_log_lt : ∀ k < logLen + 1,
          (readQ (eval s1 ops_431).mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < n := by
        intro k hk
        rw [he431_mem]
        by_cases hkl : k = logLen
        · subst hkl
          rw [readQ_writeQ_same]
          dsimp only [entry]
          rw [packLog_div (Nat.lt_trans hidx_lt env.hn_lt) (blockAmbMask_lt ..)]
          exact hidx_lt
        · simp only [readQ, writeQ, readLE_writeLE_disjoint (by omega :
            (s0.reg rcx).toNat + 8 * logLen + 8 ≤ (s0.reg rcx).toNat + 8 * k ∨
            (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rcx).toNat + 8 * logLen)]
          exact hlog_prev k (by omega)
      have rr : RetReady env (logLen + 1) (eval s1 ops_431) :=
        ⟨by omega, he431_rax, he431_cal, he431_mxcsr, he431_frame, he431_blocks, he431_log_lt⟩
      have hstk : p.stack ((eval s1 ops_431).reg rsp).toNat := by
        rw [he431_cal rsp (by decide)]; exact env.hpstk
      exact ⟨{ eval s1 ops_431 with toCore := (eval s1 ops_431).toCore.ret },
        ISA.Run.jcc decode_329 hsafe329 (by
          rw [hf]; exact ISA.Run.jcc decode_334 hsafe334 (by
            rw [htz]; exact ISA.Run.ret decode_431 hsafe431 hstk)),
        rowPost_of_ready rr⟩

/-! ### 2×-Unrolled Loop Body (`pc = 77`) + Compact Slow-Path Logger (`274..309`) -/

private theorem eval_ops77_summary {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (inv : LoopInv env idx logLen s)
    (hidx2 : idx + 2 ≤ n) :
    let e := eval s ops_77
    let res0 := blockResMask s0 r cut idx
    let amb0 := blockAmbMask s0 r cut eps idx
    let res1 := blockResMask s0 r cut (idx + 1)
    let amb1 := blockAmbMask s0 r cut eps (idx + 1)
    Safe p s ops_77 ∧
    (∀ reg : Reg, reg ≠ r11 → e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    (∀ z, z ∈ [z0, z1, z2, z5, z6] → e.zmm z = s.zmm z) ∧
    e.k k2 = amb0 ∧
    e.k k5 = amb1 ∧
    e.zf = decide (amb1.toNat = 0 ∧ amb0.toNat = 0) ∧
    e.mem = writeU16 (writeU16 s.mem ((s0.reg rdx).toNat + 2 * idx) (res0.setWidth 16))
              ((s0.reg rdx).toNat + 2 * (idx + 1)) (res1.setWidth 16) := by
  have hidx_lt : idx < n := by omega
  have hidx1_lt : idx + 1 < n := by omega
  have hidx48 : idx < 2 ^ 48 := Nat.lt_trans hidx_lt env.hn_lt
  have hax0 := addr_shl6 (base := s0.reg rdi) hidx48 (by have := env.hx_wrap; omega)
  have hay0 := addr_shl6 (base := s0.reg rsi) hidx48 (by have := env.hy_wrap; omega)
  have hax1 := addr_shl6_64 (base := s0.reg rdi) hidx48 (by have := env.hx_wrap; omega)
  have hay1 := addr_shl6_64 (base := s0.reg rsi) hidx48 (by have := env.hy_wrap; omega)
  have har0 := addr_scale2 (base := s0.reg rdx) hidx48 (by have := env.hres_wrap; omega)
  have har1 := addr_scale2_2 (base := s0.reg rdx) hidx48 (by have := env.hres_wrap; omega)
  have hax0' := eval_shl6_addr (base := s0.reg rdi) hidx48 (by have := env.hx_wrap; omega)
  have hay0' := eval_shl6_addr (base := s0.reg rsi) hidx48 (by have := env.hy_wrap; omega)
  have hax1' := eval_shl6_64_addr (base := s0.reg rdi) (idx := idx) (by have := env.hx_wrap; omega)
  have hay1' := eval_shl6_64_addr (base := s0.reg rsi) (idx := idx) (by have := env.hy_wrap; omega)
  have har0' := eval_scale2_addr (base := s0.reg rdx) (idx := idx) (by have := env.hres_wrap; omega)
  have har1' := eval_scale2_2_addr (base := s0.reg rdx) (idx := idx) (by have := env.hres_wrap; omega)
  have hrdi : s.reg rdi = s0.reg rdi := inv.hrdi
  have hrsi : s.reg rsi = s0.reg rsi := inv.hrsi
  have hrdx : s.reg rdx = s0.reg rdx := inv.hrdx
  have hr9  : s.reg r9  = BitVec.ofNat 64 idx := inv.hr9
  have hz0  : s.zmm 0  = ZVal.broadcast32 (BitVec.ofNat 32 r) := inv.hz0
  have hz1  : s.zmm 1  = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut)) := inv.hz1
  have hz2  : s.zmm z2  = ZVal.broadcast32 (BitVec.ofNat 32 eps) := inv.hz2
  have hz5  : s.zmm z5  = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff) := inv.hz5
  have hz6  : s.zmm z6  = ZVal.broadcast32 0 := inv.hz6
  have hrx0 := readD_x_eq inv hidx_lt
  have hry0 := readD_y_eq inv hidx_lt
  have hrx1 := readD_x_eq inv hidx1_lt
  have hry1 := readD_y_eq inv hidx1_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ops_77, Safe, Allowed, AllowedSrc, evalAddr, step, maskActive,
      shl6_val, shl6_cond, ↓reduceIte,
      putGPR_reg, putZMM_reg, putK_reg, putMem_reg, putFlags_reg,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide, show rdx ≠ r11 by decide,
      show r9 ≠ r11 by decide, hrdi, hrsi, hrdx, hr9, hax0, hay0, hax1, hay1, har0, har1]
    exact ⟨trivial, trivial,
      fun i _ => env.hpx idx hidx_lt i, fun i _ => env.hpy idx hidx_lt i,
      fun i _ => env.hpx (idx + 1) hidx1_lt i, fun i _ => env.hpy (idx + 1) hidx1_lt i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial,
      env.hpres idx hidx_lt, env.hpres (idx + 1) hidx1_lt, trivial, trivial, trivial⟩
  · intro reg hne; simp [ops_77, eval, step, hne]
  · simp [ops_77, eval, step]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [ops_77, eval, step, zreg_eq_iff]
  · simp [ops_77, eval, step, evalAddr, evalVecSrc, applyMask32_0, maskActive, zreg_eq_iff, kreg_eq_iff,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide,
      hrdi, hrsi, hr9, hz0, hz1, hz2, hz5, ZVal.broadcast32, fma32Lane, intVec32, buildMask16_bit,
      hax0', hay0', hrx0, hry0, blockAmbMask]
  · simp [ops_77, eval, step, evalAddr, evalVecSrc, applyMask32_0, maskActive, zreg_eq_iff, kreg_eq_iff,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide,
      hrdi, hrsi, hr9, hz0, hz1, hz2, hz5, ZVal.broadcast32, fma32Lane, intVec32, buildMask16_bit,
      hax0', hay0', hax1', hay1', hrx1, hry1, blockAmbMask]
  · simp [ops_77, eval, step, evalAddr, evalVecSrc, applyMask32_0, maskActive, zreg_eq_iff, kreg_eq_iff,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide,
      hrdi, hrsi, hr9, hz0, hz1, hz2, hz5, ZVal.broadcast32, fma32Lane, intVec32, buildMask16_bit,
      hax0', hay0', hax1', hay1', hrx0, hry0, hrx1, hry1,
      show ∀ f g, ((maskBin .kor 16 (buildMask16 f) (buildMask16 g)).toNat % 65536 == 0) =
        decide ((buildMask16 f).toNat = 0 ∧ (buildMask16 g).toNat = 0) from
        fun f g => korw_zero_iff (buildMask16_lt f) (buildMask16_lt g),
      blockAmbMask]
    rfl
  · simp [ops_77, eval, step, evalAddr, evalVecSrc, applyMask32_0, maskActive, zreg_eq_iff, kreg_eq_iff,
      show rdi ≠ r11 by decide, show rsi ≠ r11 by decide, show rdx ≠ r11 by decide, show r9 ≠ r11 by decide,
      hrdi, hrsi, hrdx, hr9, hz0, hz1, hz5, hz6, ZVal.broadcast32, fma32Lane, intVec32, buildMask16_bit,
      hax0', hay0', hax1', hay1', har0', har1', hrx0, hry0, hrx1, hry1, blockResMask]

/-- Helper: advance `r9 += 2` at `pc = 265` and jump to `pc = 64` when `idx` and `idx+1`
are both already covered in memory. -/
private theorem step_265 {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps}
    (hidx2 : idx + 2 ≤ n) (hlog : logLen ≤ idx + 2)
    (hrdi : s.reg rdi = s0.reg rdi) (hrsi : s.reg rsi = s0.reg rsi)
    (hrdx : s.reg rdx = s0.reg rdx) (hrcx : s.reg rcx = s0.reg rcx)
    (hr8 : s.reg r8 = BitVec.ofNat 64 n) (hr9 : s.reg r9 = BitVec.ofNat 64 idx)
    (hrax : s.reg rax = BitVec.ofNat 64 logLen)
    (hcal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s.reg reg = s0.reg reg)
    (hmxcsr : s.mxcsr = s0.mxcsr)
    (hz0 : s.zmm z0 = ZVal.broadcast32 (BitVec.ofNat 32 r))
    (hz1 : s.zmm z1 = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut)))
    (hz2 : s.zmm z2 = ZVal.broadcast32 (BitVec.ofNat 32 eps))
    (hz5 : s.zmm z5 = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff))
    (hz6 : s.zmm z6 = ZVal.broadcast32 0)
    (hframe : ∀ a, ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
      ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) → s.mem a = s0.mem a)
    (hblocks : ∀ b < idx + 2, BlockSound s0 s.mem logLen r b)
    (hlog_lt : ∀ k < logLen, (readQ s.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx + 2)
    (hcont : ∀ s', LoopInv env (idx + 2) logLen s' → ∃ t, ISA.Run p bytesRow32 64 s' t ∧ RowPost s0 n r t) :
    ∃ t, ISA.Run p bytesRow32 265 s t ∧ RowPost s0 n r t := by
  have hsafe : Safe p s ops_265 := by simp [ops_265, Safe, Allowed]
  have inv' : LoopInv env (idx + 2) logLen (eval s ops_265) := by
    refine ⟨hidx2, hlog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmxcsr, hz0, hz1, hz2, hz5, hz6, hframe, hblocks, hlog_lt⟩
    · simpa [ops_265, eval, step, show rdi ≠ r9 by decide] using hrdi
    · simpa [ops_265, eval, step, show rsi ≠ r9 by decide] using hrsi
    · simpa [ops_265, eval, step, show rdx ≠ r9 by decide] using hrdx
    · simpa [ops_265, eval, step, show rcx ≠ r9 by decide] using hrcx
    · simpa [ops_265, eval, step, show r8 ≠ r9 by decide] using hr8
    · simp only [ops_265, eval, List.foldl_cons, List.foldl_nil, step, putFlags_reg, putGPR_reg, ↓reduceIte, hr9]
      exact bv_ofNat_add idx 2
    · simpa [ops_265, eval, step, show rax ≠ r9 by decide] using hrax
    · intro reg hr
      have hne : reg ≠ r9 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [ops_265, eval, List.foldl_cons, List.foldl_nil, step, putFlags_reg, putGPR_reg, hne, ↓reduceIte]
      exact hcal reg hr
  obtain ⟨t, hrun, hpost⟩ := hcont (eval s ops_265) inv'
  exact ⟨t, ISA.Run.jmp decode_265 hsafe hrun, hpost⟩

/-- Helper: log block `idx + 1` at `pc = 309` and jump to `pc = 265`. -/
private theorem step_309 {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps}
    (hidx2 : idx + 2 ≤ n) (hlog : logLen ≤ idx + 1)
    (hrdi : s.reg rdi = s0.reg rdi) (hrsi : s.reg rsi = s0.reg rsi)
    (hrdx : s.reg rdx = s0.reg rdx) (hrcx : s.reg rcx = s0.reg rcx)
    (hr8 : s.reg r8 = BitVec.ofNat 64 n) (hr9 : s.reg r9 = BitVec.ofNat 64 idx)
    (hrax : s.reg rax = BitVec.ofNat 64 logLen)
    (hr10 : s.reg r10 = blockAmbMask s0 r cut eps (idx + 1))
    (hcal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s.reg reg = s0.reg reg)
    (hmxcsr : s.mxcsr = s0.mxcsr)
    (hz0 : s.zmm z0 = ZVal.broadcast32 (BitVec.ofNat 32 r))
    (hz1 : s.zmm z1 = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut)))
    (hz2 : s.zmm z2 = ZVal.broadcast32 (BitVec.ofNat 32 eps))
    (hz5 : s.zmm z5 = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff))
    (hz6 : s.zmm z6 = ZVal.broadcast32 0)
    (hframe : ∀ a, ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
      ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) → s.mem a = s0.mem a)
    (hblocks : ∀ b < idx + 1, BlockSound s0 s.mem logLen r b)
    (hres1 : BitVec.ofNat 16 (readLE s.mem ((s0.reg rdx).toNat + 2 * (idx + 1)) 2) =
      (blockResMask s0 r cut (idx + 1)).setWidth 16)
    (hlog_lt : ∀ k < logLen, (readQ s.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx + 1)
    (hcont : ∀ s', LoopInv env (idx + 2) (logLen + 1) s' → ∃ t, ISA.Run p bytesRow32 64 s' t ∧ RowPost s0 n r t) :
    ∃ t, ISA.Run p bytesRow32 309 s t ∧ RowPost s0 n r t := by
  have hlog_lt_n : logLen < n := by omega
  have halog := addr_scale8 (base := s0.reg rcx) (Nat.lt_trans hlog_lt_n env.hn_lt) (by have := env.hlog_wrap; omega)
  have hsafe : Safe p s ops_309 := by
    simp only [ops_309, Safe, Allowed, evalAddr, step, shl16_val, shl16_cond, ↓reduceIte,
      putGPR_reg, putFlags_reg, show rcx ≠ r11 by decide, show rax ≠ r11 by decide, hrcx, hrax, halog]
    exact ⟨trivial, trivial, trivial, env.hplog logLen hlog_lt_n, trivial, trivial⟩
  let entry : QWord := (BitVec.ofNat 64 (idx + 1) <<< 16) ||| blockAmbMask s0 r cut eps (idx + 1)
  have hlea : evalAddr s ⟨some r9, none, 1⟩ = BitVec.ofNat 64 (idx + 1) := by
    simp [evalAddr, hr9, bv_ofNat_add]
  have he_mem : (eval s ops_309).mem = writeQ s.mem ((s0.reg rcx).toNat + 8 * logLen) entry := by
    dsimp only [ops_309, eval, List.foldl_cons, List.foldl_nil]
    simp only [step, shl16_val, shl16_cond, ↓reduceIte, putGPR_reg, putGPR_mem, putFlags_reg,
      putFlags_mem, putMem_mem, show r10 ≠ r11 by decide, hlea, hr10]
    simp only [evalAddr, putGPR_reg, putFlags_reg, show rcx ≠ r11 by decide, show rax ≠ r11 by decide,
      ↓reduceIte, hrcx, hrax, halog]
    rfl
  have he_rax : (eval s ops_309).reg rax = BitVec.ofNat 64 (logLen + 1) := by
    simp only [ops_309, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
      putGPR_reg, putMem_reg, putFlags_reg, show rax ≠ r11 by decide, ↓reduceIte, hrax]
    exact bv_ofNat_add logLen 1
  have he_reg : ∀ reg : Reg, reg ≠ rax → reg ≠ r11 → (eval s ops_309).reg reg = s.reg reg := by
    intro reg h1 h2
    simp only [ops_309, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
      putGPR_reg, putMem_reg, putFlags_reg, h1, h2, ↓reduceIte]
  have he_cal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] →
      (eval s ops_309).reg reg = s0.reg reg := by
    intro reg hr
    have hne : reg ≠ rax ∧ reg ≠ r11 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [he_reg reg hne.1 hne.2]; exact hcal reg hr
  have he_frame : ∀ a, ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
      ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * (logLen + 1)) →
      (eval s ops_309).mem a = s0.mem a := by
    intro a hnr hnl
    rw [he_mem, writeQ, writeLE_ne (by omega)]
    exact hframe a hnr (by omega)
  have he_blocks : ∀ b < idx + 2, BlockSound s0 (eval s ops_309).mem (logLen + 1) r b := by
    intro b hb
    rw [he_mem]
    have hdisj := env.hdisj_res_log
    by_cases hb1 : b = idx + 1
    · subst hb1
      apply blockSound_of_unambig env
      · rw [writeQ, readLE_writeLE_disjoint (by omega)]; exact hres1
      · intro i hi
        refine ⟨logLen, Nat.lt_succ_self logLen, ?_, ?_⟩
        · rw [readQ_writeQ_same]
          exact packLog_div (Nat.lt_trans (by omega : idx + 1 < n) env.hn_lt) (buildMask16_lt _)
        · rw [readQ_writeQ_same, packLog_lsb]; exact hi
    · exact blockSound_mono_writeQ (hblocks b (by omega)) (by omega)
  have he_log_lt : ∀ k < logLen + 1,
      (readQ (eval s ops_309).mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx + 2 := by
    intro k hk
    rw [he_mem]
    by_cases hkl : k = logLen
    · subst hkl
      rw [readQ_writeQ_same]
      dsimp only [entry]
      rw [packLog_div (Nat.lt_trans (by omega : idx + 1 < n) env.hn_lt) (blockAmbMask_lt ..)]
      omega
    · simp only [readQ, writeQ, readLE_writeLE_disjoint (by omega :
        (s0.reg rcx).toNat + 8 * logLen + 8 ≤ (s0.reg rcx).toNat + 8 * k ∨
        (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rcx).toNat + 8 * logLen)]
      exact Nat.lt_trans (hlog_lt k (by omega)) (by omega)
  obtain ⟨t, hrun265, hpost⟩ := step_265 (env := env) hidx2 (by omega)
    (by rw [he_reg rdi (by decide) (by decide)]; exact hrdi)
    (by rw [he_reg rsi (by decide) (by decide)]; exact hrsi)
    (by rw [he_reg rdx (by decide) (by decide)]; exact hrdx)
    (by rw [he_reg rcx (by decide) (by decide)]; exact hrcx)
    (by rw [he_reg r8 (by decide) (by decide)]; exact hr8)
    (by rw [he_reg r9 (by decide) (by decide)]; exact hr9)
    he_rax he_cal hmxcsr hz0 hz1 hz2 hz5 hz6 he_frame he_blocks he_log_lt hcont
  exact ⟨t, ISA.Run.jmp decode_309 hsafe hrun265, hpost⟩

/-- Helper: check `k5` (`pc = 300`, or tail of `pc = 283`) and branch to `265` or `309`. -/
private theorem finish_k5_branch {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps}
    (hidx2 : idx + 2 ≤ n) (hlog : logLen ≤ idx + 1)
    (hrdi : s.reg rdi = s0.reg rdi) (hrsi : s.reg rsi = s0.reg rsi)
    (hrdx : s.reg rdx = s0.reg rdx) (hrcx : s.reg rcx = s0.reg rcx)
    (hr8 : s.reg r8 = BitVec.ofNat 64 n) (hr9 : s.reg r9 = BitVec.ofNat 64 idx)
    (hrax : s.reg rax = BitVec.ofNat 64 logLen)
    (hr10 : s.reg r10 = blockAmbMask s0 r cut eps (idx + 1))
    (hzf : s.zf = decide ((blockAmbMask s0 r cut eps (idx + 1)).toNat = 0))
    (hcal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s.reg reg = s0.reg reg)
    (hmxcsr : s.mxcsr = s0.mxcsr)
    (hz0 : s.zmm z0 = ZVal.broadcast32 (BitVec.ofNat 32 r))
    (hz1 : s.zmm z1 = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut)))
    (hz2 : s.zmm z2 = ZVal.broadcast32 (BitVec.ofNat 32 eps))
    (hz5 : s.zmm z5 = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff))
    (hz6 : s.zmm z6 = ZVal.broadcast32 0)
    (hframe : ∀ a, ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
      ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) → s.mem a = s0.mem a)
    (hblocks : ∀ b < idx + 1, BlockSound s0 s.mem logLen r b)
    (hres1 : BitVec.ofNat 16 (readLE s.mem ((s0.reg rdx).toNat + 2 * (idx + 1)) 2) =
      (blockResMask s0 r cut (idx + 1)).setWidth 16)
    (hlog_lt : ∀ k < logLen, (readQ s.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx + 1)
    (hcont : ∀ logLen' s', LoopInv env (idx + 2) logLen' s' →
      ∃ t, ISA.Run p bytesRow32 64 s' t ∧ RowPost s0 n r t) :
    ∃ t, ISA.Run p bytesRow32 (if taken s .z then 265 else 309) s t ∧ RowPost s0 n r t := by
  by_cases ha1 : (blockAmbMask s0 r cut eps (idx + 1)).toNat = 0
  · have ht : taken s .z = true := by simp [taken, hzf, ha1]
    simp only [ht, ↓reduceIte]
    have hblk1 : BlockSound s0 s.mem logLen r (idx + 1) :=
      blockSound_of_unambig env hres1 (fun i hi => by
        rw [blockAmbMask, buildMask16_bit] at hi
        exact absurd hi (by rw [buildMask16_eq_zero_bit ha1 i]; decide))
    exact step_265 (env := env) hidx2 (by omega) hrdi hrsi hrdx hrcx hr8 hr9 hrax hcal hmxcsr
      hz0 hz1 hz2 hz5 hz6 hframe
      (fun b hb => if h : b = idx + 1 then h ▸ hblk1 else hblocks b (by omega))
      (fun k hk => Nat.lt_trans (hlog_lt k hk) (by omega))
      (hcont logLen)
  · have hf : taken s .z = false := by simp [taken, hzf, ha1]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact step_309 (env := env) hidx2 hlog hrdi hrsi hrdx hrcx hr8 hr9 hrax hr10 hcal hmxcsr
      hz0 hz1 hz2 hz5 hz6 hframe hblocks hres1 hlog_lt (hcont (logLen + 1))

/-- Full 2-block step starting at `pc = 77`, returning via continuation at `pc = 64`. -/
private theorem body2_run {p s0 n r cut cap dcap eps idx logLen s}
    {env : RowEnv p s0 n r cut cap dcap eps} (inv : LoopInv env idx logLen s)
    (hidx2 : idx + 2 ≤ n)
    (hcont : ∀ logLen' s', LoopInv env (idx + 2) logLen' s' →
      ∃ t, ISA.Run p bytesRow32 64 s' t ∧ RowPost s0 n r t) :
    ∃ t, ISA.Run p bytesRow32 77 s t ∧ RowPost s0 n r t := by
  have ⟨hsafe77, hreg77, hmx77, hz77, hk2, hk5, hzf77, hmem77⟩ := eval_ops77_summary inv hidx2
  let s1 := eval s ops_77
  have hs1_rdi : s1.reg rdi = s0.reg rdi := by change (eval s ops_77).reg rdi = _; rw [hreg77 rdi (by decide)]; exact inv.hrdi
  have hs1_rsi : s1.reg rsi = s0.reg rsi := by change (eval s ops_77).reg rsi = _; rw [hreg77 rsi (by decide)]; exact inv.hrsi
  have hs1_rdx : s1.reg rdx = s0.reg rdx := by change (eval s ops_77).reg rdx = _; rw [hreg77 rdx (by decide)]; exact inv.hrdx
  have hs1_rcx : s1.reg rcx = s0.reg rcx := by change (eval s ops_77).reg rcx = _; rw [hreg77 rcx (by decide)]; exact inv.hrcx
  have hs1_r8  : s1.reg r8  = BitVec.ofNat 64 n := by change (eval s ops_77).reg r8 = _; rw [hreg77 r8 (by decide)]; exact inv.hr8
  have hs1_r9  : s1.reg r9  = BitVec.ofNat 64 idx := by change (eval s ops_77).reg r9 = _; rw [hreg77 r9 (by decide)]; exact inv.hr9
  have hs1_rax : s1.reg rax = BitVec.ofNat 64 logLen := by change (eval s ops_77).reg rax = _; rw [hreg77 rax (by decide)]; exact inv.hrax
  have hs1_cal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s1.reg reg = s0.reg reg := by
    intro reg hr
    have hne : reg ≠ r11 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    change (eval s ops_77).reg reg = _; rw [hreg77 reg hne]; exact inv.hcal reg hr
  have hs1_mx : s1.mxcsr = s0.mxcsr := by change (eval s ops_77).mxcsr = _; rw [hmx77]; exact inv.hmxcsr
  have hs1_z0 : s1.zmm z0 = ZVal.broadcast32 (BitVec.ofNat 32 r) := by
    change (eval s ops_77).zmm z0 = _; rw [hz77 z0 (by decide)]; exact inv.hz0
  have hs1_z1 : s1.zmm z1 = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut)) := by
    change (eval s ops_77).zmm z1 = _; rw [hz77 z1 (by decide)]; exact inv.hz1
  have hs1_z2 : s1.zmm z2 = ZVal.broadcast32 (BitVec.ofNat 32 eps) := by
    change (eval s ops_77).zmm z2 = _; rw [hz77 z2 (by decide)]; exact inv.hz2
  have hs1_z5 : s1.zmm z5 = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff) := by
    change (eval s ops_77).zmm z5 = _; rw [hz77 z5 (by decide)]; exact inv.hz5
  have hs1_z6 : s1.zmm z6 = ZVal.broadcast32 0 := by
    change (eval s ops_77).zmm z6 = _; rw [hz77 z6 (by decide)]; exact inv.hz6
  have hs1_frame : ∀ a,
      ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
      ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * logLen) →
      s1.mem a = s0.mem a := by
    intro a hnr hnl
    change (eval s ops_77).mem a = s0.mem a
    rw [hmem77, writeU16, writeU16, writeLE_ne (by omega), writeLE_ne (by omega)]
    exact inv.hframe a hnr hnl
  have hs1_blocks_prev : ∀ b < idx, BlockSound s0 s1.mem logLen r b := by
    intro b hb
    change BlockSound s0 (eval s ops_77).mem logLen r b
    rw [hmem77]
    have := env.hdisj_res_log; have := inv.hlog
    exact blockSound_mono_writeU16
      (blockSound_mono_writeU16 (inv.hblocks b hb) (by omega) (fun k hk => by omega))
      (by omega) (fun k hk => by omega)
  have hs1_log_prev : ∀ k < logLen, (readQ s1.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx := by
    intro k hk
    change (readQ (eval s ops_77).mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx
    rw [hmem77]
    have := env.hdisj_res_log; have := inv.hlog
    simp only [readQ, writeU16,
      readLE_writeLE_disjoint (by omega :
        (s0.reg rdx).toNat + 2 * (idx + 1) + 2 ≤ (s0.reg rcx).toNat + 8 * k ∨
        (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rdx).toNat + 2 * (idx + 1)),
      readLE_writeLE_disjoint (by omega :
        (s0.reg rdx).toNat + 2 * idx + 2 ≤ (s0.reg rcx).toNat + 8 * k ∨
        (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rdx).toNat + 2 * idx)]
    exact inv.hlog_lt k hk
  have hs1_res0 : BitVec.ofNat 16 (readLE s1.mem ((s0.reg rdx).toNat + 2 * idx) 2) =
      (blockResMask s0 r cut idx).setWidth 16 := by
    change BitVec.ofNat 16 (readLE (eval s ops_77).mem ((s0.reg rdx).toNat + 2 * idx) 2) = _
    rw [hmem77, writeU16, readLE_writeLE_disjoint (by omega), readU16_writeU16_same]
  have hs1_res1 : BitVec.ofNat 16 (readLE s1.mem ((s0.reg rdx).toNat + 2 * (idx + 1)) 2) =
      (blockResMask s0 r cut (idx + 1)).setWidth 16 := by
    change BitVec.ofNat 16 (readLE (eval s ops_77).mem ((s0.reg rdx).toNat + 2 * (idx + 1)) 2) = _
    rw [hmem77, readU16_writeU16_same]
  by_cases hfast : (blockAmbMask s0 r cut eps (idx + 1)).toNat = 0 ∧ (blockAmbMask s0 r cut eps idx).toNat = 0
  · -- Fast path: `jne 274` NOT taken -> `pc = 265`
    have hnf : taken s1 .nz = false := by
      change (!((eval s ops_77).zf)) = false; rw [hzf77]; simp [hfast]
    have hblk0 : BlockSound s0 s1.mem logLen r idx :=
      blockSound_of_unambig env hs1_res0 (fun i hi => by
        rw [blockAmbMask, buildMask16_bit] at hi
        exact absurd hi (by rw [buildMask16_eq_zero_bit hfast.2 i]; decide))
    have hblk1 : BlockSound s0 s1.mem logLen r (idx + 1) :=
      blockSound_of_unambig env hs1_res1 (fun i hi => by
        rw [blockAmbMask, buildMask16_bit] at hi
        exact absurd hi (by rw [buildMask16_eq_zero_bit hfast.1 i]; decide))
    obtain ⟨t, hrun265, hpost⟩ := step_265 (env := env) hidx2 (by have := inv.hlog; omega)
      hs1_rdi hs1_rsi hs1_rdx hs1_rcx hs1_r8 hs1_r9 hs1_rax hs1_cal hs1_mx
      hs1_z0 hs1_z1 hs1_z2 hs1_z5 hs1_z6 hs1_frame
      (fun b hb => if h0 : b = idx then h0 ▸ hblk0 else if h1 : b = idx + 1 then h1 ▸ hblk1 else hs1_blocks_prev b (by omega))
      (fun k hk => Nat.lt_trans (hs1_log_prev k hk) (by omega))
      (hcont logLen)
    exact ⟨t, ISA.Run.jcc decode_77 hsafe77 (by rw [hnf]; exact hrun265), hpost⟩
  · -- Slow path: `jne 274` taken
    have htk : taken s1 .nz = true := by
      change (!((eval s ops_77).zf)) = true; rw [hzf77]; simp [hfast]
    have hs1_k2 : s1.k k2 = blockAmbMask s0 r cut eps idx := hk2
    have hs1_k5 : s1.k k5 = blockAmbMask s0 r cut eps (idx + 1) := hk5
    have hsafe274 : Safe p s1 ops_274 := by simp [ops_274, Safe, Allowed]
    let s2 := eval s1 ops_274
    have hs2_r10 : s2.reg r10 = blockAmbMask s0 r cut eps idx := by
      simp only [s2, ops_274, eval, List.foldl_cons, List.foldl_nil, step, putFlags_reg, putGPR_reg,
        ↓reduceIte, hs1_k2, blockAmbMask_and_ffff]
    have hs2_zf : s2.zf = decide ((blockAmbMask s0 r cut eps idx).toNat = 0) := by
      simp only [s2, ops_274, eval, List.foldl_cons, List.foldl_nil, step, putFlags_zf, putGPR_reg,
        ↓reduceIte, hs1_k2, blockAmbMask_and_ffff]
      exact test32_zf_iff (blockAmbMask_lt ..)
    have hs2_reg : ∀ reg : Reg, reg ≠ r10 → s2.reg reg = s1.reg reg := by
      intro reg hne
      simp only [s2, ops_274, eval, List.foldl_cons, List.foldl_nil, step, putFlags_reg, putGPR_reg,
        hne, ↓reduceIte]
    have hs2_k5 : s2.k k5 = blockAmbMask s0 r cut eps (idx + 1) := hs1_k5
    by_cases ha0 : (blockAmbMask s0 r cut eps idx).toNat = 0
    · -- `k2 == 0`: `je 300` taken (check `k5`)
      have ht2 : taken s2 .z = true := by simp [taken, hs2_zf, ha0]
      have hsafe300 : Safe p s2 ops_300 := by simp [ops_300, Safe, Allowed]
      let s3 := eval s2 ops_300
      have hs3_reg : ∀ reg : Reg, reg ≠ r10 → s3.reg reg = s1.reg reg := by
        intro reg hne
        simp only [s3, ops_300, eval, List.foldl_cons, List.foldl_nil, step, putFlags_reg, putGPR_reg,
          hne, ↓reduceIte]
        exact hs2_reg reg hne
      have hs3_r10 : s3.reg r10 = blockAmbMask s0 r cut eps (idx + 1) := by
        simp only [s3, ops_300, eval, List.foldl_cons, List.foldl_nil, step, putFlags_reg, putGPR_reg,
          ↓reduceIte, hs2_k5, blockAmbMask_and_ffff]
      have hs3_zf : s3.zf = decide ((blockAmbMask s0 r cut eps (idx + 1)).toNat = 0) := by
        simp only [s3, ops_300, eval, List.foldl_cons, List.foldl_nil, step, putFlags_zf, putGPR_reg,
          ↓reduceIte, hs2_k5, blockAmbMask_and_ffff]
        exact test32_zf_iff (blockAmbMask_lt ..)
      have hblk0 : BlockSound s0 s3.mem logLen r idx :=
        blockSound_of_unambig env hs1_res0 (fun i hi => by
          rw [blockAmbMask, buildMask16_bit] at hi
          exact absurd hi (by rw [buildMask16_eq_zero_bit ha0 i]; decide))
      obtain ⟨t, hrun300, hpost⟩ := finish_k5_branch (env := env) hidx2 (by have := inv.hlog; omega)
        (by rw [hs3_reg rdi (by decide)]; exact hs1_rdi)
        (by rw [hs3_reg rsi (by decide)]; exact hs1_rsi)
        (by rw [hs3_reg rdx (by decide)]; exact hs1_rdx)
        (by rw [hs3_reg rcx (by decide)]; exact hs1_rcx)
        (by rw [hs3_reg r8 (by decide)]; exact hs1_r8)
        (by rw [hs3_reg r9 (by decide)]; exact hs1_r9)
        (by rw [hs3_reg rax (by decide)]; exact hs1_rax)
        hs3_r10 hs3_zf
        (fun reg hr => by
          have hne : reg ≠ r10 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs3_reg reg hne]; exact hs1_cal reg hr)
        hs1_mx hs1_z0 hs1_z1 hs1_z2 hs1_z5 hs1_z6 hs1_frame
        (fun b hb => if h0 : b = idx then h0 ▸ hblk0 else hs1_blocks_prev b (by omega))
        hs1_res1
        (fun k hk => Nat.lt_trans (hs1_log_prev k hk) (by omega))
        hcont
      exact ⟨t, ISA.Run.jcc decode_77 hsafe77 (by
        rw [htk]; exact ISA.Run.jcc decode_274 hsafe274 (by
          rw [ht2]; exact ISA.Run.jcc decode_300 hsafe300 hrun300)), hpost⟩
    · -- `k2 ≠ 0`: fall through to `pc = 283` (log block `idx`, then check `k5`)
      have hf2 : taken s2 .z = false := by simp [taken, hs2_zf, ha0]
      have hlog_lt_n : logLen < n := by have := inv.hlog; omega
      have halog := addr_scale8 (base := s0.reg rcx) (Nat.lt_trans hlog_lt_n env.hn_lt) (by have := env.hlog_wrap; omega)
      have hs2_rcx : s2.reg rcx = s0.reg rcx := by rw [hs2_reg rcx (by decide)]; exact hs1_rcx
      have hs2_rax : s2.reg rax = BitVec.ofNat 64 logLen := by rw [hs2_reg rax (by decide)]; exact hs1_rax
      have hs2_r9 : s2.reg r9 = BitVec.ofNat 64 idx := by rw [hs2_reg r9 (by decide)]; exact hs1_r9
      have hsafe283 : Safe p s2 ops_283 := by
        simp only [ops_283, Safe, Allowed, evalAddr, step, shl16_val, shl16_cond, ↓reduceIte,
          putGPR_reg, putFlags_reg, show rcx ≠ r11 by decide, show rax ≠ r11 by decide, hs2_rcx, hs2_rax, halog]
        exact ⟨trivial, trivial, trivial, env.hplog logLen hlog_lt_n, trivial, trivial, trivial, trivial⟩
      let s3 := eval s2 ops_283
      let entry0 : QWord := (BitVec.ofNat 64 idx <<< 16) ||| blockAmbMask s0 r cut eps idx
      have hs3_mem : s3.mem = writeQ s1.mem ((s0.reg rcx).toNat + 8 * logLen) entry0 := by
        simp only [s3, ops_283, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond, ↓reduceIte,
          evalAddr, putGPR_reg, putGPR_mem, putFlags_reg, putFlags_mem, putMem_mem,
          show rcx ≠ r11 by decide, show rax ≠ r11 by decide, show r10 ≠ r11 by decide,
          hs2_r9, hs2_r10, hs2_rcx, hs2_rax, halog]
        rfl
      have hs3_rax : s3.reg rax = BitVec.ofNat 64 (logLen + 1) := by
        simp only [s3, ops_283, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
          putGPR_reg, putMem_reg, putFlags_reg, show rax ≠ r11 by decide, show rax ≠ r10 by decide,
          ↓reduceIte, hs2_rax]
        exact bv_ofNat_add logLen 1
      have hs3_r10 : s3.reg r10 = blockAmbMask s0 r cut eps (idx + 1) := by
        simp only [s3, ops_283, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
          putGPR_reg, putGPR_k, putMem_reg, putMem_k, putFlags_reg, putFlags_k,
          ↓reduceIte, hs2_k5, blockAmbMask_and_ffff]
      have hs3_zf : s3.zf = decide ((blockAmbMask s0 r cut eps (idx + 1)).toNat = 0) := by
        simp only [s3, ops_283, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
          putGPR_reg, putGPR_k, putMem_reg, putMem_k, putFlags_zf, putFlags_reg, putFlags_k,
          ↓reduceIte, hs2_k5, blockAmbMask_and_ffff]
        exact test32_zf_iff (blockAmbMask_lt ..)
      have hs3_reg : ∀ reg : Reg, reg ≠ rax → reg ≠ r10 → reg ≠ r11 → s3.reg reg = s1.reg reg := by
        intro reg h1 h2 h3
        simp only [s3, ops_283, eval, List.foldl_cons, List.foldl_nil, step, shl16_val, shl16_cond,
          putGPR_reg, putMem_reg, putFlags_reg, h1, h2, h3, ↓reduceIte]
        exact hs2_reg reg h2
      have hs3_frame : ∀ a, ¬ ((s0.reg rdx).toNat ≤ a ∧ a < (s0.reg rdx).toNat + 2 * n) →
          ¬ ((s0.reg rcx).toNat ≤ a ∧ a < (s0.reg rcx).toNat + 8 * (logLen + 1)) →
          s3.mem a = s0.mem a := by
        intro a hnr hnl
        rw [hs3_mem, writeQ, writeLE_ne (by omega)]
        exact hs1_frame a hnr (by omega)
      have hs3_blocks : ∀ b < idx + 1, BlockSound s0 s3.mem (logLen + 1) r b := by
        intro b hb
        rw [hs3_mem]
        have hdisj := env.hdisj_res_log
        by_cases hbi : b = idx
        · subst hbi
          apply blockSound_of_unambig env
          · rw [writeQ, readLE_writeLE_disjoint (by omega)]; exact hs1_res0
          · intro i hi
            refine ⟨logLen, Nat.lt_succ_self logLen, ?_, ?_⟩
            · rw [readQ_writeQ_same]
              dsimp only [entry0]
              exact packLog_div (Nat.lt_trans (by omega : b < n) env.hn_lt) (blockAmbMask_lt ..)
            · rw [readQ_writeQ_same, packLog_lsb]; exact hi
        · exact blockSound_mono_writeQ (hs1_blocks_prev b (by omega)) (by omega)
      have hs3_res1 : BitVec.ofNat 16 (readLE s3.mem ((s0.reg rdx).toNat + 2 * (idx + 1)) 2) =
          (blockResMask s0 r cut (idx + 1)).setWidth 16 := by
        have hdisj := env.hdisj_res_log
        rw [hs3_mem, writeQ, readLE_writeLE_disjoint (by omega)]
        exact hs1_res1
      have hs3_log_lt : ∀ k < logLen + 1,
          (readQ s3.mem ((s0.reg rcx).toNat + 8 * k)).toNat / 65536 < idx + 1 := by
        intro k hk
        rw [hs3_mem]
        by_cases hkl : k = logLen
        · subst hkl
          rw [readQ_writeQ_same]
          dsimp only [entry0]
          rw [packLog_div (Nat.lt_trans (by omega : idx < n) env.hn_lt) (blockAmbMask_lt ..)]
          omega
        · simp only [readQ, writeQ, readLE_writeLE_disjoint (by omega :
            (s0.reg rcx).toNat + 8 * logLen + 8 ≤ (s0.reg rcx).toNat + 8 * k ∨
            (s0.reg rcx).toNat + 8 * k + 8 ≤ (s0.reg rcx).toNat + 8 * logLen)]
          exact Nat.lt_trans (hs1_log_prev k (by omega)) (by omega)
      obtain ⟨t, hrun283, hpost⟩ := finish_k5_branch (env := env) hidx2 (by have := inv.hlog; omega)
        (by rw [hs3_reg rdi (by decide) (by decide) (by decide)]; exact hs1_rdi)
        (by rw [hs3_reg rsi (by decide) (by decide) (by decide)]; exact hs1_rsi)
        (by rw [hs3_reg rdx (by decide) (by decide) (by decide)]; exact hs1_rdx)
        (by rw [hs3_reg rcx (by decide) (by decide) (by decide)]; exact hs1_rcx)
        (by rw [hs3_reg r8 (by decide) (by decide) (by decide)]; exact hs1_r8)
        (by rw [hs3_reg r9 (by decide) (by decide) (by decide)]; exact hs1_r9)
        hs3_rax hs3_r10 hs3_zf
        (fun reg hr => by
          have hne : reg ≠ rax ∧ reg ≠ r10 ∧ reg ≠ r11 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs3_reg reg hne.1 hne.2.1 hne.2.2]; exact hs1_cal reg hr)
        hs1_mx hs1_z0 hs1_z1 hs1_z2 hs1_z5 hs1_z6 hs3_frame hs3_blocks hs3_res1 hs3_log_lt hcont
      exact ⟨t, ISA.Run.jcc decode_77 hsafe77 (by
        rw [htk]; exact ISA.Run.jcc decode_274 hsafe274 (by
          rw [hf2]; exact ISA.Run.jcc decode_283 hsafe283 hrun283)), hpost⟩

/-! ### Strong Induction Over Arbitrary `n_blocks` (`pc = 64`) -/

private theorem taken_a_cmp {idx n : Nat} (hn : n < 2 ^ 48) (hidx : idx ≤ n) :
    let a := BitVec.ofNat 64 (idx + 2)
    let b := BitVec.ofNat 64 n
    (!(decide (a.toNat < b.toNat)) && !((a - b) == 0)) = decide (n < idx + 2) := by
  have ha : (BitVec.ofNat 64 (idx + 2)).toNat = idx + 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have heq : (BitVec.ofNat 64 (idx + 2) - BitVec.ofNat 64 n == 0) = decide (idx + 2 = n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h1 : BitVec.ofNat 64 (idx + 2) = BitVec.ofNat 64 n := by
        have hc := BitVec.sub_add_cancel (BitVec.ofNat 64 (idx + 2)) (BitVec.ofNat 64 n)
        rw [h] at hc; simpa using hc.symm
      have h2 := congrArg BitVec.toNat h1
      rw [ha, hb] at h2; exact h2
    · intro h; rw [h, BitVec.sub_self]; rfl
  dsimp only
  rw [ha, hb, heq]
  by_cases hlt : n < idx + 2
  · simp [hlt, show ¬(idx + 2 < n) by omega, show idx + 2 ≠ n by omega]
  · by_cases he : idx + 2 = n
    · simp [he]
    · simp [hlt, show idx + 2 < n by omega]

private theorem loop_run {p s0 n r cut cap dcap eps}
    (env : RowEnv p s0 n r cut cap dcap eps) :
    ∀ rem idx logLen s, rem = n - idx → LoopInv env idx logLen s →
      ∃ t, ISA.Run p bytesRow32 64 s t ∧ RowPost s0 n r t := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx logLen s hrem inv
    have hsafe64 : Safe p s ops_64 := by simp [ops_64, Safe, Allowed]
    let s1 := eval s ops_64
    have hlea : evalAddr s ⟨some r9, none, 2⟩ = BitVec.ofNat 64 (idx + 2) := by
      simp [evalAddr, inv.hr9, bv_ofNat_add]
    have htaken : taken s1 .a = decide (n < idx + 2) := by
      simp only [s1, ops_64, eval, List.foldl_cons, List.foldl_nil, step, taken,
        putFlags_cf, putFlags_zf, putGPR_reg, ↓reduceIte, show r8 ≠ r10 by decide, hlea, inv.hr8]
      exact taken_a_cmp env.hn_lt inv.hidx
    have inv1 : LoopInv env idx logLen s1 := by
      refine ⟨inv.hidx, inv.hlog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inv.hmxcsr,
        inv.hz0, inv.hz1, inv.hz2, inv.hz5, inv.hz6, inv.hframe, inv.hblocks, inv.hlog_lt⟩
      · simpa [s1, ops_64, eval, step, show rdi ≠ r10 by decide] using inv.hrdi
      · simpa [s1, ops_64, eval, step, show rsi ≠ r10 by decide] using inv.hrsi
      · simpa [s1, ops_64, eval, step, show rdx ≠ r10 by decide] using inv.hrdx
      · simpa [s1, ops_64, eval, step, show rcx ≠ r10 by decide] using inv.hrcx
      · simpa [s1, ops_64, eval, step, show r8 ≠ r10 by decide] using inv.hr8
      · simpa [s1, ops_64, eval, step, show r9 ≠ r10 by decide] using inv.hr9
      · simpa [s1, ops_64, eval, step, show rax ≠ r10 by decide] using inv.hrax
      · intro reg hr
        have hne : reg ≠ r10 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp only [s1, ops_64, eval, List.foldl_cons, List.foldl_nil, step, putFlags_reg, putGPR_reg, hne, ↓reduceIte]
        exact inv.hcal reg hr
    by_cases hdone : n < idx + 2
    · obtain ⟨t, hrun329, hpost⟩ := tail_run inv1 hdone
      exact ⟨t, ISA.Run.jcc decode_64 hsafe64 (by rw [htaken]; simp [hdone]; exact hrun329), hpost⟩
    · have hidx2 : idx + 2 ≤ n := by omega
      obtain ⟨t, hrun77, hpost⟩ := body2_run inv1 hidx2 (fun logLen' s' inv' =>
        ih (n - (idx + 2)) (by omega) (idx + 2) logLen' s' rfl inv')
      exact ⟨t, ISA.Run.jcc decode_64 hsafe64 (by rw [htaken]; simp [hdone]; exact hrun77), hpost⟩

/-! ### Top-Level End-to-End Machine-Code Theorem -/

/-- **End-to-End 2×-Unrolled AVX-512 Loop Verification Theorem (`as_if_hypotf_lt_row`)**:
From the exact 456-byte ELF `.text`, proves for ANY `n_blocks < 2⁴⁸` and ANY
inputs `x[0..16*n)`, `y[0..16*n)` (including NaNs, ±∞, signed zeros, subnormals,
and exact Pythagorean ties):
1. Unique terminating decoded execution (`ISA.Run`) obeying all memory permissions.
2. System V AMD64 ABI return contract (`Core.Returns`).
3. Compact ambiguity log count `rax ≤ n_blocks` and every entry has `block_idx < n_blocks`.
4. Exact memory frame: only `out_res[0..2*n_blocks)` and `amb_log[0..8*rax)` change.
5. Per-lane mathematical soundness across all `16 * n_blocks` lanes: every lane
   either appears in `amb_log` OR has `out_res[b][i] = (hypotf(x, y) < r)`! -/
theorem row32_correct {p : Permissions} {s0 : Machine} {n r cut cap dcap eps : Nat}
    (env : RowEnv p s0 n r cut cap dcap eps)
    (hr_reg : s0.zmm z0 ⟨0, by decide⟩ = BitVec.ofNat 32 r)
    (hc_reg : s0.zmm z1 ⟨0, by decide⟩ = BitVec.ofNat 32 (Format.binary32.pack true cut))
    (he_reg : s0.zmm z2 ⟨0, by decide⟩ = BitVec.ofNat 32 eps) :
    ∃ t, ISA.Run p bytesRow32 0 s0 t ∧ RowPost s0 n r t := by
  have hsafe0 : Safe p s0 ops_0 := by simp [ops_0, Safe, Allowed, AllowedSrc]
  let s1 := eval s0 ops_0
  have hs1_reg : ∀ reg : Reg, reg ≠ rax → s1.reg reg = s0.reg reg := by
    intro reg hne; simp [s1, ops_0, eval, step, hne]
  have hs1_rax : s1.reg rax = BitVec.ofNat 64 0 := by
    simp [s1, ops_0, eval, step, BitVec.xor_self]
  have hs1_zf : s1.zf = decide (n = 0) := by
    simp only [s1, ops_0, eval, List.foldl_cons, List.foldl_nil, step, putFlags_zf, putFlags_reg,
      putGPR32_reg, putZMM_reg, show r8 ≠ rax by decide, ↓reduceIte, env.hr8, BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := env.hn_lt; omega)] at ht
      exact ht
    · intro h; subst h; rfl
  have hs1_cal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s1.reg reg = s0.reg reg := by
    intro reg hr
    have hne : reg ≠ rax := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hs1_reg reg hne
  have hr0 : s0.zmm 0 0 = BitVec.ofNat 32 r := hr_reg
  have hc0 : s0.zmm 1 0 = BitVec.ofNat 32 (Format.binary32.pack true cut) := hc_reg
  have he0 : s0.zmm z2 0 = BitVec.ofNat 32 eps := he_reg
  have hs1_z0 : s1.zmm z0 = ZVal.broadcast32 (BitVec.ofNat 32 r) := by
    simp [s1, ops_0, eval, step, applyMask32_0, zreg_eq_iff, hr0]
  have hs1_z1 : s1.zmm z1 = ZVal.broadcast32 (BitVec.ofNat 32 (Format.binary32.pack true cut)) := by
    simp [s1, ops_0, eval, step, applyMask32_0, zreg_eq_iff, hc0]
  have hs1_z2 : s1.zmm z2 = ZVal.broadcast32 (BitVec.ofNat 32 eps) := by
    simp [s1, ops_0, eval, step, applyMask32_0, zreg_eq_iff, he0]
  have hs1_z5 : s1.zmm z5 = ZVal.broadcast32 (BitVec.ofNat 32 0x7fffffff) := by
    simp [s1, ops_0, eval, step, applyMask32_0, zreg_eq_iff]
  have hs1_z6 : s1.zmm z6 = ZVal.broadcast32 0 := by
    funext i
    simp [s1, ops_0, eval, step, evalVecSrc, applyMask32_0, zreg_eq_iff, fpBin32, ZVal.broadcast32, BitVec.xor_self]
  by_cases hn0 : n = 0
  · subst hn0
    have ht : taken s1 .z = true := by simp [taken, hs1_zf]
    have rr : RetReady env 0 s1 :=
      ⟨Nat.le_refl 0, hs1_rax, hs1_cal, rfl, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨t, hrun452, hpost⟩ := run_452 rr
    exact ⟨t, ISA.Run.jcc decode_0 hsafe0 (by rw [ht]; exact hrun452), hpost⟩
  · have hf : taken s1 .z = false := by simp [taken, hs1_zf, hn0]
    have hsafe46 : Safe p s1 ops_46 := by simp [ops_46, Safe, Allowed]
    let s2 := eval s1 ops_46
    have hs2_r9 : s2.reg r9 = BitVec.ofNat 64 0 := by
      simp [s2, ops_46, eval, step, show r9 ≠ r10 by decide, BitVec.xor_self]
    have hs2_reg : ∀ reg : Reg, reg ≠ r9 → reg ≠ r10 → s2.reg reg = s1.reg reg := by
      intro reg h1 h2; simp [s2, ops_46, eval, step, h1, h2]
    have hs2_cal : ∀ reg : Reg, reg ∈ [rsp, rbx, rbp, r12, r13, r14, r15] → s2.reg reg = s0.reg reg := by
      intro reg hr
      have hne : reg ≠ r9 ∧ reg ≠ r10 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs2_reg reg hne.1 hne.2]; exact hs1_cal reg hr
    have inv2 : LoopInv env 0 0 s2 :=
      ⟨Nat.zero_le n, Nat.le_refl 0,
        by rw [hs2_reg rdi (by decide) (by decide)]; exact hs1_reg rdi (by decide),
        by rw [hs2_reg rsi (by decide) (by decide)]; exact hs1_reg rsi (by decide),
        by rw [hs2_reg rdx (by decide) (by decide)]; exact hs1_reg rdx (by decide),
        by rw [hs2_reg rcx (by decide) (by decide)]; exact hs1_reg rcx (by decide),
        by rw [hs2_reg r8 (by decide) (by decide), hs1_reg r8 (by decide)]; exact env.hr8,
        hs2_r9,
        by rw [hs2_reg rax (by decide) (by decide)]; exact hs1_rax,
        hs2_cal, rfl, hs1_z0, hs1_z1, hs1_z2, hs1_z5, hs1_z6,
        fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    have htaken46 : taken s2 .a = decide (n < 2) := by
      simp only [s2, ops_46, eval, List.foldl_cons, List.foldl_nil, step, taken, evalAddr,
        putFlags_cf, putFlags_zf, putFlags_reg, putGPR_reg, putGPR32_reg,
        show r8 ≠ r10 by decide, show r8 ≠ r9 by decide, ↓reduceIte,
        BitVec.xor_self, hs1_reg r8 (by decide), env.hr8]
      exact taken_a_cmp env.hn_lt (Nat.zero_le n)
    by_cases hn2 : n < 2
    · obtain ⟨t, hrun329, hpost⟩ := tail_run inv2 hn2
      exact ⟨t, ISA.Run.jcc decode_0 hsafe0 (by
        rw [hf]; exact ISA.Run.jcc decode_46 hsafe46 (by rw [htaken46]; simp [hn2]; exact hrun329)), hpost⟩
    · have h2le : 2 ≤ n := by omega
      obtain ⟨t, hrun77, hpost⟩ := body2_run inv2 h2le (fun logLen' s' inv' =>
        loop_run env (n - 2) 2 logLen' s' rfl inv')
      exact ⟨t, ISA.Run.jcc decode_0 hsafe0 (by
        rw [hf]; exact ISA.Run.jcc decode_46 hsafe46 (by rw [htaken46]; simp [hn2]; exact hrun77)), hpost⟩

end AsIf.X86.HypotLoop
