import AsIf.Float.IEEE754
import AsIf.Optimizations.HypotCompare
import AsIf.GPU.Dispatch

/-!
Formal decoding and end-to-end soundness proof of the native AMD RDNA 2
(`gfx1036`, wave64) machine code emitted by Mesa RADV 26.3.1 for
`kernels/vulkan/hypot_lt_core.spvasm`.

The 41-dword (164-byte) native GPU program evaluates the pure-FP32 2-FMA
guarded `hypot(x, y) < 1.0f` filter (`0 = guaranteed false`, `1 = guaranteed
true`, `2 = ambiguous`) with zero `sqrt`, zero `div`, zero FP64, and zero
branches inside the compute body. All IEEE-754 arithmetic and mathematical
bounds are imported verbatim from `AsIf.Float.IEEE754` and
`AsIf.Optimizations.HypotCompare`.
-/

namespace AsIf.GPU.AMDHypot

open AsIf AsIf.Grid AsIf.Format AsIf.Fused AsIf.Ordered AsIf.Hypot AsIf.HypotCompare

abbrev Word := BitVec 32

/-- Canonical RDNA 2 quiet NaN for binary32 (`0x7fc00000`). -/
def qnan32 : Nat := 0x7fc00000

/-- Exact IEEE-754 binary32 RNE FMA `a * b + c` (delegates directly to `Fused.fma`). -/
def fma32 (a b c : Word) : Word :=
  BitVec.ofNat 32 (Fused.fma .binary32 .nearest qnan32
    (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat))

/-- Binary32 absolute value (`x & 0x7fffffff`). -/
def fabs32 (x : Word) : Word := x &&& BitVec.ofNat 32 0x7fffffff

/-- Ordered strict less-than (`a < b`) on IEEE-754 binary32 words. -/
def flt32 (a b : Word) : Bool :=
  Ordered.ordLt .binary32 a.toNat b.toNat

/-- Ordered strict greater-than (`a > b`, i.e., `b < a`) on IEEE-754 binary32 words. -/
def fgt32 (a b : Word) : Bool := flt32 b a

/-- RDNA 2 (`gfx1036`, wave64) instruction subset for `hypot_lt_core`. -/
inductive Op where
  | smov (dst src : Nat)
  | smovk (dst imm : Nat)
  | sload4 (dst base offset : Nat)
  | sload8 (dst base offset : Nat)
  | swait
  | vwait (vmcnt : Nat)
  | sshr (dst src amount : Nat)
  | vshlAdd (dst scalar amount src : Nat)
  | cmpx (scalar src : Nat)
  | branch (skip : Nat)
  | vshl (dst amount src : Nat)
  | load (data address resource : Nat)
  | store (data address resource : Nat)
  | vcmpGtF32Abs (sdst : Nat) (imm : Word) (vsrc : Nat)
  | vfmaF32 (vdst v0 v1 : Nat) (imm : Word)
  | vfmacF32 (vdst v0 v1 : Nat)
  | sand64 (sdst s0 s1 : Nat)
  | vcmpGtF32Lit (lit : Word) (vsrc : Nat)
  | vcmpLtF32Lit (sdst : Nat) (lit : Word) (vsrc : Nat)
  | snand64Vcc (s0 : Nat)
  | sorn2_64 (sdst s0 s1 : Nat)
  | vcndmaskImm64 (vdst fval tval smask : Nat)
  | vcndmaskVcc (vdst fval vsrc : Nat)
  | halt
  deriving DecidableEq, Repr

structure Program where
  entry : List Op
  body : List Op
  deriving DecidableEq, Repr

private def field (w start width : Nat) : Nat := w / 2 ^ start % 2 ^ width

/-- Inline binary32 floating-point constants supported by RDNA 2 (`242 = +1.0`, `243 = -1.0`). -/
private def inlineF32 (code : Nat) : Option Word :=
  match code with
  | 242 => some (BitVec.ofNat 32 0x3f800000) -- +1.0f
  | 243 => some (BitVec.ofNat 32 0xbf800000) -- -1.0f
  | _ => none

/-- Exact RDNA 2 (`gfx1036`, wave64) word-level instruction decoder. -/
def next : List Nat → Option (Op × List Nat)
  | [] => none
  | w :: tail => do
    let sd := field w 16 7
    let a := field w 0 8
    let b := field w 8 8
    let vd := field w 17 8
    let vx := field w 0 9
    let vy := field w 9 8
    let imm := w % 65536
    -- SOP1 s_mov_b32
    if w = 0xbe800300 + sd * 65536 + a && a < 8 && sd < 8 then
      return (.smov sd a, tail)
    -- SOPK s_movk_i32
    if w = 0xb0000000 + sd * 65536 + imm && sd < 8 then
      return (.smovk sd imm, tail)
    -- SOPP s_waitcnt lgkmcnt(0) / vmcnt(k) / s_cbranch_execz / s_endpgm
    if w = 0xbf8cc07f then return (.swait, tail)
    if w = 0xbf8c3f70 then return (.vwait 0, tail)
    if w = 0xbf8c3f71 then return (.vwait 1, tail)
    if w = 0xbf880000 + imm && imm < 32768 then return (.branch imm, tail)
    if w = 0xbf810000 then return (.halt, tail)
    -- SOP2 s_lshr_b32 / s_and_b64 / s_orn2_b64 / s_nand_b64
    if w = 0x90000000 + sd * 65536 + b * 256 + a && sd < 8 && a < 8 && 128 ≤ b && b < 160 then
      return (.sshr sd a (b - 128), tail)
    if w = 0x87800000 + sd * 65536 + b * 256 + a && sd < 16 && a < 16 && b < 16 then
      return (.sand64 sd a b, tail)
    if w = 0x8b800000 + sd * 65536 + b * 256 + a && sd < 16 && a < 16 && b < 16 then
      return (.sorn2_64 sd a b, tail)
    if w = 0x8c800000 + 0x6a * 65536 + 0x6a * 256 + a && a < 16 then
      return (.snand64Vcc a, tail)
    -- VOPC v_cmpx_gt_u32_e32
    if w = 0x7da80000 + vy * 512 + vx && vx < 8 then
      return (.cmpx vx vy, tail)
    -- VOP2 v_lshlrev_b32_e32
    if w = 0x34000000 + vd * 131072 + vy * 512 + vx && 128 ≤ vx && vx < 160 then
      return (.vshl vd (vx - 128) vy, tail)
    -- VOP2 v_fmac_f32_e32 (opcode 0x2b = 43 -> 43 << 25 = 0x56000000)
    if w / 2 ^ 25 = 43 && 256 ≤ vx then
      return (.vfmacF32 vd (vx - 256) vy, tail)
    -- VOP2 v_cndmask_b32_e32 with inline integer constant src0 in [0..64]
    if w / 2 ^ 25 = 1 && 128 ≤ vx && vx ≤ 192 then
      return (.vcndmaskVcc vd (vx - 128) vy, tail)
    -- Two-word (and three-word with literal) instructions
    let u :: rest := tail | none
    -- VOPC v_cmp_gt_f32_e32 vcc, lit32, vsrc (opcode 0x04 -> 0x7c0800ff + vsrc*512)
    if w = 0x7c0800ff + vy * 512 then
      return (.vcmpGtF32Lit (BitVec.ofNat 32 u) vy, rest)
    -- SMEM s_load_dwordx4 (0xf408...) / s_load_dwordx8 (0xf40c...)
    let base := w % 64
    let sdst := field w 6 7
    if w = 0xf4080000 + sdst * 64 + base && sdst % 4 = 0 && sdst ≤ 12 && base < 4 &&
       0xfa000000 ≤ u && u < 0xfa100000 then
      return (.sload4 sdst (base * 2) (u - 0xfa000000), rest)
    if w = 0xf40c0000 + sdst * 64 + base && sdst % 4 = 0 && sdst ≤ 8 && base < 4 &&
       0xfa000000 ≤ u && u < 0xfa100000 then
      return (.sload8 sdst (base * 2) (u - 0xfa000000), rest)
    -- MUBUF buffer_load_dword / buffer_store_dword (offen, soffset=0)
    if w = 0xe0301000 || w = 0xe0701000 then
      let index := field u 16 5
      let data := field u 8 8
      let offset := u % 256
      guard (u = 0x80000000 + index * 65536 + data * 256 + offset ∧ index < 4)
      let op := if w = 0xe0301000 then Op.load else Op.store
      return (op data offset (index * 4), rest)
    -- VOP3 operands
    let s0 := field u 0 9
    let s1 := field u 9 9
    let s2 := field u 18 9
    -- VOP3 v_lshl_add_u32
    if w = 0xd7460000 + a && u < 2 ^ 27 && s0 < 8 && 128 ≤ s1 && s1 < 160 && 256 ≤ s2 then
      return (.vshlAdd a s0 (s1 - 128) (s2 - 256), rest)
    -- VOP3 v_fma_f32 (0xd54b0000 + vdst) with inline f32 src2
    if w = 0xd54b0000 + a && u < 2 ^ 27 && 256 ≤ s0 && 256 ≤ s1 then
      let f2 ← inlineF32 s2
      return (.vfmaF32 a (s0 - 256) (s1 - 256) f2, rest)
    -- VOP3 v_cmp_gt_f32_e64 sdst, imm_f32, |vsrc| (opcode 0x04 -> 0xd4040200 + sdst, abs bit 9 = 1, s2 = 128)
    if w = 0xd4040200 + a && a < 16 && u < 2 ^ 27 && 256 ≤ s1 && s2 = 128 then
      let f0 ← inlineF32 s0
      return (.vcmpGtF32Abs a f0 (s1 - 256), rest)
    -- VOP3 v_cmp_lt_f32_e64 sdst, lit32, vsrc (opcode 0x01 -> 0xd4010000 + sdst, s0 = 255, s2 = 128)
    if w = 0xd4010000 + a && a < 16 && u < 2 ^ 27 && s0 = 255 && 256 ≤ s1 && s2 = 128 then
      let lit :: more := rest | none
      return (.vcmpLtF32Lit a (BitVec.ofNat 32 lit) (s1 - 256), more)
    -- VOP3 v_cndmask_b32_e64 vdst, fval, tval, smask (opcode 0x101 -> 0xd5010000 + vdst)
    if w = 0xd5010000 + a && u < 2 ^ 27 &&
       128 ≤ s0 && s0 ≤ 192 && 128 ≤ s1 && s1 ≤ 192 && s2 < 16 then
      return (.vcndmaskImm64 a (s0 - 128) (s1 - 128) s2, rest)
    none

private def straight : Nat → List Nat → Option (List Op)
  | 0, _ => none
  | fuel + 1, words => do
    let (op, rest) ← next words
    match op with
    | .halt => if rest.isEmpty then some [] else none
    | .branch _ => none
    | _ => return op :: (← straight fuel rest)

private def untilBranch : Nat → List Nat → Option Program
  | 0, _ => none
  | fuel + 1, words => do
    let (op, rest) ← next words
    match op with
    | .halt => none
    | .branch skip =>
      guard (rest.length = skip + 1 ∧ rest.drop skip = [0xbf810000])
      return ⟨[], ← straight fuel rest⟩
    | _ =>
      let p ← untilBranch fuel rest
      return { p with entry := op :: p.entry }

def decode (words : List Nat) : Option Program := do
  guard (words.all (· < 2 ^ 32))
  untilBranch words.length words

/-- Exact 41-dword (164-byte) native RDNA 2 (`gfx1036`, wave64) binary emitted by
Mesa RADV 26.3.1 for `kernels/vulkan/hypot_lt_core.spvasm`. -/
def image : List Nat :=
  [0xbe800303, 0xb0038000, 0xf4080101, 0xfa000000, 0xd7460000, 0x04010c00,
   0xbf8cc07f, 0x90018206, 0x7da80001, 0xbf88001e, 0xf40c0201, 0xfa000010,
   0x34000082, 0xe0301000, 0x80010100, 0xbf8cc07f, 0xe0301000, 0x80020200,
   0xbf8c3f71, 0xd4040200, 0x020202f2, 0xd54b0001, 0x03ce0301, 0xbf8c3f70,
   0xd4040202, 0x020204f2, 0x56020502, 0x87800200, 0x7c0802ff, 0xb5800000,
   0xd4010002, 0x020202ff, 0x35800000, 0x8cea6a00, 0x8b800002, 0xd5010003,
   0x00010082, 0x02060681, 0xe0701000, 0x80030300, 0xbf810000]

def program : Program :=
  ⟨[.smov 0 3, .smovk 3 0x8000, .sload4 4 2 0, .vshlAdd 0 0 6 0,
    .swait, .sshr 1 6 2, .cmpx 1 0],
   [.sload8 8 2 16, .vshl 0 2 0, .load 1 0 4, .swait, .load 2 0 8,
    .vwait 1,
    .vcmpGtF32Abs 0 (BitVec.ofNat 32 0x3f800000) 1,
    .vfmaF32 1 1 1 (BitVec.ofNat 32 0xbf800000),
    .vwait 0,
    .vcmpGtF32Abs 2 (BitVec.ofNat 32 0x3f800000) 2,
    .vfmacF32 1 2 2,
    .sand64 0 0 2,
    .vcmpGtF32Lit (BitVec.ofNat 32 0xb5800000) 1,
    .vcmpLtF32Lit 2 (BitVec.ofNat 32 0x35800000) 1,
    .snand64Vcc 0,
    .sorn2_64 0 2 0,
    .vcndmaskImm64 3 2 0 0,
    .vcndmaskVcc 3 1 3,
    .store 3 0 12]⟩

theorem decoded : decode image = some program := by decide

/-! ### Per-Lane RDNA 2 Execution Model (3 Storage Buffers: `srcX`, `srcY`, `dst`) -/

structure LaneState where
  v : Nat → Word
  sMask : Nat → Bool
  vcc : Bool
  vmem : List (Nat × Word) -- FIFO in-flight vector loads

def LaneState.setV (st : LaneState) (r : Nat) (val : Word) : LaneState :=
  { st with v := fun i => if i = r then val else st.v i }

def LaneState.setMask (st : LaneState) (r : Nat) (b : Bool) : LaneState :=
  { st with sMask := fun i => if i = r then b else st.sMask i }

/-- Retire oldest in-flight VMEM loads until at most `k` remain pending (`s_waitcnt vmcnt(k)`). -/
def retireList (k : Nat) (v : Nat → Word) : List (Nat × Word) → (Nat → Word) × List (Nat × Word)
  | [] => (v, [])
  | (r, val) :: rest =>
    if rest.length + 1 ≤ k then (v, (r, val) :: rest)
    else retireList k (fun i => if i = r then val else v i) rest

def retireVmem (k : Nat) (st : LaneState) : LaneState :=
  let (v', q') := retireList k st.v st.vmem
  { st with v := v', vmem := q' }

/-- Step one body instruction for an active lane given input loads `(x, y)`.
Returns `(newState, storedOutput?)`. -/
def stepBody (x y : Word) (st : LaneState) : Op → LaneState × Option Word
  | .sload8 _ _ _ | .swait => (st, none)
  | .vshl d a s => (st.setV d (st.v s <<< a), none)
  | .load d _ res =>
    let val := if res = 4 then x else y
    ({ st with vmem := st.vmem ++ [(d, val)] }, none)
  | .vwait k => (retireVmem k st, none)
  | .vcmpGtF32Abs sdst imm vsrc =>
    (st.setMask sdst (fgt32 imm (fabs32 (st.v vsrc))), none)
  | .vfmaF32 vd v0 v1 imm =>
    (st.setV vd (fma32 (st.v v0) (st.v v1) imm), none)
  | .vfmacF32 vd v0 v1 =>
    (st.setV vd (fma32 (st.v v0) (st.v v1) (st.v vd)), none)
  | .sand64 sd s0 s1 =>
    (st.setMask sd (st.sMask s0 && st.sMask s1), none)
  | .vcmpGtF32Lit lit vsrc =>
    ({ st with vcc := fgt32 lit (st.v vsrc) }, none)
  | .vcmpLtF32Lit sd lit vsrc =>
    (st.setMask sd (flt32 lit (st.v vsrc)), none)
  | .snand64Vcc s0 =>
    ({ st with vcc := !(st.sMask s0 && st.vcc) }, none)
  | .sorn2_64 sd s0 s1 =>
    (st.setMask sd (st.sMask s0 || !st.sMask s1), none)
  | .vcndmaskImm64 vd fval tval sm =>
    (st.setV vd (BitVec.ofNat 32 (if st.sMask sm then tval else fval)), none)
  | .vcndmaskVcc vd fval vsrc =>
    (st.setV vd (if st.vcc then st.v vsrc else BitVec.ofNat 32 fval), none)
  | .store d _ _ => (st, some (st.v d))
  | _ => (st, none)

def execBody (x y : Word) : List Op → LaneState → Option Word
  | [], _ => none
  | op :: rest, st =>
    let (st', out) := stepBody x y st op
    match out with
    | some w => some w
    | none => execBody x y rest st'

/-- Closed-form specification of the RDNA 2 `hypot_lt_core` output tag (`0`, `1`, or `2`). -/
def tag32 (x y : Word) : Word :=
  let inbox := flt32 (fabs32 x) (BitVec.ofNat 32 0x3f800000) &&
               flt32 (fabs32 y) (BitVec.ofNat 32 0x3f800000)
  let t := fma32 x x (BitVec.ofNat 32 0xbf800000)
  let s := fma32 y y t
  let ltg := flt32 s (BitVec.ofNat 32 0xb5800000)
  let gtg := flt32 (BitVec.ofNat 32 0x35800000) s
  let res0 := BitVec.ofNat 32 (if gtg || !inbox then 0 else 2)
  if !(inbox && ltg) then res0 else BitVec.ofNat 32 1

/-- Symbolic execution of the decoded RDNA 2 body produces `tag32 x y` verbatim. -/
theorem execBody_program (x y : Word) (tid : Word) :
    execBody x y program.body
      ⟨fun i => if i = 0 then tid else 0, fun _ => false, false, []⟩ = some (tag32 x y) := by
  rfl

/-! ### Mathematical Soundness of `tag32` via `AsIf.HypotCompare.fma2_uniform_guard_of_bound` -/

private theorem fabs32_toNat (x : Word) :
    (fabs32 x).toNat = x.toNat % Format.binary32.sign := by
  have h : (fabs32 x).toNat = x.toNat &&& 0x7fffffff := by
    simp [fabs32, BitVec.toNat_and]
  rw [h, show (0x7fffffff : Nat) = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem word_of_word (d : Word) (hd : d.toNat % Format.binary32.sign ≤ Format.binary32.inf) :
    Ordered.word .binary32 d.toNat =
      Ordered.signed .binary32 (decide (Format.binary32.sign ≤ d.toNat))
        (d.toNat % Format.binary32.sign) := by
  obtain ⟨s, m, hm, heq⟩ := Format.words (f := .binary32) d.isLt
  have ⟨hm_eq, hs_eq⟩ := Format.packed (f := .binary32) s hm
  rw [heq, hm_eq, hs_eq]
  rw [heq, hm_eq] at hd
  exact Ordered.word_pack .binary32 s hd

private theorem flt32_fabs_iff (x : Word) :
    flt32 (fabs32 x) (BitVec.ofNat 32 0x3f800000) = true ↔ x.toNat % Format.binary32.sign < 0x3f800000 := by
  unfold flt32 Ordered.ordLt
  rw [decide_eq_true_eq, fabs32_toNat, show (BitVec.ofNat 32 0x3f800000).toNat = 0x3f800000 by decide]
  rw [show Ordered.word .binary32 0x3f800000 = Ordered.zero .binary32 + 0x3f800000 by decide]
  have hmod : x.toNat % Format.binary32.sign < Format.binary32.sign := Nat.mod_lt _ (by decide)
  have hzero : Ordered.zero .binary32 = 0x7f800001 := by decide
  by_cases hnan : Format.binary32.inf < x.toNat % Format.binary32.sign
  · have hw0 : Ordered.word .binary32 (x.toNat % Format.binary32.sign) = 0 :=
      Ordered.word_nan (by rwa [Nat.mod_eq_of_lt hmod])
    rw [hw0]
    have hinf : (0x3f800000 : Nat) ≤ Format.binary32.inf := by decide
    omega
  · have hle : x.toNat % Format.binary32.sign ≤ Format.binary32.inf := Nat.le_of_not_gt hnan
    have hw : Ordered.word .binary32 (x.toNat % Format.binary32.sign) =
        Ordered.zero .binary32 + x.toNat % Format.binary32.sign := by
      simpa [Format.pack, Ordered.signed] using Ordered.word_pack .binary32 false hle
    rw [hw]
    omega

private theorem flt32_neg_eps_iff (d : Word) (hd : d.toNat % Format.binary32.sign < Format.binary32.inf) :
    flt32 d (BitVec.ofNat 32 0xb5800000) = true ↔
      Format.binary32.sign ≤ d.toNat ∧ 0x35800000 < d.toNat % Format.binary32.sign := by
  unfold flt32 Ordered.ordLt
  rw [decide_eq_true_eq, show (BitVec.ofNat 32 0xb5800000).toNat = 0xb5800000 by decide]
  rw [show Ordered.word .binary32 0xb5800000 = 0x4a000001 by decide]
  rw [word_of_word d (Nat.le_of_lt hd)]
  have hzero : Ordered.zero .binary32 = 0x7f800001 := by decide
  have hinf : Format.binary32.inf = 0x7f800000 := by decide
  rw [hinf] at hd
  unfold Ordered.signed
  rw [hzero]
  by_cases hs : Format.binary32.sign ≤ d.toNat
  · simp only [hs, decide_true, ↓reduceIte, true_and]
    generalize d.toNat % Format.binary32.sign = m at hd ⊢; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    generalize d.toNat % Format.binary32.sign = m at hd ⊢; omega

private theorem flt32_pos_eps_iff (d : Word) (hd : d.toNat % Format.binary32.sign < Format.binary32.inf) :
    flt32 (BitVec.ofNat 32 0x35800000) d = true ↔
      ¬ (Format.binary32.sign ≤ d.toNat) ∧ 0x35800000 < d.toNat % Format.binary32.sign := by
  unfold flt32 Ordered.ordLt
  rw [decide_eq_true_eq, show (BitVec.ofNat 32 0x35800000).toNat = 0x35800000 by decide]
  rw [show Ordered.word .binary32 0x35800000 = 0xb5000001 by decide]
  rw [word_of_word d (Nat.le_of_lt hd)]
  have hzero : Ordered.zero .binary32 = 0x7f800001 := by decide
  have hinf : Format.binary32.inf = 0x7f800000 := by decide
  rw [hinf] at hd
  unfold Ordered.signed
  rw [hzero]
  by_cases hs : Format.binary32.sign ≤ d.toNat
  · simp only [hs, decide_true, ↓reduceIte, not_true_eq_false, false_and, iff_false]
    generalize d.toNat % Format.binary32.sign = m at hd ⊢; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_and]
    generalize d.toNat % Format.binary32.sign = m at hd ⊢; omega

private theorem hypot_lt_1_outside (x y : Word)
    (hout : ¬ (x.toNat % Format.binary32.sign < 0x3f800000 ∧ y.toNat % Format.binary32.sign < 0x3f800000)) :
    Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) 0x3f800000 = false := by
  rw [Bool.eq_false_iff]
  intro hlt
  have hiff := HypotCompare.hypot_lt_iff (f := .binary32) (nan := qnan32) (r := 0x3f800000)
    (by decide) (by decide) (by decide) x.toNat y.toNat
  have ⟨hx, hy, _⟩ := hiff.mp hlt
  exact hout ⟨hx, hy⟩

private theorem r1_cut_err :
    Int.natAbs (↑(4 * 2 ^ Format.binary32.q * Grid.value Format.binary32.n 0x3f800000) -
        ↑(Grid.midpoint4 Format.binary32.n (0x3f800000 - 1))) ≤
      2 * 2 ^ Format.binary32.q * Grid.spacing Format.binary32.n 0x3f800000 := by
  decide

private theorem fma32_eq_nat (a b c : Word) :
    (fma32 a b c).toNat =
      Fused.fma .binary32 .nearest qnan32
        (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat) := by
  unfold fma32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Fused.write_bound (by decide) .nearest _

/-- Core mathematical soundness theorem for the native RDNA 2 `hypot_lt_core` filter:
for EVERY binary32 pair `(x, y)` (all 2^64 inputs, including subnormals, `FLT_MAX`,
`±Inf`, `NaN`, and exact Pythagorean ties):
- `tag32 x y = 1 → hypot(x, y) < 1.0f`
- `tag32 x y = 0 → hypot(x, y) < 1.0f` is false. -/
theorem tag32_sound (x y : Word) :
    (tag32 x y = BitVec.ofNat 32 1 →
      Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) 0x3f800000 = true) ∧
    (tag32 x y = BitVec.ofNat 32 0 →
      Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) 0x3f800000 = false) := by
  have h10 : BitVec.ofNat 32 1 ≠ BitVec.ofNat 32 0 := by decide
  have h20 : BitVec.ofNat 32 2 ≠ BitVec.ofNat 32 0 := by decide
  have h21 : BitVec.ofNat 32 2 ≠ BitVec.ofNat 32 1 := by decide
  by_cases hin : x.toNat % Format.binary32.sign < 0x3f800000 ∧ y.toNat % Format.binary32.sign < 0x3f800000
  · have hbx : flt32 (fabs32 x) (BitVec.ofNat 32 0x3f800000) = true := (flt32_fabs_iff x).mpr hin.1
    have hby : flt32 (fabs32 y) (BitVec.ofNat 32 0x3f800000) = true := (flt32_fabs_iff y).mpr hin.2
    have hpack : (BitVec.ofNat 32 0xbf800000).toNat = Format.binary32.pack true 0x3f800000 := by decide
    have ⟨_, hd_le, hguard⟩ := HypotCompare.fma2_uniform_guard_of_bound
      (f := .binary32) (nan := qnan32) (r := 0x3f800000) (cut := 0x3f800000)
      (cap := 0x3f800000) (dcap := 0x40000000) (eps := 0x35800000)
      (by decide) (by decide) (by decide) (by decide) r1_cut_err
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      x.isLt y.isLt hin.1 hin.2
    let t := fma32 x x (BitVec.ofNat 32 0xbf800000)
    let s := fma32 y y t
    have ht_eq : t.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 x.toNat) (read .binary32 x.toNat) (read .binary32 (Format.binary32.pack true 0x3f800000)) := by
      simpa [t, hpack] using fma32_eq_nat x x (BitVec.ofNat 32 0xbf800000)
    have hs_eq : s.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 y.toNat) (read .binary32 y.toNat)
        (read .binary32 (Fused.fma .binary32 .nearest qnan32
          (read .binary32 x.toNat) (read .binary32 x.toNat) (read .binary32 (Format.binary32.pack true 0x3f800000)))) := by
      simpa [s, ht_eq] using fma32_eq_nat y y t
    have hs_fin : s.toNat % Format.binary32.sign < Format.binary32.inf := by
      rw [hs_eq]; exact Nat.lt_of_le_of_lt hd_le (by decide)
    have htag : tag32 x y =
        if !flt32 s (BitVec.ofNat 32 0xb5800000) then
          BitVec.ofNat 32 (if flt32 (BitVec.ofNat 32 0x35800000) s then 0 else 2)
        else BitVec.ofNat 32 1 := by
      simp [tag32, hbx, hby, t, s]
    constructor
    · intro h1
      rw [htag] at h1
      by_cases hlt : flt32 s (BitVec.ofNat 32 0xb5800000) = true
      · have ⟨hneg, heps⟩ := (flt32_neg_eps_iff s hs_fin).mp hlt
        rw [hs_eq] at hneg heps
        exact (hguard heps).mpr hneg
      · simp only [hlt, Bool.not_false, ↓reduceIte] at h1
        split at h1
        · exact absurd h1.symm h10
        · exact absurd h1 h21
    · intro h0
      rw [htag] at h0
      by_cases hlt : flt32 s (BitVec.ofNat 32 0xb5800000) = true
      · simp only [hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
        exact absurd h0 h10
      · simp only [hlt, Bool.not_false, ↓reduceIte] at h0
        by_cases hgt : flt32 (BitVec.ofNat 32 0x35800000) s = true
        · have ⟨hpos, heps⟩ := (flt32_pos_eps_iff s hs_fin).mp hgt
          rw [hs_eq] at hpos heps
          rw [Bool.eq_false_iff]
          intro hord
          exact hpos ((hguard heps).mp hord)
        · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h0
          exact absurd h0 h20
  · have hinbox : (flt32 (fabs32 x) (BitVec.ofNat 32 0x3f800000) &&
        flt32 (fabs32 y) (BitVec.ofNat 32 0x3f800000)) = false := by
      by_cases hbx : flt32 (fabs32 x) (BitVec.ofNat 32 0x3f800000) = true
      · have hx := (flt32_fabs_iff x).mp hbx
        have hby : flt32 (fabs32 y) (BitVec.ofNat 32 0x3f800000) = false := by
          cases h : flt32 (fabs32 y) (BitVec.ofNat 32 0x3f800000)
          · rfl
          · exact False.elim (hin ⟨hx, (flt32_fabs_iff y).mp h⟩)
        simp [hbx, hby]
      · have hbx' : flt32 (fabs32 x) (BitVec.ofNat 32 0x3f800000) = false :=
          Bool.eq_false_iff.mpr hbx
        simp [hbx']
    have htag0 : tag32 x y = BitVec.ofNat 32 0 := by
      simp [tag32, hinbox]
    exact ⟨fun h1 => absurd (htag0.symm.trans h1) h10.symm,
           fun _ => hypot_lt_1_outside x y hin⟩

/-- End-to-end native RDNA 2 machine-code theorem:
decoding the exact 41-dword (164-byte) RADV `gfx1036` binary image and executing
its body on any `(x, y)` stores a tag whose `1` and `0` outcomes are 100% sound
with respect to exact IEEE-754 `hypot(x, y) < 1.0f`. -/
theorem amd_hypot_core_exact (x y tid : Word) :
    ∃ p, decode image = some p ∧
      ∃ out, execBody x y p.body ⟨fun i => if i = 0 then tid else 0, fun _ => false, false, []⟩ = some out ∧
        (out = BitVec.ofNat 32 1 →
          Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) 0x3f800000 = true) ∧
        (out = BitVec.ofNat 32 0 →
          Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) 0x3f800000 = false) := by
  refine ⟨program, decoded, tag32 x y, execBody_program x y tid, tag32_sound x y⟩

end AsIf.GPU.AMDHypot
