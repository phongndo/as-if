import AsIf.X86.QuantColumns.Token
import AsIf.X86.ISA.Decode
import AsIf.X86.ImageTile

/-!
`as_if_q4_tile1_fused` and `as_if_q4_tile1_separate` from their bytes: `asif_q4_columns_tile` of
`kernels/x86_64/q4_columns.h` for one token, with a fused multiply-add and without.

The bytes are the shipped C as a function of its own (`kernels/tile_image/library.c`). The copy
that the compiler puts into the loops of the timed binary is not covered, and there is no version
for Arm.

`tile1_fused` and `tile1_separate` give a run that returns by the ABI for any number of blocks. It
writes only the 64 output bytes, and each output word is `QuantDot.q4q8DotRow` of its row and the
vector. `Entry` lists what the caller has to provide. The stored `sum_q` of each activation block
has to be the sum of its bytes. `asif_e8m0_quantize_q8` makes it, and no theorem covers that
function. The fused tile also needs scales that `weights_ok` and `scales_ok` accept. The separate
tile does not, and there a word can be another NaN than that of the model. This is only possible if
a scale is a NaN or an infinity, or if a product or a sum overflows.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open QuantDot QuantScale

/-! ## The blocks of instructions -/

def start1 : List Instr := [.vxor128 0 0 0, .test64 rcx rcx]

/-- The mask, from the constant at the offset `c`, and the first index. -/
def mask1 (c : Int) : List Instr := [.vbcst128Rip 1 c, .movImm32 rax 32#32, .nop]

/-- One block of the fused tile. -/
def loop1Fused : List Instr :=
  [.vmovaLoad 2 ⟨some rdi, some (rax, 8), -256⟩, .load32 8 ⟨some rsi, some (rax, 1), -28⟩,
    .vmovaLoad 3 ⟨some rdi, some (rax, 8), -192⟩, .vmovaLoad 4 ⟨some rdi, some (rax, 8), -128⟩,
    .vmovaLoad 5 ⟨some rdi, some (rax, 8), -64⟩, .vmovaLoad 9 ⟨some rdi, some (rax, 8), 0⟩,
    .shlImm32 8 3, .neg32 8, .vpbcast32GPR 10 0 false 8, .vpsrl32 11 2 4,
    .vint64 .band 2 0 false 2 (.reg 1),
    .vpdpbusd 10 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -24⟩), .vpsrl32 6 3 4,
    .vpsrl32 7 4 4, .vpsrl32 8 5 4, .vint64 .band 5 0 false 5 (.reg 1),
    .vint64 .band 2 0 false 11 (.reg 1), .vxor128 11 11 11,
    .vpdpbusd 11 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -8⟩),
    .vint64 .band 2 0 false 3 (.reg 1), .vxor128 3 3 3,
    .vpdpbusd 10 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -20⟩),
    .vint64 .band 2 0 false 6 (.reg 1), .vint64 .band 6 0 false 4 (.reg 1),
    .vpdpbusd 3 0 false 6 (.bcst32 ⟨some rsi, some (rax, 1), -16⟩), .vxor128 4 4 4,
    .vpdpbusd 11 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -4⟩),
    .vint64 .band 2 0 false 7 (.reg 1),
    .vpdpbusd 4 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), 0⟩),
    .vint64 .band 2 0 false 8 (.reg 1),
    .vpdpbusd 3 0 false 5 (.bcst32 ⟨some rsi, some (rax, 1), -12⟩),
    .vpdpbusd 4 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), 4⟩),
    .vint32 .add 2 0 false 10 (.reg 3), .vint32 .add 2 0 false 11 (.reg 2),
    .vint32 .add 2 0 false 2 (.reg 4),
    .vfp32 .mul 4 0 false 9 (.bcst32 ⟨some rsi, some (rax, 1), -32⟩), .addImm64 rax 40#64,
    .dec64 rcx, .vcvtdq2ps .rn 2 0 false (.reg 2), .vfma32 .fmadd231 0 0 false 2 (.reg 4)]

/-- One block of the separate tile. -/
def loop1Separate : List Instr :=
  [.vmovaLoad 2 ⟨some rdi, some (rax, 8), -256⟩, .load32 8 ⟨some rsi, some (rax, 1), -28⟩,
    .vmovaLoad 3 ⟨some rdi, some (rax, 8), -192⟩, .vmovaLoad 4 ⟨some rdi, some (rax, 8), -128⟩,
    .vmovaLoad 5 ⟨some rdi, some (rax, 8), -64⟩, .shlImm32 8 3, .neg32 8,
    .vpbcast32GPR 9 0 false 8, .vpsrl32 10 2 4, .vint64 .band 2 0 false 2 (.reg 1),
    .vpdpbusd 9 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -24⟩), .vpsrl32 6 3 4,
    .vpsrl32 7 4 4, .vpsrl32 8 5 4, .vint64 .band 5 0 false 5 (.reg 1),
    .vint64 .band 2 0 false 10 (.reg 1), .vxor128 10 10 10,
    .vpdpbusd 10 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -8⟩),
    .vint64 .band 2 0 false 3 (.reg 1), .vxor128 3 3 3,
    .vpdpbusd 9 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -20⟩),
    .vint64 .band 2 0 false 6 (.reg 1), .vint64 .band 6 0 false 4 (.reg 1),
    .vpdpbusd 3 0 false 6 (.bcst32 ⟨some rsi, some (rax, 1), -16⟩), .vxor128 4 4 4,
    .vpdpbusd 10 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), -4⟩),
    .vint64 .band 2 0 false 7 (.reg 1),
    .vpdpbusd 4 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), 0⟩),
    .vint64 .band 2 0 false 8 (.reg 1),
    .vpdpbusd 3 0 false 5 (.bcst32 ⟨some rsi, some (rax, 1), -12⟩),
    .vpdpbusd 4 0 false 2 (.bcst32 ⟨some rsi, some (rax, 1), 4⟩),
    .vint32 .add 2 0 false 9 (.reg 3), .vint32 .add 2 0 false 10 (.reg 2),
    .vint32 .add 2 0 false 2 (.reg 4), .vmovaLoad 4 ⟨some rdi, some (rax, 8), 0⟩,
    .vfp32 .mul 3 0 false 4 (.bcst32 ⟨some rsi, some (rax, 1), -32⟩),
    .vcvtdq2ps .rn 2 0 false (.reg 2), .addImm64 rax 40#64, .dec64 rcx,
    .vfp32 .mul 2 0 false 3 (.reg 2), .vfp32 .add 0 0 false 0 (.reg 2)]

def last1 : List Instr := [.vmovStore32 ⟨some rdx, none, 0⟩ 0 0, .vzeroupper]

/-! ## The block step -/

/-- The packed block and the activation block of a step. -/
def panel1 : Lin := ((Lin.unit rdi).add ((Lin.unit rax).times 8)).shift (-256)
def token1 : Lin := ((Lin.unit rsi).add ((Lin.unit rax).times 1)).shift (-32)

/-- What the symbols must show after a step whose accumulator is `acc`. -/
def After1 (acc : E) (y : Sym × List Acc) : Prop :=
  y.1.z 0 = acc ∧ y.1.z 1 = .lane 1 ∧
  y.1.g rax = .lin ((Lin.unit rax).shift ((40 : Nat) : Int)) ∧
  y.1.g rcx = .lin ((Lin.unit rcx).shift (-1)) ∧
  (∀ r, r ≠ rax → r ≠ rcx → r ≠ 8 → y.1.g r = .lin (.unit r)) ∧
  y.1.zf = some ((Lin.unit rcx).shift (-1)) ∧ y.1.w = [] ∧
  ∀ a ∈ y.2, a ∈ panelReads panel1 ++ tokenReads token1

instance (acc : E) : DecidablePred (After1 acc) := fun _ => by unfold After1; infer_instance

theorem fused1_found : Found loop1Fused (After1 (fusedLane 1 panel1 token1 dot1 0)) :=
  found (by decide +kernel)

theorem separate1_found : Found loop1Separate (After1 (separateLane 1 panel1 token1 dot1 0)) :=
  found (by decide +kernel)

/-! ## What the caller provides -/

/-- The panel at RDI and the vector at RSI have `n` blocks, and the result goes to RDX. The mask is
the constant at the offset `c` of the function. -/
structure Entry (p : Permissions) (o : Machine) (c : Int) (n : Nat) : Prop where
  count : (o.reg rcx).toNat = n
  panel : (o.reg rdi).toNat + 320*n < 2^64
  vector : (o.reg rsi).toNat + 40*n < 2^64
  aligned : (o.reg rdi).toNat % 64 = 0
  readPanel : ∀ b < n, ∀ g < 5, p.read ((o.reg rdi).toNat + 320*b + 64*g) 64
  readVector : ∀ b < n, ∀ k < 10, p.read ((o.reg rsi).toNat + 40*b + 4*k) 4
  write : ∀ i : Fin 16, p.write ((o.reg rdx).toNat + 4*i.val) 4
  stack : p.stack (o.reg rsp).toNat
  apart : (o.reg rdx).toNat + 64 ≤ (o.reg rsp).toNat ∨ (o.reg rsp).toNat + 8 ≤ (o.reg rdx).toNat
  readMask : p.read (ripAddr o c).toNat 16
  mask : ∀ k < 16, o.mem ((ripAddr o c).toNat + k) = 0x0f#8
  sums : ∀ b < n, SumStored o.mem ((o.reg rsi).toNat + 40*b)

/-- What the function gives. `V i n v` says that `v` is right for row `i` after `n` blocks. -/
structure Done (o : Machine) (V : Nat → Nat → DWord → Prop) (n : Nat) (t : Machine) : Prop where
  returns : Returns o.toCore t.toCore
  frame : ∀ a, a < (o.reg rdx).toNat ∨ (o.reg rdx).toNat + 64 ≤ a → t.mem a = o.mem a
  out : ∀ i : Fin 16, V i.val n (readD t.mem ((o.reg rdx).toNat + 4*i.val))

/-! ## The run -/

/-- The registers that the function keeps, and the memory before the store. -/
structure Kept (o s : Machine) : Prop where
  reg : ∀ r, r ≠ rax → r ≠ rcx → r ≠ 8 → s.reg r = o.reg r
  mem : s.mem = o.mem
  mxcsr : s.mxcsr = o.mxcsr

/-- The state after `b` blocks. -/
structure Loop1 (o : Machine) (V : Nat → Nat → DWord → Prop) (n b : Nat) (s : Machine) : Prop where
  kept : Kept o s
  rax : (s.reg rax).toNat = 32 + 40*b
  rcx : (s.reg rcx).toNat = n - b
  mask : ∀ i, s.zmm 1 i = 0x0f0f0f0f#32
  acc : ∀ i : Fin 16, V i.val b (s.zmm 0 i)

section
variable {p : Permissions} {o : Machine} {c : Int} {n : Nat} {V : Nat → Nat → DWord → Prop}

theorem pred_toNat {x : QWord} (h : 0 < x.toNat) :
    (x + BitVec.ofInt 64 (-1)).toNat = x.toNat - 1 := by
  rw [show x + BitVec.ofInt 64 (-1) = x - 1#64 from (BitVec.sub_eq_add_neg x 1#64).symm,
    BitVec.toNat_sub_of_le (BitVec.le_def.2 (show (1#64).toNat ≤ x.toNat from h))]
  rfl

theorem beq_zero (x : QWord) : (x == 0) = decide (x.toNat = 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have : x.toNat ≠ 0 := fun t => h (BitVec.eq_of_toNat_eq t)
    rw [beq_eq_false_iff_ne.2 h, decide_eq_false this]

theorem place1 (H : Entry p o c n) {b : Nat} (hb : b < n) {s : Machine} (L : Loop1 o V n b s) :
    Place s 1 panel1 token1 ((o.reg rdi).toNat + 320*b) ((o.reg rsi).toNat + 40*b) := by
  have h1 := H.panel
  have h2 := H.vector
  have ha := L.rax
  have hd := L.kept.reg rdi (by decide) (by decide) (by decide)
  have hs := L.kept.reg rsi (by decide) (by decide) (by decide)
  refine ⟨Lin.toNat_eval s ?_ (by omega), Lin.toNat_eval s ?_ (by omega), by omega, by omega,
    L.mask⟩
  · have e : Lin.num panel1.c (Lin.regs s) = 8 * (s.reg rax).toNat + (0 * (s.reg 1).toNat +
        (0 * (s.reg 2).toNat + (0 * (s.reg 3).toNat + (0 * (s.reg 4).toNat +
        (0 * (s.reg 5).toNat + (0 * (s.reg 6).toNat + (1 * (s.reg rdi).toNat + 0))))))) := rfl
    have f : panel1.off = -256 := rfl
    rw [e, f, hd, ha]
    omega
  · have e : Lin.num token1.c (Lin.regs s) = 1 * (s.reg rax).toNat + (0 * (s.reg 1).toNat +
        (0 * (s.reg 2).toNat + (0 * (s.reg 3).toNat + (0 * (s.reg 4).toNat +
        (0 * (s.reg 5).toNat + (1 * (s.reg rsi).toNat + 0)))))) := rfl
    have f : token1.off = -32 := rfl
    rw [e, f, hs, ha]
    omega

/-- One step of the loop. -/
theorem body1 (H : Entry p o c n) {loop : List Instr} {acc : E} (F : Found loop (After1 acc))
    (next : ∀ s b, b < n → Loop1 o V n b s →
      Place s 1 panel1 token1 ((o.reg rdi).toNat + 320*b) ((o.reg rsi).toNat + 40*b) →
      ∀ i : Fin 16, V i.val (b+1) (acc.eval s i))
    {b : Nat} (hb : b < n) {s : Machine} (L : Loop1 o V n b s) :
    Safe p s loop ∧ Loop1 o V n (b+1) (eval s loop) ∧
      (eval s loop).zf = decide (n - b = 1) := by
  obtain ⟨y, hy, z0, z1, gax, gcx, gr, zf, w, reads⟩ := F
  have P := place1 H hb L
  have R := run_sound p (Rep.init s) hy
  have h1 := H.panel
  have h2 := H.vector
  have pos : 0 < (s.reg rcx).toNat := by have := L.rcx; omega
  have cx : (((Lin.unit rcx).shift (-1)).eval s).toNat = n - (b+1) := by
    rw [Lin.eval_shift, Lin.eval_unit, pred_toNat pos, L.rcx]
    omega
  refine ⟨R.2 fun a ha => ?_,
    ⟨⟨fun r ne0 ne1 ne8 => ?_, ?_, ?_⟩, ?_, ?_, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rcases List.mem_append.1 (reads a ha) with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
      have hg := List.mem_range.1 hg
      show p.read _ 64 ∧ _ % 64 = 0
      rw [Lin.toNat_shift s P.pl (by omega)]
      refine ⟨H.readPanel b hb g hg, ?_⟩
      have := H.aligned
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      have hk := List.mem_range.1 hk
      show p.read _ 4
      rw [Lin.toNat_shift s P.tl (by omega)]
      exact H.readVector b hb k hk
  · rw [R.1.g, gr r ne0 ne1 ne8]
    exact (Lin.eval_unit s r).trans (L.kept.reg r ne0 ne1 ne8)
  · rw [R.1.mem, w]; exact L.kept.mem
  · exact R.1.mxcsr.trans L.kept.mxcsr
  · rw [R.1.g, gax]
    show (((Lin.unit rax).shift ((40 : Nat) : Int)).eval s).toNat = _
    rw [Lin.toNat_shift s (n := 32 + 40*b) (by rw [Lin.eval_unit]; exact L.rax) (by omega)]
    omega
  · rw [R.1.g, gcx]
    exact cx
  · rw [R.1.z, z1]
    exact L.mask i
  · rw [R.1.z, z0]
    exact next s b hb L P i
  · rw [R.1.zf _ zf, beq_zero, cx]
    exact decide_eq_decide.2 (by omega)

/-- The store and the return. -/
theorem exit1 (H : Entry p o c n) {bytes : Code} {pc : Nat}
    (dec : decodeAt bytes pc = some (last1, .ret)) {s : Machine} (K : Kept o s)
    (acc : ∀ i : Fin 16, V i.val n (s.zmm 0 i)) : ∃ t, Run p bytes pc s t ∧ Done o V n t := by
  have dx : (evalAddr s ⟨some rdx, none, 0⟩).toNat = (o.reg rdx).toNat := by
    show (s.reg rdx + 0 + BitVec.ofInt 64 0).toNat = _
    rw [K.reg rdx (by decide) (by decide) (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl,
      show (0 : QWord) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
  have sp := K.reg rsp (by decide) (by decide) (by decide)
  have mem : (eval s last1).mem = writeZMM o.mem (o.reg rdx).toNat (s.zmm 0) := by
    show writeZMMMasked32 s.mem (evalAddr s ⟨some rdx, none, 0⟩).toNat s.k 0 (s.zmm 0) = _
    rw [dx, K.mem]
    exact writeZMMMasked32_k0 ..
  have ret : readLE (eval s last1).mem (o.reg rsp).toNat 8 = readLE o.mem (o.reg rsp).toNat 8 := by
    rw [mem]
    exact readLE_writeZMM_disjoint H.apart
  have reg (r : Reg) (h0 : r ≠ rax) (h1 : r ≠ rcx) (h8 : r ≠ 8) :
      (eval s last1).reg r = o.reg r := K.reg r h0 h1 h8
  refine ⟨_, .ret dec ⟨fun i _ => ?_, trivial, trivial⟩ ?_, ?_, fun a ha => ?_, fun i => ?_⟩
  · rw [dx]; exact H.write i
  · rw [reg rsp (by decide) (by decide) (by decide)]; exact H.stack
  · have sp' := reg rsp (by decide) (by decide) (by decide)
    refine ⟨?_, ?_, K.mxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Machine.ret, Core.ret, Core.write, sp']
    · simp [Machine.ret, Core.ret, Core.write, sp', ret]
    all_goals
      simp only [Machine.ret, Core.ret, Core.write]
      rw [ite_eq_right (by decide)]
      exact reg _ (by decide) (by decide) (by decide)
  · show (eval s last1).mem a = o.mem a
    rw [mem]
    exact writeZMM_ne ha
  · show V i.val n (readD (eval s last1).mem _)
    rw [mem, readD_writeZMM]
    exact acc i

/-- All steps, and the return. -/
theorem steps1 (H : Entry p o c n) {bytes : Code} {pc : Nat} {loop : List Instr} {acc : E}
    (F : Found loop (After1 acc))
    (next : ∀ s b, b < n → Loop1 o V n b s →
      Place s 1 panel1 token1 ((o.reg rdi).toNat + 320*b) ((o.reg rsi).toNat + 40*b) →
      ∀ i : Fin 16, V i.val (b+1) (acc.eval s i))
    (dec : decodeAt bytes 32 = some (loop, .jcc .nz 32 pc))
    (exit : decodeAt bytes pc = some (last1, .ret)) :
    ∀ k b s, n - b = k + 1 → Loop1 o V n b s → Safe p s loop ∧
      ∃ t, Run p bytes (if taken (eval s loop) .nz then 32 else pc) (eval s loop) t ∧
        Done o V n t
  | 0, b, s, hk, L => by
    obtain ⟨safe, L', zf⟩ := body1 H F next (by omega) L
    refine ⟨safe, ?_⟩
    rw [show taken (eval s loop) .nz = false by
      show (!(eval s loop).zf) = false
      rw [zf, decide_eq_true (by omega)]; rfl]
    have e : b + 1 = n := by omega
    exact exit1 H exit L'.kept (e ▸ L'.acc)
  | k+1, b, s, hk, L => by
    obtain ⟨safe, L', zf⟩ := body1 H F next (by omega) L
    refine ⟨safe, ?_⟩
    rw [show taken (eval s loop) .nz = true by
      show (!(eval s loop).zf) = true
      rw [zf, decide_eq_false (by omega)]; rfl]
    obtain ⟨safe', t, run, done⟩ := steps1 H F next dec exit k (b+1) _ (by omega) L'
    exact ⟨t, .jcc dec safe' run, done⟩

/-- The whole function, for one of the two loops. -/
theorem tile1 (H : Entry p o c n) {bytes : Code} {pc : Nat} {loop : List Instr} {acc : E}
    (F : Found loop (After1 acc))
    (next : ∀ s b, b < n → Loop1 o V n b s →
      Place s 1 panel1 token1 ((o.reg rdi).toNat + 320*b) ((o.reg rsi).toNat + 40*b) →
      ∀ i : Fin 16, V i.val (b+1) (acc.eval s i))
    (zero : ∀ i, V i 0 0)
    (enter : decodeAt bytes 0 = some (start1, .jcc .z pc 13))
    (before : decodeAt bytes 13 = some (mask1 c ++ loop, .jcc .nz 32 pc))
    (dec : decodeAt bytes 32 = some (loop, .jcc .nz 32 pc))
    (exit : decodeAt bytes pc = some (last1, .ret)) : ∃ t, Run p bytes 0 o t ∧ Done o V n t := by
  have z0 (i : Fin 16) : (eval o start1).zmm 0 i = 0 := by
    show (if i.val < 4 then o.zmm 0 i ^^^ o.zmm 0 i else 0#32) = 0#32
    rw [BitVec.xor_self]; exact ite_self _
  have K : Kept o (eval o start1) := ⟨fun _ _ _ _ => rfl, rfl, rfl⟩
  have zf : (eval o start1).zf = decide (n = 0) := by
    show (o.reg rcx &&& o.reg rcx == 0) = _
    rw [BitVec.and_self, beq_zero, H.count]
  have go (t) (h : Run p bytes (if taken (eval o start1) .z then pc else 13) (eval o start1) t) :
      Run p bytes 0 o t := .jcc enter ⟨trivial, trivial, trivial⟩ h
  by_cases hn : n = 0
  · obtain ⟨t, run, done⟩ := exit1 H exit K fun i => by rw [z0, hn]; exact zero _
    refine ⟨t, go t ?_, done⟩
    rw [show taken (eval o start1) .z = true from zf.trans (decide_eq_true hn)]
    exact run
  · have L : Loop1 o V n 0 (eval (eval o start1) (mask1 c)) := by
      refine ⟨⟨fun r h0 _ _ => ?_, rfl, rfl⟩, rfl, H.count, fun i => ?_, fun i => ?_⟩
      · show (if r = rax then _ else o.reg r) = _
        rw [ite_eq_right h0]
      · show readD o.mem ((ripAddr o c).toNat + 4*(i.val % 4)) = _
        have byte (k : Nat) (h : k < 16) := H.mask k h
        simp only [readD, readLE, Nat.add_assoc]
        rw [byte _ (by omega), byte _ (by omega), byte _ (by omega), byte _ (by omega)]
        rfl
      · rw [show (eval (eval o start1) (mask1 c)).zmm 0 i = (eval o start1).zmm 0 i from rfl, z0]
        exact zero _
    obtain ⟨safe, t, run, done⟩ := steps1 H F next dec exit (n-1) 0 _ (by omega) L
    refine ⟨t, go t ?_, done⟩
    rw [show taken (eval o start1) .z = false from zf.trans (decide_eq_false hn)]
    refine .jcc before ((safe_append ..).2 ⟨⟨?_, trivial, trivial, trivial⟩, safe⟩) ?_
    · exact H.readMask
    · rw [eval_append]
      exact run

end

/-! ## The bytes -/

section
open ImageTile

theorem fused1_enter : decodeAt as_if_q4_tile1_fused.bytes 0 =
    some (start1, .jcc .z 292 13) := by decide +kernel
theorem fused1_before : decodeAt as_if_q4_tile1_fused.bytes 13 =
    some (mask1 0x1000 ++ loop1Fused, .jcc .nz 32 292) := by decide +kernel
theorem fused1_loop : decodeAt as_if_q4_tile1_fused.bytes 32 =
    some (loop1Fused, .jcc .nz 32 292) := by decide +kernel
theorem fused1_exit : decodeAt as_if_q4_tile1_fused.bytes 292 = some (last1, .ret) := by
  decide +kernel

theorem separate1_enter : decodeAt as_if_q4_tile1_separate.bytes 0 =
    some (start1, .jcc .z 298 13) := by decide +kernel
theorem separate1_before : decodeAt as_if_q4_tile1_separate.bytes 13 =
    some (mask1 0xed0 ++ loop1Separate, .jcc .nz 32 298) := by decide +kernel
theorem separate1_loop : decodeAt as_if_q4_tile1_separate.bytes 32 =
    some (loop1Separate, .jcc .nz 32 298) := by decide +kernel
theorem separate1_exit : decodeAt as_if_q4_tile1_separate.bytes 298 = some (last1, .ret) := by
  decide +kernel

/-- The scales pass `weights_ok` and `scales_ok`. -/
structure Checked (o : Machine) (n : Nat) : Prop where
  weights : ∀ b < n, ∀ r < 16, Weight (rowBlock o.mem (o.reg rdi).toNat r b).scale
  vector : ∀ b < n, Activation (xBlock o.mem (o.reg rsi).toNat b).scale

/-- One token, with the fused multiply-add. Each of the 16 output words is the model's. -/
theorem tile1_fused {p : Permissions} {o : Machine} {n nan : Nat} (hn : IsNaN nan)
    (H : Entry p o 0x1000 n) (C : Checked o n) :
    ∃ t, Run p as_if_q4_tile1_fused.bytes 0 o t ∧ Returns o.toCore t.toCore ∧
      (∀ a, a < (o.reg rdx).toNat ∨ (o.reg rdx).toNat + 64 ≤ a → t.mem a = o.mem a) ∧
      ∀ i : Fin 16, (readD t.mem ((o.reg rdx).toNat + 4*i.val)).toNat =
        rows nan o.mem (o.reg rdi).toNat i.val (o.reg rsi).toNat n := by
  obtain ⟨t, run, D⟩ := tile1 H fused1_found
    (V := fun i b v => Same nan o.mem (o.reg rdi).toNat i (o.reg rsi).toNat b v)
    (fun s b hb L P i => by
      show Same _ _ _ _ _ _ (fmadd32 (cvtdq2ps .rn ((dot1 1 panel1 token1).eval s i))
        ((scales panel1 token1).eval s i) (s.zmm 0 i))
      rw [P.dot1_eval (by rw [L.kept.mem]; exact H.sums b hb), P.scales_eval, L.kept.mem]
      exact same_succ hn (L.acc i) (C.weights b hb i.val i.isLt) (C.vector b hb))
    (fun _ => same_zero) fused1_enter fused1_before fused1_loop fused1_exit
  exact ⟨t, run, D.returns, D.frame, fun i => (D.out i).1⟩

/-- One token, with a product and a sum. The scales may be any words, and `Like` allows another NaN
where the model has a NaN. -/
theorem tile1_separate {p : Permissions} {o : Machine} {n nan : Nat} (hn : IsNaN nan)
    (H : Entry p o 0xed0 n) :
    ∃ t, Run p as_if_q4_tile1_separate.bytes 0 o t ∧ Returns o.toCore t.toCore ∧
      (∀ a, a < (o.reg rdx).toNat ∨ (o.reg rdx).toNat + 64 ≤ a → t.mem a = o.mem a) ∧
      ∀ i : Fin 16, Like (readD t.mem ((o.reg rdx).toNat + 4*i.val)).toNat
        (rows nan o.mem (o.reg rdi).toNat i.val (o.reg rsi).toNat n) := by
  obtain ⟨t, run, D⟩ := tile1 H separate1_found
    (V := fun i b v => Near nan o.mem (o.reg rdi).toNat i (o.reg rsi).toNat b v)
    (fun s b hb L P i => by
      show Near _ _ _ _ _ _ (add32 (s.zmm 0 i) (mul32 ((scales panel1 token1).eval s i)
        (cvtdq2ps .rn ((dot1 1 panel1 token1).eval s i))))
      rw [P.dot1_eval (by rw [L.kept.mem]; exact H.sums b hb), P.scales_eval, L.kept.mem]
      exact near_succ hn (L.acc i))
    (fun _ => near_zero) separate1_enter separate1_before separate1_loop separate1_exit
  exact ⟨t, run, D.returns, D.frame, D.out⟩

end

end AsIf.X86.QuantColumns
