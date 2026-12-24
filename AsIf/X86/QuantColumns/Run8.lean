import AsIf.X86.QuantColumns.Tile8

/-!
The loop of the tiles for eight tokens, and the two theorems about their bytes.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open QuantDot QuantScale

/-! ## The loop -/

/-- The state after `b` blocks. `q` is the state after RBX is saved. -/
structure Loop8 (o q : Machine) (V : Nat → Nat → Nat → DWord → Prop) (n b : Nat) (s : Machine) :
    Prop where
  reg : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rbx → r ≠ rsi → r ≠ 9 → r ≠ 10 → r ≠ 11 →
    s.reg r = q.reg r
  mem : s.mem = q.mem
  mxcsr : s.mxcsr = q.mxcsr
  rax : (s.reg rax).toNat = 40*n
  rsi : (s.reg rsi).toNat = (o.reg rsi).toNat + 4
  r9 : (s.reg 9).toNat = 40*b
  rcx : (s.reg rcx).toNat = n - b
  mask : ∀ i, s.zmm 8 i = 0x0f0f0f0f#32
  acc : ∀ t < 8, ∀ i : Fin 16, V t i.val b (s.zmm (acc8 t) i)

/-- The state after `push rbx`. -/
structure Pushed (o q : Machine) : Prop where
  reg : ∀ r, r ≠ rsp → q.reg r = o.reg r
  sp : (q.reg rsp).toNat = (o.reg rsp).toNat - 8
  mem : ∀ a, a < (o.reg rsp).toNat - 8 ∨ (o.reg rsp).toNat ≤ a → q.mem a = o.mem a
  saved : readQ q.mem ((o.reg rsp).toNat - 8) = o.reg rbx
  back : q.reg rsp + 8 = o.reg rsp
  mxcsr : q.mxcsr = o.mxcsr
  rip : q.rip = o.rip

section
variable {p : Permissions} {o q : Machine} {c : Int} {n : Nat}
  {V : Nat → Nat → Nat → DWord → Prop}

/-- The state after the test and the push. -/
abbrev saved8 (o : Machine) : Machine := step (eval o [.test64 rcx rcx]) (.push64 rbx)

theorem sp8 (H : Entry8 p o c n) : (o.reg rsp - 8).toNat = (o.reg rsp).toNat - 8 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.2 (show (8#64).toNat ≤ (o.reg rsp).toNat from H.below))

theorem pushed (H : Entry8 p o c n) : Pushed o (saved8 o) := by
  have below := H.below
  have sp := sp8 H
  refine ⟨fun r h => ?_, ?_, fun a ha => ?_, ?_, ?_, rfl, rfl⟩
  · show (if r = rsp then _ else o.reg r) = _
    rw [ite_eq_right h]
  · exact sp
  · show writeLE o.mem (o.reg rsp - 8).toNat 8 (o.reg rbx).toNat a = _
    rw [sp]
    exact writeLE_ne (by omega)
  · show readQ (writeQ o.mem (o.reg rsp - 8).toNat (o.reg rbx)) _ = _
    rw [sp]
    exact readQ_writeQ_same ..
  · show o.reg rsp - 8 + 8 = _
    exact BitVec.sub_add_cancel ..

theorem place8 (H : Entry8 p o c n) (Q : Pushed o q) {b : Nat} (hb : b < n) {s : Machine}
    (L : Loop8 o q V n b s) {t : Nat} (ht : t < 8) :
    Place s 8 panel8 (token8 t) ((o.reg rdi).toNat + 320*b)
      ((o.reg rsi).toNat + 40*n*t + 40*b) := by
  have h1 := H.panel
  have h2 := H.vectors
  have hd := (L.reg rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (Q.reg rdi (by decide))
  have m : n*t ≤ n*7 := Nat.mul_le_mul_left _ (by omega)
  have a : 40*n*t = 40*(n*t) := Nat.mul_assoc ..
  refine ⟨Lin.toNat_eval s ?_ (by omega), Lin.toNat_eval s ?_ (by omega), by omega, by omega,
    L.mask⟩
  · have e : Lin.num panel8.c (Lin.regs s) = 0 * (s.reg 0).toNat + (0 * (s.reg 1).toNat +
        (0 * (s.reg 2).toNat + (0 * (s.reg 3).toNat + (0 * (s.reg 4).toNat +
        (0 * (s.reg 5).toNat + (0 * (s.reg 6).toNat + (1 * (s.reg rdi).toNat +
        (0 * (s.reg 8).toNat + (8 * (s.reg 9).toNat + 0))))))))) := rfl
    have f : panel8.off = 0 := rfl
    rw [e, f, hd, L.r9]
    omega
  · have e : Lin.num (token8 t).c (Lin.regs s) = t * (s.reg rax).toNat + (0 * (s.reg 1).toNat +
        (0 * (s.reg 2).toNat + (0 * (s.reg 3).toNat + (0 * (s.reg 4).toNat +
        (0 * (s.reg 5).toNat + (1 * (s.reg rsi).toNat + (0 * (s.reg 7).toNat +
        (0 * (s.reg 8).toNat + (1 * (s.reg 9).toNat + 0))))))))) := rfl
    have f : (token8 t).off = -4 := rfl
    have g : t * (40*n) = 40*(n*t) := by rw [Nat.mul_comm t, Nat.mul_assoc]
    rw [e, f, L.rsi, L.rax, L.r9, g, a]
    omega

theorem body8 (H : Entry8 p o c n) (Q : Pushed o q) {loop : List Instr} {acc : Nat → E}
    (F : Found loop (After8 acc))
    (next : ∀ s b, b < n → Loop8 o q V n b s → ∀ t < 8,
      Place s 8 panel8 (token8 t) ((o.reg rdi).toNat + 320*b) ((o.reg rsi).toNat + 40*n*t + 40*b) →
      ∀ i : Fin 16, V t i.val (b+1) ((acc t).eval s i))
    {b : Nat} (hb : b < n) {s : Machine} (L : Loop8 o q V n b s) :
    Safe p s loop ∧ Loop8 o q V n (b+1) (eval s loop) ∧
      (eval s loop).zf = decide (n - b = 1) := by
  obtain ⟨y, hy, za, z8, g9, gcx, gr, zf, w, reads⟩ := F
  have P := fun {t : Nat} (ht : t < 8) => place8 H Q hb L ht
  have R := run_sound p (Rep.init s) hy
  have h1 := H.panel
  have h2 := H.vectors
  have pos : 0 < (s.reg rcx).toNat := by have := L.rcx; omega
  have cx : (((Lin.unit rcx).shift (-1)).eval s).toNat = n - (b+1) := by
    rw [Lin.eval_shift, Lin.eval_unit, pred_toNat pos, L.rcx]
    omega
  have same (r : Reg) (h1 : r ≠ rcx) (h3 : r ≠ rbx) (h9 : r ≠ 9) (h10 : r ≠ 10) (h11 : r ≠ 11) :
      (eval s loop).reg r = s.reg r := by
    rw [R.1.g, gr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h1, h3, h9, h10, h11⟩)]
    exact Lin.eval_unit s r
  refine ⟨R.2 fun a ha => ?_, ⟨fun r h0 h1 h3 h6 h9 h10 h11 => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i => ?_, fun t ht i => ?_⟩, ?_⟩
  · rcases List.mem_append.1 (reads a ha) with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
      have hg := List.mem_range.1 hg
      show p.read _ 64 ∧ _ % 64 = 0
      rw [Lin.toNat_shift s (P (t := 0) (by decide)).pl (by omega)]
      refine ⟨H.readPanel b hb g hg, ?_⟩
      have := H.aligned
      omega
    · obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
      have ht := List.mem_range.1 ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      have hk := List.mem_range.1 hk
      have := (P ht).small
      show p.read _ 4
      rw [Lin.toNat_shift s (P ht).tl (by omega)]
      exact H.readVectors t ht b hb k hk
  · rw [same r h1 h3 h9 h10 h11]
    exact L.reg r h0 h1 h3 h6 h9 h10 h11
  · rw [R.1.mem, w]; exact L.mem
  · exact R.1.mxcsr.trans L.mxcsr
  · rw [same rax (by decide) (by decide) (by decide) (by decide) (by decide)]; exact L.rax
  · rw [same rsi (by decide) (by decide) (by decide) (by decide) (by decide)]; exact L.rsi
  · rw [R.1.g, g9]
    show (((Lin.unit 9).shift ((40 : Nat) : Int)).eval s).toNat = _
    rw [Lin.toNat_shift s (n := 40*b) (by rw [Lin.eval_unit]; exact L.r9) (by omega)]
    omega
  · rw [R.1.g, gcx]
    exact cx
  · rw [R.1.z, z8]
    exact L.mask i
  · rw [R.1.z, za t ht]
    exact next s b hb L t ht (P ht) i
  · rw [R.1.zf _ zf, beq_zero, cx]
    exact decide_eq_decide.2 (by omega)

/-- RBX comes back, then the stores. -/
theorem after8 (H : Entry8 p o c n) (Q : Pushed o q) {bytes : Code} {pc pop : Nat}
    (out : decodeAt bytes pop = some ([.pop64 rbx], .jmp pc))
    (dec : decodeAt bytes pc = some (stores8 ++ [.vzeroupper], .ret)) {s : Machine}
    (L : Loop8 o q V n n s) : ∃ t, Run p bytes pop s t ∧ Done8 o V n t := by
  have sp := L.reg rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have rsp4 (r : Reg) (h : r = rsp) : (eval s [.pop64 rbx]).reg r = o.reg r := by
    subst h
    show s.reg rsp + 8 = _
    rw [sp]; exact Q.back
  have rbx3 (r : Reg) (h : r = rbx) : (eval s [.pop64 rbx]).reg r = o.reg r := by
    subst h
    show readQ s.mem (s.reg rsp).toNat = _
    rw [sp, L.mem, Q.sp]; exact Q.saved
  obtain ⟨t, run, done⟩ := exit8 (V := V) H dec stores8_found (s := eval s [.pop64 rbx])
    (fun r h0 h1 h6 h9 h10 h11 => by
      by_cases h4 : r = rsp
      · exact rsp4 r h4
      by_cases h3 : r = rbx
      · exact rbx3 r h3
      show (if r = rbx then _ else if r = rsp then _ else s.reg r) = _
      rw [ite_eq_right h3, ite_eq_right h4]
      exact (L.reg r h0 h1 h3 h6 h9 h10 h11).trans (Q.reg r h4))
    (L.mxcsr.trans Q.mxcsr) (fun a ha => (congrFun L.mem a).trans (Q.mem a ha)) L.acc
  refine ⟨t, .jmp out ⟨?_, trivial⟩ run, done⟩
  show p.read (s.reg rsp).toNat 8
  rw [sp, Q.sp]; exact H.save.2

/-- All steps, and the return. -/
theorem steps8 (H : Entry8 p o c n) (Q : Pushed o q) {bytes : Code} {pc pop : Nat}
    {loop : List Instr} {acc : Nat → E} (F : Found loop (After8 acc))
    (next : ∀ s b, b < n → Loop8 o q V n b s → ∀ t < 8,
      Place s 8 panel8 (token8 t) ((o.reg rdi).toNat + 320*b) ((o.reg rsi).toNat + 40*n*t + 40*b) →
      ∀ i : Fin 16, V t i.val (b+1) ((acc t).eval s i))
    (dec : decodeAt bytes 80 = some (loop, .jcc .nz 80 pop))
    (out : decodeAt bytes pop = some ([.pop64 rbx], .jmp pc))
    (exit : decodeAt bytes pc = some (stores8 ++ [.vzeroupper], .ret)) :
    ∀ k b s, n - b = k + 1 → Loop8 o q V n b s → Safe p s loop ∧
      ∃ t, Run p bytes (if taken (eval s loop) .nz then 80 else pop) (eval s loop) t ∧
        Done8 o V n t
  | 0, b, s, hk, L => by
    obtain ⟨safe, L', zf⟩ := body8 H Q F next (by omega) L
    refine ⟨safe, ?_⟩
    rw [show taken (eval s loop) .nz = false by
      show (!(eval s loop).zf) = false
      rw [zf, decide_eq_true (by omega)]; rfl]
    have e : b + 1 = n := by omega
    exact after8 H Q out exit (e ▸ L')
  | k+1, b, s, hk, L => by
    obtain ⟨safe, L', zf⟩ := body8 H Q F next (by omega) L
    refine ⟨safe, ?_⟩
    rw [show taken (eval s loop) .nz = true by
      show (!(eval s loop).zf) = true
      rw [zf, decide_eq_false (by omega)]; rfl]
    obtain ⟨safe', t, run, done⟩ := steps8 H Q F next dec out exit k (b+1) _ (by omega) L'
    exact ⟨t, .jcc dec safe' run, done⟩

/-- The state before the first block. -/
theorem enter8 (H : Entry8 p o c n) (hn : n ≠ 0) (S : Found (.vbcst128Rip 8 c :: set8) (Set8 c))
    (zero : ∀ t i, V t i 0 0) : Safe p (saved8 o) (.vbcst128Rip 8 c :: set8) ∧
      Loop8 o (saved8 o) V n 0 (eval (saved8 o) (.vbcst128Rip 8 c :: set8)) := by
  have Q := pushed H
  have h2 := H.vectors
  obtain ⟨y, hy, z8, za, gax, gsi, g9, gr, w, reads⟩ := S
  have R := run_sound p (Rep.init (saved8 o)) hy
  have cx := (congrArg BitVec.toNat (Q.reg rcx (by decide))).trans H.count
  refine ⟨R.2 fun a ha => ?_, fun r h0 h1 h3 h6 h9 h10 h11 => ?_, ?_, R.1.mxcsr, ?_, ?_, ?_, ?_,
    fun i => ?_, fun t ht i => ?_⟩
  · rw [reads a ha]; exact H.readMask
  · rw [R.1.g, gr r h0 h6 h9]
    exact Lin.eval_unit _ r
  · rw [R.1.mem, w]; rfl
  · rw [R.1.g, gax]
    refine Lin.toNat_eval _ ?_ (by omega)
    show ((0 * ((saved8 o).reg 0).toNat + (40 * ((saved8 o).reg rcx).toNat + 0) : Nat) : Int) +
      0 = _
    rw [cx]
    omega
  · rw [R.1.g, gsi]
    refine Lin.toNat_shift _ ?_ (by omega)
    rw [Lin.eval_unit, Q.reg rsi (by decide)]
  · rw [R.1.g, g9]; rfl
  · rw [R.1.g, gr rcx (by decide) (by decide) (by decide)]
    exact (congrArg BitVec.toNat (Lin.eval_unit _ rcx)).trans cx
  · rw [R.1.z, z8]
    show readD (saved8 o).mem ((ripAddr o c).toNat + 4*(i.val % 4)) = _
    have byte (k : Nat) (h : k < 16) : (saved8 o).mem ((ripAddr o c).toNat + k) = 0x0f#8 :=
      (Q.mem _ (by have := H.maskApart; omega)).trans (H.mask k h)
    simp only [readD, readLE, Nat.add_assoc]
    rw [byte _ (by omega), byte _ (by omega), byte _ (by omega), byte _ (by omega)]
    rfl
  · rw [R.1.z, za t ht]
    exact zero _ _

/-- The whole function, for one of the two loops. -/
theorem tile8 (H : Entry8 p o c n) {bytes : Code} {pc pop empty : Nat} {loop : List Instr}
    {acc : Nat → E} (F : Found loop (After8 acc))
    (S : Found (.vbcst128Rip 8 c :: set8) (Set8 c))
    (next : ∀ s b, b < n → Loop8 o (saved8 o) V n b s → ∀ t < 8,
      Place s 8 panel8 (token8 t) ((o.reg rdi).toNat + 320*b) ((o.reg rsi).toNat + 40*n*t + 40*b) →
      ∀ i : Fin 16, V t i.val (b+1) ((acc t).eval s i))
    (zero : ∀ t i, V t i 0 0)
    (enter : decodeAt bytes 0 = some ([.test64 rcx rcx], .jcc .z empty 9))
    (before : decodeAt bytes 9 =
      some (.push64 rbx :: ((.vbcst128Rip 8 c :: set8) ++ loop), .jcc .nz 80 pop))
    (dec : decodeAt bytes 80 = some (loop, .jcc .nz 80 pop))
    (out : decodeAt bytes pop = some ([.pop64 rbx], .jmp pc))
    (none : decodeAt bytes empty = some ((zeros8 ++ stores8) ++ [.vzeroupper], .ret))
    (exit : decodeAt bytes pc = some (stores8 ++ [.vzeroupper], .ret)) :
    ∃ t, Run p bytes 0 o t ∧ Done8 o V n t := by
  have zf : (eval o [.test64 rcx rcx]).zf = decide (n = 0) := by
    show (o.reg rcx &&& o.reg rcx == 0) = _
    rw [BitVec.and_self, beq_zero, H.count]
  have go (t) (h : Run p bytes (if taken (eval o [.test64 rcx rcx]) .z then empty else 9)
      (eval o [.test64 rcx rcx]) t) : Run p bytes 0 o t := .jcc enter ⟨trivial, trivial⟩ h
  by_cases hn : n = 0
  · obtain ⟨t, run, done⟩ := exit8 (V := V) H none empty8_found (s := eval o [.test64 rcx rcx])
      (fun _ _ _ _ _ _ _ => rfl) rfl (fun _ _ => rfl) fun t _ i => by rw [hn]; exact zero _ _
    refine ⟨t, go t ?_, done⟩
    rw [show taken (eval o [.test64 rcx rcx]) .z = true from zf.trans (decide_eq_true hn)]
    exact run
  · obtain ⟨first, L⟩ := enter8 (V := V) H hn S zero
    obtain ⟨safe, t, run, done⟩ := steps8 H (pushed H) F next dec out exit (n-1) 0 _ (by omega) L
    refine ⟨t, go t ?_, done⟩
    rw [show taken (eval o [.test64 rcx rcx]) .z = false from zf.trans (decide_eq_false hn)]
    refine .jcc before ⟨?_, (safe_append ..).2 ⟨first, safe⟩⟩ ?_
    · show p.write (o.reg rsp - 8).toNat 8
      rw [sp8 H]; exact H.save.1
    · show Run p bytes (if taken (eval (saved8 o) ((.vbcst128Rip 8 c :: set8) ++ loop)) .nz
        then 80 else pop) (eval (saved8 o) ((.vbcst128Rip 8 c :: set8) ++ loop)) t
      rw [eval_append]
      exact run

/-! ## The input is still there after the push -/

theorem panel_same (H : Entry8 p o c n) {b r : Nat} (hb : b < n) (hr : r < 16) :
    rowBlock (saved8 o).mem (o.reg rdi).toNat r b = rowBlock o.mem (o.reg rdi).toNat r b := by
  have := H.panelApart
  exact rowBlock_congr hr fun k hk => (pushed H).mem _ (by omega)

theorem vector_bytes (H : Entry8 p o c n) {t b : Nat} (ht : t < 8) (hb : b < n) :
    ∀ k < 40, (saved8 o).mem ((o.reg rsi).toNat + 40*n*t + 40*b + k) =
      o.mem ((o.reg rsi).toNat + 40*n*t + 40*b + k) := by
  have := H.vectorsApart
  have m : n*t ≤ n*7 := Nat.mul_le_mul_left _ (by omega)
  have a : 40*n*t = 40*(n*t) := Nat.mul_assoc ..
  exact fun k hk => (pushed H).mem _ (by omega)

theorem sums_same (H : Entry8 p o c n) {t b : Nat} (ht : t < 8) (hb : b < n) :
    SumStored (saved8 o).mem ((o.reg rsi).toNat + 40*n*t + 40*b) :=
  sumStored_congr (vector_bytes H ht hb) (H.sums t ht b hb)

theorem rows_same (H : Entry8 p o c n) (nan : Nat) {t r : Nat} (ht : t < 8) (hr : r < 16) :
    rows nan (saved8 o).mem (o.reg rdi).toNat r ((o.reg rsi).toNat + 40*n*t) n =
      rows nan o.mem (o.reg rdi).toNat r ((o.reg rsi).toNat + 40*n*t) n :=
  rows_congr (fun _ hb => panel_same H hb hr) fun _ hb => xBlock_congr (vector_bytes H ht hb)

end

/-! ## The bytes -/

section
open ImageTile

theorem fused8_enter : decodeAt as_if_q4_tile8_fused.bytes 0 =
    some ([.test64 rcx rcx], .jcc .z 0x46c 9) := by decide +kernel
theorem fused8_before : decodeAt as_if_q4_tile8_fused.bytes 9 =
    some (.push64 rbx :: ((.vbcst128Rip 8 0xd90 :: set8) ++ loop8Fused), .jcc .nz 80 0x469) := by
  decide +kernel
theorem fused8_loop : decodeAt as_if_q4_tile8_fused.bytes 80 =
    some (loop8Fused, .jcc .nz 80 0x469) := by decide +kernel
theorem fused8_pop : decodeAt as_if_q4_tile8_fused.bytes 0x469 =
    some ([.pop64 rbx], .jmp 0x48c) := by decide +kernel
theorem fused8_empty : decodeAt as_if_q4_tile8_fused.bytes 0x46c =
    some ((zeros8 ++ stores8) ++ [.vzeroupper], .ret) := by decide +kernel
theorem fused8_exit : decodeAt as_if_q4_tile8_fused.bytes 0x48c =
    some (stores8 ++ [.vzeroupper], .ret) := by decide +kernel

theorem separate8_enter : decodeAt as_if_q4_tile8_separate.bytes 0 =
    some ([.test64 rcx rcx], .jcc .z 0x49a 9) := by decide +kernel
theorem separate8_before : decodeAt as_if_q4_tile8_separate.bytes 9 =
    some (.push64 rbx :: ((.vbcst128Rip 8 0x8a0 :: set8) ++ loop8Separate),
      .jcc .nz 80 0x497) := by decide +kernel
theorem separate8_loop : decodeAt as_if_q4_tile8_separate.bytes 80 =
    some (loop8Separate, .jcc .nz 80 0x497) := by decide +kernel
theorem separate8_pop : decodeAt as_if_q4_tile8_separate.bytes 0x497 =
    some ([.pop64 rbx], .jmp 0x4ba) := by decide +kernel
theorem separate8_empty : decodeAt as_if_q4_tile8_separate.bytes 0x49a =
    some ((zeros8 ++ stores8) ++ [.vzeroupper], .ret) := by decide +kernel
theorem separate8_exit : decodeAt as_if_q4_tile8_separate.bytes 0x4ba =
    some (stores8 ++ [.vzeroupper], .ret) := by decide +kernel

/-- The scales pass `weights_ok` and `scales_ok`. -/
structure Checked8 (o : Machine) (n : Nat) : Prop where
  weights : ∀ b < n, ∀ r < 16, Weight (rowBlock o.mem (o.reg rdi).toNat r b).scale
  vectors : ∀ t < 8, ∀ b < n, Activation (xBlock o.mem ((o.reg rsi).toNat + 40*n*t) b).scale

/-- Eight tokens, with the fused multiply-add. Each of the 128 output words is the model's. -/
theorem tile8_fused {p : Permissions} {o : Machine} {n nan : Nat} (hn : IsNaN nan)
    (H : Entry8 p o 0xd90 n) (C : Checked8 o n) :
    ∃ t, Run p as_if_q4_tile8_fused.bytes 0 o t ∧ Returns o.toCore t.toCore ∧
      (∀ a, (∀ u < 8, a < (o.reg rdx).toNat + 4*(o.reg 8).toNat*u ∨
          (o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 64 ≤ a) →
        a < (o.reg rsp).toNat - 8 ∨ (o.reg rsp).toNat ≤ a → t.mem a = o.mem a) ∧
      ∀ u < 8, ∀ i : Fin 16,
        (readD t.mem ((o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 4*i.val)).toNat =
          rows nan o.mem (o.reg rdi).toNat i.val ((o.reg rsi).toNat + 40*n*u) n := by
  obtain ⟨t, run, D⟩ := tile8 H fused8_found set8_fused
    (V := fun u i b v => Same nan (saved8 o).mem (o.reg rdi).toNat i
      ((o.reg rsi).toNat + 40*n*u) b v)
    (fun s b hb L u hu P i => by
      show Same _ _ _ _ _ _ (fmadd32 (cvtdq2ps .rn ((dot8 8 panel8 (token8 u)).eval s i))
        ((scales panel8 (token8 u)).eval s i) (s.zmm (acc8 u) i))
      rw [P.dot8_eval (by rw [L.mem]; exact sums_same H hu hb), P.scales_eval, L.mem]
      exact same_succ hn (L.acc u hu i)
        (by rw [panel_same H hb i.isLt]; exact C.weights b hb i.val i.isLt)
        (by rw [xBlock_congr (vector_bytes H hu hb)]; exact C.vectors u hu b hb))
    (fun _ _ => same_zero) fused8_enter fused8_before fused8_loop fused8_pop fused8_empty
    fused8_exit
  exact ⟨t, run, D.returns, D.frame, fun u hu i =>
    (D.out u hu i).1.trans (rows_same H nan hu i.isLt)⟩

/-- Eight tokens, with a product and a sum. The scales may be any words, and `Like` allows another
NaN where the model has a NaN. -/
theorem tile8_separate {p : Permissions} {o : Machine} {n nan : Nat} (hn : IsNaN nan)
    (H : Entry8 p o 0x8a0 n) :
    ∃ t, Run p as_if_q4_tile8_separate.bytes 0 o t ∧ Returns o.toCore t.toCore ∧
      (∀ a, (∀ u < 8, a < (o.reg rdx).toNat + 4*(o.reg 8).toNat*u ∨
          (o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 64 ≤ a) →
        a < (o.reg rsp).toNat - 8 ∨ (o.reg rsp).toNat ≤ a → t.mem a = o.mem a) ∧
      ∀ u < 8, ∀ i : Fin 16,
        Like (readD t.mem ((o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 4*i.val)).toNat
          (rows nan o.mem (o.reg rdi).toNat i.val ((o.reg rsi).toNat + 40*n*u) n) := by
  obtain ⟨t, run, D⟩ := tile8 H separate8_found set8_separate
    (V := fun u i b v => Near nan (saved8 o).mem (o.reg rdi).toNat i
      ((o.reg rsi).toNat + 40*n*u) b v)
    (fun s b hb L u hu P i => by
      show Near _ _ _ _ _ _ (add32 (s.zmm (acc8 u) i) (mul32 ((scales panel8 (token8 u)).eval s i)
        (cvtdq2ps .rn ((dot8 8 panel8 (token8 u)).eval s i))))
      rw [P.dot8_eval (by rw [L.mem]; exact sums_same H hu hb), P.scales_eval, L.mem]
      exact near_succ hn (L.acc u hu i))
    (fun _ _ => near_zero) separate8_enter separate8_before separate8_loop separate8_pop
    separate8_empty separate8_exit
  exact ⟨t, run, D.returns, D.frame, fun u hu i =>
    rows_same H nan hu i.isLt ▸ D.out u hu i⟩

end

end AsIf.X86.QuantColumns
