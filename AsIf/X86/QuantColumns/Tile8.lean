import AsIf.X86.QuantColumns.Ops8

/-!
`as_if_q4_tile8_fused` and `as_if_q4_tile8_separate` from their bytes: `asif_q4_columns_tile` of
`kernels/x86_64/q4_columns.h` for eight tokens. The limits of `Tile1.lean` hold here too.

The function saves RBX below the return address, so the 8 bytes there must not be in the input. The
outputs of the tokens are `4 * M` bytes apart, with `M` at least 16.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open QuantDot QuantScale

/-! ## Stores one after another -/

theorem foldl_same {α β : Type} {f g : β → α → β} : ∀ {l : List α} {b : β},
    (∀ b, ∀ a ∈ l, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b a List.mem_cons_self]
    exact foldl_same fun b x hx => h b x (List.mem_cons_of_mem a hx)

def puts (m : Memory) (l : List (Nat × ZVal)) : Memory :=
  l.foldl (fun m x => writeZMM m x.1 x.2) m

theorem puts_succ (m : Memory) (f : Nat → Nat × ZVal) (n : Nat) :
    puts m ((List.range (n+1)).map f) =
      writeZMM (puts m ((List.range n).map f)) (f n).1 (f n).2 := by
  unfold puts
  rw [List.range_succ, List.map_append, List.foldl_append]
  rfl

theorem puts_ne {m : Memory} {f : Nat → Nat × ZVal} {a : Nat} : ∀ {n : Nat},
    (∀ t < n, a < (f t).1 ∨ (f t).1 + 64 ≤ a) → puts m ((List.range n).map f) a = m a
  | 0, _ => rfl
  | n+1, h => by
    rw [puts_succ, writeZMM_ne (h n (Nat.lt_succ_self n))]
    exact puts_ne fun t ht => h t (Nat.lt_succ_of_lt ht)

theorem puts_read {m : Memory} {f : Nat → Nat × ZVal} {t : Nat} (i : Fin 16) : ∀ {n : Nat}, t < n →
    (∀ u < n, u ≠ t → (f u).1 + 64 ≤ (f t).1 ∨ (f t).1 + 64 ≤ (f u).1) →
    readD (puts m ((List.range n).map f)) ((f t).1 + 4*i.val) = (f t).2 i
  | 0, h, _ => absurd h (Nat.not_lt_zero t)
  | n+1, h, apart => by
    rw [puts_succ]
    by_cases e : n = t
    · subst e; exact readD_writeZMM ..
    · have := apart n (Nat.lt_succ_self n) e
      rw [show readD (writeZMM _ _ _) _ = readD (puts m ((List.range n).map f)) _ from
        congrArg _ (readLE_writeZMM_disjoint (by omega))]
      exact puts_read i (by omega) fun u hu => apart u (by omega)

/-! ## What the symbols show -/

/-- The accumulator of a token. -/
def acc8 : Nat → ZReg
  | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 6 | 4 => 3 | 5 => 4 | 6 => 7 | _ => 1

/-- The packed block, the activation block of token `t`, and its output. -/
def panel8 : Lin := ⟨[0, 0, 0, 0, 0, 0, 0, 1, 0, 8], 0⟩
def token8 (t : Nat) : Lin := ⟨[t, 0, 0, 0, 0, 0, 1, 0, 0, 1], -4⟩
def out8 : Nat → Lin
  | 0 => ⟨[0, 0, 1], 0⟩
  | t+1 => ⟨[0, 0, 1, 0, 0, 0, 0, 0, 4*(t+1)], 0⟩

def Set8 (c : Int) (y : Sym × List Acc) : Prop :=
  y.1.z 8 = .const c ∧ (∀ t < 8, y.1.z (acc8 t) = .zero) ∧
  y.1.g rax = .lin ⟨[0, 40], 0⟩ ∧ y.1.g rsi = .lin ((Lin.unit rsi).shift ((4 : Nat) : Int)) ∧
  y.1.g 9 = .lin ⟨[], 0⟩ ∧ (∀ r, r ≠ rax → r ≠ rsi → r ≠ 9 → y.1.g r = .lin (.unit r)) ∧
  y.1.w = [] ∧ ∀ a ∈ y.2, a = .const c

def After8 (acc : Nat → E) (y : Sym × List Acc) : Prop :=
  (∀ t < 8, y.1.z (acc8 t) = acc t) ∧ y.1.z 8 = .lane 8 ∧
  y.1.g 9 = .lin ((Lin.unit 9).shift ((40 : Nat) : Int)) ∧
  y.1.g rcx = .lin ((Lin.unit rcx).shift (-1)) ∧
  (∀ r, r ∉ [rcx, rbx, 9, 10, 11] → y.1.g r = .lin (.unit r)) ∧
  y.1.zf = some ((Lin.unit rcx).shift (-1)) ∧ y.1.w = [] ∧
  ∀ a ∈ y.2, a ∈ panelReads panel8 ++ (List.range 8).flatMap fun t => tokenReads (token8 t)

def Stored8 (v : Nat → E) (y : Sym × List Acc) : Prop :=
  y.1.w = (List.range 8).map (fun t => (out8 t, v t)) ∧
  (∀ r, r ≠ rax → r ≠ rcx → y.1.g r = .lin (.unit r)) ∧
  ∀ a ∈ y.2, a ∈ (List.range 8).map fun t => .out (out8 t)

instance (c : Int) : DecidablePred (Set8 c) := fun _ => by unfold Set8; infer_instance
instance (acc : Nat → E) : DecidablePred (After8 acc) := fun _ => by unfold After8; infer_instance
instance (v : Nat → E) : DecidablePred (Stored8 v) := fun _ => by unfold Stored8; infer_instance

theorem set8_fused : Found (.vbcst128Rip 8 0xd90 :: set8) (Set8 0xd90) := found (by decide +kernel)
theorem set8_separate : Found (.vbcst128Rip 8 0x8a0 :: set8) (Set8 0x8a0) :=
  found (by decide +kernel)

theorem fused8_found :
    Found loop8Fused (After8 fun t => fusedLane 8 panel8 (token8 t) dot8 (acc8 t)) :=
  found (by decide +kernel)
theorem separate8_found :
    Found loop8Separate (After8 fun t => separateLane 8 panel8 (token8 t) dot8 (acc8 t)) :=
  found (by decide +kernel)

theorem stores8_found : Found stores8 (Stored8 fun t => .lane (acc8 t)) :=
  found (by decide +kernel)
theorem empty8_found : Found (zeros8 ++ stores8) (Stored8 fun _ => .zero) :=
  found (by decide +kernel)

/-! ## What the caller provides -/

/-- The panel at RDI has `n` blocks, the vectors at RSI have `n` blocks each, one behind the other,
and the output of token `t` goes to `RDX + 4 * M * t`, with `M` in R8. The mask is the constant at
the offset `c` of the function. -/
structure Entry8 (p : Permissions) (o : Machine) (c : Int) (n : Nat) : Prop where
  count : (o.reg rcx).toNat = n
  stride : 16 ≤ (o.reg 8).toNat
  panel : (o.reg rdi).toNat + 320*n < 2^64
  vectors : (o.reg rsi).toNat + 320*n < 2^64
  output : (o.reg rdx).toNat + 28*(o.reg 8).toNat + 64 < 2^64
  aligned : (o.reg rdi).toNat % 64 = 0
  readPanel : ∀ b < n, ∀ g < 5, p.read ((o.reg rdi).toNat + 320*b + 64*g) 64
  readVectors : ∀ t < 8, ∀ b < n, ∀ k < 10,
    p.read ((o.reg rsi).toNat + 40*n*t + 40*b + 4*k) 4
  write : ∀ t < 8, ∀ i : Fin 16, p.write ((o.reg rdx).toNat + 4*(o.reg 8).toNat*t + 4*i.val) 4
  stack : p.stack (o.reg rsp).toNat
  below : 8 ≤ (o.reg rsp).toNat
  save : p.write ((o.reg rsp).toNat - 8) 8 ∧ p.read ((o.reg rsp).toNat - 8) 8
  apart : ∀ t < 8, (o.reg rdx).toNat + 4*(o.reg 8).toNat*t + 64 ≤ (o.reg rsp).toNat ∨
    (o.reg rsp).toNat + 8 ≤ (o.reg rdx).toNat + 4*(o.reg 8).toNat*t
  panelApart : (o.reg rdi).toNat + 320*n ≤ (o.reg rsp).toNat - 8 ∨
    (o.reg rsp).toNat ≤ (o.reg rdi).toNat
  vectorsApart : (o.reg rsi).toNat + 320*n ≤ (o.reg rsp).toNat - 8 ∨
    (o.reg rsp).toNat ≤ (o.reg rsi).toNat
  maskApart : (ripAddr o c).toNat + 16 ≤ (o.reg rsp).toNat - 8 ∨
    (o.reg rsp).toNat ≤ (ripAddr o c).toNat
  readMask : p.read (ripAddr o c).toNat 16
  mask : ∀ k < 16, o.mem ((ripAddr o c).toNat + k) = 0x0f#8
  sums : ∀ t < 8, ∀ b < n, SumStored o.mem ((o.reg rsi).toNat + 40*n*t + 40*b)

/-- What the function gives. `V t i n v` says that `v` is right for token `t` and row `i` after `n`
blocks. -/
structure Done8 (o : Machine) (V : Nat → Nat → Nat → DWord → Prop) (n : Nat) (t : Machine) :
    Prop where
  returns : Returns o.toCore t.toCore
  frame : ∀ a, (∀ u < 8, a < (o.reg rdx).toNat + 4*(o.reg 8).toNat*u ∨
      (o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 64 ≤ a) →
    a < (o.reg rsp).toNat - 8 ∨ (o.reg rsp).toNat ≤ a → t.mem a = o.mem a
  out : ∀ u < 8, ∀ i : Fin 16,
    V u i.val n (readD t.mem ((o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 4*i.val))

/-! ## The stores and the return -/

theorem out8_eval {s : Machine} {t : Nat} (ht : t < 8)
    (h : (s.reg rdx).toNat + 28*(s.reg 8).toNat + 64 < 2^64) :
    ((out8 t).eval s).toNat = (s.reg rdx).toNat + 4*(s.reg 8).toNat*t := by
  match t, ht with
  | 0, _ =>
    refine Lin.toNat_eval s ?_ (by omega)
    have e : Lin.num (out8 0).c (Lin.regs s) = 0 * (s.reg 0).toNat + (0 * (s.reg 1).toNat +
      (1 * (s.reg rdx).toNat + 0)) := rfl
    have f : (out8 0).off = 0 := rfl
    rw [e, f]
    omega
  | u+1, hu =>
    have m : (s.reg 8).toNat * (u+1) ≤ (s.reg 8).toNat * 7 := Nat.mul_le_mul_left _ (by omega)
    have a : 4*(s.reg 8).toNat*(u+1) = 4*((s.reg 8).toNat * (u+1)) := Nat.mul_assoc ..
    refine Lin.toNat_eval s ?_ (by omega)
    have e : Lin.num (out8 (u+1)).c (Lin.regs s) = 0 * (s.reg 0).toNat + (0 * (s.reg 1).toNat +
      (1 * (s.reg rdx).toNat + (0 * (s.reg 3).toNat + (0 * (s.reg 4).toNat +
      (0 * (s.reg 5).toNat + (0 * (s.reg 6).toNat + (0 * (s.reg 7).toNat +
      (4*(u+1) * (s.reg 8).toNat + 0)))))))) := rfl
    have f : (out8 (u+1)).off = 0 := rfl
    have g : 4*(u+1) * (s.reg 8).toNat = 4*((s.reg 8).toNat * (u+1)) := by
      rw [Nat.mul_assoc, Nat.mul_comm (u+1)]
    rw [e, f, g, a]
    omega

section
variable {p : Permissions} {o : Machine} {c : Int} {n : Nat} {V : Nat → Nat → Nat → DWord → Prop}

theorem exit8 (H : Entry8 p o c n) {bytes : Code} {pc : Nat} {ops : List Instr} {v : Nat → E}
    (dec : decodeAt bytes pc = some (ops ++ [.vzeroupper], .ret)) (F : Found ops (Stored8 v))
    {s : Machine} (reg : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rsi → r ≠ 9 → r ≠ 10 → r ≠ 11 →
      s.reg r = o.reg r) (mxcsr : s.mxcsr = o.mxcsr)
    (mem : ∀ a, a < (o.reg rsp).toNat - 8 ∨ (o.reg rsp).toNat ≤ a → s.mem a = o.mem a)
    (acc : ∀ t < 8, ∀ i : Fin 16, V t i.val n ((v t).eval s i)) :
    ∃ t, Run p bytes pc s t ∧ Done8 o V n t := by
  obtain ⟨y, hy, w, gr, writes⟩ := F
  have R := run_sound p (Rep.init s) hy
  have dx := reg rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r8 := reg 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have room := H.output
  have below := H.below
  have far := H.stride
  have at8 {t : Nat} (ht : t < 8) : ((out8 t).eval s).toNat =
      (o.reg rdx).toNat + 4*(o.reg 8).toNat*t := by
    rw [out8_eval ht (by rw [dx, r8]; exact room), dx, r8]
  let e := eval s (ops ++ [.vzeroupper])
  let f : Nat → Nat × ZVal := fun t => ((o.reg rdx).toNat + 4*(o.reg 8).toNat*t, (v t).eval s)
  have last : e.mem = puts s.mem ((List.range 8).map f) := by
    show (eval s (ops ++ [.vzeroupper])).mem = _
    rw [eval_append]
    show (eval s ops).mem = _
    rw [R.1.mem, w]
    unfold stored puts
    rw [List.foldl_map, List.foldl_map]
    refine foldl_same fun m t ht => ?_
    show writeZMM m ((out8 t).eval s).toNat _ = _
    rw [at8 (List.mem_range.1 ht)]
  have keep (r : Reg) (h0 : r ≠ rax) (h1 : r ≠ rcx) (h6 : r ≠ rsi) (h9 : r ≠ 9) (h10 : r ≠ 10)
      (h11 : r ≠ 11) : e.reg r = o.reg r := by
    show (eval s (ops ++ [.vzeroupper])).reg r = _
    rw [eval_append]
    show (eval s ops).reg r = _
    rw [R.1.g, gr r h0 h1]
    exact (Lin.eval_unit s r).trans (reg r h0 h1 h6 h9 h10 h11)
  have mx : e.mxcsr = o.mxcsr := by
    show (eval s (ops ++ [.vzeroupper])).mxcsr = _
    rw [eval_append]
    exact R.1.mxcsr.trans mxcsr
  have frame (a : Nat) (h : ∀ u < 8, a < (o.reg rdx).toNat + 4*(o.reg 8).toNat*u ∨
      (o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 64 ≤ a)
      (h' : a < (o.reg rsp).toNat - 8 ∨ (o.reg rsp).toNat ≤ a) : e.mem a = o.mem a := by
    rw [last, puts_ne h, mem a h']
  have ret : readLE e.mem (o.reg rsp).toNat 8 = readLE o.mem (o.reg rsp).toNat 8 := by
    have byte (k : Nat) (hk : k < 8) :
        e.mem ((o.reg rsp).toNat + k) = o.mem ((o.reg rsp).toNat + k) :=
      frame _ (fun u hu => by have := H.apart u hu; omega) (by omega)
    have b0 := byte 0 (by decide)
    have b1 := byte 1 (by decide)
    have b2 := byte 2 (by decide)
    have b3 := byte 3 (by decide)
    have b4 := byte 4 (by decide)
    have b5 := byte 5 (by decide)
    have b6 := byte 6 (by decide)
    have b7 := byte 7 (by decide)
    simp only [readLE, Nat.add_assoc, Nat.reduceAdd]
    rw [show e.mem (o.reg rsp).toNat = o.mem (o.reg rsp).toNat from b0, b1, b2, b3, b4, b5, b6, b7]
  have sp := keep rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨e.ret, .ret dec ((safe_append ..).2 ⟨R.2 fun a ha => ?_, trivial, trivial⟩) ?_,
    ⟨?_, ?_, mx, ?_, ?_, ?_, ?_, ?_, ?_⟩, frame, fun u hu i => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (writes a ha)
    intro i
    rw [at8 (List.mem_range.1 ht)]
    exact H.write t (List.mem_range.1 ht) i
  · show p.stack (e.reg rsp).toNat
    rw [sp]; exact H.stack
  · simp [Machine.ret, Core.ret, Core.write, sp]
  · simp [Machine.ret, Core.ret, Core.write, sp, ret]
  iterate 6
    · simp only [Machine.ret, Core.ret, Core.write]
      rw [ite_eq_right (by decide)]
      exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · show V u i.val n (readD e.mem _)
    rw [last]
    refine (puts_read (f := f) i hu fun t ht ne => ?_) ▸ acc u hu i
    show (o.reg rdx).toNat + 4*(o.reg 8).toNat*t + 64 ≤ (o.reg rdx).toNat + 4*(o.reg 8).toNat*u ∨
      (o.reg rdx).toNat + 4*(o.reg 8).toNat*u + 64 ≤ (o.reg rdx).toNat + 4*(o.reg 8).toNat*t
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have : 4*(o.reg 8).toNat*(t+1) ≤ 4*(o.reg 8).toNat*u := Nat.mul_le_mul_left _ l
      rw [Nat.mul_add] at this
      omega
    · have : 4*(o.reg 8).toNat*(u+1) ≤ 4*(o.reg 8).toNat*t := Nat.mul_le_mul_left _ l
      rw [Nat.mul_add] at this
      omega

end

end AsIf.X86.QuantColumns
