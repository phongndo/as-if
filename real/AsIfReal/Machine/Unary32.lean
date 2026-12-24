import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Sincos
import AsIf.X86.Calls32
import AsIf.AArch64.Calls32
import AsIf.Machine.Example
import AsIfReal.Machine.Spec32

/-!
The final statement for a function of one binary32 word in the images for x86-64 Linux and Apple
silicon, and the step from its contract. It is `Spec.X86` and `Spec.Arm64` for `Spec32`.

`S.X86 c` says: from every state in which the image is in memory and the function `c` is called, as
`Ready` says, the machine comes back, wherever the image is loaded, and the low half of the result
register is right for the low half of the argument register. The upper bits of the argument, the
other registers and the rest of the memory are arbitrary, and nothing is said about the upper bits
of the result. `Returned` says what the function keeps. No function here calls the C library, so
there is no assumption about it. `X64.exists_state32`, `A64.exists_state32` and `exists_sincos32`
show that such states exist for all arguments.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Machine AsIf.Machine.Sym AsIf.MathCore

/-- `y` is right for the word `x`. A NaN can have any sign and payload, as the machines differ. -/
def Spec32.Correct (S : Spec32) (x y : W) : Prop := ∃ w, Alike y w ∧ S.Right x w

/-- A result that is not a NaN is exactly as `Right` says. -/
theorem Spec32.Correct.right {S : Spec32} {x y : W} (h : S.Correct x y) (n : isNaN32 y = false) :
    S.Right x y := by
  obtain ⟨w, e | ⟨e, _⟩, r⟩ := h
  · exact e ▸ r
  · rw [n] at e; cases e

/-- The code at `c.id` comes back with a `Correct` result in the low half of the register `r`, for
every word in the low half of `r`. -/
def Rounded32 (A : Abi) (P : List Chunk) (E : Env) (c : Call) (r : ℕ) (S : Spec32) : Prop :=
  ∀ s, s.pc = E.base + BitVec.ofNat 64 c.id → Ready A P E c.frame s →
    Reach A.dec E (fun t => Returned A c s t ∧ S.Correct (lo (s.reg r)) (lo (t.reg r))) s

/-- The function `c` of the x86-64 image returns in `xmm0` what `S` asks for the float in `xmm0`. -/
def Spec32.X86 (S : Spec32) (c : Call) : Prop :=
  ∀ E : Env, Rounded32 X64.abi [X64.text32, X64.rodata32] E c 16 S

/-- The function `c` of the AArch64 image returns in `s0` what `S` asks for the float in `s0`. -/
def Spec32.Arm64 (S : Spec32) (c : Call) : Prop :=
  ∀ E : Env, Rounded32 A64.abi [A64.text32, A64.rodata32] E c 32 S

theorem rounded32 {A : Abi} {P : List Chunk} {E : Env} {c : Call} {r : ℕ} {S : Spec32} {f : W → W}
    (h : S.Holds f) (args : c.args = [(r, .half)]) (res : c.res = [(r, .s, 32)])
    (fn : Implements A P E (fun _ => False) c.id c (Math32.unary f c).pre (Math32.unary f c).f) :
    Rounded32 A P E c r S := by
  intro s pc ready
  refine (fn s [s.reg r] pc ready ?_ trivial).mono fun t g => ?_
  · rw [args]; exact ⟨rfl, trivial⟩
  · obtain ⟨k, g⟩ := g.resolve_left id
    rw [res] at g
    refine ⟨k, f (lo (s.reg r)), ?_, h _⟩
    have e : Alike (lo (t.reg r)) (lo (up (f (lo (s.reg r))))) := g.1
    rwa [Sym.lo_up] at e

theorem Spec32.x86 {S : Spec32} {f : W → W} {c : Call} (h : S.Holds f)
    (args : c.args = [(16, .half)]) (res : c.res = [(16, .s, 32)])
    (fn : ∀ {E Ab}, X64.Fn32 E Ab (Math32.unary f c)) : S.X86 c :=
  fun _ => rounded32 h args res fn

theorem Spec32.arm64 {S : Spec32} {f : W → W} {c : Call} (h : S.Holds f)
    (args : c.args = [(32, .half)]) (res : c.res = [(32, .s, 32)])
    (fn : ∀ {E Ab}, A64.Fn32 E Ab (Math32.unary f c)) : S.Arm64 c :=
  fun _ => rounded32 h args res fn

/-! ## Proofs about a list of callees -/

theorem every_nil {p : Callee → Prop} : ∀ d ∈ ([] : Callees), p d := fun _ m => nomatch m

theorem every_cons {p : Callee → Prop} {c : Callee} {l : Callees} (h : p c) (t : ∀ d ∈ l, p d) :
    ∀ d ∈ c :: l, p d := fun _ m => by
  cases m with
  | head => exact h
  | tail _ m => exact t _ m

/-! ## The sine and the cosine together

`as_if_sincosf_cr(x, out_s, out_c)` writes its two results to memory. -/

/-- `a` is one of the 4 bytes at `p` or at `q`. -/
def output (p q : W64) (a : ℕ) : Bool := span p.toNat 4 a || span q.toNat 4 a

/-- The state without the permission to use the 4 bytes at `p` and at `q`. -/
def hide (p q : W64) (s : State) : State :=
  { s with rd := fun a => s.rd a && !output p q a, wr := fun a => s.wr a && !output p q a }

/-- The code at `c.id` gets a float in the low half of the register `r` and two addresses `p` and
`q`, in the registers `rp` and `rq`, of 4 bytes that can be read and written. The program, the stack
frame and the return address are elsewhere: this is `Ready` for the state without these bytes. Then
it comes back with a `Correct` cosine at `q` and, if the two places do not overlap, a `Correct` sine
at `p`. `Returned` says that nothing else has changed. -/
def Sincos32 (A : Abi) (P : List Chunk) (E : Env) (c : Call) (r rp rq : ℕ) : Prop :=
  ∀ s, s.pc = E.base + BitVec.ofNat 64 c.id →
    allowed (fun a => s.rd a && s.wr a) (s.reg rp).toNat 4 = true →
    allowed (fun a => s.rd a && s.wr a) (s.reg rq).toNat 4 = true →
    Ready A P E c.frame (hide (s.reg rp) (s.reg rq) s) →
    Reach A.dec E (fun t => ∃ a b : W,
      Returned A c (hide (s.reg rp) (s.reg rq) s) (hide (s.reg rp) (s.reg rq) t) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧
      Spec32.sinf.Correct (lo (s.reg r)) a ∧ Spec32.cosf.Correct (lo (s.reg r)) b ∧
      t.mem.read (s.reg rq).toNat 4 = b.toNat ∧
      (Apart (s.reg rp).toNat 4 (s.reg rq).toNat 4 → t.mem.read (s.reg rp).toNat 4 = a.toNat)) s

/-- The function `c` of the x86-64 image is right for the float in `xmm0` and the addresses in `rdi`
and `rsi`. -/
def X86Sincos32 (c : Call) : Prop :=
  ∀ E : Env, Sincos32 X64.abi [X64.text32, X64.rodata32] E c 16 7 6

/-- The function `c` of the AArch64 image is right for the float in `s0` and the addresses in `x0`
and `x1`. -/
def Arm64Sincos32 (c : Call) : Prop :=
  ∀ E : Env, Sincos32 A64.abi [A64.text32, A64.rodata32] E c 32 0 1

/-- The outputs as a heap. -/
def outputs (p q : W64) (s : State) : Heap where
  mem := fun a => cond (output p q a) (s.mem a) 0#8
  rd := output p q
  wr := output p q
  live := fun _ => none
  out := fun a e => by rw [e]; rfl
  sub := fun _ e => e

theorem usable {f : ℕ → Bool} {p a : ℕ} (h : allowed f p 4 = true) (m : span p 4 a = true) :
    f a = true := by
  rw [span_iff] at m
  exact (allowed_iff_range.1 h).2 a m.1 m.2

theorem word_of_fill {h : Heap} {R : Rest} {t : State} {p : ℕ} (i : h.In R t)
    (a : h.Array 4 p 1 true) {v : W} (e : h.words 4 p 1 = [up v]) : t.mem.read p 4 = v.toNat := by
  have g := Heap.words_getD (h := h) (k := 4) (p := p) (n := 1) (i := 0) Nat.zero_lt_one
  rw [e, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at g
  have same : t.mem.read p 4 = h.mem.read p 4 := Mem.read_congr fun j lt =>
    i.mem _ (h.sub _ (a.ok _ (span_iff.2 ⟨Nat.le_add_right p j, by omega⟩)))
  have small : h.mem.read p 4 < 2^64 := Mem.read_lt_word h.mem p (by decide)
  have g := congrArg BitVec.toNat g
  rw [toNat_up, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at g
  exact same.trans g.symm

theorem sincos32 {A : Abi} {P : List Chunk} {E : Env} {c : Call} {r rp rq : ℕ}
    (args : c.args = [(r, .half), (rp, .word), (rq, .word)])
    (fn : Transforms A P E (fun _ => False) (E.base + BitVec.ofNat 64 (Sincos.callee c).call.id)
      (Sincos.callee c).call (Sincos.callee c).pre (Sincos.callee c).post) :
    Sincos32 A P E c r rp rq := by
  intro s pc hp hq ready
  generalize ep : s.reg rp = p at *
  generalize eq : s.reg rq = q at *
  have both : ∀ a, output p q a = true → s.rd a = true ∧ s.wr a = true := fun a e => by
    rw [← Bool.and_eq_true]
    exact (Bool.or_eq_true _ _ ▸ e).elim (usable hp) (usable hq)
  let R : Rest := ⟨(hide p q s).rd, (hide p q s).wr, s.live⟩
  have there : (outputs p q s).In R s := {
    mem := fun a e => by
      change output p q a = true at e
      change _ = cond _ _ _
      rw [e]; rfl
    rd := fun a => by
      change s.rd a = ((s.rd a && !output p q a) || output p q a)
      cases e : output p q a with
      | false => simp
      | true => rw [(both a e).1]; rfl
    wr := fun a => by
      change s.wr a = ((s.wr a && !output p q a) || output p q a)
      cases e : output p q a with
      | false => simp
      | true => rw [(both a e).2]; rfl
    live := fun _ => rfl
    apart := fun a e => by
      change output p q a = true at e
      change (s.rd a && !output p q a) = false
      rw [e, Bool.not_true, Bool.and_false]
    old := fun _ e => nomatch e }
  have ap : (outputs p q s).Array 4 p.toNat 1 true :=
    ⟨(allowed_iff_range.1 hp).1, fun a m => Bool.or_eq_true_iff.2 (.inl m)⟩
  have aq : (outputs p q s).Array 4 q.toNat 1 true :=
    ⟨(allowed_iff_range.1 hq).1, fun a m => Bool.or_eq_true_iff.2 (.inr m)⟩
  have regs : Args s (Sincos.callee c).call.args [s.reg r, p, q] := by
    change Args s c.args _
    rw [args]; exact ⟨rfl, ep, eq, trivial⟩
  refine (fn s [s.reg r, p, q] R (outputs p q s) pc ready regs there ⟨ap, aq⟩).mono fun t g => ?_
  obtain ⟨vs, h', back, i, -, -, post⟩ := g.resolve_left id
  obtain ⟨-, a, b, ha, hb, rfl⟩ := id post
  have rd : t.rd = s.rd := funext fun a => (i.rd a).trans (there.rd a).symm
  have wr : t.wr = s.wr := funext fun a => (i.wr a).trans (there.wr a).symm
  have hidden : hide p q t = R.of t := by
    have live : t.live = s.live := funext fun a => (i.live a).trans (there.live a).symm
    unfold hide Rest.of
    rw [rd, wr, live]; rfl
  refine ⟨a, b, ?_, rd, wr, ⟨_, ?_, Spec32.sinf_holds _⟩, ⟨_, ?_, Spec32.cosf_holds _⟩,
    word_of_fill i aq.fill.fill ?_, fun o => ?_⟩
  · rw [hidden]
    exact ⟨back.back, back.pc, back.sp, back.keep, back.mem, back.rd, back.wr, back.live, back.ctl⟩
  · have e : Alike (lo (up a)) (lo (up _)) := ha
    rwa [Sym.lo_up, Sym.lo_up] at e
  · have e : Alike (lo (up b)) (lo (up _)) := hb
    rwa [Sym.lo_up, Sym.lo_up] at e
  · exact Heap.words_fill (l := [up b]) aq.fill fun y m => by
      rw [List.mem_singleton.1 m, toNat_up]; exact b.isLt
  · refine word_of_fill i ap.fill.fill ?_
    rw [Heap.words_fill_apart (l := [up b]) o]
    exact Heap.words_fill (l := [up a]) ap fun y m => by
      rw [List.mem_singleton.1 m, toNat_up]; exact a.isLt

theorem x86Sincos32 {c : Call} (args : c.args = [(16, .half), (7, .word), (6, .word)])
    (fn : ∀ {E Ab}, X64.HFn32 E Ab (Sincos.callee c)) : X86Sincos32 c :=
  fun _ => sincos32 args fn

theorem arm64Sincos32 {c : Call} (args : c.args = [(32, .half), (0, .word), (1, .word)])
    (fn : ∀ {E Ab}, A64.HFn32 E Ab (Sincos.callee c)) : Arm64Sincos32 c :=
  fun _ => sincos32 args fn

/-! ## The states exist -/

/-- A state right before the call `c` of the x86-64 image with these words in its argument
registers. MXCSR has its value at the start of a process. -/
theorem X64.exists_state32 (c : Call) (args : List W64) (hc : Call.plain X64.abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      Ready X64.abi [X64.text32, X64.rodata32] E c.frame s ∧ Args s c.args args ∧
      s.ctl = 0x1f80#64 := by
  simp only [Call.plain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at hc
  obtain ⟨E, s, pc, ready, hr, ctl, -⟩ := exists_ready X64.abi [X64.text32, X64.rodata32]
    0x100000 c.id c.frame (2^32) 0x1f80#64 (argRegs c.args args) (by decide +kernel)
    (by decide +kernel) (by omega) (by decide)
    X64.plain.mod X64.plain.unit X64.plain.page (fun _ e => by cases e; decide)
    fun l e => ⟨X64.plain.link l e, argRegs_other fun p m n => (hc.1.2 p m).2 (n ▸ e)⟩
  exact ⟨E, s, pc, ready, argRegs_args hc.1.1 len fun p m => hr p.1 (hc.1.2 p m).1, ctl⟩

/-- The same for the AArch64 image. FPCR is 0 at the start of a process. -/
theorem A64.exists_state32 (c : Call) (args : List W64) (hc : Call.plain A64.abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      Ready A64.abi [A64.text32, A64.rodata32] E c.frame s ∧ Args s c.args args ∧
      s.ctl = 0#64 := by
  simp only [Call.plain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at hc
  obtain ⟨E, s, pc, ready, hr, ctl, -⟩ := exists_ready A64.abi [A64.text32, A64.rodata32]
    0x100000 c.id c.frame (2^32) 0#64 (argRegs c.args args) (by decide +kernel) (by decide +kernel)
    (by omega) (by decide)
    A64.plain.mod A64.plain.unit A64.plain.page (fun _ e => by cases e; decide)
    fun l e => ⟨A64.plain.link l e, argRegs_other fun p m n => (hc.1.2 p m).2 (n ▸ e)⟩
  exact ⟨E, s, pc, ready, argRegs_args hc.1.1 len fun p m => hr p.1 (hc.1.2 p m).1, ctl⟩

/-- A state as `Sincos32` asks for it, with any word `x` and two places that do not overlap. -/
theorem exists_sincos32 (A : Abi) (P : List Chunk) (c : Call) (r rp rq : ℕ) (x ctl : W64)
    (hP : separate 0x100000 P = true) (hm : A.mode ctl = true) (mod : A.mod < 16)
    (unit : A.unit = 16) (frame : c.frame ≤ 2^32) (hr : r ≠ A.sp ∧ r ≠ rp ∧ r ≠ rq)
    (hp : rp ≠ A.sp ∧ rp ≠ rq) (hq : rq ≠ A.sp) (page : 0x100000 % A.page = 0)
    (step : 0x10000000004 % A.step = 0) (high : ∀ t, A.top = some t → 0x10000000004 < t)
    (link : ∀ l, A.link = some l → l ≠ A.sp ∧ l ≠ r ∧ l ≠ rp) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      allowed (fun a => s.rd a && s.wr a) (s.reg rp).toNat 4 = true ∧
      allowed (fun a => s.rd a && s.wr a) (s.reg rq).toNat 4 = true ∧
      Ready A P E c.frame (hide (s.reg rp) (s.reg rq) s) ∧
      Apart (s.reg rp).toNat 4 (s.reg rq).toNat 4 ∧ s.reg r = x ∧ s.ctl = ctl := by
  obtain ⟨E, s, pc, ready, -, rfl, hb, -⟩ := exists_ready A P 0x100000 c.id c.frame (2^32) ctl
    (fun _ => 0#64) hP hm (by omega) (by decide) mod unit page
    (fun t e => by have := high t e; omega) fun l e => ⟨(link l e).1, rfl⟩
  let t : State := { s with
    reg := fun k => if k = A.sp then BitVec.ofNat 64 (2^36 + A.mod) else if k = r then x else
      if k = rp then 0x10000000000#64 else 0x10000000004#64
    mem := fun a => if a < 0x200000 then s.mem a else 0#8
    rd := fun _ => true
    wr := fun a => decide (0x200000 ≤ a) }
  have tp : t.reg rp = 0x10000000000#64 := by
    simp only [t, ite_eq_right hp.1, ite_eq_right hr.2.1.symm, ite_true]
  have tq : t.reg rq = 0x10000000004#64 := by
    simp only [t, ite_eq_right hq, ite_eq_right hr.2.2.symm, ite_eq_right hp.2.symm]
  have tr : t.reg r = x := by simp only [t, ite_eq_right hr.1, ite_true]
  have sp : (t.reg A.sp).toNat = 2^36 + A.mod := by
    simp only [t, ite_true]; rw [BitVec.toNat_ofNat]; omega
  have base : E.base.toNat = 0x100000 := by rw [hb]; rfl
  have low : ∀ a, a < 2^40 → output 0x10000000000#64 0x10000000004#64 a = false := fun a lt =>
    Bool.or_eq_false_iff.2 ⟨span_not.2 (.inl lt), span_not.2 (.inl (Nat.lt_add_right 4 lt))⟩
  refine ⟨E, t, pc, ?_, ?_, ?_, ?_, tr, rfl⟩
  · rw [tp]
    exact allowed_iff_range.2 ⟨by decide, fun a l _ => decide_eq_true (le_trans (by decide) l)⟩
  · rw [tq]
    exact allowed_iff_range.2 ⟨by decide, fun a l _ => decide_eq_true (le_trans (by decide) l)⟩
  · rw [tp, tq]
    exact {
      program := fun k m => by
        have room := separate_room hP k m
        have l := ready.program k m
        refine ⟨l.size, l.room, fun i _ u => ?_, fun i _ u => ?_, fun i lo u => ?_⟩
        · change (true && !output _ _ _) = true
          rw [low _ (by omega)]; rfl
        · change (decide _ && _) = false
          rw [decide_eq_false (by omega), Bool.false_and]
        · refine Eq.trans ?_ (l.byte i lo u)
          exact congrArg BitVec.toNat (ite_eq_left (by omega) :
            (if E.base.toNat + i < 0x200000 then s.mem (E.base.toNat + i) else 0#8) = _)
      place := ready.place
      top := ready.top
      env := ready.env
      mode := ready.mode
      align := by change (t.reg A.sp).toNat % A.unit = A.mod; rw [sp, unit]; omega
      room := by change c.frame ≤ (t.reg A.sp).toNat; rw [sp]; omega
      stack := fun a l u => by
        change (t.reg A.sp).toNat - c.frame ≤ a at l
        change a < (t.reg A.sp).toNat at u
        rw [sp] at l u
        change (decide _ && !output _ _ _) = true
        rw [low _ (by omega), decide_eq_true (by omega)]; rfl
      sub := fun a e => by
        change (decide _ && !output _ _ _) = true at e
        exact (Bool.and_eq_true_iff.1 e).2
      back := fun _ => allowed_iff_range.2 ⟨by change (t.reg A.sp).toNat + 8 ≤ _; rw [sp]; omega,
        fun a _ u => by
          change a < (t.reg A.sp).toNat + 8 at u
          rw [sp] at u
          change (true && !output _ _ _) = true
          rw [low _ (by omega)]; rfl⟩
      goes := by
        change A.goes (A.back t)
        unfold Abi.back
        split
        · rename_i l e
          have : t.reg l = 0x10000000004#64 := by
            simp only [t, ite_eq_right (link l e).1, ite_eq_right (link l e).2.1,
              ite_eq_right (link l e).2.2]
          rw [this]; exact ⟨step, high⟩
        · have z : Mem.read t.mem (t.reg A.sp).toNat 8 = Mem.read (fun _ => 0#8) 0 8 := by
            rw [sp]
            exact Mem.read_congr_at fun i _ => ite_eq_right (by omega)
          rw [z]
          exact ⟨Nat.zero_mod _, fun t e => Nat.lt_of_le_of_lt (Nat.zero_le _) (high t e)⟩ }
  · rw [tp, tq]; exact .inl (by decide)

example (x : W64) := exists_sincos32 X64.abi [X64.text32, X64.rodata32]
  X86.Calls32.as_if_sincosf_cr 16 7 6 x 0x1f80#64 (by decide +kernel) (by decide +kernel)
  (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (fun _ e => by cases e; decide) (fun _ e => by cases e)
example (x : W64) := exists_sincos32 A64.abi [A64.text32, A64.rodata32]
  AArch64.Calls32.as_if_sincosf_cr 32 0 1 x 0#64 (by decide +kernel) (by decide +kernel) (by decide)
  rfl (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (fun _ e => by cases e; decide) (fun _ e => by cases e; decide)

end AsIfReal.Machine
