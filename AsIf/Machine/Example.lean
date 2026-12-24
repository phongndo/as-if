import AsIf.Machine.Library
import AsIf.Machine.Link

/-!
The hypotheses of the contracts can be met: for every program whose chunks do not overlap there is a
machine with the program in memory, a stack, and any values in the other registers. So a theorem
that starts with `Ready` is about something. Each of these machines has a C library that satisfies
`Library`: all outcomes that the contracts allow. `calloc` can return 0 there, and it can return a
new block if one is free (`calloc_zero`, `calloc_new`). The program can read only its own bytes and
its stack at the start, so there are free blocks: `X64.calloc_block` and `A64.calloc_block` say that
a call can return one.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- The chunks are span of the first `size` bytes and do not overlap. The kernel checks it. -/
def separate (size : Nat) : List Chunk → Bool
  | [] => true
  | c::cs => Nat.ble (c.off + c.size) size &&
      (cs.all fun d => Nat.ble (c.off + c.size) d.off || Nat.ble (d.off + d.size) c.off) &&
      separate size cs

/-- The byte `a` of the program. -/
def imageByte : List Chunk → Nat → Nat
  | [], _ => 0
  | c::cs, a => cond (Nat.ble c.off a && Nat.blt a (c.off + c.size)) (c.byte a) (imageByte cs a)

theorem imageByte_eq {size : Nat} : ∀ {P : List Chunk}, separate size P = true → ∀ c ∈ P, ∀ a,
    c.off ≤ a → a < c.off + c.size → imageByte P a = c.byte a
  | c::cs, h, d, m, a, l, u => by
    simp only [separate, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    cases m with
    | head =>
      have : (Nat.ble c.off a && Nat.blt a (c.off + c.size)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
      simp only [imageByte, this, Bool.cond_true]
    | tail _ m =>
      have o := h.1.2 d m
      have : (Nat.ble c.off a && Nat.blt a (c.off + c.size)) = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
      simp only [imageByte, this, Bool.cond_false]
      exact imageByte_eq h.2 d m a l u

theorem separate_room {size : Nat} : ∀ {P : List Chunk}, separate size P = true → ∀ c ∈ P,
    c.off + c.size ≤ size
  | c::cs, h, d, m => by
    simp only [separate, Bool.and_eq_true, Nat.ble_eq] at h
    cases m with
    | head => exact h.1.1
    | tail _ m => exact separate_room h.2 d m

theorem imageByte_out {size a : Nat} (le : size ≤ a) : ∀ {P : List Chunk}, separate size P = true →
    imageByte P a = 0
  | [], _ => rfl
  | c::cs, h => by
    simp only [separate, Bool.and_eq_true, Nat.ble_eq] at h
    have : (Nat.ble c.off a && Nat.blt a (c.off + c.size)) = false := by
      rw [Bool.eq_false_iff]
      simp only [ne_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
    simp only [imageByte, this, Bool.cond_false]
    exact imageByte_out le h.2

theorem byte_lt (c : Chunk) (i : Nat) : c.byte i < 256 := Nat.mod_lt _ (by decide)

/-- The machine at the first instruction of the function at `entry`: the program is at `0x100000`,
and the stack pointer is `16 * top + A.mod`, above all the program. Only the program and the stack
can be read, and no block is allocated. The return address is 0. The control word is any that the
processor `A` asks for. -/
theorem exists_ready (A : Abi) (P : List Chunk) (size entry frame top : Nat) (ctl : W64)
    (regs : Nat → W64) (hP : separate size P = true) (hm : A.mode ctl = true)
    (hf : 0x100000 + size + frame ≤ 16 * top) (ht : 16 * top < 2^40) (mod : A.mod < 16)
    (unit : A.unit = 16) (page : 0x100000 % A.page = 0)
    (high : ∀ t, A.top = some t → 0x100000 + size ≤ t)
    (link : ∀ l, A.link = some l → l ≠ A.sp ∧ regs l = 0#64) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 entry ∧ Ready A P E frame s ∧
      (∀ r, r ≠ A.sp → s.reg r = regs r) ∧ s.ctl = ctl ∧ E.base = 0x100000#64 ∧ E.size = size ∧
      (∀ a, 2^41 ≤ a → s.rd a = false) ∧ ∀ a, s.live a = none := by
  refine ⟨{
      base := 0x100000#64, size := size, mode := A.mode, nan1 := fun _ _ a => a,
      nan2 := fun _ _ a _ => a, nan3 := fun _ _ a _ _ => a, junk := fun _ _ => 0#64,
      ext := fun _ _ _ => False }, {
      reg := fun r => if r = A.sp then BitVec.ofNat 64 (16 * top + A.mod) else regs r
      mem := fun a => BitVec.ofNat 8 (imageByte P (a - 0x100000))
      rd := fun a => decide (0x100000 ≤ a ∧ a < 16 * top + A.mod + 8)
      wr := fun a => decide (0x100000 + size ≤ a ∧ a < 16 * top + A.mod + 8)
      pc := 0x100000#64 + BitVec.ofNat 64 entry, ctl := ctl, tick := 0 },
    rfl, ?_, ?_, rfl, rfl, rfl, fun a _ => decide_eq_false (by omega), fun _ => rfl⟩
  · have sp : (BitVec.ofNat 64 (16 * top + A.mod)).toNat = 16 * top + A.mod := by
      rw [BitVec.toNat_ofNat]; omega
    have base : (0x100000#64).toNat = 0x100000 := rfl
    exact {
      program := fun c m => {
        size := separate_room hP c m
        room := fun _ => by have := separate_room hP c m; dsimp only; rw [base]; omega
        rd := fun i _ u => by
          have := separate_room hP c m
          dsimp only; rw [base, decide_eq_true_eq]; omega
        wr := fun i _ u => by
          have := separate_room hP c m
          dsimp only; rw [base, decide_eq_false_iff_not]; omega
        byte := fun i l u => by
          dsimp only
          rw [base, Nat.add_sub_cancel_left, imageByte_eq hP c m i l u, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (byte_lt c i) }
      place := page
      top := high
      env := rfl
      mode := hm
      align := by simp only [ite_true, sp, unit]; omega
      room := by simp only [ite_true, sp]; omega
      stack := fun a l u => by
        simp only [ite_true, sp] at l u
        exact decide_eq_true (by omega)
      sub := fun a w => by
        have w := of_decide_eq_true w
        exact decide_eq_true (by omega)
      back := fun _ => allowed_iff.2 ⟨by simp only [ite_true, sp]; omega, fun i u => by
        simp only [ite_true, sp]; exact decide_eq_true (by omega)⟩
      goes := by
        have z : ∀ {a : W64}, a = 0#64 → A.goes a := by
          rintro _ rfl
          exact ⟨Nat.zero_mod _, fun t e => by have := high t e; show 0 < t; omega⟩
        refine z ?_
        unfold Abi.back
        split
        · rename_i l hl
          simp only [ite_eq_right (link l hl).1, (link l hl).2]
        · simp only [ite_true, sp]
          have e : Mem.read (fun a => BitVec.ofNat 8 (imageByte P (a - 0x100000)))
              (16 * top + A.mod) 8 = Mem.read (fun _ => 0#8) 0 8 :=
            Mem.read_congr_at fun i _ => by
              show BitVec.ofNat 8 (imageByte P _) = 0#8
              rw [imageByte_out (by omega) hP]
          exact congrArg _ e }
  · intro r h
    simp only [ite_eq_right h]

/-! ## The C library -/

variable {A : Abi} {P : List Chunk} {E E' : Env} {s t : State} {c : Call}

/-- `Ready` does not depend on the imported functions. -/
theorem Ready.other {frame : Nat} (hb : E'.base = E.base) (hs : E'.size = E.size)
    (hm : E'.mode = E.mode) (h : Ready A P E frame s) : Ready A P E' frame s where
  program := fun c m => by
    have l := h.program c m
    exact ⟨hs ▸ l.size, hb ▸ l.room, hb ▸ l.rd, hb ▸ l.wr, hb ▸ l.byte⟩
  place := hb ▸ h.place
  top := hb ▸ hs ▸ h.top
  env := hm.trans h.env
  mode := hm ▸ h.mode
  align := h.align
  room := h.room
  stack := h.stack
  sub := h.sub
  back := h.back
  goes := h.goes

/-- The state after a return with `v` in the register `r`, and `u` in its place in memory. -/
def after (A : Abi) (s : State) (r : Nat) (v : W64) (u : State) : State :=
  { u with
    reg := fun q => if q = A.sp then A.popped s else if q = r then v else s.reg q
    pc := A.back s, ctl := s.ctl }

theorem after_returned {R : Rest} {r : Nat} {v : W64} {u : State} (hb : c.back = true)
    (hsp : A.sp ∉ c.keep) (hr : r ∉ c.keep) (mem : ∀ a, R.rd a = true → u.mem a = s.mem a) :
    Returned A c (R.of s) (R.of (after A s r v u)) where
  back := hb
  pc := rfl
  sp := by
    show (if A.sp = A.sp then A.popped s else _) = _
    rw [ite_eq_left rfl]; rfl
  keep := fun q m => by
    show (if q = A.sp then _ else if q = r then v else s.reg q) = s.reg q
    rw [ite_eq_right (show q ≠ A.sp from fun e => hsp (e ▸ m)),
      ite_eq_right (show q ≠ r from fun e => hr (e ▸ m))]
  mem := fun a h _ => mem a h
  rd := rfl
  wr := rfl
  live := rfl
  ctl := rfl

/-- `calloc` as a program calls it: two words, and a word in the register `r`. -/
structure CallocCall (A : Abi) (c : Call) (r r1 r2 : Nat) : Prop where
  args : c.args = [(r1, .word), (r2, .word)]
  res : c.res = [(r, .word, 64)]
  back : c.back = true
  sp : A.sp ∉ c.keep
  keep : r ∉ c.keep
  ne : r ≠ A.sp

/-- `free` as a program calls it: a word and no result. The register `r` has any value after it. -/
structure FreeCall (A : Abi) (c : Call) (r r1 : Nat) : Prop where
  args : c.args = [(r1, .word)]
  res : c.res = []
  back : c.back = true
  sp : A.sp ∉ c.keep
  keep : r ∉ c.keep

theorem args_two {l : List (Nat × Tag)} {r1 r2 : Nat} {args : List W64}
    (e : l = [(r1, .word), (r2, .word)]) (h : Args s l args) : args = [s.reg r1, s.reg r2] := by
  subst e
  match args, h with
  | [_, _], ⟨rfl, rfl, _⟩ => rfl

theorem args_one {l : List (Nat × Tag)} {r1 : Nat} {args : List W64}
    (e : l = [(r1, .word)]) (h : Args s l args) : args = [s.reg r1] := by
  subst e
  match args, h with
  | [_], ⟨rfl, _⟩ => rfl

theorem after_result {r : Nat} {v : W64} {u : State} {k : CallocCall A c r r1 r2} :
    [v].length = c.res.length ∧ Results (after A s r v u) ([v].getD · 0#64) 0 c.res := by
  rw [k.res]
  refine ⟨rfl, ?_, v.isLt, trivial⟩
  show (if r = A.sp then _ else if r = r then v else s.reg r) = v
  rw [ite_eq_right k.ne, ite_eq_left rfl]

/-- `calloc` may find no memory. -/
theorem calloc_zero {r r1 r2 : Nat} (k : CallocCall A c r r1 r2) (s : State) :
    Obeys A P E c (fun _ _ => True) callocPost s (after A s r 0#64 s) := by
  intro args R h _ _ i _
  have ⟨len, res⟩ := after_result (k := k) (s := s) (v := 0#64) (u := s)
  exact ⟨[0#64], h, after_returned k.back k.sp k.keep fun _ _ => rfl,
    ⟨i.mem, i.rd, i.wr, i.live, i.apart, i.old⟩, len, res, .inl ⟨rfl, rfl⟩⟩

/-- The memory with a new block of `n` zeros at `p`. -/
def withBlock (s : State) (p n : Nat) : State :=
  { s with
    mem := fun a => cond (span p n a) 0#8 (s.mem a)
    rd := fun a => span p n a || s.rd a
    wr := fun a => span p n a || s.wr a
    live := fun q => cond (Nat.beq q p) (some n) (s.live q) }

/-- `calloc` may return each block that is free. -/
theorem calloc_new {r r1 r2 : Nat} (k : CallocCall A c r r1 r2) (s : State) (p : W64) (n : Nat)
    (hn : n = (s.reg r1).toNat * (s.reg r2).toNat) (p0 : p ≠ 0#64) (room : p.toNat + n ≤ 2^64)
    (unread : ∀ a, span p.toNat n a = true → s.rd a = false) (new : s.live p.toNat = none) :
    Obeys A P E c (fun _ _ => True) callocPost s (after A s r p (withBlock s p.toNat n)) := by
  intro args R h _ ha i _
  have ⟨len, res⟩ := after_result (k := k) (s := s) (v := p) (u := withBlock s p.toNat n)
  have out (a : Nat) (m : span p.toNat n a = true) : R.rd a = false ∧ h.rd a = false := by
    have := unread a m
    rw [i.rd, Bool.or_eq_false_iff] at this
    exact this
  have old : h.live p.toNat = none ∧ R.live p.toNat = none := by
    have := new
    rw [i.live, Option.or_eq_none_iff] at this
    exact this
  refine ⟨[p], h.alloc p.toNat n, after_returned k.back k.sp k.keep fun a e => ?_, ?_, len, res,
    .inr ⟨p, p0, rfl, ?_⟩⟩
  · show cond (span p.toNat n a) _ _ = _
    cases m : span p.toNat n a with
    | false => rfl
    | true => rw [(out a m).1] at e; cases e
  · constructor
    · intro a e
      show cond (span p.toNat n a) _ _ = cond (span p.toNat n a) _ _
      cases m : span p.toNat n a with
      | true => rfl
      | false =>
        have e : (span p.toNat n a || h.rd a) = true := e
        rw [m] at e
        exact i.mem a e
    · intro a
      show (span p.toNat n a || s.rd a) = (R.rd a || (span p.toNat n a || h.rd a))
      rw [i.rd]
      cases span p.toNat n a <;> cases R.rd a <;> rfl
    · intro a
      show (span p.toNat n a || s.wr a) = (R.wr a || (span p.toNat n a || h.wr a))
      rw [i.wr]
      cases span p.toNat n a <;> cases R.wr a <;> rfl
    · intro q
      show cond (Nat.beq q p.toNat) _ _ = Option.or (cond (Nat.beq q p.toNat) _ _) _
      cases Nat.beq q p.toNat with
      | true => rfl
      | false => exact i.live q
    · intro a e
      have e : (span p.toNat n a || h.rd a) = true := e
      cases m : span p.toNat n a with
      | true => exact (out a m).1
      | false => rw [m] at e; exact i.apart a e
    · intro q e
      have e : (cond (Nat.beq q p.toNat) (some n) (h.live q)).isSome = true := e
      cases m : Nat.beq q p.toNat with
      | true => rw [Nat.eq_of_beq_eq_true m]; exact old.2
      | false => rw [m] at e; exact i.old q e
  · rw [args_two k.args ha]
    subst hn
    exact ⟨room, ⟨old.1, fun a m => (out a m).2⟩, rfl⟩

/-- The memory without the block at `p`. -/
def without (s : State) (p : W64) : State :=
  let n := (s.live p.toNat).getD 0
  cond (p == 0#64) s { s with
    rd := fun a => !span p.toNat n a && s.rd a
    wr := fun a => !span p.toNat n a && s.wr a
    live := fun q => cond (Nat.beq q p.toNat) none (s.live q) }

/-- `free` has an outcome for 0 and for each block of the heap. -/
theorem free_block {r r1 : Nat} (k : FreeCall A c r r1) (s : State) (v : W64) :
    Obeys A P E c freePre freePost s (after A s r v (without s (s.reg r1))) := by
  intro args R h ready ha i pre
  cases args_one k.args ha
  have res : ([] : List W64).length = c.res.length ∧
      Results (after A s r v (without s (s.reg r1))) (([] : List W64).getD · 0#64) 0 c.res := by
    rw [k.res]; exact ⟨rfl, trivial⟩
  have mem : (without s (s.reg r1)).mem = s.mem := by
    unfold without; cases s.reg r1 == 0#64 <;> rfl
  refine ⟨[], _, after_returned k.back k.sp k.keep fun a _ => congrFun mem a, ?_, res.1, res.2, rfl,
    rfl⟩
  show Heap.In (cond (s.reg r1 == 0#64) h
    (h.free (s.reg r1).toNat ((h.live (s.reg r1).toNat).getD 0))) R _
  have pre : s.reg r1 = 0#64 ∨ ∃ n, h.live (s.reg r1).toNat = some n ∧
    ∀ a, span (s.reg r1).toNat n a = true → h.rd a = true := pre
  unfold without
  generalize s.reg r1 = p at pre ⊢
  cases z : p == 0#64 with
  | true => exact ⟨i.mem, i.rd, i.wr, i.live, i.apart, i.old⟩
  | false =>
    obtain e | ⟨n, live, own⟩ := pre
    · rw [e] at z; cases z
    have live' : s.live p.toNat = some n := by rw [i.live, live]; rfl
    rw [live, live']
    have rest (a : Nat) (m : span p.toNat n a = true) : R.rd a = false ∧ R.wr a = false := by
      have e := i.apart a (own a m)
      refine ⟨e, ?_⟩
      cases w : R.wr a with
      | false => rfl
      | true =>
        have e' : R.rd a = true := ready.sub a w
        rw [e] at e'; cases e'
    constructor
    · intro a e
      have e : (!span p.toNat n a && h.rd a) = true := e
      show s.mem a = cond (span p.toNat n a) _ _
      cases m : span p.toNat n a with
      | true => rw [m] at e; cases e
      | false => rw [m] at e; exact i.mem a e
    · intro a
      show (!span p.toNat n a && s.rd a) = (R.rd a || (!span p.toNat n a && h.rd a))
      rw [i.rd]
      cases m : span p.toNat n a with
      | true => rw [(rest a m).1]; rfl
      | false => rfl
    · intro a
      show (!span p.toNat n a && s.wr a) = (R.wr a || (!span p.toNat n a && h.wr a))
      rw [i.wr]
      cases m : span p.toNat n a with
      | true => rw [(rest a m).2]; rfl
      | false => rfl
    · intro q
      show cond (Nat.beq q p.toNat) _ _ = Option.or (cond (Nat.beq q p.toNat) _ _) _
      cases m : Nat.beq q p.toNat with
      | true => rw [Nat.eq_of_beq_eq_true m, i.old _ (by rw [live]; rfl)]; rfl
      | false => exact i.live q
    · intro a e
      have e : (!span p.toNat n a && h.rd a) = true := e
      rw [Bool.and_eq_true] at e
      exact i.apart a e.2
    · intro q e
      have e : (cond (Nat.beq q p.toNat) none (h.live q)).isSome = true := e
      cases m : Nat.beq q p.toNat with
      | true => rw [m] at e; cases e
      | false => rw [m] at e; exact i.old q e

/-- For every machine there is one that differs only in the imported functions and has this library:
at the addresses `m`, `f` and `a`, if the processor can go to them and `m` and `f` are outside of
the program. A call of `calloc` there may return each free block. -/
theorem exists_library (E : Env) (l : Lib) {m f a : W64} {r r1 r2 r' r3 : Nat}
    (hc : CallocCall A l.calloc r r1 r2) (hf : FreeCall A l.free r' r3) (ne : m ≠ f)
    (hm : E.size ≤ (m - E.base).toNat) (ho : E.size ≤ (f - E.base).toNat)
    (gm : A.goes m) (gf : A.goes f) (ga : A.goes a) :
    ∃ E' : Env, E'.base = E.base ∧ E'.size = E.size ∧ E'.mode = E.mode ∧
      Library A P E' (fun s => s.pc = a) l m f a ∧
      ∀ s p, p ≠ 0#64 → p.toNat + (s.reg r1).toNat * (s.reg r2).toNat ≤ 2^64 →
        (∀ a, span p.toNat ((s.reg r1).toNat * (s.reg r2).toNat) a = true → s.rd a = false) →
        s.live p.toNat = none → E'.ext m s
          (after A s r p (withBlock s p.toNat ((s.reg r1).toNat * (s.reg r2).toNat))) := by
  let E' : Env := { E with
    ext := fun p s t => p = m ∧ Obeys A P E l.calloc (fun _ _ => True) callocPost s t ∨
      p = f ∧ Obeys A P E l.free freePre freePost s t }
  have obeys {c : Call} {pre : List W64 → Heap → Prop}
      {post : List W64 → Heap → List W64 → Heap → Prop} {s t : State}
      (h : Obeys A P E c pre post s t) : Obeys A P E' c pre post s t :=
    fun args R h' ready => h args R h' (ready.other (E := E') (E' := E) rfl rfl rfl)
  refine ⟨E', rfl, rfl, rfl, ⟨⟨hm, gm, ?_, ?_⟩, ⟨ho, gf, ?_, ?_⟩, ga, fun _ e => e⟩,
    fun s p p0 room unread new => .inl ⟨rfl, calloc_new hc s p _ rfl p0 room unread new⟩⟩
  · exact fun s _ _ _ _ _ _ _ _ => ⟨_, .inl ⟨rfl, calloc_zero hc s⟩⟩
  · exact fun s t _ e => e.elim (fun e => obeys e.2) fun e => absurd e.1 ne
  · exact fun s _ _ _ _ _ _ _ _ => ⟨_, .inr ⟨rfl, free_block hf s 0#64⟩⟩
  · exact fun s t _ e => e.elim (fun e => absurd e.1.symm ne) fun e => obeys e.2

/-! ## The two images -/

/-- Registers with these arguments. -/
def argRegs : List (Nat × Tag) → List W64 → Nat → W64
  | (q, _)::rs, a::as, r => cond (Nat.beq r q) a (argRegs rs as r)
  | _, _, _ => 0#64

theorem argRegs_args : ∀ {rs : List (Nat × Tag)} {args : List W64}, (rs.map (·.1)).Nodup →
    args.length = rs.length → (∀ p ∈ rs, s.reg p.1 = argRegs rs args p.1) → Args s rs args
  | [], [], _, _, _ => trivial
  | (q, t)::rs, a::as, d, e, h => by
    rw [List.map_cons, List.nodup_cons] at d
    have first := h (q, t) List.mem_cons_self
    simp only [argRegs, Nat.beq_refl, Bool.cond_true] at first
    refine ⟨by rw [first]; exact Tag.Same.refl t a, argRegs_args d.2 (Nat.succ.inj e) fun p m => ?_⟩
    have ne : p.1 ≠ q := fun e => d.1 (e ▸ List.mem_map_of_mem (f := (·.1)) m)
    rw [h p (List.mem_cons_of_mem _ m), argRegs, show Nat.beq p.1 q = false from beq_ne.2 ne,
      Bool.cond_false]

theorem argRegs_other {r : Nat} : ∀ {rs : List (Nat × Tag)} {args : List W64},
    (∀ p ∈ rs, p.1 ≠ r) → argRegs rs args r = 0#64
  | [], _, _ => by unfold argRegs; rfl
  | _::_, [], _ => rfl
  | (q, _)::rs, a::as, h => by
    have ne : r ≠ q := fun e => h _ List.mem_cons_self e.symm
    rw [argRegs, show Nat.beq r q = false from beq_ne.2 ne, Bool.cond_false]
    exact argRegs_other fun p m => h p (List.mem_cons_of_mem _ m)

/-- What a call must have: its arguments are in different registers, none of them is the stack
pointer or the register with the return address, and its frame is not huge. The kernel checks it. -/
def Call.plain (A : Abi) (c : Call) : Bool :=
  decide (c.args.map (·.1)).Nodup &&
    c.args.all (fun p => decide (p.1 ≠ A.sp ∧ A.link ≠ some p.1)) && Nat.ble c.frame (2^32)

/-- What the example needs of a calling convention. -/
structure Abi.Plain (A : Abi) : Prop where
  mod : A.mod < 16
  unit : A.unit = 16
  page : 0x100000 % A.page = 0
  step : 0x1000 % A.step = 0 ∧ 0x2000 % A.step = 0 ∧ 0x3000 % A.step = 0
  top : ∀ t, A.top = some t → 0x110000 ≤ t
  link : ∀ l, A.link = some l → l ≠ A.sp

/-- A state right before each call `c` with any arguments, where the control word is `ctl`. -/
theorem exists_call (A : Abi) (P : List Chunk) (c : Call) (args : List W64) (ctl : W64)
    (hP : separate 0x10000 P = true) (hm : A.mode ctl = true) (hA : A.Plain)
    (hc : Call.plain A c = true) (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧ Ready A P E c.frame s ∧ Args s c.args args ∧
      s.ctl = ctl ∧ E.size = 0x10000 ∧ E.base = 0x100000#64 ∧ (∀ a, 2^41 ≤ a → s.rd a = false) ∧
      ∀ a, s.live a = none := by
  simp only [Call.plain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at hc
  obtain ⟨E, s, pc, ready, hr, ctl, hb, hs, rd, live⟩ := exists_ready A P 0x10000 c.id c.frame
    (2^32) ctl (argRegs c.args args) hP hm (by omega) (by decide) hA.mod hA.unit hA.page hA.top
    fun l e => ⟨hA.link l e, argRegs_other fun p m n => (hc.1.2 p m).2 (n ▸ e)⟩
  exact ⟨E, s, pc, ready, argRegs_args hc.1.1 len fun p m => hr p.1 (hc.1.2 p m).1, ctl, hs, hb,
    rd, live⟩

/-- The same with a C library at the addresses 0x1000, 0x2000 and 0x3000. A call of `calloc` for `n`
bytes, with `n ≤ 2^63`, from a state with the same memory rights as at the start, may return a block
of `n` zeros at `2^41`. -/
theorem exists_call_library (A : Abi) (P : List Chunk) (l : Lib) (c : Call) (args : List W64)
    (ctl : W64) {r r1 r2 r' r3 : Nat} (hP : separate 0x10000 P = true) (hm : A.mode ctl = true)
    (hA : A.Plain) (hc : Call.plain A c = true) (len : args.length = c.args.length)
    (h1 : CallocCall A l.calloc r r1 r2) (h2 : FreeCall A l.free r' r3) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧ Ready A P E c.frame s ∧ Args s c.args args ∧
      s.ctl = ctl ∧ Library A P E (fun s => s.pc = 0x3000#64) l 0x1000 0x2000 0x3000 ∧
      ∀ u : State, u.rd = s.rd → u.live = s.live → ∀ n,
        n = (u.reg r1).toNat * (u.reg r2).toNat → n ≤ 2^63 → ∃ t, E.ext 0x1000 u t ∧
          t.reg r = 0x20000000000#64 ∧ t.live (2^41) = some n ∧
          ∀ a, 2^41 ≤ a → a < 2^41 + n → t.mem a = 0#8 ∧ t.rd a = true ∧ t.wr a = true := by
  obtain ⟨E, s, pc, ready, ha, ctl, hs, hb, rd, live⟩ := exists_call A P c args ctl hP hm hA hc len
  obtain ⟨E', b, z, m, L, new⟩ := exists_library (P := P) E l (m := 0x1000) (f := 0x2000)
    (a := 0x3000) h1 h2 (by decide) (by rw [hb, hs]; decide) (by rw [hb, hs]; decide)
    ⟨hA.step.1, fun t e => Nat.lt_of_lt_of_le (by decide) (hA.top t e)⟩
    ⟨hA.step.2.1, fun t e => Nat.lt_of_lt_of_le (by decide) (hA.top t e)⟩
    ⟨hA.step.2.2, fun t e => Nat.lt_of_lt_of_le (by decide) (hA.top t e)⟩
  refine ⟨E', s, b ▸ pc, ready.other b z m, ha, ctl, L, fun u hr hl n hn le => ?_⟩
  have p : (0x20000000000#64).toNat = 2^41 := rfl
  refine ⟨_, new u 0x20000000000#64 (by decide) (by rw [p, ← hn]; omega) (fun a h => ?_) ?_, ?_, ?_,
    fun a l r => ?_⟩
  · rw [hr]
    simp only [span, p, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact rd a h.1
  · rw [hl]; exact live (2^41)
  · show (if r = A.sp then A.popped u else if r = r then 0x20000000000#64 else u.reg r) = _
    rw [ite_eq_right h1.ne, ite_eq_left rfl]
  · show cond (Nat.beq (2^41) (2^41)) (some ((u.reg r1).toNat * (u.reg r2).toNat))
      (u.live (2^41)) = some n
    rw [Nat.beq_refl, Bool.cond_true, hn]
  · have h : span (2^41) n a = true := by
      simp only [span, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
    rw [← hn]
    show cond (span (2^41) n a) _ _ = _ ∧ (span (2^41) n a || _) = _ ∧ (span (2^41) n a || _) = _
    rw [h]; exact ⟨rfl, rfl, rfl⟩

/-- Of the 16 bits of MXCSR, only the sticky flags 0 to 5 may differ from its first value 0x1f80. -/
example : (List.range 16).filter (fun i => X86.Micro.mode (0x1f80#64 ^^^ 1#64 <<< i)) =
    [0, 1, 2, 3, 4, 5] := by decide +kernel

theorem X64.plain : abi.Plain := ⟨by decide, rfl, by decide, by decide,
  fun _ e => by cases e; decide, fun _ e => by cases e⟩

/-- The hypotheses of the theorems about the x86-64 image can be met, for each function and all
arguments: at the start of a process MXCSR is 0x1f80. -/
theorem X64.exists_state (c : Call) (args : List W64) (hc : Call.plain abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧ Ready abi [text, rodata] E c.frame s ∧
      Args s c.args args ∧ s.ctl = 0x1f80#64 := by
  obtain ⟨E, s, pc, ready, ha, ctl, _⟩ := exists_call abi [text, rodata] c args 0x1f80#64
    (by decide +kernel) (by decide +kernel) plain hc len
  exact ⟨E, s, pc, ready, ha, ctl⟩

/-- The same with a C library, for the functions that allocate memory. The last part says that
`calloc` does not only return 0 there: while the program has allocated nothing, a call for up to
`2^63` bytes may return a block of zeros. -/
theorem X64.calloc_block (c : Call) (args : List W64) (hc : Call.plain abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.frame s ∧ Args s c.args args ∧
      s.ctl = 0x1f80#64 ∧ Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 ∧
      ∀ u : State, u.rd = s.rd → u.live = s.live → ∀ n,
        n = (u.reg 7).toNat * (u.reg 6).toNat → n ≤ 2^63 → ∃ t, E.ext 0x1000 u t ∧
          t.reg 0 = 0x20000000000#64 ∧ t.live (2^41) = some n ∧
          ∀ a, 2^41 ≤ a → a < 2^41 + n → t.mem a = 0#8 ∧ t.rd a = true ∧ t.wr a = true :=
  exists_call_library abi (program 0x1000 0x2000 0x3000) lib c args 0x1f80#64 (r' := 0)
    (r3 := 7) (by decide +kernel) (by decide +kernel) plain hc len
    ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩ ⟨rfl, rfl, rfl, by decide, by decide⟩

theorem X64.exists_library_state (c : Call) (args : List W64) (hc : Call.plain abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.frame s ∧ Args s c.args args ∧
      s.ctl = 0x1f80#64 ∧ Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 :=
  (calloc_block c args hc len).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1⟩

theorem A64.plain : abi.Plain := ⟨by decide, rfl, by decide, by decide,
  fun _ e => by cases e; decide, fun _ e => by cases e; decide⟩

/-- The same for the AArch64 image. FPCR is 0 at the start of a process. -/
theorem A64.exists_state (c : Call) (args : List W64) (hc : Call.plain abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧ Ready abi [text, rodata] E c.frame s ∧
      Args s c.args args ∧ s.ctl = 0#64 := by
  obtain ⟨E, s, pc, ready, ha, ctl, _⟩ := exists_call abi [text, rodata] c args 0#64
    (by decide +kernel) (by decide +kernel) plain hc len
  exact ⟨E, s, pc, ready, ha, ctl⟩

/-- The same with a C library, for the functions that allocate memory. The last part says that
`calloc` does not only return 0 there: while the program has allocated nothing, a call for up to
`2^63` bytes may return a block of zeros. -/
theorem A64.calloc_block (c : Call) (args : List W64) (hc : Call.plain abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.frame s ∧ Args s c.args args ∧
      s.ctl = 0#64 ∧ Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 ∧
      ∀ u : State, u.rd = s.rd → u.live = s.live → ∀ n,
        n = (u.reg 0).toNat * (u.reg 1).toNat → n ≤ 2^63 → ∃ t, E.ext 0x1000 u t ∧
          t.reg 0 = 0x20000000000#64 ∧ t.live (2^41) = some n ∧
          ∀ a, 2^41 ≤ a → a < 2^41 + n → t.mem a = 0#8 ∧ t.rd a = true ∧ t.wr a = true :=
  exists_call_library abi (program 0x1000 0x2000 0x3000) lib c args 0#64 (r' := 0)
    (r3 := 0) (by decide +kernel) (by decide +kernel) plain hc len
    ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩ ⟨rfl, rfl, rfl, by decide, by decide⟩

theorem A64.exists_library_state (c : Call) (args : List W64) (hc : Call.plain abi c = true)
    (len : args.length = c.args.length) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.frame s ∧ Args s c.args args ∧
      s.ctl = 0#64 ∧ Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 :=
  (calloc_block c args hc len).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1⟩

/-- All assumptions of a theorem about `Fn` can be met at once, for each function and all arguments
of its contract. So the theorem says something about a run from such a state. -/
theorem X64.fn_runs {c : Callee} (h : ∀ E Ab, Fn E Ab c) (args : List W64)
    (hc : Call.plain abi c.call = true) (len : args.length = c.call.args.length) (p : c.pre args) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.call.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.call.frame s ∧ Args s c.call.args args ∧
      Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 ∧
      Reach abi.dec E (fun t => t.pc = 0x3000#64 ∨ Returned abi c.call s t ∧
        Results t (c.f · args) 0 c.call.res) s := by
  obtain ⟨E, s, pc, ready, ha, -, L⟩ := exists_library_state c.call args hc len
  exact ⟨E, s, pc, ready, ha, L, h E _ _ _ _ L s args pc ready ha p⟩

@[inherit_doc X64.fn_runs]
theorem A64.fn_runs {c : Callee} (h : ∀ E Ab, Fn E Ab c) (args : List W64)
    (hc : Call.plain abi c.call = true) (len : args.length = c.call.args.length) (p : c.pre args) :
    ∃ E s, s.pc = E.base + BitVec.ofNat 64 c.call.id ∧
      Ready abi (program 0x1000 0x2000 0x3000) E c.call.frame s ∧ Args s c.call.args args ∧
      Library abi (program 0x1000 0x2000 0x3000) E (fun s => s.pc = 0x3000#64)
        lib 0x1000 0x2000 0x3000 ∧
      Reach abi.dec E (fun t => t.pc = 0x3000#64 ∨ Returned abi c.call s t ∧
        Results t (c.f · args) 0 c.call.res) s := by
  obtain ⟨E, s, pc, ready, ha, -, L⟩ := exists_library_state c.call args hc len
  exact ⟨E, s, pc, ready, ha, L, h E _ _ _ _ L s args pc ready ha p⟩

/-- Real functions: `asif_m64_hypot_guess`, which reads constants that must be aligned, and
`asif_m64_limbs`, which calls `calloc`. -/
example (a b : W64) := X64.exists_state (X64.call X86.Image64.asif_m64_hypot_guess.offset
  [(16, .d), (20, .d)] [(16, .d, 64)] 8) [a, b] (by decide) rfl
example (n : W64) := X64.exists_library_state (X64.call X86.Image64.asif_m64_limbs.offset
  [(7, .word)] [(0, .word, 64)] 65552) [n] (by decide) rfl
example (n : W64) := A64.exists_library_state (A64.call AArch64.Image64.asif_m64_limbs.offset
  [(0, .word)] [(0, .word, 64)] 65552) [n] (by decide) rfl

end AsIf.Machine
