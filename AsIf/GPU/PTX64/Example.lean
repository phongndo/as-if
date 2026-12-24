import AsIf.GPU.PTX64.Library
import AsIf.GPU.PTX64.Machine
import AsIf.GPU.PTX64.Fn
import AsIf.Machine.Example

/-!
The hypotheses of the PTX theorems can be met, so the theorems are about something.

`device` is a GPU with the library alone. Its `malloc` and `free` can do all that their contracts
allow, and `device_system` shows that they satisfy `System`. This alone would also hold if `malloc`
always returned 0, or if nobody could call it. So `malloc_free` shows more: in a state where a piece
of memory is free, `malloc` can return exactly that piece, with any contents, and `free` can take it
away. `malloc_free_runs` is such a call with numbers.

`exists_start` gives a state in which a function of the library can start. `fn_runs` adds any
arguments, so a theorem about `Fn` is about a run from there.
-/

namespace AsIf.GPU.PTX64

set_option autoImplicit false

open AsIf.Math64 AsIf.Machine Sym

namespace Example

variable {s t u : State} {p v : W64} {n : Nat}

/-- `t` keeps the contract `c` for every caller that asks for it in the state `s`. -/
def Keeps (c : HSpec) (s t : State) : Prop :=
  ∀ args R h, Asks c s args R h → Answers c s t args R h

/-- The caller in the state `s` after the call, with the result `v` and the memory of `u`. -/
def resumed (s : State) (v : W64) (u : State) : State :=
  { u with
    reg := fun r => cond (Nat.beq r (gotSlot 0)) v (s.reg r)
    ctl := s.ctl, tick := s.tick + 1 }

theorem resumed_resumes : Resumes s (resumed s v u) where
  regs := fun r _ g => by
    have : Nat.beq r (gotSlot 0) = false := Bool.eq_false_iff.2 fun e =>
      g 0 (by decide) (Nat.eq_of_beq_eq_true e)
    show cond (Nat.beq r (gotSlot 0)) v (s.reg r) = _
    rw [this]; rfl
  ctl := rfl
  tick := rfl

theorem one_arg {args : List W64} {r : Nat} (h : Args s [(r, .word)] args) : args = [s.reg r] := by
  match args, h with
  | [_], ⟨rfl, _⟩ => rfl

theorem got_result : Results (resumed s v u) ([v].getD · 0#64) 0 (got mallocSpec.res) :=
  ⟨rfl, v.isLt, trivial⟩

/-- `malloc` may find no memory. -/
theorem malloc_zero (s : State) : Keeps mallocSpec s (resumed s 0#64 s) := fun _ _ h a =>
  ⟨[0#64], h, fun _ _ => rfl, ⟨a.heap.mem, a.heap.rd, a.heap.wr, a.heap.live, a.heap.apart,
    a.heap.old⟩, rfl, got_result, .inl ⟨rfl, rfl⟩⟩

/-- The memory with a new block of `n` bytes at `p`, with the contents `b`. -/
def withBlock (s : State) (p n : Nat) (b : Nat → Byte) : State :=
  { s with
    mem := fun a => cond (span p n a) (b (a-p)) (s.mem a)
    rd := fun a => span p n a || s.rd a
    wr := fun a => span p n a || s.wr a
    live := fun q => cond (Nat.beq q p) (some n) (s.live q) }

/-- The bytes `b` as `mallocPost` has them. -/
def bytes (b : Nat → Byte) (n : Nat) : List W64 := (List.range n).map fun i => (b i).setWidth 64

theorem bytes_length {b : Nat → Byte} : (bytes b n).length = n := by
  rw [bytes, List.length_map, List.length_range]

theorem byteAt_bytes {b : Nat → Byte} {j : Nat} (lt : j < n) :
    Heap.byteAt 1 (bytes b n) j = b j := by
  have g : (bytes b n).getD j 0#64 = (b j).setWidth 64 := by
    rw [bytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]; rfl
  unfold Heap.byteAt
  rw [Nat.div_one, Nat.mod_one, Nat.pow_zero, Nat.div_one, g]
  apply BitVec.eq_of_toNat_eq
  have := (b j).isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- The state with the new block has the heap with the new block. -/
theorem in_block {R : Rest} {h : Heap} (b : Nat → Byte) (i : h.In R s)
    (unread : ∀ a, span p.toNat n a = true → s.rd a = false) (new : s.live p.toNat = none) :
    h.Fresh p.toNat n ∧ ((h.alloc p.toNat n).fill 1 p.toNat (bytes b n)).In R
      (withBlock s p.toNat n b) := by
  have out (a : Nat) (m : span p.toNat n a = true) : R.rd a = false ∧ h.rd a = false := by
    have := unread a m
    rw [i.rd, Bool.or_eq_false_iff] at this
    exact this
  have old : h.live p.toNat = none ∧ R.live p.toNat = none := by
    have := new
    rw [i.live, Option.or_eq_none_iff] at this
    exact this
  refine ⟨⟨old.1, fun a m => (out a m).2⟩, ?_⟩
  constructor
  · intro a e
    show cond (span p.toNat n a) _ _ = cond ((span p.toNat n a || h.wr a) &&
      span p.toNat (1 * (bytes b n).length) a) _ (cond (span p.toNat n a) _ _)
    rw [bytes_length, Nat.one_mul]
    cases m : span p.toNat n a with
    | true =>
      have lt := span_iff.1 m
      exact (byteAt_bytes (by omega)).symm
    | false =>
      have e : (span p.toNat n a || h.rd a) = true := e
      rw [m] at e
      rw [Bool.and_false]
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

/-- `malloc` may return each block that is free, with any contents. -/
theorem malloc_new (b : Nat → Byte) (hn : n = (s.reg (outSlot 0 0)).toNat) (p0 : p ≠ 0#64)
    (al : p.toNat % 8 = 0) (room : p.toNat + n ≤ 2^64)
    (unread : ∀ a, span p.toNat n a = true → s.rd a = false) (new : s.live p.toNat = none) :
    Keeps mallocSpec s (resumed s p (withBlock s p.toNat n b)) := by
  rintro args R h ⟨ha, i, -, -⟩
  have ⟨fresh, i'⟩ := in_block b i unread new
  refine ⟨[p], _, fun a e => ?_, i'.congr rfl rfl rfl fun _ _ => rfl, rfl, got_result,
    .inr ⟨p, bytes b n, p0, rfl, al, ?_⟩⟩
  · show cond (span p.toNat n a) _ _ = _
    cases m : span p.toNat n a with
    | false => rfl
    | true =>
      have := unread a m
      rw [i.rd, e] at this; cases this
  · cases one_arg ha
    subst hn
    exact ⟨room, bytes_length, fresh, rfl⟩

/-- The state without the block at `p` has the heap without it. -/
theorem in_without {R : Rest} {h : Heap} (i : h.In R s) (sub : ∀ a, R.wr a = true → R.rd a = true)
    (pre : p = 0#64 ∨ ∃ n, h.live p.toNat = some n ∧
      ∀ a, span p.toNat n a = true → h.rd a = true) :
    (cond (p == 0#64) h (h.free p.toNat ((h.live p.toNat).getD 0))).In R (without s p) := by
  unfold without
  cases z : p == 0#64 with
  | true => exact i
  | false =>
    obtain e | ⟨n, live, own⟩ := pre
    · rw [e] at z; cases z
    have live' : s.live p.toNat = some n := by rw [i.live, live]; rfl
    rw [live, live']
    have rest (a : Nat) (m : span p.toNat n a = true) : R.rd a = false ∧ R.wr a = false := by
      have e := i.apart a (own a m)
      refine ⟨e, Bool.eq_false_iff.2 fun w => ?_⟩
      rw [sub a w] at e; cases e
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

/-- `free` has an outcome for 0 and for each block of the heap. -/
theorem free_block (s : State) :
    Keeps freeSpec s (resumed s v (without s (s.reg (outSlot 0 0)))) := by
  rintro args R h ⟨ha, i, sub, pre⟩
  cases one_arg ha
  have mem : (without s (s.reg (outSlot 0 0))).mem = s.mem := by
    unfold without; cases s.reg (outSlot 0 0) == 0#64 <;> rfl
  refine ⟨[], _, fun a _ => congrFun mem a, ?_, rfl, trivial, rfl, rfl⟩
  show Heap.In (cond (s.reg (outSlot 0 0) == 0#64) h
    (h.free (s.reg (outSlot 0 0)).toNat ((h.live (s.reg (outSlot 0 0)).toNat).getD 0))) R _
  have pre : s.reg (outSlot 0 0) = 0#64 ∨ ∃ n, h.live (s.reg (outSlot 0 0)).toNat = some n ∧
    ∀ a, span (s.reg (outSlot 0 0)).toNat n a = true → h.rd a = true := pre
  exact (in_without i sub pre).congr rfl rfl rfl fun _ _ => rfl

/-! ## A GPU with the library -/

/-- Each table has 2^20 bytes for itself, in the order of `Lib.tables`, from 2^20 on. -/
def tablePlace (n : Nat) : Nat := 2^20 * (Lib.tables.findIdx (Nat.beq ·.name n) + 1)

/-- The library alone, and a system whose functions do all that their contracts allow. -/
def device : World where
  lib := Lib.library
  tables := Lib.tables
  addr n := BitVec.ofNat 64 (tablePlace n)
  nan1 _ _ _ := 0x7ff8000000000000#64
  nan2 _ _ _ _ := 0x7ff8000000000000#64
  nan3 _ _ _ _ _ := 0x7ff8000000000000#64
  junk _ _ := 0#64
  sys n s t := n = ptx% "malloc" ∧ Keeps mallocSpec s t ∨ n = ptx% "free" ∧ Keeps freeSpec s t

theorem device_math64 : HasMath64 device := .alone rfl rfl

/-- What the theorems assume of `malloc` and `free` can be met. -/
theorem device_system : System device where
  malloc := {
    absent := by decide +kernel
    returns := fun s _ _ _ _ => ⟨_, .inl ⟨rfl, malloc_zero s⟩, resumed_resumes⟩
    obeys := fun _ _ e _ => e.elim (·.2) fun e => absurd e.1 (by decide) }
  free := {
    absent := by decide +kernel
    returns := fun s _ _ _ _ => ⟨_, .inr ⟨rfl, free_block (v := 0#64) s⟩, resumed_resumes⟩
    obeys := fun _ _ e _ => e.elim (fun e => absurd e.1 (by decide)) (·.2) }

/-- The caller gives `p` to the next function that it calls. -/
def give (s : State) (p : W64) : State :=
  { s with reg := fun r => cond (Nat.beq r (outSlot 0 0)) p (s.reg r) }

/-- **`malloc` can return a block, and `free` can take it away.** For each caller that asks for `n`
bytes in the state `s`, and each piece of `n` bytes at a multiple of 8 where nothing is, there is an
execution of `malloc` that returns this piece, with any contents `b`. The caller may then read and
write it, and may give it to `free`, and there is an execution of `free` after which it is gone. -/
theorem malloc_free (b : Nat → Byte) {args : List W64} {R : Rest} {h : Heap}
    (ask : Asks mallocSpec s args R h) (hn : n = (s.reg (outSlot 0 0)).toNat) (p0 : p ≠ 0#64)
    (al : p.toNat % 8 = 0) (room : p.toNat + n ≤ 2^64)
    (unread : ∀ a, span p.toNat n a = true → s.rd a = false) (new : s.live p.toNat = none) :
    ∃ t, device.sys (ptx% "malloc") s t ∧ Resumes s t ∧ t.reg (gotSlot 0) = p ∧
      (∀ a, span p.toNat n a = true → t.rd a = true ∧ t.wr a = true ∧
        t.mem a = b (a - p.toNat)) ∧
      ∃ h' u, Asks freeSpec (give t p) [p] R h' ∧ device.sys (ptx% "free") (give t p) u ∧
        Resumes (give t p) u ∧ ∀ a, span p.toNat n a = true → u.rd a = false ∧ u.wr a = false := by
  have keeps := malloc_new b hn p0 al room unread new
  have mine (a : Nat) (m : span p.toNat n a = true) :
      (withBlock s p.toNat n b).rd a = true ∧ (withBlock s p.toNat n b).wr a = true ∧
        (withBlock s p.toNat n b).mem a = b (a - p.toNat) := by
    unfold withBlock
    dsimp only
    rw [m]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨resumed s p (withBlock s p.toNat n b), .inl ⟨rfl, keeps⟩, resumed_resumes, rfl, mine, ?_⟩
  have ⟨_, i⟩ := in_block b ask.heap unread new
  refine ⟨_, _, ⟨⟨rfl, trivial⟩, i.congr rfl rfl rfl fun _ _ => rfl, ask.sub, .inr ⟨n, ?_, ?_⟩⟩,
    .inr ⟨rfl, free_block (v := 0#64) _⟩, resumed_resumes, fun a m => ?_⟩
  · show cond (Nat.beq p.toNat p.toNat) _ _ = _
    rw [Nat.beq_refl]; rfl
  · intro a m
    show (span p.toNat n a || _) = true
    rw [show span p.toNat n a = true from m]; rfl
  show (without (give _ p) p).rd a = false ∧ (without (give _ p) p).wr a = false
  have l : (resumed s p (withBlock s p.toNat n b)).live p.toNat = some n := by
    show cond (Nat.beq p.toNat p.toNat) _ _ = _
    rw [Nat.beq_refl]; rfl
  unfold without give
  dsimp only
  rw [l, beq_eq_false_iff_ne.2 p0]
  show (!span p.toNat n a && _) = false ∧ (!span p.toNat n a && _) = false
  rw [m]
  exact ⟨rfl, rfl⟩

/-- A state in which nothing is in memory, with the word `n` for the next function. -/
def bare (n : W64) : State where
  reg r := cond (Nat.beq r (outSlot 0 0)) n 0#64
  mem _ := 0#8
  rd _ := false
  wr _ := false
  pc := 0#64
  ctl := 0#64
  tick := 0
  live _ := none

/-- The conditions of `malloc_free` can be met: 64 bytes at 4096. -/
theorem malloc_free_runs : ∃ s t u, ∃ p : W64, p ≠ 0#64 ∧
    device.sys (ptx% "malloc") s t ∧ Resumes s t ∧ t.reg (gotSlot 0) = p ∧
    (∀ a, span p.toNat 64 a = true → t.wr a = true) ∧
    device.sys (ptx% "free") (give t p) u ∧ Resumes (give t p) u ∧
    ∀ a, span p.toNat 64 a = true → u.rd a = false := by
  have ask : Asks mallocSpec (bare 64#64) [64#64] ⟨fun _ => false, fun _ => false, fun _ => none⟩
      .empty := ⟨⟨rfl, trivial⟩, Heap.In.empty (bare 64#64), fun _ e => (nomatch e), trivial⟩
  obtain ⟨t, a, b, c, d, _, u, -, e, f, g⟩ := malloc_free (n := 64) (p := 4096#64)
    (fun _ => 1#8) ask rfl (by decide) (by decide) (by decide) (fun _ _ => rfl) rfl
  exact ⟨_, t, u, _, by decide, a, b, c, fun x m => (d x m).2.1, e, f, fun x m => (g x m).1⟩

/-! ## A state at the start of a function -/

/-- Byte `i` of table `k`. -/
def byteOf (k i : Nat) : Nat :=
  match Lib.tables[k]? with
  | some t => t.data / 256^i % 256
  | none => 0

/-- Byte `a` of the tables, each at its place. -/
def tableByte (a : Nat) : Nat := byteOf (a / 2^20 - 1) (a % 2^20)

/-- `a` is one of the addresses for tables. -/
def ofTables (a : Nat) : Bool := Nat.ble (2^20) a && Nat.blt a (2^20 * (Lib.tables.length + 1))

/-- What the numbers of the library have to satisfy, for the kernel. -/
theorem tables_fit {k : Nat} {t : Table} (e : Lib.tables[k]? = some t) :
    k < Lib.tables.length ∧ Lib.tables.length < 100 ∧ tablePlace t.name = 2^20 * (k + 1) ∧
      t.size ≤ 2^20 ∧ 2^20 % t.align = 0 := by
  have h : (List.range Lib.tables.length).all (fun k => match Lib.tables[k]? with
      | some t => Nat.beq (tablePlace t.name) (2^20 * (k + 1)) && Nat.ble t.size (2^20) &&
        Nat.beq (2^20 % t.align) 0
      | none => false) = true := by decide +kernel
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have := List.all_eq_true.1 h k (List.mem_range.2 lt)
  rw [e] at this
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact ⟨lt, by decide +kernel, Nat.eq_of_beq_eq_true this.1.1, this.1.2,
    Nat.eq_of_beq_eq_true this.2⟩

theorem functions_fit : ∀ f ∈ Lib.library, f.size ≤ 2^19 ∧ 2^19 % f.align = 0 := by
  have h : Lib.library.all (fun f =>
      Nat.ble f.size (2^19) && Nat.beq (2^19 % f.align) 0) = true := by decide +kernel
  intro f m
  have := List.all_eq_true.1 h f m
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact ⟨this.1, Nat.eq_of_beq_eq_true this.2⟩

/-- The memory of `f` in `.local` is from 2^19 on, and `regs` are the other registers. -/
def begin (f : Func) (regs : Nat → W64) : State where
  reg r := cond (Nat.beq r localEnd) (BitVec.ofNat 64 (2^19 + f.size)) (regs r)
  mem a := BitVec.ofNat 8 (tableByte a)
  rd a := ofTables a || inside (2^19) f.size a
  wr a := inside (2^19) f.size a
  pc := 0#64
  ctl := 0#64
  tick := 0

theorem tableByte_eq {k i : Nat} {t : Table} (e : Lib.tables[k]? = some t) (lt : i < 2^20) :
    tableByte (2^20 * (k + 1) + i) = t.data / 256^i % 256 := by
  obtain ⟨a, h⟩ : ∃ a, a = 2^20 * (k + 1) + i := ⟨_, rfl⟩
  rw [← h]
  refine (congr (congrArg byteOf (?_ : _ = k)) (?_ : _ = i)).trans (by unfold byteOf; rw [e])
  · omega
  · omega

theorem byte_eq {a b : Nat} (h : a = b % 256) : (BitVec.ofNat 8 a).toNat = b % 256 := by
  rw [h, BitVec.toNat_ofNat]
  omega

theorem begin_loaded (f : Func) (regs : Nat → W64) (small : f.size ≤ 2^19) :
    device.Loaded (begin f regs) := by
  intro t m
  obtain ⟨k, e⟩ := List.mem_iff_getElem?.1 (show t ∈ Lib.tables from m)
  obtain ⟨lt, ten, pl, size, al⟩ := tables_fit e
  have at' : (device.addr t.name).toNat = 2^20 * (k + 1) := by
    show (BitVec.ofNat 64 (tablePlace _)).toNat = _
    rw [pl, BitVec.toNat_ofNat]
    omega
  rw [at']
  refine ⟨?_, by omega, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · rw [Nat.mul_mod, al, Nat.zero_mul, Nat.zero_mod]
  · show (ofTables _ || _) = true
    rw [Bool.or_eq_true]; left
    simp only [ofTables, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  · show inside _ _ _ = false
    rw [Bool.eq_false_iff]
    simp only [inside, ne_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  · exact byte_eq (tableByte_eq e (by omega))

/-- Every function of the library can start, with any arguments: `regs` are its registers. The end
of its memory and the addresses of its tables are given. -/
theorem exists_start {f : Func} (m : f ∈ Lib.library) (regs : Nat → W64)
    (tables : ∀ k n, f.tables[k+1]? = some n → regs (tableAt (k+1)) = device.addr n) :
    Starts device f (begin f regs) := by
  obtain ⟨small, al⟩ := functions_fit f m
  have e : ((begin f regs).reg localEnd).toNat = 2^19 + f.size := by
    show (BitVec.ofNat 64 (2^19 + f.size)).toNat = _
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨begin_loaded f regs small, fun k n h => ?_, by omega, ?_, fun a l u => ?_, fun a w => ?_⟩
  · have ne : Nat.beq (tableAt (k+1)) localEnd = false := Bool.eq_false_iff.2 fun e =>
      absurd (Nat.eq_of_beq_eq_true e) (by unfold tableAt localEnd; omega)
    show cond (Nat.beq (tableAt (k+1)) localEnd) _ _ = _
    rw [ne]
    exact tables k n h
  · rw [e, Nat.add_sub_cancel]; exact al
  · show inside _ _ _ = true
    simp only [inside, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  · show (_ || _) = true
    rw [show inside (2^19) f.size a = true from w, Bool.or_true]

/-- The registers of `f` before its first instruction: the arguments and the addresses of its
tables. -/
def given (f : Func) (rs : List (Nat × Tag)) (args : List W64) (r : Nat) : W64 :=
  cond (Nat.blt r 64) (argRegs rs args r) (device.addr (f.tables.getD (r - tableAt 0) 0))

/-- All assumptions of a theorem about `Fn` can be met at once, for each function of the library and
all arguments of its contract. So the theorem says something about a run from such a state. -/
theorem fn_runs {f : Func} {c : Spec} (m : f ∈ Lib.library)
    (h : ∀ W, Fn W f c) (args : List W64)
    (low : ∀ p ∈ c.args, p.1 < 64) (nd : (c.args.map (·.1)).Nodup)
    (len : args.length = c.args.length) (p : c.pre args) (up : List Frame) :
    ∃ s, Starts device f s ∧ Args s c.args args ∧
      Reach device (Outcome f c s up) ⟨f, 0, s, up, none⟩ := by
  have st := exists_start m (given f c.args args) fun k n h => by
    unfold given tableAt
    rw [show Nat.blt (65 + (k+1)) 64 = false from Bool.eq_false_iff.2 fun e => by
      rw [Nat.blt_eq] at e; omega, Bool.cond_false, Nat.add_sub_add_left,
      List.getD_eq_getElem?_getD, Nat.sub_zero, h]
    rfl
  have ar : Args (begin f (given f c.args args)) c.args args := argRegs_args nd len fun p m => by
    have lt := low p m
    show cond (Nat.beq p.1 localEnd) _ (cond (Nat.blt p.1 64) _ _) = _
    rw [show Nat.beq p.1 localEnd = false from Bool.eq_false_iff.2 fun e => by
      have := Nat.eq_of_beq_eq_true e; unfold localEnd at this; omega,
      show Nat.blt p.1 64 = true from by rw [Nat.blt_eq]; exact lt]
    rfl
  exact ⟨_, st, ar, h device device_math64 device_system _ up st ⟨args, ar, p⟩⟩

/-- 15 functions of the library use the bits of a result of `abs.f64` or `neg.f64`, which are open
for a NaN (`Func.loose`). Their proofs have to hold for each NaN there. -/
theorem loose_functions : (Lib.library.filter fun f => !f.loose.isEmpty).length = 15 := by
  decide +kernel

end Example

end AsIf.GPU.PTX64
