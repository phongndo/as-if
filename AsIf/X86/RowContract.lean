import AsIf.X86.BF16Lanes
import AsIf.X86.BF16Code

/-!
Loop invariants for a forward, shrinking System V row converter. Reads
before a store are allowed to alias its destination. A processed prefix
must leave the *unprocessed* source intact. This covers disjoint buffers
in either order and in-place packing, with no alignment restriction.
-/

namespace AsIf.X86.BF16Row

open Packed BF16Lanes

def src (s : State) := (s.reg rdi).toNat
def dst (s : State) := (s.reg rsi).toNat
def count (s : State) := (s.reg rdx).toNat
def slot (s : State) := (s.reg rsp).toNat

structure Args (s : State) : Prop where
  inputEnd : src s + 4*count s < 2^64
  outputEnd : dst s + 2*count s < 2^64
  slotEnd : slot s + 8 < 2^64
  aliasing : dst s ≤ src s ∨ src s + 4*count s ≤ dst s
  stackDisjoint : count s = 0 ∨ dst s + 2*count s ≤ slot s ∨ slot s + 8 ≤ dst s

def permissions (s : State) : Permissions where
  read a k := src s ≤ a ∧ a+k ≤ src s + 4*count s
  write a k := dst s ≤ a ∧ a+k ≤ dst s + 2*count s
  stack a := a = slot s

/-- Suffix still lies in the original regions. -/
structure Within (p : Permissions) (s : State) (n : Nat) : Prop where
  eq : count s = n
  inputEnd : src s + 4*n < 2^64
  outputEnd : dst s + 2*n < 2^64
  aliasing : dst s ≤ src s ∨ src s + 4*n ≤ dst s
  read : ∀ a k, src s ≤ a → a+k ≤ src s + 4*n → p.read a k
  write : ∀ a k, dst s ≤ a → a+k ≤ dst s + 2*n → p.write a k
  stack : p.stack (slot s)

theorem Args.within {s : State} (h : Args s) : Within (permissions s) s (count s) :=
  ⟨rfl, h.inputEnd, h.outputEnd, h.aliasing,
    fun _ _ lo hi => ⟨lo, hi⟩, fun _ _ lo hi => ⟨lo, hi⟩, rfl⟩

def saved (s : State) :=
  (s.reg rsp, s.reg rbx, s.reg rbp, s.reg 12, s.reg 13, s.reg 14, s.reg 15, s.mxcsr)

structure Effect (s t : State) (n : Nat) : Prop where
  keep : saved t = saved s
  writes : Writes s.mem t.mem (dst s) n (output s.mem (src s))

structure Advance (s t : State) (k : Nat) : Prop extends Effect s t k where
  fromEq : src t = src s + 4*k
  toEq : dst t = dst s + 2*k
  remaining : count t = count s - k

variable {p : Permissions} {s t u : State} {n k : Nat}

theorem Advance.same (keep : saved t = saved s) (mem : t.mem = s.mem)
    (a : src t = src s) (d : dst t = dst s) (c : count t = count s) :
    Advance s t 0 :=
  ⟨⟨keep, by rw [mem]; exact Writes.empty ..⟩, a, d, c⟩

theorem Advance.within (h : Advance s t k) (w : Within p s n) (le : k ≤ n) :
    Within p t (n-k) := by
  have r := h.fromEq
  have d := h.toEq
  have := w.inputEnd
  have := w.outputEnd
  have := w.aliasing
  refine ⟨by rw [h.remaining, w.eq], by omega, by omega, by omega,
    fun a b _ _ => w.read a b (by omega) (by omega),
    fun a b _ _ => w.write a b (by omega) (by omega), ?_⟩
  have sp : t.reg rsp = s.reg rsp := congrArg Prod.fst h.keep
  rw [slot, sp]
  exact w.stack

theorem Advance.thenEffect (h : Advance s t k) (w : Within p s n) (le : k ≤ n)
    (rest : Effect t u (n-k)) : Effect s u n := by
  have r := rest.writes
  rw [h.toEq, h.fromEq] at r
  refine ⟨rest.keep.trans h.keep, ?_⟩
  have combined := h.writes.join r (by
    intro i hi
    simp only [output, readD, show src s + 4*k + 4*i = src s + 4*(k+i) by omega]
    have sep := w.aliasing
    rw [readLE_agree (m := t.mem) (t := s.mem) (by
      intro j lo up; exact h.writes.frame j (by omega))])
  rw [Nat.add_sub_of_le le] at combined
  exact combined

def Executes (code : Code) (p : Permissions) (pc : Nat) (s : State) (n : Nat) :=
  ∃ t, ReachesRet p code pc s t ∧ Effect s t n

abbrev From := Executes bytes

theorem prepend {code pc ops cc yes no}
    (dec : decodeAt code pc = some (ops, .branch cc yes no))
    (safe : Safe p s ops) (w : Within p s n) (le : k ≤ n)
    (a : Advance s (eval s ops) k)
    (next : Executes code p (if taken (eval s ops) cc then yes else no) (eval s ops) (n-k)) :
    Executes code p pc s n := by
  obtain ⟨t, ht, out⟩ := next
  exact ⟨t, .jump dec safe ht, a.thenEffect w le out⟩

theorem Effect.returns (h : Effect s t (count s)) (args : Args s) : Returns s.toCore t.ret := by
  have keep := h.keep
  simp only [saved, Prod.mk.injEq] at keep
  obtain ⟨sp, b, bp, r12, r13, r14, r15, mx⟩ := keep
  have ra : readLE t.mem (slot s) 8 = readLE s.mem (slot s) 8 := by
    have sep := args.stackDisjoint
    apply readLE_agree
    intro i lo hi
    exact h.writes.frame i (by omega)
  simp only [slot] at ra
  simp [Returns, Core.ret, Core.write, rsp, rbx, rbp, sp, b, bp, r12, r13, r14, r15, mx, ra]

end AsIf.X86.BF16Row
