import AsIf.Machine.Config
import AsIf.Machine.Sound.Function

/-!
What the programs assume about the C library, as a condition on the outcomes `Env.ext` of an
imported function.

The addresses `m`, `f` and `a` of `calloc`, `free` and `abort` are in three slots of the program,
where the loader writes them. `Library` says that they are outside of the program, that the
processor can go to them (`Abi.goes`), that each outcome of `calloc` and `free` keeps the contract
(`callocPost`, `freePost`) for every heap of the caller, that there is an outcome, and that a state
at the address of `abort` satisfies `Ab`. It is
ASSUMED that the two functions use at most `importFrame` bytes of the stack. So the caller of a
function that allocates must have these bytes below the frame of the function: they count in the
`frame` of its call.

The rights `rd` and `wr` of a state are about the bytes that belong to the program: its image, its
stack, and the blocks that it got. The C library has bytes of its own, for example `errno` and the
lists of `calloc`, and it writes them. The program cannot read them, so `Returned` says nothing
about them, and no theorem says that they stay the same.

No proof uses the conditions `goes`, because in the model a jump to any address outside of the
program is a call of `Env.ext`. A real CPU faults at an address that it cannot go to, so without
them the theorems would claim a return where there is none. As no proof needs them, no planted
defect can test them.

`Machine/Example.lean` has a machine that satisfies this.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- `t` is an outcome of a function with this contract that is called in the state `s`, for every
part of the memory that is taken as its heap. -/
def Obeys (A : Abi) (P : List Chunk) (E : Env) (c : Call) (pre : List W64 → Heap → Prop)
    (post : List W64 → Heap → List W64 → Heap → Prop) (s t : State) : Prop :=
  ∀ args R h, Ready A P E c.frame (R.of s) → Args s c.args args → h.In R s → pre args h →
    ∃ vs h', Returned A c (R.of s) (R.of t) ∧ h'.In R t ∧ vs.length = c.res.length ∧
      Results t (vs.getD · 0#64) 0 c.res ∧ post args h vs h'

/-- The function at the address `start` is not in the program, the processor can go there, the
function returns, and all its outcomes keep the contract. -/
structure External (A : Abi) (P : List Chunk) (E : Env) (start : W64) (c : Call)
    (pre : List W64 → Heap → Prop) (post : List W64 → Heap → List W64 → Heap → Prop) : Prop where
  outside : E.size ≤ (start - E.base).toNat
  goes : A.goes start
  returns : ∀ s args R h, s.pc = start → Ready A P E c.frame (R.of s) → Args s c.args args →
    h.In R s → pre args h → ∃ t, E.ext start s t
  obeys : ∀ s t, s.pc = start → E.ext start s t → Obeys A P E c pre post s t

theorem External.transforms {A : Abi} {P : List Chunk} {E : Env} {start : W64} {c : Call}
    {pre : List W64 → Heap → Prop} {post : List W64 → Heap → List W64 → Heap → Prop}
    (x : External A P E start c pre post) (Ab : State → Prop) :
    Transforms A P E Ab start c pre post := by
  intro s args R h pc ready ha i hp
  subst pc
  exact .call x.outside (x.returns s args R h rfl ready ha i hp) fun t e =>
    .done (.inr (x.obeys s t rfl e args R h ready ha i hp))

/-- The slots for the addresses of `calloc`, `free` and `abort`, which are at `off`, `off + 8` and
`off + 16` in the program, and the functions as the program calls them. The offset of its slot is
the name of a function. -/
structure Lib where
  off : Nat
  calloc : Call
  free : Call
  abort : Call

namespace Lib

variable {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {l : Lib} {m f a : W64}

/-- What the loader writes. -/
def slots (l : Lib) (m f a : W64) : Chunk :=
  ⟨l.off, 24, m.toNat + 2^64 * f.toNat + 2^128 * a.toNat⟩

/-- For `Cfg.imports`. -/
def imports (l : Lib) : List (Nat × Nat × Call) :=
  [(120, l.off, l.calloc), (121, l.off+8, l.free), (122, l.off+16, l.abort)]

/-- The contracts of the three functions, and those of `S`. -/
def specs (l : Lib) (S : Specs) : Specs :=
  { S with
    hpre := fun g => cond (Nat.beq g l.off) (fun _ _ => True) (cond (Nat.beq g (l.off+8)) freePre
      (cond (Nat.beq g (l.off+16)) (fun _ _ => True) (S.hpre g)))
    hpost := fun g => cond (Nat.beq g l.off) callocPost (cond (Nat.beq g (l.off+8)) freePost
      (cond (Nat.beq g (l.off+16)) (fun _ _ _ _ => False) (S.hpost g))) }

/-- The three functions have the names of their slots, and a heap. -/
structure Named (l : Lib) : Prop where
  calloc : l.calloc.id = l.off ∧ l.calloc.heap = true
  free : l.free.id = l.off+8 ∧ l.free.heap = true
  abort : l.abort.id = l.off+16 ∧ l.abort.heap = true

end Lib

/-- What a program assumes about the C library. -/
structure Library (A : Abi) (P : List Chunk) (E : Env) (Ab : State → Prop) (l : Lib) (m f a : W64) :
    Prop where
  calloc : External A P E m l.calloc (fun _ _ => True) callocPost
  free : External A P E f l.free freePre freePost
  goes : A.goes a
  abort : ∀ s : State, s.pc = a → Ab s

/-- The assumption about the imports in the proof rules. -/
theorem Library.imported {C : Cfg} {P : List Chunk} {E : Env} {Ab : State → Prop} {S : Specs}
    {l : Lib} {m f a : W64} (L : Library C.abi P E Ab l m f a) (n : l.Named)
    (hi : C.imports = l.imports) (hs : l.slots m f a ∈ P) : Imported C P E Ab (l.specs S) := by
  have m1 := m.isLt
  have f1 := f.isLt
  have a1 := a.isLt
  have off (i : Nat) : l.off + i - (l.slots m f a).off = i := Nat.add_sub_cancel_left ..
  have data (i : Nat) (w : W64)
      (e : (m.toNat + 2^64 * f.toNat + 2^128 * a.toNat) / 256^i % 2^64 = w.toNat) :
      BitVec.ofNat 64 ((l.slots m f a).data / 256^(l.off + i - (l.slots m f a).off) % 256^8)
        = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, off]
    show (m.toNat + 2^64 * f.toNat + 2^128 * a.toNat) / 256^i % 2^64 % 2^64 = _
    rw [Nat.mod_mod, e]
  have d0 := data 0 m (by simp only [Nat.pow_zero, Nat.div_one]; omega)
  have d1 := data 8 f (by simp only [Nat.reducePow]; omega)
  have d2 := data 16 a (by simp only [Nat.reducePow]; omega)
  have eq (x : Nat) : Nat.beq x x = true := Nat.beq_refl x
  have ne (x k : Nat) (h : k ≠ 0) : Nat.beq (x+k) x = false := beq_ne.2 (by omega)
  have ne' (x : Nat) : Nat.beq (x+16) (x+8) = false := beq_ne.2 (by omega)
  refine ⟨by rw [hi]; exact (by decide : [120, 121, 122].Nodup), ?_⟩
  rw [hi]
  intro p hp
  simp only [Lib.imports, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨(by decide : 112 ≤ 120), (by decide : 120 < 127), _, hs, Nat.le_refl _,
      Nat.add_le_add_left (by decide : 8 ≤ 24) _, ?_⟩
    refine d0.symm ▸ ?_
    unfold Keeps
    simp only [n.calloc, Lib.specs, eq, Bool.cond_true]
    exact L.calloc.transforms Ab
  · refine ⟨(by decide : 112 ≤ 121), (by decide : 121 < 127), _, hs, Nat.le_add_right _ _,
      Nat.add_le_add_left (by decide : 8 + 8 ≤ 24) _, ?_⟩
    refine d1.symm ▸ ?_
    unfold Keeps
    simp only [n.free, Lib.specs, eq, ne _ 8 (by decide), Bool.cond_true, Bool.cond_false]
    exact L.free.transforms Ab
  · refine ⟨(by decide : 112 ≤ 122), (by decide : 122 < 127), _, hs, Nat.le_add_right _ _,
      Nat.le_refl _, ?_⟩
    refine d2.symm ▸ ?_
    unfold Keeps
    simp only [n.abort, Lib.specs, eq, ne _ 16 (by decide), ne', Bool.cond_true, Bool.cond_false]
    exact fun s _ _ _ pc _ _ _ _ => .done (.inl (L.abort s pc))

/-! The two images -/

/-- The slots of the x86-64 image, and the functions in the System V convention. -/
def X64.lib : Lib where
  off := 0xdfe8
  calloc := { X64.call 0xdfe8 [(7, .word), (6, .word)] [(0, .word, 64)] importFrame with
    heap := true }
  free := { X64.call 0xdff0 [(7, .word)] [] importFrame with heap := true }
  abort := { X64.call 0xdff8 [] [] with heap := true, back := false }

theorem X64.lib_named : X64.lib.Named := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The slots of the AArch64 image, and the functions in the convention of macOS. -/
def A64.lib : Lib where
  off := 0xc000
  calloc := { A64.call 0xc000 [(0, .word), (1, .word)] [(0, .word, 64)] importFrame with
    heap := true }
  free := { A64.call 0xc008 [(0, .word)] [] importFrame with heap := true }
  abort := { A64.call 0xc010 [] [] with heap := true, back := false }

theorem A64.lib_named : A64.lib.Named := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end AsIf.Machine
