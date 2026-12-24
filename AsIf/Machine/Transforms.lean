import AsIf.Machine.Contract

/-!
Contracts of functions that read and write arrays or allocate memory.

`Transforms` says that a function makes results and a new heap of its arguments and a heap. The heap
is any part of the memory that has what the function needs, and the rest does not change: `Rest` is
what the caller has besides, with the frame of the function and the program. So a contract is about
the arrays of the function only, and a caller can use it with all of its own heap.

A function that frees all that it allocates gives back the heap that it got. Its contract is the
same as that of a function without memory (`Transforms.implements`).
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- The function at the address `start` makes the results `vs` and the heap `h'` of its arguments
and the heap `h`, as `post` says, or it ends in a state with `Ab`. -/
def Transforms (A : Abi) (P : List Chunk) (E : Env) (Ab : State → Prop) (start : W64) (c : Call)
    (pre : List W64 → Heap → Prop) (post : List W64 → Heap → List W64 → Heap → Prop) : Prop :=
  ∀ s args R h, s.pc = start → Ready A P E c.frame (R.of s) → Args s c.args args → h.In R s →
    pre args h → Reach A.dec E (fun t => Ab t ∨ ∃ vs h', Returned A c (R.of s) (R.of t) ∧
      h'.In R t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
      post args h vs h') s

/-- The results of `f` as a list. -/
def outcomes (c : Call) (f : Nat → List W64 → W64) (args : List W64) : List W64 :=
  (List.range c.res.length).map (f · args)

variable {A : Abi} {P P' : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {start : W64}
  {entry : Nat} {pre : List W64 → Prop} {f : Nat → List W64 → W64}

theorem outcomes_length {args : List W64} : (outcomes c f args).length = c.res.length := by
  unfold outcomes; rw [List.length_map, List.length_range]

theorem outcomes_getD {args : List W64} {i : Nat} (lt : i < c.res.length) :
    (outcomes c f args).getD i 0#64 = f i args := by
  unfold outcomes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]; rfl

theorem Results.congr {t : State} {f g : Nat → W64} : ∀ {l : List (Nat × Tag × Nat)} {j : Nat},
    (∀ i, j ≤ i → i < j + l.length → f i = g i) → Results t f j l → Results t g j l
  | [], _, _, _ => trivial
  | (r, k, b)::l, j, e, ⟨s, lt, h⟩ => by
    rw [List.length_cons] at e
    rw [e j (Nat.le_refl j) (by omega)] at s lt
    exact ⟨s, lt, Results.congr (fun i a b => e i (by omega) (by omega)) h⟩

/-- A function that gives the heap back has the contract of a function without one. Its caller sees
nothing of the memory. -/
theorem Transforms.implements
    (h : Transforms A P E Ab (E.base + BitVec.ofNat 64 entry) c (fun args _ => pre args)
      (fun args h vs h' => vs = outcomes c f args ∧ h' = h)) :
    Implements A P E Ab entry c pre f := by
  intro s args pc ready ha hp
  refine (h s args ⟨s.rd, s.wr, s.live⟩ .empty pc ready ha (.empty s) hp).mono fun t => Or.imp id ?_
  rintro ⟨vs, h', r, i, _, res, rfl, rfl⟩
  have ⟨rd, wr, live⟩ := i.of_empty
  exact ⟨⟨r.back, r.pc, r.sp, r.keep, r.mem, rd, wr, live, r.ctl⟩,
    res.congr fun i _ lt => outcomes_getD (by omega)⟩

/-- A function without memory leaves every heap as it is. -/
theorem Implements.transforms (h : Implements A P E Ab entry c pre f) :
    Transforms A P E Ab (E.base + BitVec.ofNat 64 entry) c (fun args _ => pre args)
      (fun args h vs h' => vs = outcomes c f args ∧ h' = h) := by
  intro s args R K pc ready ha i hp
  have ready' : Ready A P E c.frame s := {
    program := fun d m => by
      have l := ready.program d m
      exact ⟨l.size, l.room, fun j a b => i.rd_rest (l.rd j a b),
        fun j a b => i.wr_not (l.rd j a b) (l.wr j a b), l.byte⟩
    place := ready.place
    top := ready.top
    env := ready.env
    mode := ready.mode
    align := ready.align
    room := ready.room
    stack := fun a l u => i.wr_rest (ready.stack a l u)
    sub := fun a w => by
      rw [i.wr, Bool.or_eq_true] at w
      exact w.elim (fun w => i.rd_rest (ready.sub a w)) fun w => i.rd_heap (K.sub a w)
    back := fun e => allowed_mono (ready.back e) fun _ => i.rd_rest
    goes := ready.goes }
  refine (h s args pc ready' ha hp).mono fun t => Or.imp id ?_
  rintro ⟨r, res⟩
  refine ⟨_, K, ⟨r.back, r.pc, r.sp, r.keep, fun a e o => r.mem a (i.rd_rest e) o, rfl, rfl, rfl,
    r.ctl⟩, i.congr r.rd r.wr r.live fun a e => ?_, outcomes_length,
    res.congr fun i _ lt => (outcomes_getD (by omega)).symm, rfl, rfl⟩
  -- the frame of the function is in the rest
  refine r.mem a (i.rd_heap e) (Decidable.byContradiction fun o => ?_)
  have f := i.not_heap (ready.sub a (ready.stack a (by
    show (s.reg A.sp).toNat - c.frame ≤ a; omega) (by show a < (s.reg A.sp).toNat; omega)))
  rw [e] at f; cases f

/-! What a program expects of the C library -/

/-- The stack that `calloc` and `free` may use. This is an assumption. -/
def importFrame : Nat := 65536

/-- `calloc` returns 0, or the address of a new block of zeros. -/
def callocPost (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  let n := (args.getD 0 0#64).toNat * (args.getD 1 0#64).toNat
  vs = [0#64] ∧ h' = h ∨ ∃ p : W64, p ≠ 0#64 ∧ vs = [p] ∧ p.toNat + n ≤ 2^64 ∧
    h.Fresh p.toNat n ∧ h' = h.alloc p.toNat n

/-- `malloc` returns 0, or the address of a new block with any bytes `b`. The address is a multiple
of `align`. -/
def mallocPost (align : Nat) (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  let n := (args.getD 0 0#64).toNat
  vs = [0#64] ∧ h' = h ∨ ∃ (p : W64) (b : List W64), p ≠ 0#64 ∧ vs = [p] ∧ p.toNat % align = 0 ∧
    p.toNat + n ≤ 2^64 ∧ b.length = n ∧ h.Fresh p.toNat n ∧
    h' = (h.alloc p.toNat n).fill 1 p.toNat b

/-- `free` takes 0 or the address of a block. All bytes of the block are in the heap: a function
cannot free memory that its caller does not give it. -/
def freePre (args : List W64) (h : Heap) : Prop :=
  args.getD 0 0#64 = 0#64 ∨ ∃ n, h.live (args.getD 0 0#64).toNat = some n ∧
    ∀ a, span (args.getD 0 0#64).toNat n a = true → h.rd a = true

def freePost (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  vs = [] ∧ h' = cond (args.getD 0 0#64 == 0#64) h
    (h.free (args.getD 0 0#64).toNat ((h.live (args.getD 0 0#64).toNat).getD 0))

end AsIf.Machine
