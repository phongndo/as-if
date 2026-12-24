import AsIf.GPU.PTX64.Func
import AsIf.Machine.Transforms

/-!
How a thread executes the functions of a PTX module.

A function has its own registers. They are arbitrary at its start, except for the numbers below 112,
which are its parameters, the end of its memory in `.local` and the addresses of its tables. A call
gives the function a new piece of memory in `.local` with arbitrary contents, at any aligned address
where nothing else is. It is gone after `ret`. The registers of the caller stay, but the carry flag
is arbitrary after a call. PTX does not say how many calls fit into the memory of a thread, or what
happens if one does not. So the thread can stop with `full` at every call, whatever memory is left.
A theorem here says what a function returns if the thread does not stop, and not how much memory it
needs. That a thread without enough memory stops, and does not go on with damaged memory, is an
ASSUMPTION. By the CUDA C++ Programming Guide 12.6, 3.2.13, the kernel call fails then, with a stack
overflow error or an unspecified launch error. A call that does not fit the called function is no
stop: the thread has no step there.

A function that the module does not have is a function of the system (`World.sys`). `System` is the
ASSUMPTION about the two that the library calls, `malloc` and `free`: `malloc` returns 0 or a new
block with any contents, and `free` takes such a block away. These are the CUDA system calls with
these names ("System Calls" in the PTX Writer's Guide to Interoperability). The CUDA Programming
Guide says that `malloc` returns NULL if there is not enough memory, that its blocks are aligned to
16 bytes, and that `free` ignores NULL. `System` asks only for 8 bytes. There is no `calloc` on the
GPU: `asif_ptx_calloc` in kernels/ptx/math64/memory.ptx writes the zeros itself. `asif_ptx_abort`
there is `trap; exit;`, which ends the thread.

A step that the PTX manual leaves undefined, such as an access outside of the allowed bytes, does
not exist here: a thread that arrives there does not `Reach` anything. The other threads of the GPU
are not modeled. They must not write the memory that this one reads. This file is trusted.
-/

namespace AsIf.GPU.PTX64

set_option autoImplicit false

open AsIf.Math64 AsIf.Machine Sym

/-- A `.global` variable that nothing writes: `size` bytes as one number, lowest byte first. -/
structure Table where
  name : Nat
  align : Nat
  size : Nat
  data : Nat
  deriving DecidableEq, Repr

/-- A module on a GPU: its functions and tables, the addresses of the tables, and the choices that
PTX leaves open, as in `AsIf.Machine.Env`. -/
structure World where
  lib : List Func
  tables : List Table
  addr : Nat → W64
  nan1 : Nat → Un → W64 → W64
  nan2 : Nat → Bi → W64 → W64 → W64
  nan3 : Nat → Tr → W64 → W64 → W64 → W64
  junk : Nat → Nat → W64
  /-- `sys n s t`: the function `n` of the system can go from the state `s` to `t`. -/
  sys : Nat → State → State → Prop := fun _ _ _ => False

def World.find (W : World) (name : Nat) : Option Func := W.lib.find? fun f => Nat.beq f.name name

/-- What the micro-operations of the function `f` refer to. -/
def World.env (W : World) (f : Func) : Env where
  base := match f.tables with
    | t :: _ => W.addr t
    | [] => 0#64
  size := 0
  mode := fun _ => true
  nan1 := W.nan1
  nan2 := W.nan2
  nan3 := W.nan3
  junk := W.junk
  ext := fun _ _ _ => False

/-- The tables are in memory, aligned, and nothing may write them. -/
def World.Loaded (W : World) (s : State) : Prop :=
  ∀ t ∈ W.tables, (W.addr t.name).toNat % t.align = 0 ∧ (W.addr t.name).toNat + t.size ≤ 2^64 ∧
    ∀ i, i < t.size → s.rd ((W.addr t.name).toNat + i) = true ∧
      s.wr ((W.addr t.name).toNat + i) = false ∧
      (s.mem ((W.addr t.name).toNat + i)).toNat = t.data / 256^i % 256

inductive Stop where
  /-- `exit` or `trap`, or a call for which the memory of the thread was not enough. -/
  | exit | full
  deriving DecidableEq, Repr

/-- A function that waits for the end of a call: the number of the `call`, its state, and where the
memory of the called function starts. -/
structure Frame where
  f : Func
  pos : Nat
  s : State
  start : Nat

/-- A thread before statement `pos` of `f`. `State.pc` and `State.ctl` are not used. -/
structure Thread where
  f : Func
  pos : Nat
  s : State
  up : List Frame
  stop : Option Stop := none

/-- The next step. -/
def State.next (s : State) : State := { s with tick := s.tick + 1 }

/-- `n` bytes from `d` on are free for the memory of a function. -/
structure Free (f : Func) (s : State) (d : Nat) : Prop where
  align : d % f.align = 0
  room : d + f.size < 2^64
  none : ∀ a, d ≤ a → a < d + f.size → s.rd a = false

/-- The address `a` is one of `n` bytes from `d` on. -/
def inside (d n a : Nat) : Bool := Nat.ble d a && Nat.blt a (d + n)

/-- `t` is a state at the start of the function `f`, called in the state `s`, with its memory at
`d`. -/
structure Enters (W : World) (f : Func) (s : State) (d : Nat) (t : State) : Prop where
  args : ∀ i, i < 64 → t.reg i = s.reg (outSlot 0 (4*i))
  local' : t.reg localEnd = BitVec.ofNat 64 (d + f.size)
  tables : ∀ k n, f.tables[k+1]? = some n → t.reg (tableAt (k+1)) = W.addr n
  mem : ∀ a, s.rd a = true → t.mem a = s.mem a
  rd : ∀ a, t.rd a = (s.rd a || inside d f.size a)
  wr : ∀ a, t.wr a = (s.wr a || inside d f.size a)
  live : t.live = s.live
  ctl : t.ctl = s.ctl
  tick : t.tick = s.tick + 1

/-- `t` is a state of the caller after the end of the function `f`. `s` is the state at its `ret`,
and `c` waits for it. -/
structure Leaves (f : Func) (c : Frame) (s t : State) : Prop where
  res : ∀ i, i < 8 → t.reg (gotSlot (4*i)) = s.reg (retSlot (4*i))
  regs : ∀ r, r ≠ carryFlag → (∀ i, i < 8 → r ≠ gotSlot (4*i)) → t.reg r = c.s.reg r
  mem : t.mem = s.mem
  rd : ∀ a, t.rd a = (s.rd a && !inside c.start f.size a)
  wr : ∀ a, t.wr a = (s.wr a && !inside c.start f.size a)
  live : t.live = s.live
  ctl : t.ctl = s.ctl
  tick : t.tick = s.tick + 1

/-- `t` is a state of the caller after a function of the system, which was called in the state `s`.
What the function does to the memory is in `World.sys`. -/
structure Resumes (s t : State) : Prop where
  regs : ∀ r, r ≠ carryFlag → (∀ i, i < 8 → r ≠ gotSlot (4*i)) → t.reg r = s.reg r
  ctl : t.ctl = s.ctl
  tick : t.tick = s.tick + 1

inductive Step (W : World) : Thread → Thread → Prop where
  | op {f i s up ms t} : f.code[i]? = some (.op ms) → execAll (W.env f) ms s = some t →
      Step W ⟨f, i, s, up, none⟩ ⟨f, i+1, State.next t, up, none⟩
  | label {f i s up l} : f.code[i]? = some (.label l) →
      Step W ⟨f, i, s, up, none⟩ ⟨f, i+1, State.next s, up, none⟩
  | jump {f i s up l} : f.code[i]? = some (.jump l) →
      Step W ⟨f, i, s, up, none⟩ ⟨f, l, State.next s, up, none⟩
  | branch {f i s up neg p l} : f.code[i]? = some (.branch neg p l) →
      Step W ⟨f, i, s, up, none⟩
        ⟨f, cond ((s.reg p == 0#64) == neg) l (i+1), State.next s, up, none⟩
  | call {f i s up n sizes res g d t} : f.code[i]? = some (.call n sizes res) →
      W.find n = some g → g.params = sizes → g.res = res → Free g s d → Enters W g s d t →
      Step W ⟨f, i, s, up, none⟩ ⟨g, 0, t, ⟨f, i, s, d⟩ :: up, none⟩
  | full {f i s up n sizes res g} : f.code[i]? = some (.call n sizes res) →
      W.find n = some g → g.params = sizes → g.res = res →
      Step W ⟨f, i, s, up, none⟩ ⟨f, i, s, up, some .full⟩
  | sys {f i s up n sizes res t} : f.code[i]? = some (.call n sizes res) → W.find n = none →
      W.sys n s t → Resumes s t → Step W ⟨f, i, s, up, none⟩ ⟨f, i+1, t, up, none⟩
  | sysFull {f i s up n sizes res t} : f.code[i]? = some (.call n sizes res) → W.find n = none →
      W.sys n s t → Resumes s t → Step W ⟨f, i, s, up, none⟩ ⟨f, i, s, up, some .full⟩
  | ret {f i s c up t} : f.code[i]? = some .ret → Leaves f c s t →
      Step W ⟨f, i, s, c :: up, none⟩ ⟨c.f, c.pos + 1, t, up, none⟩
  | exit {f i s up} : f.code[i]? = some .exit → Step W ⟨f, i, s, up, none⟩ ⟨f, i, s, up, some .exit⟩
  | trap {f i s up} : f.code[i]? = some .trap → Step W ⟨f, i, s, up, none⟩ ⟨f, i, s, up, some .exit⟩

/-- Every execution from `t` arrives at a thread with `P` after finitely many steps. -/
inductive Reach (W : World) (P : Thread → Prop) : Thread → Prop where
  | done {t} : P t → Reach W P t
  | step {t} : (∃ u, Step W t u) → (∀ u, Step W t u → Reach W P u) → Reach W P t

/-- A state in which the function `f` can start: its tables are in memory, and the bytes of its
memory in `.local` are its own. -/
structure Starts (W : World) (f : Func) (s : State) : Prop where
  loaded : W.Loaded s
  tables : ∀ k n, f.tables[k+1]? = some n → s.reg (tableAt (k+1)) = W.addr n
  room : f.size ≤ (s.reg localEnd).toNat
  align : ((s.reg localEnd).toNat - f.size) % f.align = 0
  own : ∀ a, (s.reg localEnd).toNat - f.size ≤ a → a < (s.reg localEnd).toNat → s.wr a = true
  /-- What the thread may write it may read. -/
  sub : ∀ a, s.wr a = true → s.rd a = true

/-! ## Contracts -/

/-- What a function computes: its arguments and results are registers of the function, as in
`AsIf.Machine.Call`. `quits` says that it may end the thread, as `abort` does. -/
structure Spec where
  args : List (Nat × Tag)
  res : List (Nat × Tag × Nat)
  pre : List W64 → Prop := fun _ => True
  f : Nat → List W64 → W64
  quits : Bool := false

/-- `t` is at a `ret` of `g`, which started in the state `s`. Only the memory of `g` in `.local` can
be different for a reader. -/
structure Ends (g : Func) (s : State) (up : List Frame) (t : Thread) : Prop where
  f : t.f = g
  up : t.up = up
  stop : t.stop = none
  ret : g.code[t.pos]? = some .ret
  mem : ∀ a, s.rd a = true → (a < (s.reg localEnd).toNat - g.size ∨ (s.reg localEnd).toNat ≤ a) →
    t.s.mem a = s.mem a
  rd : t.s.rd = s.rd
  wr : t.s.wr = s.wr
  live : t.s.live = s.live
  ctl : t.s.ctl = s.ctl

/-- The outcomes of `g` from the state `s` on: it is at a `ret` with the results `c.f args`, or the
thread has stopped at a call (`full`), or by `exit` or `trap` if `c.quits`. -/
def Outcome (g : Func) (c : Spec) (s : State) (up : List Frame) (t : Thread) : Prop :=
  t.stop = some .full ∨ (c.quits = true ∧ t.stop = some .exit) ∨
    Ends g s up t ∧ ∀ args, Args s c.args args → c.pre args → Results t.s (c.f · args) 0 c.res

/-- Every execution of `g` with arguments that satisfy `c.pre` has one of the outcomes above. -/
def Fulfils (W : World) (g : Func) (c : Spec) : Prop :=
  ∀ s up, Starts W g s → (∃ args, Args s c.args args ∧ c.pre args) →
    Reach W (Outcome g c s up) ⟨g, 0, s, up, none⟩

/-! ## Contracts with a heap -/

/-- What a function does with arrays and blocks of `malloc`, as in `AsIf.Machine.Transforms`:
`pre args h` is what it needs of its arguments and the heap `h`, and `post args h vs h'` says which
results `vs` and which heap `h'` it makes. -/
structure HSpec where
  args : List (Nat × Tag)
  res : List (Nat × Tag × Nat)
  pre : List W64 → Heap → Prop
  post : List W64 → Heap → List W64 → Heap → Prop
  quits : Bool := false

/-- The function `g` can start in the state `s` with the arguments `as` and the heap `h`. `R` is
the rest of the memory. It has the tables, and the memory of `g` in `.local`. -/
structure Given (W : World) (g : Func) (c : HSpec) (s : State) (as : List W64) (R : Rest)
    (h : Heap) : Prop where
  starts : Starts W g (R.of s)
  args : Args s c.args as
  heap : h.In R s
  pre : c.pre as h

/-- The state `t` has results and a heap as `c.post` says, and the rest of the memory `R` is as in
the state `s`, except for the memory of `g` in `.local`. -/
def Made (g : Func) (c : HSpec) (s t : State) (args : List W64) (R : Rest) (h : Heap) : Prop :=
  ∃ vs h', (∀ a, R.rd a = true → (a < (s.reg localEnd).toNat - g.size ∨
      (s.reg localEnd).toNat ≤ a) → t.mem a = s.mem a) ∧
    h'.In R t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧ c.post args h vs h'

/-- The thread `t` is at a `ret` of `g`, for the same callers. -/
structure AtRet (g : Func) (s : State) (up : List Frame) (t : Thread) : Prop where
  f : t.f = g
  up : t.up = up
  stop : t.stop = none
  ret : g.code[t.pos]? = some .ret
  ctl : t.s.ctl = s.ctl

/-- The outcomes of `g` from the state `s` on, as in `Outcome`. -/
def HOutcome (W : World) (g : Func) (c : HSpec) (s : State) (up : List Frame) (t : Thread) : Prop :=
  t.stop = some .full ∨ (c.quits = true ∧ t.stop = some .exit) ∨
    AtRet g s up t ∧ ∀ args R h, Given W g c s args R h → Made g c s t.s args R h

/-- Every execution of `g` with a heap that satisfies `c.pre` has one of the outcomes above. -/
def HFulfils (W : World) (g : Func) (c : HSpec) : Prop :=
  ∀ s up, (∃ args R h, Given W g c s args R h) → Reach W (HOutcome W g c s up) ⟨g, 0, s, up, none⟩

/-! ## The system -/

/-- The places of the arguments and the results of a function, in the registers of its caller. -/
def sent (l : List (Nat × Tag)) : List (Nat × Tag) := l.map fun p => (outSlot 0 (4 * p.1), p.2)
def got (l : List (Nat × Tag × Nat)) : List (Nat × Tag × Nat) := l.map fun p => (p.1 + 32, p.2)

/-- A function with the contract `c` is called in the state `s`. -/
structure Asks (c : HSpec) (s : State) (as : List W64) (R : Rest) (h : Heap) : Prop where
  args : Args s (sent c.args) as
  heap : h.In R s
  sub : ∀ a, R.wr a = true → R.rd a = true
  pre : c.pre as h

/-- The outcome `t` of the call keeps the contract `c`, and it does not change the rest of the
memory. -/
def Answers (c : HSpec) (s t : State) (args : List W64) (R : Rest) (h : Heap) : Prop :=
  ∃ vs h', (∀ a, R.rd a = true → t.mem a = s.mem a) ∧ h'.In R t ∧ vs.length = c.res.length ∧
    Results t (vs.getD · 0#64) 0 (got c.res) ∧ c.post args h vs h'

/-- The function `n` is not in the module, it returns, and all its outcomes keep the contract, for
every part of the memory that is taken as its heap. -/
structure External (W : World) (n : Nat) (c : HSpec) : Prop where
  absent : W.find n = none
  returns : ∀ s args R h, Asks c s args R h → ∃ t, W.sys n s t ∧ Resumes s t
  obeys : ∀ s t, W.sys n s t → Resumes s t → ∀ args R h, Asks c s args R h → Answers c s t args R h

def mallocSpec : HSpec := ⟨[(0, .word)], [(retSlot 0, .word, 64)], fun _ _ => True, mallocPost 8,
  false⟩
def freeSpec : HSpec := ⟨[(0, .word)], [], freePre, freePost, false⟩

/-- What is ASSUMED about the functions of the system. -/
structure System (W : World) : Prop where
  malloc : External W (ptx% "malloc") mallocSpec
  free : External W (ptx% "free") freeSpec

end AsIf.GPU.PTX64
