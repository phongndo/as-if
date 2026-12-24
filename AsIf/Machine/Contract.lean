import AsIf.Machine.Sem

/-!
What it means that a function of a program computes given results, in the calling convention of the
platform. `Implements` is the statement that all proofs about machine code end in, and that the
symbolic executor uses for a call.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- A calling convention: the decoder, the stack pointer, its value modulo `unit` at the start of a
function, and the register with the return address (`none`: it is on the stack). The registers that
a function keeps are in its `Call`, because the functions of a program can differ in them. -/
structure Abi where
  dec : Decoder
  sp : Nat
  mod : Nat
  link : Option Nat
  /-- The control words with rounding to nearest even that keep subnormal numbers. -/
  mode : W64 → Bool
  unit : Nat := 16
  /-- The program is loaded at a multiple of `page`. -/
  page : Nat := 1
  /-- Instructions are at multiples of `step`, and below `top` if it is a number. A processor faults
  when it goes to another address. -/
  step : Nat := 1
  top : Option Nat := none

/-- The return address at the start of a function. -/
def Abi.back (A : Abi) (s : State) : W64 :=
  match A.link with
  | some l => s.reg l
  | none => BitVec.ofNat 64 (s.mem.read (s.reg A.sp).toNat 8)

/-- The processor can go to this address without a fault. -/
def Abi.goes (A : Abi) (a : W64) : Prop :=
  a.toNat % A.step = 0 ∧ ∀ t, A.top = some t → a.toNat < t

/-- The stack pointer after the return. -/
def Abi.popped (A : Abi) (s : State) : W64 :=
  match A.link with
  | some _ => s.reg A.sp
  | none => s.reg A.sp + 8#64

/-- The bytes of the program are in memory. -/
def Program (P : List Chunk) (E : Env) (s : State) : Prop :=
  ∀ c ∈ P, c.Loaded E s.rd s.wr s.mem

/-- What a function may expect: the program is in memory, at a place where the processor can run it,
the stack has `frame` free bytes and the right alignment, the return address can be read and is one
that the processor can go to, and the control word has the usual mode. -/
structure Ready (A : Abi) (P : List Chunk) (E : Env) (frame : Nat) (s : State) : Prop where
  program : Program P E s
  place : E.base.toNat % A.page = 0
  top : ∀ t, A.top = some t → E.base.toNat + E.size ≤ t
  /-- The machine computes as this processor does with such a control word, and it has one. -/
  env : E.mode = A.mode
  mode : E.mode s.ctl = true
  align : (s.reg A.sp).toNat % A.unit = A.mod
  room : frame ≤ (s.reg A.sp).toNat
  stack : ∀ a, (s.reg A.sp).toNat - frame ≤ a → a < (s.reg A.sp).toNat → s.wr a = true
  /-- What the program may write it may read. -/
  sub : ∀ a, s.wr a = true → s.rd a = true
  back : A.link = none → allowed s.rd (s.reg A.sp).toNat 8 = true
  goes : A.goes (A.back s)

/-- What every function does at its end. `t` is the state after the return. Memory below the first
stack pointer may have changed for `c.frame` bytes, and so may bytes that the caller did not own. No
state is the return of a function that does not come back. -/
structure Returned (A : Abi) (c : Call) (s t : State) : Prop where
  back : c.back = true
  pc : t.pc = A.back s
  sp : t.reg A.sp = A.popped s
  keep : ∀ r ∈ c.keep, t.reg r = s.reg r
  mem : ∀ a, s.rd a = true → (a < (s.reg A.sp).toNat - c.frame ∨ (s.reg A.sp).toNat ≤ a) →
    t.mem a = s.mem a
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  live : t.live = s.live
  ctl : t.ctl = s.ctl

/-- The registers hold the arguments. -/
def Args (s : State) : List (Nat × Tag) → List W64 → Prop
  | [], [] => True
  | (r, t)::rs, a::as => t.Same (s.reg r) a ∧ Args s rs as
  | _, _ => False

/-- The registers hold the results `f j`, `f (j+1)`, ... -/
def Results (t : State) (f : Nat → W64) : Nat → List (Nat × Tag × Nat) → Prop
  | _, [] => True
  | j, (r, k, b)::rs => k.Same (t.reg r) (f j) ∧ (f j).toNat < 2^b ∧ Results t f (j+1) rs

/-- The function at the offset `entry` returns the results `f args` for all arguments with `pre`, or
ends in a state with `Ab`, for example in `abort`. If `c.back` is false, it ends in `Ab`. -/
def Implements (A : Abi) (P : List Chunk) (E : Env) (Ab : State → Prop) (entry : Nat) (c : Call)
    (pre : List W64 → Prop) (f : Nat → List W64 → W64) : Prop :=
  ∀ s args, s.pc = E.base + BitVec.ofNat 64 entry → Ready A P E c.frame s → Args s c.args args →
    pre args →
    Reach A.dec E (fun t => Ab t ∨ Returned A c s t ∧ Results t (f · args) 0 c.res) s

/-- A proof may use the place of the program, because `Ready` has it. -/
theorem Implements.placed {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {entry : Nat}
    {c : Call} {pre : List W64 → Prop} {f : Nat → List W64 → W64}
    (h : E.base.toNat % A.page = 0 → Implements A P E Ab entry c pre f) :
    Implements A P E Ab entry c pre f :=
  fun s args pc r => h r.place s args pc r

end AsIf.Machine
