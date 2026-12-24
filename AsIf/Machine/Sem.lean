import AsIf.Machine.Heap
import AsIf.Machine.Sym

/-!
The meaning of the programs that `Sym.lean` writes, and the relation between a state of the executor
and a state of the machine. `Prog.wp X Q p ρ` says that the conditions of `p` hold on the way that
the definitions `ρ` take, and that `Q` holds at its end. `Prog.wpH X Q p h ρ` is the same for a
function that works on a heap: `h` is the heap now, and `Q` gets the one at the end.

The memory of the machine has two parts that do not meet. `Ctx` describes the one that the executor
follows itself: the stack, the program, and everything that the function leaves alone. The other is
the heap, which is empty for a function without pointers.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

/-- `x` is related to the value `v`, as described at `Tag`. -/
def Tag.Same (t : Tag) (x v : W64) : Prop :=
  match t with
  | .word => x = v
  | .d => x = v ∨ (isNaN64 x = true ∧ isNaN64 v = true)
  | .half => lo x = lo v
  | .s => lo x = lo v ∨ (isNaN32 (lo x) = true ∧ isNaN32 (lo v) = true)

/-- Everything outside of the executor that a program refers to. -/
structure Ctx where
  base : W64
  /-- Memory and permissions at the start. -/
  mem : Mem
  rd : Nat → Bool
  wr : Nat → Bool
  /-- The control word. -/
  ctl : W64
  rom : Chunk
  /-- Result `k` of the function `g`, and its condition. -/
  fn : Nat → Nat → List W64 → W64
  pre : Nat → List W64 → Prop

/-- The same for a function with a heap. -/
structure HCtx extends Ctx where
  /-- The condition of the function `g` on its arguments and the heap, and what it makes of them:
  results and a new heap. -/
  hpre : Nat → List W64 → Heap → Prop
  hpost : Nat → List W64 → Heap → List W64 → Heap → Prop
  /-- The blocks of `calloc` that are not in the heap. -/
  live : Nat → Option Nat

instance : Coe HCtx Ctx := ⟨HCtx.toCtx⟩

/-- The contracts of the functions that a program calls, by their numbers. -/
structure Specs where
  fn : Nat → Nat → List W64 → W64
  pre : Nat → List W64 → Prop
  hpre : Nat → List W64 → Heap → Prop := fun _ _ _ => False
  hpost : Nat → List W64 → Heap → List W64 → Heap → Prop := fun _ _ _ _ _ => False

/-- For a program without calls. -/
def Specs.none : Specs :=
  ⟨fun _ _ _ => 0#64, fun _ _ => True, fun _ _ _ => True, fun _ _ _ _ _ => True⟩

def HCtx.specs (X : HCtx) : Specs := ⟨X.fn, X.pre, X.hpre, X.hpost⟩

def HCtx.rest (X : HCtx) : Rest := ⟨X.rd, X.wr, X.live⟩

/-- The definitions, by number. -/
abbrev Defs := Nat → W64

def Defs.set (ρ : Defs) (i : Nat) (v : W64) : Defs := fun j => cond (Nat.beq j i) v (ρ j)

/-- The definitions `vs` from `i` on. -/
def Defs.loop (ρ : Defs) : Nat → List W64 → Defs
  | _, [] => ρ
  | i, v::vs => (Defs.loop ρ (i+1) vs).set i v

def Val.eval (B : W64) (ρ : Defs) : Val → W64
  | .const n => BitVec.ofNat 64 n
  | .image off => B + BitVec.ofNat 64 off
  | .node i => ρ i
  | .plus i off => ρ i + BitVec.ofNat 64 off
  | .mix i off => B + BitVec.ofNat 64 off + ρ i

/-- `n` constant bytes from the offset `p` on. -/
def Chunk.get (c : Chunk) (n : Nat) (p : W64) : W64 :=
  BitVec.ofNat 64 (c.data / 256^(p.toNat - c.off) % 256^n)

def Node.eval (X : Ctx) (ρ : Defs) : Node → W64
  | .un o a => o.eval (a.eval X.base ρ)
  | .bi o a b => o.eval (a.eval X.base ρ) (b.eval X.base ρ)
  | .tr o a b c => o.eval (a.eval X.base ρ) (b.eval X.base ρ) (c.eval X.base ρ)
  | .load n a => BitVec.ofNat 64 (X.mem.read (a.eval X.base ρ).toNat n)
  | .rom n off i => X.rom.get n (BitVec.ofNat 64 off + ρ i)
  | .app g k l => X.fn g k (l.map (·.eval X.base ρ))

def Need.holds (X : Ctx) (ρ : Defs) : Need → Prop
  | .num64 a => isNaN64 (a.eval X.base ρ) = false
  | .num32 a => isNaN32 (lo (a.eval X.base ρ)) = false
  | .nonzero a => a.eval X.base ρ ≠ 0#64
  | .can w a n => allowed (cond w X.wr X.rd) (a.eval X.base ρ).toNat n = true
  | .apart a n b m => (a.eval X.base ρ).toNat + n ≤ (b.eval X.base ρ).toNat ∨
      (b.eval X.base ρ).toNat + m ≤ (a.eval X.base ρ).toNat
  | .table n off i => X.rom.off ≤ (BitVec.ofNat 64 off + ρ i).toNat ∧
      (BitVec.ofNat 64 off + ρ i).toNat + n ≤ X.rom.off + X.rom.size
  | .pre g l => X.pre g (l.map (·.eval X.base ρ))

/-- `b` is a word that `Prog.any` allows. -/
def Fits (B : W64) (ρ : Defs) (r : Option (Tag × Val)) (b : W64) : Prop :=
  match r with
  | none => True
  | some (t, a) => t.Same b (a.eval B ρ)

def Prog.wp (X : Ctx) (Q : Exit → Defs → Prop) : Prog → Defs → Prop
  | .bind i nd k, ρ => k.wp X Q (ρ.set i (nd.eval X ρ))
  | .need p k, ρ => p.holds X ρ ∧ k.wp X Q ρ
  | .test c yes no, ρ => cond (c.eval X.base ρ == 0#64) (no.wp X Q ρ) (yes.wp X Q ρ)
  | .any i r k, ρ => ∀ b, Fits X.base ρ r b → k.wp X Q (ρ.set i b)
  | .stop e, ρ => Q e ρ
  | .quit, _ => True
  | .fail _, _ => False
  -- a function without a heap does none of these
  | .peek .., _ | .put .., _ | .heap .., _ => False

/-- What is to prove at an end: the heap there, the end, and the definitions. -/
abbrev Post := Heap → Exit → Defs → Prop

def Prog.wpH (X : HCtx) (Q : Post) : Prog → Heap → Defs → Prop
  | .bind i nd k, h, ρ => k.wpH X Q h (ρ.set i (nd.eval X ρ))
  | .need p k, h, ρ => p.holds X ρ ∧ k.wpH X Q h ρ
  | .test c yes no, h, ρ => cond (c.eval X.base ρ == 0#64) (no.wpH X Q h ρ) (yes.wpH X Q h ρ)
  | .any i r k, h, ρ => ∀ b, Fits X.base ρ r b → k.wpH X Q h (ρ.set i b)
  | .stop e, h, ρ => Q h e ρ
  | .quit, _, _ => True
  | .fail _, _, _ => False
  | .peek i n a k, h, ρ => allowed h.rd (a.eval X.base ρ).toNat n = true ∧
      k.wpH X Q h (ρ.set i (BitVec.ofNat 64 (h.mem.read (a.eval X.base ρ).toNat n)))
  | .put n a v k, h, ρ => allowed h.wr (a.eval X.base ρ).toNat n = true ∧
      k.wpH X Q (h.store (a.eval X.base ρ).toNat n (v.eval X.base ρ).toNat) ρ
  | .heap g l i r k, h, ρ => X.hpre g (l.map (·.eval X.base ρ)) h ∧ ∀ vs h', vs.length = r →
      X.hpost g (l.map (·.eval X.base ρ)) h vs h' → k.wpH X Q h' (ρ.loop i vs)

theorem Prog.wpH_mono {X : HCtx} {Q Q' : Post} (m : ∀ h e ρ, Q h e ρ → Q' h e ρ) :
    ∀ {p : Prog} {h : Heap} {ρ : Defs}, p.wpH X Q h ρ → p.wpH X Q' h ρ
  | .bind _ _ k, _, _, w => wpH_mono m (p := k) w
  | .need _ k, _, _, w | .peek _ _ _ k, _, _, w | .put _ _ _ k, _, _, w =>
    ⟨w.1, wpH_mono m (p := k) w.2⟩
  | .test c y n, h, ρ, w => by
    unfold Prog.wpH at w ⊢
    cases z : c.eval X.base ρ == 0#64 with
    | true => rw [z] at w; exact wpH_mono m (p := n) w
    | false => rw [z] at w; exact wpH_mono m (p := y) w
  | .any _ _ k, _, _, w => fun b f => wpH_mono m (p := k) (w b f)
  | .stop _, _, _, w => m _ _ _ w
  | .quit, _, _, _ => trivial
  | .fail _, _, _, w => w.elim
  | .heap _ _ _ _ k, _, _, w =>
    ⟨w.1, fun vs h' len post => wpH_mono m (p := k) (w.2 vs h' len post)⟩

/-- A function without a heap leaves any heap as it is. -/
theorem Prog.wp_heap {X : HCtx} {Q : Exit → Defs → Prop} {h : Heap} : ∀ {p : Prog} {ρ : Defs},
    p.wp X.toCtx Q ρ → p.wpH X (fun h' e ρ => h' = h ∧ Q e ρ) h ρ
  | .bind _ _ k, _, w => wp_heap (p := k) w
  | .need _ k, _, w => ⟨w.1, wp_heap (p := k) w.2⟩
  | .test c y n, ρ, w => by
    unfold Prog.wp at w
    unfold Prog.wpH
    cases z : c.eval X.base ρ == 0#64 with
    | true => rw [z] at w; exact wp_heap (p := n) w
    | false => rw [z] at w; exact wp_heap (p := y) w
  | .any _ _ k, _, w => fun b f => wp_heap (p := k) (w b f)
  | .stop _, _, w => ⟨rfl, w⟩
  | .quit, _, _ => trivial

/-! The relation between the executor and the machine -/

/-- The definitions that a value uses are below `n`. -/
def Val.below (n : Nat) : Val → Prop
  | .const _ | .image _ => True
  | .node i | .plus i _ | .mix i _ => i < n

/-- `x` is what the executor knows as `a`. -/
structure SV.Ok (B : W64) (ρ : Defs) (n : Nat) (a : SV) (x : W64) : Prop where
  same : a.tag.Same x (a.val.eval B ρ)
  bits : (a.val.eval B ρ).toNat < 2^a.bits
  below : a.val.below n

/-- The memory `m` comes from that at the start by the writes, latest first. This is about the
bytes that the program may read. -/
def Holds (X : Ctx) (ρ : Defs) (n : Nat) : List Write → Mem → Prop
  | [], m => ∀ a, X.rd a = true → m a = X.mem a
  | w::ws, m => w.addr.below n ∧ (w.addr.eval X.base ρ).toNat + w.n ≤ 2^64 ∧
    ∃ m', Holds X ρ n ws m' ∧ match w.sv with
      | none => ∀ a, X.rd a = true → (a < (w.addr.eval X.base ρ).toNat ∨
          (w.addr.eval X.base ρ).toNat + w.n ≤ a) → m a = m' a
      | some v => ∃ x, v.Ok X.base ρ n x ∧ (w.n = 8 ∨ v.tag ≠ .d ∧ (v.tag = .word → v.bits ≤ 8*w.n)
          ∧ (v.tag ≠ .word → w.n = 4)) ∧
          allowed X.rd (w.addr.eval X.base ρ).toNat w.n = true ∧
          ∀ a, X.rd a = true → m a = m'.write (w.addr.eval X.base ρ).toNat w.n x.toNat a

/-- Later definitions do not change earlier ones. -/
def Grows (ρ ρ' : Defs) (n n' : Nat) : Prop := n ≤ n' ∧ ∀ i, i < n → ρ' i = ρ i

/-- The part of the stack that the function may use. `ρ C.sp` is the first stack pointer. -/
structure Stack (C : Cfg) (X : Ctx) (ρ : Defs) : Prop where
  room : C.frame ≤ (ρ C.sp).toNat
  rd : ∀ a, (ρ C.sp).toNat - C.frame ≤ a → a < (ρ C.sp).toNat → X.rd a = true
  wr : ∀ a, (ρ C.sp).toNat - C.frame ≤ a → a < (ρ C.sp).toNat → X.wr a = true

/-- The bytes of a chunk are in memory and can be read and not written. -/
structure Chunk.Loaded (c : Chunk) (E : Env) (rd wr : Nat → Bool) (m : Mem) : Prop where
  size : c.off + c.size ≤ E.size
  room : 0 < c.size → E.base.toNat + (c.off + c.size) ≤ 2^64
  rd : ∀ i, c.off ≤ i → i < c.off + c.size → rd (E.base.toNat + i) = true
  wr : ∀ i, c.off ≤ i → i < c.off + c.size → wr (E.base.toNat + i) = false
  byte : ∀ i, c.off ≤ i → i < c.off + c.size → (m (E.base.toNat + i)).toNat = c.byte i

/-- The definition `i` holds what is in the slot at the offset `off`. -/
structure Slot (E : Env) (X : Ctx) (ρ : Defs) (i off : Nat) : Prop where
  lt : i < 128
  rd : allowed X.rd (E.base + BitVec.ofNat 64 off).toNat 8 = true
  wr : ∀ a, (E.base + BitVec.ofNat 64 off).toNat ≤ a →
    a < (E.base + BitVec.ofNat 64 off).toNat + 8 → X.wr a = false
  val : ρ i = BitVec.ofNat 64 (X.mem.read (E.base + BitVec.ofNat 64 off).toNat 8)

/-- What does not change during an execution. -/
structure Fixed (C : Cfg) (E : Env) (X : Ctx) (ρ : Defs) : Prop where
  base : X.base = E.base
  rom : X.rom = C.rom
  code : C.code.Loaded E X.rd X.wr X.mem
  const : C.rom.Loaded E X.rd X.wr X.mem
  stack : Stack C X ρ
  align : (ρ C.sp).toNat % C.unit = C.mod
  /-- What the program may write it may read. -/
  sub : ∀ a, X.wr a = true → X.rd a = true
  sp : C.sp < 128
  /-- The place of the program, as in `Ready`. -/
  place : E.base.toNat % C.page = 0
  top : ∀ t, C.top = some t → E.base.toNat + E.size ≤ t
  env : E.mode = C.mode
  mode : E.mode X.ctl = true
  slots : ∀ p ∈ C.imports, Slot E X ρ p.1 p.2.1

/-- The state `st` of the executor and the heap `K` describe the state `s` of the machine. -/
structure Inv (C : Cfg) (E : Env) (X : HCtx) (K : Heap) (st : St) (ρ : Defs) (s : State) :
    Prop where
  fixed : Fixed C E X ρ
  regs : ∀ r v, st.regs.get r = some v → v.Ok X.base ρ st.next (s.reg r)
  mem : Holds X ρ st.next st.mem s.mem
  /-- Memory that cannot be written has not changed. -/
  same : ∀ a, X.rd a = true → X.wr a = false → s.mem a = X.mem a
  heap : K.In X.rest s
  ctl : s.ctl = X.ctl
  next : 128 ≤ st.next

end AsIf.Machine.Sym
