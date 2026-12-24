import AsIf.Machine.Sym

/-!
The meaning of the programs that `Sym.lean` writes, and the relation between a state of the executor
and a state of the machine. `Prog.wp X Q p ρ` says that the conditions of `p` hold on the way that
the definitions `ρ` take, and that `Q` holds at its end.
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

/-- The definitions, by number. -/
abbrev Defs := Nat → W64

def Defs.set (ρ : Defs) (i : Nat) (v : W64) : Defs := fun j => cond (Nat.beq j i) v (ρ j)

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
  mode : E.mode X.ctl = true

/-- The state `st` of the executor describes the state `s` of the machine. -/
structure Inv (C : Cfg) (E : Env) (X : Ctx) (st : St) (ρ : Defs) (s : State) : Prop where
  fixed : Fixed C E X ρ
  regs : ∀ r v, st.regs.get r = some v → v.Ok X.base ρ st.next (s.reg r)
  mem : Holds X ρ st.next st.mem s.mem
  /-- Memory that cannot be written has not changed. -/
  same : ∀ a, X.rd a = true → X.wr a = false → s.mem a = X.mem a
  rd : s.rd = X.rd
  wr : s.wr = X.wr
  ctl : s.ctl = X.ctl
  next : 128 ≤ st.next

end AsIf.Machine.Sym
