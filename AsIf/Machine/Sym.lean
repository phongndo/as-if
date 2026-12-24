import AsIf.Machine.Basic

/-!
A symbolic executor for the micro-operation machine.

`run C fuel off st` executes the code from an offset on, with registers and memory cells that hold
expressions, and writes the result as a `Prog`: a list of definitions, tests, and conditions that
somebody has to prove, with the final registers at each end. The kernel evaluates it on the bytes of a
function. `Sound.lean` proves that every execution follows this program, so nothing here is trusted.

The values of a `Prog` are those of the operations in `Word.lean`, where every NaN is one fixed word.
The hardware may have other bits in a NaN. A `Tag` says how a register and its value are related, and
an operation that reads the bits of a number asks for a proof that it is no NaN.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

/-! A map from register numbers. A path has the low bits of the number, and a leaf has the rest of
it, so a leaf holds one register at a time: two numbers that differ by a multiple of the size push
each other out. A value that is lost this way is unknown, and all numbers are allowed. -/

inductive Map (α : Type) where
  | leaf (i : Nat) (v : Option α)
  | fork (l r : Map α)
  deriving DecidableEq, Repr

def Map.get {α : Type} : Map α → Nat → Option α
  | .leaf j v, i => cond (Nat.beq j i) v none
  | .fork l r, i => cond (Nat.beq (i % 2) 0) (l.get (i/2)) (r.get (i/2))

def Map.put {α : Type} : Map α → Nat → Option α → Map α
  | .leaf _ _, i, v => .leaf i v
  | .fork l r, i, v =>
    cond (Nat.beq (i % 2) 0) (.fork (l.put (i/2) v) r) (.fork l (r.put (i/2) v))

def Map.empty {α : Type} : Nat → Map α
  | 0 => .leaf 0 none
  | d+1 => .fork (Map.empty d) (Map.empty d)

/-! Values -/

/-- How a register `x` is related to its value `v`. `word`: they are equal. `d`: equal, or both a
binary64 NaN. `half`: their low halves are equal. `s`: their low halves are equal, or both a
binary32 NaN. -/
inductive Tag where
  | word | d | half | s
  deriving DecidableEq, Repr

def Tag.of : Kind → Tag
  | .word => .word
  | .d => .d
  | .s => .s

/-- A value: a number, an address in the program, or the definition number `i`, with an offset. The
definitions below 128 are the registers at the start. -/
inductive Val where
  | const (n : Nat)
  | image (off : Nat)
  | node (i : Nat)
  | plus (i off : Nat)
  /-- The address `off` in the program plus the definition `i`. -/
  | mix (i off : Nat)
  deriving DecidableEq, Repr

/-- A value that is below `2^bits`, with its relation to the register. -/
structure SV where
  tag : Tag
  bits : Nat
  val : Val
  deriving DecidableEq, Repr

inductive Node where
  | un (o : Un) (a : Val)
  | bi (o : Bi) (a b : Val)
  | tr (o : Tr) (a b c : Val)
  /-- `n` bytes of the memory at the start. -/
  | load (n : Nat) (a : Val)
  /-- `n` constant bytes of the program from `off` plus the definition `i` on. -/
  | rom (n off i : Nat)
  /-- Result `k` of the function `g`. -/
  | app (g k : Nat) (args : List Val)
  deriving DecidableEq, Repr

/-- What has to be proved about the values. -/
inductive Need where
  | num64 (a : Val)
  | num32 (a : Val)
  | nonzero (a : Val)
  /-- The program may write (`w`) or read `n` bytes from `a` on. -/
  | can (w : Bool) (a : Val) (n : Nat)
  /-- The `n` bytes from `a` on and the `m` bytes from `b` on do not meet. -/
  | apart (a : Val) (n : Nat) (b : Val) (m : Nat)
  /-- `off` plus the definition `i` is the offset of `n` constant bytes. -/
  | table (n off i : Nat)
  /-- The condition of the function `g`. -/
  | pre (g : Nat) (args : List Val)
  deriving DecidableEq, Repr

/-- `n` bytes at `addr` hold a value, or something unknown. -/
structure Write where
  addr : Val
  n : Nat
  sv : Option SV
  deriving DecidableEq, Repr

structure Exit where
  pc : Val
  regs : List (Nat × SV)
  mem : List Write
  deriving DecidableEq, Repr

inductive Prog where
  | bind (i : Nat) (nd : Node) (k : Prog)
  | need (p : Need) (k : Prog)
  /-- `yes` if the value is not zero. -/
  | test (c : Val) (yes no : Prog)
  /-- Definition `i` is any word, or any word that has the given relation to a value. -/
  | any (i : Nat) (r : Option (Tag × Val)) (k : Prog)
  | stop (e : Exit)
  /-- Definition `i` is what the `n` bytes from `a` on in the heap hold. -/
  | peek (i n : Nat) (a : Val) (k : Prog)
  /-- The `n` low bytes of `v` are stored in the heap from `a` on. -/
  | put (n : Nat) (a v : Val) (k : Prog)
  /-- The function `g` changes the heap. Its `r` results are the definitions from `i` on. -/
  | heap (g : Nat) (args : List Val) (i r : Nat) (k : Prog)
  /-- A call that does not come back. -/
  | quit
  | fail (off : Nat)
  deriving DecidableEq, Repr

/-- What is known at a point of an execution. The latest write is first. -/
structure St where
  regs : Map SV
  mem : List Write
  next : Nat

/-! What the executor knows about the program -/

/-- Bytes of the program: `size` bytes from `off` on, as one number with the lowest byte first. -/
structure Chunk where
  off : Nat
  size : Nat
  data : Nat

def Chunk.byte (c : Chunk) (i : Nat) : Nat := c.data / 256^(i - c.off) % 256

/-- `n` bytes from `off` on. A shift of a long number is much faster than the division that defines
its bytes. -/
def Chunk.piece (c : Chunk) (off n : Nat) : Nat :=
  Nat.shiftRight c.data (8 * (off - c.off)) % 256^n

/-- `n` bytes from `off` on, if they are in the chunk. -/
def Chunk.read (c : Chunk) (off n : Nat) : Option Nat :=
  cond (Nat.ble c.off off && Nat.ble (off+n) (c.off+c.size)) (some (c.piece off n)) none

/-- A function that is called and not entered. The callee may change `frame` bytes below the stack
pointer that it gets. -/
structure Call where
  id : Nat
  args : List (Nat × Tag)
  /-- Register, relation and number of bits of each result. -/
  res : List (Nat × Tag × Nat)
  frame : Nat
  /-- The registers that the function keeps, without the stack pointer. -/
  keep : List Nat
  /-- Whether the function can return. `abort` does not. -/
  back : Bool := true
  /-- Whether the contract of the function is about the heap. -/
  heap : Bool := false

/-- A decoder that does not read the bytes. -/
structure Listing (D : Decoder) where
  insn : Nat → Option Insn
  same : ∀ w off, D w off = insn off

structure Cfg where
  dec : Decoder
  /-- The code of the program with the 16 bytes that follow it, and the constants. -/
  code : Chunk
  rom : Chunk
  /-- The first instruction of the function. -/
  entry : Nat
  /-- The stack pointer, and how many bytes below it the function uses. -/
  sp : Nat
  frame : Nat
  /-- The first stack pointer modulo `unit`. -/
  mod : Nat
  /-- The register that holds the return address, or `none` if it is on the stack. -/
  link : Option Nat
  /-- The control words that a function may start with, as in `Abi`. -/
  mode : W64 → Bool
  /-- The definition that is the return address of this function: `link`, or 127. -/
  ret : Nat
  calls : Nat → Option Call
  /-- Offsets where the execution stops, and the registers of interest there. -/
  cut : Nat → Option (List Nat)
  /-- The registers of interest at the end. -/
  obs : List Nat
  /-- The registers that become words again before the instruction at an offset. A function may read
  the bits of a number that can be a NaN, if its result does not depend on them: this asks for no
  proof that it is none, but the rest has to be right for every word with the relation to the
  value. -/
  loose : Nat → List Nat := fun _ => []
  /-- Registers, such as flags, that become unknown when their value depends on an unknown one. Any
  other use of an unknown register gives it a definition that may be any word. -/
  lazy : Nat → Bool := fun _ => false
  /-- Registers of floating-point numbers. A copy or a store of the low half of one keeps what is
  known of it, so that a NaN can be moved. -/
  float : Nat → Bool := fun _ => false
  /-- The depth of the map of registers. Registers with the same `depth` low bits push each other
  out. -/
  depth : Nat := 7
  /-- The instructions, if the code is not in memory. Their size is 0. `code` is then the empty
  chunk whose offset is the number of instructions. -/
  text : Option (Listing dec) := none
  /-- What the calling convention aligns the stack pointer to: a power of two up to 16. -/
  unit : Nat := 16
  /-- Where the program and its instructions can be, as in `Abi`. -/
  page : Nat := 1
  step : Nat := 1
  top : Option Nat := none
  /-- Whether an address that is not relative to the stack pointer is in the heap. -/
  heap : Bool := false
  /-- The slots with the addresses of imported functions: a definition from 112 to 126 that is the
  contents, the offset of the slot, and the function. -/
  imports : List (Nat × Nat × Call) := []
  /-- The registers with the results that are words. -/
  whole : List Nat := []

def Cfg.insn (C : Cfg) (off : Nat) : Option Insn :=
  match C.text with
  | some t => cond (Nat.blt off (C.code.off + C.code.size) && Nat.blt off (2^64)) (match t.insn off with
    | some i => cond (Nat.beq i.size 0) (some i) none
    | none => none) none
  | none => cond (Nat.ble C.code.off off && Nat.ble (off+16) (C.code.off+C.code.size))
    (match C.dec (let l := C.code.piece off 16
        window fun i => Nat.shiftRight l (8*i) % 256) off with
    | some i => cond (Nat.ble i.size 16) (some i) none
    | none => none) none

/-! Simplification of values -/

def bitsOf (n : Nat) : Nat := cond (Nat.beq n 0) 0 (n.log2 + 1)

def num (n : Nat) : SV := ⟨.word, bitsOf n, .const n⟩

/-- `v + c` for a number `c`. -/
def Val.shift (v : Val) (c : Nat) : Val :=
  match v with
  | .const n => .const ((n+c) % 2^64)
  | .image o => .image ((o+c) % 2^64)
  | .node i => cond (Nat.beq (c % 2^64) 0) (.node i) (.plus i (c % 2^64))
  | .plus i o => cond (Nat.beq ((o+c) % 2^64) 0) (.node i) (.plus i ((o+c) % 2^64))
  | .mix i o => .mix i ((o+c) % 2^64)

/-- The sum of two values, if it is a value. -/
def Val.sum (a b : Val) : Option Val :=
  match a, b with
  | .const c, v => some (v.shift c)
  | v, .const c => some (v.shift c)
  | .image o, .node i => some (.mix i o)
  | .image o, .plus i c => some (.mix i ((o+c) % 2^64))
  | .node i, .image o => some (.mix i o)
  | .plus i c, .image o => some (.mix i ((o+c) % 2^64))
  | _, _ => none

def Bi.fold (o : Bi) (a b : Nat) : Option Nat :=
  match o with
  | .add => some ((a+b) % 2^64)
  | .sub => some ((a + (2^64 - b % 2^64)) % 2^64)
  | .mul => some (a*b % 2^64)
  | .and => some (Nat.land a b)
  | .or => some (Nat.lor a b)
  | .xor => some (Nat.xor a b)
  | .shl => some (a * 2^(b % 64) % 2^64)
  | .shr => some (a % 2^64 / 2^(b % 64))
  | .eq => some (cond (Nat.beq (a % 2^64) (b % 2^64)) 1 0)
  | .ult => some (cond (Nat.blt (a % 2^64) (b % 2^64)) 1 0)
  | _ => none

/-- A result that needs no definition. Both operands have the relation `word`. -/
def simpBi (o : Bi) (a b : SV) : Option SV :=
  match a.val, b.val with
  | .const m, .const n => match Bi.fold o m n with
    | some r => some (num r)
    | none => none
  | x, .const n => match o with
    | .add => some ⟨.word, 64, x.shift n⟩
    | .sub => some ⟨.word, 64, x.shift (2^64 - n % 2^64)⟩
    | .or | .xor | .shl | .shr | .sar => cond (Nat.beq n 0) (some a) none
    | .and => cond (Nat.beq n 0) (some (num 0))
        (cond (Nat.beq n (2^64-1)) (some a) none)
    | _ => none
  | .const n, x => match o with
    | .add => some ⟨.word, 64, x.shift n⟩
    | .or | .xor => cond (Nat.beq n 0) (some b) none
    | .and => cond (Nat.beq n 0) (some (num 0))
        (cond (Nat.beq n (2^64-1)) (some b) none)
    | _ => none
  | x, y => cond (decide (x = y))
      (match o with
      | .sub | .xor => some (num 0)
      | .and | .or => some a
      | _ => none)
      (match o with
      | .add => match x.sum y with
        | some v => some ⟨.word, 64, v⟩
        | none => none
      | _ => none)

def min' (a b : Nat) : Nat := cond (Nat.ble a b) a b
def max' (a b : Nat) : Nat := cond (Nat.ble a b) b a

/-- The operation depends on the low half of its operand only. -/
def Un.low : Un → Bool
  | .zext w | .sext w | .clz w | .ctz w | .rbit w | .i2d w | .u2d w | .i2s w | .u2s w =>
    Nat.ble w 32
  | _ => false

/-- A number of bits that is enough for the result. -/
def Un.bits : Un → Nat → Nat
  | .zext w, b => min' w b
  | .clz w, _ | .ctz w, _ => bitsOf w
  | .rbit w, _ => w
  | .sneg, _ | .sabs, _ | .ssqrt, _ | .srint, _ | .sfloor, _ | .sceil, _ | .strunc, _ => 32
  | .d2s, _ | .i2s _, _ | .u2s _, _ => 32
  | .d2iX w, _ | .s2iX w, _ | .d2iA w, _ | .s2iA w, _ => max' w 1
  | _, _ => 64

def Bi.bits (o : Bi) (a b : SV) : Nat :=
  match o with
  | .and => min' a.bits b.bits
  | .or | .xor => max' a.bits b.bits
  | .shr => match b.val with
    | .const n => a.bits - n % 64
    | _ => a.bits
  | .eq | .ult | .slt | .dlt | .dle | .deq | .duno | .slts | .sles | .seqs | .suno => 1
  | .sadd | .ssub | .smul | .sdiv => 32
  | _ => 64

/-- The relation of a value that is one of two. -/
def Tag.join : Tag → Tag → Option Tag
  | .word, t => some t
  | t, .word => some t
  | .d, .d => some .d
  | .half, .half => some .half
  | .half, .s | .s, .half | .s, .s => some .s
  | _, _ => none

/-! Execution. Each function gets what to do next with its result. -/

abbrev Next := SV → St → Prog

def fresh (st : St) (nd : Node) (t : Tag) (bits : Nat) (k : Next) : Prog :=
  .bind st.next nd (k ⟨t, bits, .node st.next⟩ { st with next := st.next + 1 })

/-- Go on with an operand of which the relation `t` is known. The bits of a number count only if it
is no NaN. If more bits are asked for than are known, the operand is any word that fits. -/
def take (t : Tag) (a : SV) (st : St) (k : Next) : Prog :=
  match t, a.tag with
  | _, .word | .d, .d | .half, .half | .s, .half | .s, .s => k a st
  | _, .d => .need (.num64 a.val) (k { a with tag := .word } st)
  | .half, .s => .need (.num32 a.val) (k { a with tag := .half } st)
  | _, u => .any st.next (some (u, a.val))
      (k ⟨.word, 64, .node st.next⟩ { st with next := st.next + 1 })

/-- `|x|` and `-x` are exact for a word and for the low half of a register: only the sign of a NaN
changes. So the result is a word, and its bits can be read. -/
def un (o : Un) (a : SV) (st : St) (k : Next) : Prog :=
  match o, a.tag, a.val with
  | .zext w, .word, .const n => k (num (n % 2^w)) st
  | .zext w, .word, _ => cond (Nat.ble a.bits w) (k a st)
      (fresh st (.un o a.val) .word (Un.bits o a.bits) k)
  | .dabs, .word, v => fresh st (.bi .and v (.const (2^63-1))) .word 63 k
  | .dneg, .word, v => fresh st (.un .dneg v) .word 64 k
  | .sabs, .word, v | .sabs, .half, v => fresh st (.bi .and v (.const (2^31-1))) .word 31 k
  | .sneg, .word, v | .sneg, .half, v => fresh st (.un .sneg v) .word 32 k
  | _, _, _ => take (cond (Un.low o) .half (.of o.arg)) a st fun a st =>
      fresh st (.un o a.val) (.of o.res) (Un.bits o a.bits) k

/-- The value is the constant `c` for `w = 64`, or its low half is for `w = 32`. -/
def SV.is (a : SV) (w c : Nat) : Bool :=
  match a.tag, a.val with
  | .word, .const n => Nat.beq (n % 2^w) c
  | _, _ => false

/-- `x o 0 = x`. -/
def Bi.zeroR : Bi → Bool
  | .add | .sub | .or | .xor | .shl | .shr | .sar => true
  | _ => false

/-- `0 o x = x`. -/
def Bi.zeroL : Bi → Bool
  | .add | .or | .xor => true
  | _ => false

/-- A change of the sign of a number, which keeps a NaN one: `x` with a constant that flips or
clears the highest bit. -/
def signs (o : Bi) (x c : SV) : Option Un :=
  match o, x.tag with
  | .xor, .d => cond (c.is 64 (2^63)) (some .dneg) none
  | .and, .d => cond (c.is 64 (2^63-1)) (some .dabs) none
  | .xor, .half | .xor, .s => cond (c.is 32 (2^31)) (some .sneg) none
  | .and, .half | .and, .s => cond (c.is 32 (2^31-1)) (some .sabs) none
  | _, _ => none

/-- An operation that is not simplified. -/
def plainBi (o : Bi) (a b : SV) (st : St) (k : Next) : Prog :=
  take (.of o.arg) a st fun a st => take (.of o.arg) b st fun b st =>
    fresh st (.bi o a.val b.val) (.of o.res) (Bi.bits o a b) k

-- Nothing that contains `k` is the value of a `let` here: compiled code would run it, and the rest
-- of the function with it, also if the result is simplified.
def bi (o : Bi) (a b : SV) (st : St) (k : Next) : Prog :=
  match a.tag, b.tag with
  | .word, .word => match simpBi o a b with
    | some r => k r st
    | none => plainBi o a b st k
  | t, u => cond (Bi.zeroR o && b.is 64 0) (k a st) (cond (Bi.zeroL o && a.is 64 0) (k b st)
    (match signs o a b, signs o b a with
    | some g, _ => fresh st (.un g a.val) t (Un.bits g 64) k
    | none, some g => fresh st (.un g b.val) u (Un.bits g 64) k
    | none, none => plainBi o a b st k))

/-- The carry out of a sum of three numbers. A loop that counts down with `add r, -1` and leaves
when there is no carry has a known end only with this. -/
def foldTr (o : Tr) (a b c : SV) : Option Nat :=
  match o, a, b, c with
  | .carry, ⟨.word, _, .const i⟩, ⟨.word, _, .const j⟩, ⟨.word, _, .const n⟩ =>
    some ((i % 2^64 + j % 2^64 + n % 2^64) / 2^64)
  | _, _, _, _ => none

def tr (o : Tr) (a b c : SV) (st : St) (k : Next) : Prog :=
  match o with
  | .sel => take .word a st fun a st => match a.val with
    | .const n => cond (Nat.beq (n % 2^64) 0) (k c st) (k b st)
    | v => match b.tag.join c.tag with
      | some t => fresh st (.tr .sel v b.val c.val) t (max' b.bits c.bits) k
      | none => take .word b st fun b st => take .word c st fun c st =>
        fresh st (.tr .sel v b.val c.val) .word (max' b.bits c.bits) k
  | _ => match foldTr o a b c with
    | some n => k (num n) st
    | none => take (.of o.arg) a st fun a st => take (.of o.arg) b st fun b st =>
      take (.of o.arg) c st fun c st => fresh st (.tr o a.val b.val c.val) (.of o.res)
        (match o with
        | .carry => cond (Nat.ble c.bits 1) 1 2
        | .borrow => 1
        | .sfma => 32
        | _ => 64) k

/-- The same register, or the same extension of it. -/
def Exp.twin : Exp → Exp → Bool
  | .reg r, .reg q => Nat.beq r q
  | .un (.zext v) (.reg r), .un (.zext w) (.reg q) => Nat.beq v w && Nat.beq r q
  | _, _ => false

/-- `e ^^^ e` and `e - e` are zero and do not read `e`. -/
def cancels (o : Bi) (a b : Exp) : Bool :=
  match o with
  | .xor | .sub => Exp.twin a b
  | _ => false

def exp : Exp → St → Next → Prog
  | .reg r, st, k => match st.regs.get r with
    | some a => k a st
    | none => .fail 0
  | .const n, st, k => k (num (n % 2^64)) st
  | .image off, st, k => k ⟨.word, 64, .image off⟩ st
  | .un o a, st, k => exp a st fun x st => un o x st k
  | .bi o a b, st, k => cond (cancels o a b) (k (num 0) st)
      (exp a st fun x st => exp b st fun y st => bi o x y st k)
  | .tr o a b c, st, k =>
    exp a st fun x st => exp b st fun y st => exp c st fun z st => tr o x y z st k

/-! Memory -/

/-- A value as a definition and an offset. -/
def Val.place : Val → Option (Nat × Nat)
  | .node i => some (i, 0)
  | .plus i o => some (i, o)
  | _ => none

inductive Rel where
  | same | apart | clash | unknown

/-- How `n` bytes at `a` lie to `m` bytes at `b`. -/
def relate (a : Val) (n : Nat) (b : Val) (m : Nat) : Rel :=
  match a.place, b.place with
  | some (i, x), some (j, y) => cond (Nat.beq i j)
      (let d := (y + (2^64 - x % 2^64)) % 2^64
      cond (Nat.beq d 0) .same
        (cond (Nat.ble n d && Nat.ble (d+m) (2^64)) .apart .clash)) .unknown
  | _, _ => .unknown

/-- Whether `n` bytes at `a` are in the part of the stack below the first stack pointer that the
function may use. -/
def Cfg.inFrame (C : Cfg) (a : Val) (n : Nat) : Bool :=
  match a with
  | .plus i o => Nat.beq i C.sp && Nat.ble (2^64 - C.frame) o && Nat.ble (o+n) (2^64)
  | _ => false

/-- Of a value only the low half is known. -/
def SV.part (a : SV) : Bool :=
  match a.tag with
  | .half | .s => true
  | _ => false

/-- The `n < 8` low bytes of a value. -/
def shorten (n : Nat) (v : SV) (st : St) (k : Next) : Prog :=
  cond (Nat.beq n 4 && v.part) (k v st) (un (.zext (8*n)) v st k)

/-- Bytes of several writes, or bytes that nobody knows: any word, if they can be read. -/
def mixed (own : Bool) (st : St) (k : Next) : Prog :=
  cond own (.any st.next none (k ⟨.word, 64, .node st.next⟩ { st with next := st.next + 1 }))
    (.fail 0)

/-- `n` bytes at `a`, from the writes so far. `own`: they are in the part of the stack that the
function may use. -/
def scan (own : Bool) (st : St) (n : Nat) (a : Val) (k : Next) : List Write → Prog
  | [] => .need (.can false a n) (fresh st (.load n a) .word (8*n) k)
  | w::ws => match relate a n w.addr w.n with
    | .same => match w.sv with
      | none => mixed own st k
      | some v => cond (Nat.beq n w.n) (k v st)
          (cond (Nat.blt n w.n && Nat.ble w.n 8) (shorten n v st k)
            -- Of 8 bytes the low half was stored.
            (cond (Nat.beq n 8 && Nat.beq w.n 4)
              (let v := cond v.part v { v with tag := .half }
              cond own (k v st) (.need (.can false a n) (k v st))) (mixed own st k)))
    | .apart => scan own st n a k ws
    | .unknown => .need (.apart a n w.addr w.n) (scan own st n a k ws)
    | .clash => mixed own st k

/-- Whether an address belongs to the memory that is not the heap. -/
def Cfg.frames (C : Cfg) (a : Val) : Bool :=
  cond C.heap (match a.place with
    | some (i, _) => Nat.beq i C.sp
    | none => false) true

/-- The import whose slot is at an offset, and the one whose address is a definition. -/
def Cfg.slot? (C : Cfg) (off : Nat) : Option (Nat × Nat × Call) :=
  C.imports.find? fun p => Nat.beq p.2.1 off
def Cfg.import? (C : Cfg) (i : Nat) : Option (Nat × Nat × Call) :=
  C.imports.find? fun p => Nat.beq p.1 i

def load (C : Cfg) (n : Nat) (a : SV) (st : St) (k : Next) : Prog :=
  match a.tag with
  | .word => match a.val with
    | .image off => match C.rom.read off n with
      | some v => cond (Nat.ble n 8) (k (num v) st) (.fail 0)
      | none => match C.slot? off with
        | some p => cond (Nat.beq n 8) (k ⟨.word, 64, .node p.1⟩ st) (.fail 0)
        | none => .fail 0
    | .mix i off => cond (Nat.ble n 8)
        (.need (.table n off i) (fresh st (.rom n off i) .word (8*n) k)) (.fail 0)
    | v => cond (Nat.ble n 8) (cond (C.frames v) (scan (C.inFrame v n) st n v k st.mem)
        (.peek st.next n v (k ⟨.word, 8*n, .node st.next⟩ { st with next := st.next + 1 })))
        (.fail 0)
  | _ => .fail 0

/-- What a store of `n` bytes keeps of a value. -/
def cut (n : Nat) (v : SV) (st : St) (k : Next) : Prog :=
  cond (Nat.beq n 8) (k v st) (shorten n v st k)

def store (C : Cfg) (n : Nat) (a v : SV) (st : St) (k : St → Prog) : Prog :=
  match a.tag with
  | .word => cond (Nat.ble n 8) (cond (C.frames a.val)
      (cut n v st fun v st =>
        let next := k { st with mem := ⟨a.val, n, some v⟩ :: st.mem }
        cond (C.inFrame a.val n) next (.need (.can true a.val n) next))
      (take (cond (Nat.ble n 4) .half .word) v st fun v st => .put n a.val v.val (k st)))
      (.fail 0)
  | _ => .fail 0

def St.put (st : St) (d : Nat) (v : Option SV) : St := { st with regs := st.regs.put d v }

/-- `m` is one less than a power of two up to 16 that divides `unit`. -/
def Cfg.mask (C : Cfg) (m : Nat) : Bool :=
  (Nat.beq m 15 || Nat.beq m 7 || Nat.beq m 3 || Nat.beq m 1) && Nat.beq (C.unit % (m+1)) 0

/-- Whether a value is a multiple of `m+1` because the first stack pointer is `C.mod` more than
one. -/
def Cfg.aligned (C : Cfg) (m : Nat) (a : SV) : Bool :=
  match a.tag, a.val.place with
  | .word, some (i, o) => Nat.beq i C.sp && Nat.beq ((C.mod + o) % (m+1)) 0
  | _, _ => false

/-- Whether the bits of `n` are clear in a value, because the first stack pointer is `C.mod` more than
a multiple of 16. -/
def Cfg.clear (C : Cfg) (n : Nat) (a : SV) : Bool :=
  match a.tag, a.val.place with
  | .word, some (i, o) => C.mask 15 && Nat.beq i C.sp && Nat.blt n 16 &&
    Nat.beq (Nat.land ((C.mod + o) % 16) n) 0
  | _, _ => false

/-- `r ||| n` for the address of a slot is `r + n` if these bits are clear. A compiler for AArch64
writes a sum like this, and only as a sum it is the address of a slot. -/
def Cfg.adds (C : Cfg) (st : St) (e : Exp) : Exp :=
  match e with
  | .bi .or (.reg r) (.const n) => match st.regs.get r with
    | some a => cond (C.clear n a) (.bi .add (.reg r) (.const n)) e
    | none => e
  | _ => e

/-- Go on after a guard. -/
def guard (e : Exp) (st : St) (k : St → Prog) : Prog :=
  exp e st fun v st => match v.tag, v.val with
    | .word, .const n => cond (Nat.beq (n % 2^64) 0) (.fail 0) (k st)
    | .word, x => .need (.nonzero x) (k st)
    | _, _ => .fail 0

/-- Register `r` gets a new definition: any word that fits. -/
def renew (st : St) (r : Nat) (f : Option (Tag × Val)) (k : St → Prog) : Prog :=
  .any st.next f (k ({ st with next := st.next + 1 }.put r (some ⟨.word, 64, .node st.next⟩)))

/-- Give an unknown register a definition. -/
def settleReg (r : Nat) (st : St) (k : St → Prog) : Prog :=
  match st.regs.get r with
  | some _ => k st
  | none => renew st r none k

/-- The same for the registers that an expression reads. -/
def settle : Exp → St → (St → Prog) → Prog
  | .reg r, st, k => settleReg r st k
  | .const _, st, k | .image _, st, k => k st
  | .un _ a, st, k => settle a st k
  | .bi o a b, st, k => cond (cancels o a b) (k st) (settle a st fun st => settle b st k)
  | .tr _ a b c, st, k => settle a st fun st => settle b st fun st => settle c st k

def settleRegs : List Nat → St → (St → Prog) → Prog
  | [], st, k => k st
  | r::rs, st, k => settleReg r st fun st => settleRegs rs st k

/-- Whether the registers that an expression reads are known. -/
def St.knows (st : St) : Exp → Bool
  | .reg r => (st.regs.get r).isSome
  | .const _ | .image _ => true
  | .un _ a => st.knows a
  | .bi o a b => cancels o a b || (st.knows a && st.knows b)
  | .tr _ a b c => st.knows a && st.knows b && st.knows c

/-- The value whose low half `e` extends with zeros, if it is that of a floating-point register or
one of two. -/
def Cfg.moves (C : Cfg) : Exp → Option Exp
  | .un (.zext w) (.reg r) => cond (Nat.beq w 32 && C.float r) (some (.reg r)) none
  | .tr .sel c a b => match C.moves a, C.moves b with
    | some a, some b => some (.tr .sel c a b)
    | _, _ => none
  | _ => none

/-- What is known of a value after a NaN of the kind `o` has become any NaN. -/
def blurred (o : Kind) (t : Tag) : Option Tag :=
  match o, t with
  | .word, t => some t
  | .d, .word | .d, .d => some .d
  | .s, .word | .s, .half | .s, .s => some .s
  | _, _ => none

def micro (C : Cfg) (m : Micro) (st : St) (k : St → Prog) : Prog :=
  match m with
  | .set d e => cond (C.lazy d && !st.knows e) (k (st.put d none))
      (settle e st fun st => match cond (C.float d) (C.moves e) none with
      | some f => exp f st fun v st => shorten 4 v st fun v st => k (st.put d (some v))
      | none => exp (C.adds st e) st fun v st => k (st.put d (some v)))
  | .low d e => settle e st fun st => exp e st fun v st => cond (decide (v.tag = .s))
      (k (st.put d (some v)))
      (take .half v st fun v st => k (st.put d (some { v with tag := .half })))
  | .load d n a => settle a st fun st => exp a st fun a st => load C n a st fun v st =>
      k (st.put d (some v))
  | .store n a v => settle a st fun st => settle v st fun st => exp a st fun a st =>
      match cond (Nat.beq n 4) (C.moves v) none with
      | some v => exp v st fun v st => store C n a v st k
      | none => exp v st fun v st => store C n a v st k
  | .junk d => k (st.put d none)
  | .blur o d => match st.regs.get d with
    | none => k (st.put d none)
    | some v => match blurred o v.tag with
      | some t => k (st.put d (some { v with tag := t }))
      | none => .fail 0
  | .guard e => settle e st fun st => match e with
    | .bi .eq (.bi .and a (.const m)) (.const 0) => cond (C.mask m)
      (exp a st fun v st' => cond (C.aligned m v) (k st') (guard e st k)) (guard e st k)
    | _ => guard e st k

def micros (C : Cfg) : List Micro → St → (St → Prog) → Prog
  | [], st, k => k st
  | m::ms, st, k => micro C m st fun st => micros C ms st k

/-! Calls and ends -/

def collect (st : St) : List Nat → Option (List (Nat × SV))
  | [] => some []
  | r::rs => match st.regs.get r, collect st rs with
    | some v, some l => some ((r, v) :: l)
    | _, _ => none

def finish (st : St) (pc : Val) (rs : List Nat) : Prog :=
  settleRegs rs st fun st => match collect st rs with
  | some l => .stop ⟨pc, l, st.mem⟩
  | none => .fail 0

def arguments : List (Nat × Tag) → List Val → St → (List Val → St → Prog) → Prog
  | [], l, st, k => k l.reverse st
  | (r, t)::rs, l, st, k => settleReg r st fun st => match st.regs.get r with
    | some v => take t v st fun v st => arguments rs (v.val :: l) st k
    | none => .fail 0

def results (g : Nat) (args : List Val) : Nat → List (Nat × Tag × Nat) → St → (St → Prog) → Prog
  | _, [], st, k => k st
  | j, (r, t, b)::rs, st, k =>
    fresh st (.app g j args) t b fun v st => results g args (j+1) rs (st.put r (some v)) k

def keepOnly (d : Nat) (old : Map SV) : List Nat → Map SV
  | [] => Map.empty d
  | r::rs => (keepOnly d old rs).put r (old.get r)

/-- Whether the stack pointer has the alignment that a function expects at its start. -/
def Cfg.enters (C : Cfg) (sp : Val) : Bool :=
  match sp.place with
  | some (i, o) => Nat.beq i C.sp && Nat.beq (o % C.unit) 0 && Nat.beq (2^64 % C.unit) 0
  | none => false

/-- Whether the processor can go to the offset `off` of the program, wherever the program is. A
callee needs this of its return address. -/
def Cfg.lands (C : Cfg) (off : Nat) : Bool :=
  Nat.beq (off % C.step) 0 && Nat.beq (C.page % C.step) 0 && Nat.beq (2^64 % C.step) 0 &&
  match C.top with
  | some _ => Nat.blt off (C.code.off + C.code.size)
  | none => true

/-- The results of a function that changes the heap are the definitions from `i` on. -/
def arrived : Nat → List (Nat × Tag × Nat) → St → St
  | _, [], st => st
  | i, (r, t, b)::rs, st => arrived (i+1) rs (st.put r (some ⟨t, b, .node i⟩))

/-- Replace a call by its results, and go on at the return address, if the function returns. -/
def call (C : Cfg) (c : Call) (st : St) (k : Nat → St → Prog) : Prog :=
  match st.regs.get C.sp with
  | none => .fail 0
  | some sp =>
    let back (r : SV) (sp' : Val) (st : St) : Prog :=
      match r.tag, r.val with
      | .word, .image off =>
        let low := sp.val.shift (2^64 - c.frame % 2^64)
        cond (C.enters sp.val && (Nat.beq c.frame 0 || C.inFrame low c.frame) && C.lands off)
          (arguments c.args [] st fun args st =>
            let st' := { st with
              regs := (keepOnly C.depth st.regs c.keep).put C.sp (some ⟨.word, 64, sp'⟩)
              mem := cond (Nat.beq c.frame 0) st.mem (⟨low, c.frame, none⟩ :: st.mem) }
            cond c.heap
              (.heap c.id args st.next c.res.length (cond c.back
                (k off (arrived st.next c.res { st' with next := st.next + c.res.length })) .quit))
              (.need (.pre c.id args) (cond c.back (results c.id args 0 c.res st' (k off)) .quit)))
          (.fail 0)
      | _, _ => .fail 0
    match sp.tag with
    | .word => match C.link with
      | some l => match st.regs.get l with
        | some r => back r sp.val st
        | none => .fail 0
      | none => load C 8 sp st fun r st => back r (sp.val.shift 8) st
    | _ => .fail 0

/-- Make a register a word. -/
def loosenReg (r : Nat) (st : St) (k : St → Prog) : Prog :=
  match st.regs.get r with
  | none => k st
  | some v => match v.tag with
    | .word => k st
    | t => renew st r (some (t, v.val)) k

/-- The same for several registers. -/
def loosenRegs : List Nat → St → (St → Prog) → Prog
  | [], st, k => k st
  | r::rs, st, k => loosenReg r st fun st => loosenRegs rs st k

/-- Make registers words, as `Cfg.loose` says. -/
def loosen (C : Cfg) (off : Nat) (st : St) (k : St → Prog) : Prog :=
  loosenRegs (C.loose off) st k

/-- Numbers in these registers become words: the conditions say that they are no NaN. A function may
return the bits of a number as an integer. -/
def words : List Nat → St → (St → Prog) → Prog
  | [], st, k => k st
  | r::rs, st, k => match st.regs.get r with
    | some v => cond (decide (v.tag = .d))
        (.need (.num64 v.val) (words rs (st.put r (some { v with tag := .word })) k))
        (words rs st k)
    | none => words rs st k

/-- Go on with `yes` if `c` is not zero, and with `no` if it is. -/
def fork (off : Nat) (c : Exp) (st : St) (yes no : St → Prog) : Prog :=
  settle c st fun st => exp c st fun v st => match v.tag, v.val with
    | .word, .const n => cond (Nat.beq (n % 2^64) 0) (no st) (yes st)
    | .word, x => .test x (yes st) (no st)
    | _, _ => .fail off

/-- An address that is one of two offsets: the first one if the condition is not zero. -/
def Exp.choice : Exp → Option (Exp × Nat × Nat)
  | .tr .sel c (.image t) (.image e) => some (c, t, e)
  | _ => none

/-- `fuel` instructions from the offset `off` on. -/
def run (C : Cfg) : Nat → Nat → St → Prog
  | 0, off, _ => .fail off
  | n+1, off, st =>
    let after (off : Nat) (st : St) : Prog :=
      match C.cut off with
      | some rs => finish st (.image off) rs
      | none => run C n off st
    let go (off : Nat) (st : St) : Prog :=
      match C.cut off with
      | some rs => finish st (.image off) rs
      | none => match C.calls off with
        | some c => call C c st after
        | none => run C n off st
    loosen C off st fun st => match C.insn off with
    | none => .fail off
    | some i => micros C i.body st fun st =>
      match i.flow with
      | .next => go (off + i.size) st
      | .jump t => go t st
      | .branch c t => fork off c st (go t) (go (off + i.size))
      | .goto a => match Exp.choice a with
        | some (c, t, e) => fork off c st (go t) (go e)
        | none => settle a st fun st => exp a st fun v st => match v.tag, v.val with
          | .word, .image t => go t st
          | .word, .node i => match C.import? i with
            | some p => call C p.2.2 st after
            | none => words C.whole st fun st => finish st (.node i) C.obs
          | .word, x => finish st x C.obs
          | _, _ => .fail off

/-- The registers at the start: definition `r` is register `r`. `tags` lists the arguments that are
not equal to their value but related to it. -/
def startOf (d : Nat) (tags : List (Nat × Tag)) : Nat → Map SV
  | 0 => Map.empty d
  | r+1 => (startOf d tags r).put r (some ⟨((tags.find? fun p => Nat.beq p.1 r).map (·.2)).getD .word,
      64, .node r⟩)

abbrev start (tags : List (Nat × Tag)) : Nat → Map SV := startOf 7 tags

/-- The program of a function: from its first instruction to its end. -/
def Cfg.prog (C : Cfg) (tags : List (Nat × Tag)) (fuel : Nat) : Prog :=
  run C fuel C.entry ⟨startOf C.depth tags 112, match C.link with
    | some _ => []
    | none => [⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩], 128⟩

end AsIf.Machine.Sym
