import AsIf.TPU.HLO.Text

/-!
What a StableHLO function of the subset computes in one lane.

Every operation but `gather` from a table and the test of a loop works on each lane alone, so a value
is one element, or a table, or the counter of a loop. Words are bit vectors, and `i32` and `i64` are
in two's complement.

The specification of StableHLO leaves some results open. This file takes these as the text needs
them, and docs/hlo.md says which of them were tested on a TPU and on the CPU backend of XLA:
- a sum, a difference or a product outside of the type wraps around,
- `convert` to a narrower integer type keeps the low bits,
- a shift by the width or more gives 0, and copies of the sign for an arithmetic shift,
- `bitcast_convert` between a signed and an unsigned type of one width keeps the bits.
What it does not fix are parameters, so that a theorem holds for every choice: the quotient and the
remainder of a division by 0, and `gather` with an index outside of the table (`Free`).

An operation on values of other types, a function that calls itself, and a loop that does not end
within `2^32` steps have no result here (`none`). This file is trusted.
-/

namespace AsIf.TPU.HLO

/-- What is left open. -/
structure Free where
  /-- `x / 0` and `x % 0` for words of each width. -/
  quotient : (w : Nat) → BitVec w → BitVec w
  remainder : (w : Nat) → BitVec w → BitVec w
  /-- The element that `gather` gives for an index outside of a table. -/
  outside : (w : Nat) → List Nat → Nat → BitVec w

inductive Val where
  /-- The element of this lane. -/
  | b (x : Bool)
  | w (x : BitVec 32)
  | d (x : BitVec 64)
  | s (x : BitVec 32)
  | l (x : BitVec 64)
  /-- The numbers that all lanes share. -/
  | count (x : BitVec 32)
  | test (x : Bool)
  /-- A table with elements of type `t`. -/
  | table (t : Ty) (l : List Nat)
  /-- An index as a row of one element. -/
  | column (x : Val)
  deriving Repr, Inhabited

def Ty.bits : Ty → Nat
  | .b | .test => 1
  | .w | .s | .count => 32
  | .d | .l => 64

/-- The type of a value that is no table. -/
def Val.type : Val → Option Ty
  | .b _ => some .b | .w _ => some .w | .d _ => some .d | .s _ => some .s | .l _ => some .l
  | .count _ => some .count | .test _ => some .test
  | .table .. | .column _ => none

/-- The values have these types. -/
def typed : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => match v.type with
    | some u => decide (u = t) && typed vs ts
    | none => false
  | _, _ => false

/-! ## Operations on words -/

/-- The number of zeros above the highest bit that is set. -/
def zeros {n : Nat} (x : BitVec n) : BitVec n :=
  cond (x == 0#n) (BitVec.ofNat n n) (BitVec.ofNat n (n - 1 - x.toNat.log2))

def Bin.word {n : Nat} (E : Free) (o : Bin) (x y : BitVec n) : Option (BitVec n) :=
  match o with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => some (cond (y == 0#n) (E.quotient n x) (x / y))
  | .rem => some (cond (y == 0#n) (E.remainder n x) (x % y))
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shl => some (x <<< y.toNat)
  | .shr => some (x >>> y.toNat)
  | .sar => none

def Bin.flag (o : Bin) (x y : Bool) : Option Bool :=
  match o with
  | .and => some (x && y)
  | .or => some (x || y)
  | .xor => some (x ^^ y)
  | _ => none

def Cmp.word {n : Nat} (o : Cmp) (x y : BitVec n) : Bool :=
  match o with
  | .eq => x == y
  | .ne => x != y
  | .lt => BitVec.ult x y
  | .le => BitVec.ule x y

def Cmp.signed {n : Nat} (o : Cmp) (x y : BitVec n) : Bool :=
  match o with
  | .eq => x == y
  | .ne => x != y
  | .lt => BitVec.slt x y
  | .le => BitVec.sle x y

def Cmp.flag (o : Cmp) (x y : Bool) : Option Bool :=
  match o with
  | .eq => some (x == y)
  | .ne => some (x != y)
  | _ => none

/-- The same number in every lane. -/
def Ty.constant (t : Ty) (v : Nat) : Val :=
  match t with
  | .b => .b (Nat.beq v 1)
  | .w => .w (BitVec.ofNat 32 v)
  | .d => .d (BitVec.ofNat 64 v)
  | .s => .s (BitVec.ofNat 32 v)
  | .l => .l (BitVec.ofNat 64 v)
  | .count => .count (BitVec.ofNat 32 v)
  | .test => .test (Nat.beq v 1)

/-- `convert`: a value of the type `t` as one of type `u`. -/
def converted (x : Val) (t u : Ty) : Option Val :=
  match t, x, u with
  | .b, .b x, .w => some (.w (cond x 1#32 0#32))
  | .b, .b x, .d => some (.d (cond x 1#64 0#64))
  | .w, .w x, .d => some (.d (BitVec.setWidth 64 x))
  | .d, .d x, .w => some (.w (BitVec.setWidth 32 x))
  | .s, .s x, .l => some (.l (BitVec.signExtend 64 x))
  | _, _, _ => none

/-- `bitcast_convert`: the same bits. -/
def recast (x : Val) (t u : Ty) : Option Val :=
  match t, x, u with
  | .w, .w x, .s => some (.s x)
  | .s, .s x, .w => some (.w x)
  | .d, .d x, .l => some (.l x)
  | .l, .l x, .d => some (.d x)
  | _, _, _ => none

/-- An element of a table of `n`-bit numbers. -/
def element (E : Free) (n : Nat) (l : List Nat) (i : Nat) : BitVec n :=
  match l[i]? with
  | some v => BitVec.ofNat n v
  | none => E.outside n l i

/-! ## Names -/

/-- The values with names: the arguments, the results `%n`, and the states `%sn` of loops, the
latest first. -/
structure Env where
  args : List Val
  vals : List (Nat × List Val)
  states : List (Nat × List Val)

/-- The entry for `n`. -/
def find (n : Nat) : List (Nat × List Val) → List Val
  | [] => []
  | (m, v) :: l => cond (Nat.beq m n) v (find n l)

/-- Entry `n` of a list. -/
def entry : List Val → Nat → Option Val
  | [], _ => none
  | v :: l, n => cond (Nat.beq n 0) (some v) (entry l (n-1))

def Env.get (ρ : Env) : Ref → Option Val
  | .arg i => entry ρ.args i
  | .val n k => entry (find n ρ.vals) k
  | .st n k => entry (find n ρ.states) k

def Env.all (ρ : Env) : List Ref → Option (List Val)
  | [] => some []
  | r :: l => match ρ.get r, ρ.all l with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def Env.set (ρ : Env) (n : Nat) (v : List Val) : Env := { ρ with vals := (n, v) :: ρ.vals }
def Env.enter (ρ : Env) (n : Nat) (v : List Val) : Env := { ρ with states := (n, v) :: ρ.states }

/-! ## Operations, blocks and functions -/

def Op.eval (E : Free) (ρ : Env) : Op → Option Val
  | .const t v => cond (Nat.blt v (2^t.bits)) (some (t.constant v)) none
  | .table t n l =>
    cond (Nat.beq l.length n && l.all fun v => Nat.blt v (2^t.bits)) (some (.table t l)) none
  | .bin o t x y => match t, ρ.get x, ρ.get y with
    | .w, some (.w x), some (.w y) => (o.word E x y).map .w
    | .d, some (.d x), some (.d y) => (o.word E x y).map .d
    | .b, some (.b x), some (.b y) => (o.flag x y).map .b
    | .s, some (.s x), some (.s y) => match o with
      | .sar => some (.s (BitVec.sshiftRight x y.toNat))
      | _ => none
    | .l, some (.l x), some (.l y) => match o with
      | .sar => some (.l (BitVec.sshiftRight x y.toNat))
      | _ => none
    | .count, some (.count x), some (.count y) => match o with
      | .add => some (.count (x + y))
      | _ => none
    | _, _, _ => none
  | .not t x => match t, ρ.get x with
    | .b, some (.b x) => some (.b (!x))
    | .w, some (.w x) => some (.w (~~~x))
    | .d, some (.d x) => some (.d (~~~x))
    | _, _ => none
  | .clz t x => match t, ρ.get x with
    | .w, some (.w x) => some (.w (zeros x))
    | .d, some (.d x) => some (.d (zeros x))
    | _, _ => none
  | .cmp o signed t x y => match signed, t, ρ.get x, ρ.get y with
    | false, .w, some (.w x), some (.w y) => some (.b (o.word x y))
    | false, .d, some (.d x), some (.d y) => some (.b (o.word x y))
    | false, .b, some (.b x), some (.b y) => (o.flag x y).map .b
    | true, .s, some (.s x), some (.s y) => some (.b (o.signed x y))
    | true, .l, some (.l x), some (.l y) => some (.b (o.signed x y))
    | true, .count, some (.count x), some (.count y) => some (.test (o.signed x y))
    | _, _, _, _ => none
  | .select t c x y => match t, ρ.get c, ρ.get x, ρ.get y with
    | .b, some (.b c), some (.b x), some (.b y) => some (.b (cond c x y))
    | .w, some (.b c), some (.w x), some (.w y) => some (.w (cond c x y))
    | .d, some (.b c), some (.d x), some (.d y) => some (.d (cond c x y))
    | _, _, _, _ => none
  | .convert t u x => match ρ.get x with
    | some x => converted x t u
    | none => none
  | .bitcast t u x => match ρ.get x with
    | some x => recast x t u
    | none => none
  | .column t x => match t, ρ.get x with
    | .w, some (.w x) => some (.column (.w x))
    | .d, some (.d x) => some (.column (.d x))
    | _, _ => none
  | .gather t n u x i => match ρ.get x, ρ.get i with
    | some (.table t' l), some (.column i) =>
      let at' (i : Nat) : Option Val :=
        cond (decide (t' = t) && Nat.beq l.length n) (match t with
          | .w => some (.w (element E 32 l i))
          | .d => some (.d (element E 64 l i))
          | _ => none) none
      match u, i with
      | .w, .w i => at' i.toNat
      | .d, .d i => at' i.toNat
      | _, _ => none
    | _, _ => none

/-- What the functions of a module compute, by name. -/
abbrev Calls := Nat → List Val → Option (List Val)

/-- `while (go s) s := step s`, with at most `n` tests. -/
def iterate (go step : List Val → Option (List Val)) : Nat → List Val → Option (List Val)
  | 0, _ => none
  | n+1, s => match go s with
    | some [.test true] => match step s with
      | some s => iterate go step n s
      | none => none
    | some [.test false] => some s
    | _ => none

/-- The steps that a loop may take. -/
def fuel : Nat := 2^32

/-- The results of a block. -/
def Block.run (E : Free) (I : Calls) : Block → Env → Option (List Val)
  | .ret l t, ρ => match ρ.all l with
    | some v => cond (typed v t) (some v) none
    | none => none
  | .op n o k, ρ => match o.eval E ρ with
    | some v => k.run E I (ρ.set n [v])
    | none => none
  | .call n r g l t u k, ρ => match ρ.all l with
    | some a => cond (typed a t) (match I g a with
      | some v => cond (typed v u && Nat.beq v.length r) (k.run E I (ρ.set n v)) none
      | none => none) none
    | none => none
  | .loop n r l t c s k, ρ => match ρ.all l with
    | some a => cond (typed a t && Nat.beq a.length r)
      (match iterate (fun v => c.run E I (ρ.enter n v)) (fun v => s.run E I (ρ.enter n v)) fuel a with
        | some v => cond (typed v t) (k.run E I (ρ.set n v)) none
        | none => none) none
    | none => none

def Func.run (E : Free) (I : Calls) (f : Func) (a : List Val) : Option (List Val) :=
  cond (typed a f.args) (match f.body.run E I ⟨a, [], []⟩ with
    | some v => cond (typed v f.res) (some v) none
    | none => none) none

/-- What the functions of a list compute, the last function of the text first. A function may call
those after it in the list. -/
def meaning (E : Free) : List Func → Calls
  | [], _, _ => none
  | f :: l, g, a => cond (Nat.beq g f.name) (f.run E (meaning E l) a) (meaning E l g a)

/-! ## Modules -/

/-- The texts of a module: its head without the lines of comment, and its functions in order. -/
structure Module where
  head : List Nat
  functions : List (List Nat)

/-- The tokens of the head of a module, where `n` is the word with the number of lanes. -/
def headTokens (n : Nat) : List Nat :=
  let name (a b : Nat) : List Nat := [a, txt% "=", txt% "tensor", txt% "<", b, txt% ">", 10]
  name (txt% "!b") (256^3 * n + txt% "xi1") ++ name (txt% "!w") (256^5 * n + txt% "xui32") ++
  name (txt% "!d") (256^5 * n + txt% "xui64") ++ name (txt% "!s") (256^4 * n + txt% "xi32") ++
  name (txt% "!l") (256^4 * n + txt% "xi64") ++ name (txt% "!w1") (256^7 * n + txt% "x1xui32") ++
  name (txt% "!d1") (256^7 * n + txt% "x1xui64") ++ (pat% "#row = #stablehlo.gather < \
    collapsed_slice_dims = [ 0 ] , start_index_map = [ 0 ] , index_vector_dim = 1 >") ++ [10]

/-- The names of the types mean one element for each of the same number of lanes. -/
def headKnown (text : List Nat) : Bool :=
  let l := tokens text 0
  let n := l.getD 4 0 / 256^3
  (ending 0 n).isSome && decide (l = headTokens n)

/-- The functions of the texts, the last one first. -/
def readAll : List (List Nat) → List Func → Option (List Func)
  | [], l => some l
  | t :: ts, l => match function t with
    | some f => readAll ts (f :: l)
    | none => none

/-- **What the function `g` of a module computes in one lane** from the arguments `a`. -/
def run (E : Free) (M : Module) (g : Nat) (a : List Val) : Option (List Val) :=
  cond (headKnown M.head) (match readAll M.functions [] with
    | some l => meaning E l g a
    | none => none) none

end AsIf.TPU.HLO
