import Lean

/-!
From the text of a StableHLO module to functions, for the subset that `kernels/tpu/hlo` uses.

A text is a list of numbers, because the kernel computes fast with numbers: each has 64 bytes of the
text, the first one in its lowest 8 bits. A token is the number of its bytes in base 256, the first
one highest. So `txt% "add"` is `0x616464`. Letters, digits and `_ . % @ ! # "` form words, each of
`( ) { } [ ] < > , : = -` is a token of its own, and a space separates tokens.

`docs/hlo.md` describes the subset. Every tensor has one element for each lane, but for tables, for
the counter of a loop (`tensor<i32>`) and its test (`tensor<i1>`). An operation has one line. This
file is trusted, because it says what the text is. It answers `none` for a text that it does not
know.
-/

namespace AsIf.TPU.HLO

open Lean in
/-- The number of a word: `txt% "add"` is `0x616464`. -/
def wordNumber (s : String) : Nat := s.toUTF8.foldl (fun n b => 256*n + b.toNat) 0

open Lean in
elab "txt% " s:str : term => return mkRawNatLit (wordNumber s.getString)

open Lean Meta in
/-- The tokens of a line, which are separated by spaces here, with 0 for a `_`. -/
elab "pat% " s:str : term => do
  let l := (s.getString.splitOn " ").map fun w => if w == "_" then 0 else wordNumber w
  mkListLit (mkConst ``Nat) (l.map mkRawNatLit)

example : txt% "add" = 0x616464 := rfl
example : pat% "_ = add" = [0, 0x3d, 0x616464] := rfl

/-! ## Tokens -/

/-- The bits of a set of characters. -/
def has (set c : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight set c) 1) 1

/-- Letters, digits and `_ . % @ ! # "`. -/
def wordSet : Nat := 0x7fffffe87ffffff03ff402e00000000
/-- `( ) , - : < = > [ ] { }` -/
def markSet : Nat := 0x28000000280000007400330000000000

/-- A finished word before the other tokens. -/
def flush (w : Nat) (l : List Nat) : List Nat := cond (Nat.beq w 0) l (w :: l)

/-- The tokens of at most `n` bytes in `t`, where `w` is the word so far. A chunk ends with its last
byte that is not 0. `k` gives the tokens after the chunk. An unknown character is the token 0. -/
def chunk (k : Nat → List Nat) : Nat → Nat → Nat → List Nat
  | 0, t, w => cond (Nat.beq t 0) (k w) [0]
  | n+1, t, w =>
    let c := t % 256
    let r := t / 256
    cond (has wordSet c) (chunk k n r (256*w + c)) <|
    cond (Nat.beq c 32) (flush w (chunk k n r 0)) <|
    cond (has markSet c || Nat.beq c 10) (flush w (c :: chunk k n r 0)) <|
    cond (Nat.beq t 0) (k w) [0]

/-- The tokens of a text. A line feed is the token 10. -/
def tokens : List Nat → Nat → List Nat
  | [], w => flush w []
  | t :: l, w => chunk (tokens l) 64 t w

/-- The first line, and the rest. -/
def line : List Nat → List Nat × List Nat
  | [] => ([], [])
  | a :: r => cond (Nat.beq a 10) ([], r) (let (l, r) := line r; (a :: l, r))

/-! ## Words with numbers -/

/-- `w` without the decimal digits at its end, the number they form, and how many there are. -/
def digits : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, w, _, v, k => (w, v, k)
  | n+1, w, m, v, k =>
    let c := w % 256
    cond (Nat.ble 48 c && Nat.ble c 57) (digits n (w/256) (10*m) (v + m*(c-48)) (k+1)) (w, v, k)

/-- `stem` and a decimal number without a leading 0. -/
def ending (stem w : Nat) : Option Nat :=
  let (s, v, k) := digits 24 w 1 0 0
  cond (Nat.beq s stem && Nat.blt 0 k && (Nat.beq k 1 || Nat.ble (10^(k-1)) v)) (some v) none

/-- A word that ends with the character `c` and a decimal number: what is before it, and the number. -/
def after (c w : Nat) : Option (Nat × Nat) :=
  let (s, _, _) := digits 24 w 1 0 0
  cond (Nat.beq (s % 256) c) ((ending s w).map fun v => (s / 256, v)) none

/-- A word of hexadecimal digits after `0x`, with small letters. -/
def hex : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, w =>
    cond (Nat.beq w (txt% "0x")) (some 0) <|
    let c := w % 256
    let v := hex n (w/256)
    cond (Nat.ble 48 c && Nat.ble c 57) (v.map fun v => 16*v + (c-48)) <|
    cond (Nat.ble 97 c && Nat.ble c 102) (v.map fun v => 16*v + (c-87)) none

/-- A decimal or hexadecimal number. -/
def number (w : Nat) : Option Nat :=
  match ending 0 w with
  | some v => some v
  | none => cond (Nat.beq w (txt% "0x")) none (hex 24 w)

/-! ## The parts of a line -/

/-- The type of one element for each lane, with the names of the head of a module, and the types of
the counter of a loop and of its test, which all lanes share. -/
inductive Ty where
  /-- `!b` is `i1`, `!w` is `ui32`, `!d` is `ui64`, `!s` is `i32`, `!l` is `i64`. -/
  | b | w | d | s | l
  /-- `tensor<i32>` and `tensor<i1>` -/
  | count | test
  deriving DecidableEq, Repr, Inhabited

/-- The name of a value. -/
inductive Ref where
  /-- `%arg0`, an argument of the function. -/
  | arg (i : Nat)
  /-- `%7` is `val 7 0`, and `%7#1` is `val 7 1`. -/
  | val (n k : Nat)
  /-- `%s7_1`, a part of the state of the loop `%7`. -/
  | st (n k : Nat)
  deriving DecidableEq, Repr, Inhabited

def ty (w : Nat) : Option Ty :=
  cond (Nat.beq w (txt% "!d")) (some .d) <| cond (Nat.beq w (txt% "!w")) (some .w) <|
  cond (Nat.beq w (txt% "!b")) (some .b) <| cond (Nat.beq w (txt% "!s")) (some .s) <|
  cond (Nat.beq w (txt% "!l")) (some .l) none

/-- The number in `%7`. -/
def result (w : Nat) : Option Nat := ending (txt% "%") w

def ref (w : Nat) : Option Ref :=
  match result w with
  | some n => some (.val n 0)
  | none => match ending (txt% "%arg") w with
    | some i => some (.arg i)
    | none => match after (txt% "#") w with
      | some (v, k) => (result v).map (.val · k)
      | none => match after (txt% "_") w with
        | some (v, k) => (ending (txt% "%s") v).map (.st · k)
        | none => none

/-- The words at the places of the 0 in the pattern `p`, if the other tokens are those of `p`. -/
def holes : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | p :: ps, t :: ts =>
    cond (Nat.beq p 0) ((holes ps ts).map (t :: ·)) (cond (Nat.beq p t) (holes ps ts) none)
  | _, _ => none

/-- Names with commas between them, and the tokens after them. -/
def refs : List Nat → Option (List Ref × List Nat)
  | [] => none
  | a :: r => match ref a with
    | none => none
    | some a => match r with
      | [] => some ([a], [])
      | c :: r' => cond (Nat.beq c (txt% ",")) ((refs r').map fun (l, r) => (a :: l, r)) (some ([a], r))

/-- One type, and the tokens after it. -/
def aType : List Nat → Option (Ty × List Nat)
  | [] => none
  | a :: r => match ty a, r with
    | some t, r => some (t, r)
    | none, o :: i :: c :: r => cond (Nat.beq a (txt% "tensor") && Nat.beq o (txt% "<") &&
        Nat.beq c (txt% ">")) (cond (Nat.beq i (txt% "i32")) (some (.count, r))
          (cond (Nat.beq i (txt% "i1")) (some (.test, r)) none)) none
    | none, _ => none

/-- At most `n` types with commas between them, and the tokens after them. -/
def types : Nat → List Nat → Option (List Ty × List Nat)
  | 0, _ => none
  | n+1, l => match aType l with
    | none => none
    | some (t, []) => some ([t], [])
    | some (t, c :: r) =>
      cond (Nat.beq c (txt% ",")) ((types n r).map fun (l, r) => (t :: l, r)) (some ([t], c :: r))

/-- Numbers with commas between them, and the tokens after them. -/
def numbers : List Nat → Option (List Nat × List Nat)
  | [] => none
  | a :: r => match number a with
    | none => none
    | some a => match r with
      | [] => some ([a], [])
      | c :: r' => cond (Nat.beq c (txt% ",")) ((numbers r').map fun (l, r) => (a :: l, r))
          (some ([a], r))

/-- The number of elements in `3xui64` and their type. -/
def tableType (w : Nat) : Option (Nat × Ty) :=
  cond (Nat.beq (w % 256^5) (txt% "xui64")) ((ending 0 (w / 256^5)).map (·, .d)) <|
  cond (Nat.beq (w % 256^5) (txt% "xui32")) ((ending 0 (w / 256^5)).map (·, .w)) none

/-! ## Operations -/

inductive Bin where
  | add | sub | mul | div | rem | and | or | xor
  /-- To the left, to the right, and to the right with copies of the sign. -/
  | shl | shr | sar
  deriving DecidableEq, Repr, Inhabited

inductive Cmp where
  | eq | ne | lt | le
  deriving DecidableEq, Repr, Inhabited

inductive Op where
  /-- The same number in every lane. `true` is 1 and `false` is 0. -/
  | const (t : Ty) (v : Nat)
  /-- A table of `n` numbers. -/
  | table (t : Ty) (n : Nat) (l : List Nat)
  | bin (o : Bin) (t : Ty) (x y : Ref)
  | not (t : Ty) (x : Ref)
  | clz (t : Ty) (x : Ref)
  /-- `signed` is the word SIGNED in the text. -/
  | cmp (o : Cmp) (signed : Bool) (t : Ty) (x y : Ref)
  | select (t : Ty) (c x y : Ref)
  | convert (t u : Ty) (x : Ref)
  | bitcast (t u : Ty) (x : Ref)
  /-- From one element for each lane to one row of one element for each lane. -/
  | column (t : Ty) (x : Ref)
  /-- The element of a table of `n` numbers of type `t` at the index `i` of type `u`. -/
  | gather (t : Ty) (n : Nat) (u : Ty) (x i : Ref)
  deriving DecidableEq, Repr, Inhabited

/-- The operations of a function or of a region, up to its `return`. -/
inductive Block where
  | ret (l : List Ref) (t : List Ty)
  /-- `%n = o` -/
  | op (n : Nat) (o : Op) (k : Block)
  /-- `%n = func.call @g(l)`, with `r` results. -/
  | call (n r g : Nat) (l : List Ref) (t u : List Ty) (k : Block)
  /-- `%n = stablehlo.while` from the state `l`, with `r` parts, the test `c` and the step `s`. -/
  | loop (n r : Nat) (l : List Ref) (t : List Ty) (c s k : Block)
  deriving DecidableEq, Repr, Inhabited

structure Func where
  name : Nat
  args : List Ty
  res : List Ty
  body : Block
  deriving DecidableEq, Repr, Inhabited

/-- `%1, %2 : !d` for two operands of one type. -/
def binary (l : List Nat) (f : Ty → Ref → Ref → Op) : Option Op :=
  match holes (pat% "_ , _ : _") l with
  | some [x, y, t] => match ref x, ref y, ty t with
    | some x, some y, some t => some (f t x y)
    | _, _, _ => none
  | _ => match holes (pat% "_ , _ : tensor < i32 >") l with
    | some [x, y] => match ref x, ref y with
      | some x, some y => some (f .count x y)
      | _, _ => none
    | _ => none

def unary (l : List Nat) (f : Ty → Ref → Op) : Option Op :=
  match holes (pat% "_ : _") l with
  | some [x, t] => match ref x, ty t with
    | some x, some t => some (f t x)
    | _, _ => none
  | _ => none

/-- `%1 : (!w) -> !d` -/
def change (l : List Nat) (f : Ty → Ty → Ref → Op) : Option Op :=
  match holes (pat% "_ : ( _ ) - > _") l with
  | some [x, t, u] => match ref x, ty t, ty u with
    | some x, some t, some u => some (f t u x)
    | _, _, _ => none
  | _ => none

def constant (l : List Nat) : Option Op :=
  match holes (pat% "dense < _ > : _") l with
  | some [v, t] => match ty t with
    | some .b => cond (Nat.beq v (txt% "true")) (some (.const .b 1)) <|
        cond (Nat.beq v (txt% "false")) (some (.const .b 0)) none
    | some t => (number v).map (.const t)
    | none => none
  | _ => match holes (pat% "dense < _ > : tensor < i32 >") l with
    | some [v] => (number v).map (.const .count)
    | _ => match l with
      | a :: b :: c :: r => cond (Nat.beq a (txt% "dense") && Nat.beq b (txt% "<") &&
          Nat.beq c (txt% "[")) (match numbers r with
            | some (v, r) => match holes (pat% "] > : tensor < _ >") r with
              | some [t] => (tableType t).map fun (n, t) => .table t n v
              | _ => none
            | none => none) none
      | _ => none

def compare (l : List Nat) : Option Op :=
  let order (w : Nat) : Option Cmp :=
    cond (Nat.beq w (txt% "EQ")) (some .eq) <| cond (Nat.beq w (txt% "NE")) (some .ne) <|
    cond (Nat.beq w (txt% "LT")) (some .lt) <| cond (Nat.beq w (txt% "LE")) (some .le) none
  let sign (w : Nat) : Option Bool :=
    cond (Nat.beq w (txt% "SIGNED")) (some true) <| cond (Nat.beq w (txt% "UNSIGNED")) (some false) none
  match holes (pat% "_ , _ , _ , _ : ( _ , _ ) - > !b") l with
  | some [o, x, y, s, t, u] => match order o, ref x, ref y, sign s, ty t with
    | some o, some x, some y, some s, some t => cond (Nat.beq (l.getD 9 0) u) (some (.cmp o s t x y)) none
    | _, _, _, _, _ => none
  | _ => match holes (pat% "LT , _ , _ , SIGNED : ( tensor < i32 > , tensor < i32 > ) - > tensor < i1 >") l with
    | some [x, y] => match ref x, ref y with
      | some x, some y => some (.cmp .lt true .count x y)
      | _, _ => none
    | _ => none

def choose (l : List Nat) : Option Op :=
  match holes (pat% "_ , _ , _ : !b , _") l with
  | some [c, x, y, t] => match ref c, ref x, ref y, ty t with
    | some c, some x, some y, some t => some (.select t c x y)
    | _, _, _, _ => none
  | _ => none

def reshape (l : List Nat) : Option Op :=
  match holes (pat% "_ : ( _ ) - > _") l with
  | some [x, t, u] => match ref x, ty t with
    | some x, some t => cond (Nat.beq u (256*(l.getD 3 0) + 49)) (some (.column t x)) none
    | _, _ => none
  | _ => none

def gather (l : List Nat) : Option Op :=
  match holes (pat% "( _ , _ ) < { dimension_numbers = #row , slice_sizes = array < i64 : 1 > } > : ( tensor < _ > , _ ) - > _") l with
  | some [x, i, n, u, t] => match ref x, ref i, tableType n, ty (u / 256), ty t with
    | some x, some i, some (n, t'), some u', some t =>
      cond (Nat.beq (u % 256) 49 && decide (t = t')) (some (.gather t n u' x i)) none
    | _, _, _, _, _ => none
  | _ => none

/-- An operation with one result, by its name `o` and the tokens after it. -/
def operation (o : Nat) (l : List Nat) : Option Op :=
  cond (Nat.beq o (txt% "stablehlo.constant")) (constant l) <|
  cond (Nat.beq o (txt% "stablehlo.select")) (choose l) <|
  cond (Nat.beq o (txt% "stablehlo.compare")) (compare l) <|
  cond (Nat.beq o (txt% "stablehlo.or")) (binary l (.bin .or)) <|
  cond (Nat.beq o (txt% "stablehlo.and")) (binary l (.bin .and)) <|
  cond (Nat.beq o (txt% "stablehlo.xor")) (binary l (.bin .xor)) <|
  cond (Nat.beq o (txt% "stablehlo.add")) (binary l (.bin .add)) <|
  cond (Nat.beq o (txt% "stablehlo.subtract")) (binary l (.bin .sub)) <|
  cond (Nat.beq o (txt% "stablehlo.multiply")) (binary l (.bin .mul)) <|
  cond (Nat.beq o (txt% "stablehlo.divide")) (binary l (.bin .div)) <|
  cond (Nat.beq o (txt% "stablehlo.remainder")) (binary l (.bin .rem)) <|
  cond (Nat.beq o (txt% "stablehlo.shift_left")) (binary l (.bin .shl)) <|
  cond (Nat.beq o (txt% "stablehlo.shift_right_logical")) (binary l (.bin .shr)) <|
  cond (Nat.beq o (txt% "stablehlo.shift_right_arithmetic")) (binary l (.bin .sar)) <|
  cond (Nat.beq o (txt% "stablehlo.not")) (unary l .not) <|
  cond (Nat.beq o (txt% "stablehlo.count_leading_zeros")) (unary l .clz) <|
  cond (Nat.beq o (txt% "stablehlo.convert")) (change l .convert) <|
  cond (Nat.beq o (txt% "stablehlo.bitcast_convert")) (change l .bitcast) <|
  cond (Nat.beq o (txt% "stablehlo.reshape")) (reshape l) <|
  cond (Nat.beq o (txt% "\"stablehlo.gather\"")) (gather l) none

/-- One type, or several in parentheses. -/
def resultTypes : List Nat → Option (List Ty × List Nat)
  | [] => none
  | a :: r => cond (Nat.beq a (txt% "(")) (match types 64 r with
      | some (t, c :: r) => cond (Nat.beq c (txt% ")")) (some (t, r)) none
      | _ => none) ((ty a).map fun t => ([t], r))

/-- What comes before a `)`: nothing, or what `f` reads. -/
def closed {α : Type} (f : List Nat → Option (List α × List Nat)) (l : List Nat) :
    Option (List α × List Nat) :=
  match l with
  | [] => none
  | c :: r => cond (Nat.beq c (txt% ")")) (some ([], r)) <| match f l with
    | some (v, c :: r) => cond (Nat.beq c (txt% ")")) (some (v, r)) none
    | _ => none

/-- `@g(%1, %2) : (!d, !d) -> !d`: the function, its arguments, and the types. -/
def callee : List Nat → Option (Nat × List Ref × List Ty × List Ty)
  | g :: o :: r => cond (!Nat.beq o (txt% "(")) none <| match closed refs r with
    | some (a, k :: o :: r) =>
      cond (Nat.beq k (txt% ":") && Nat.beq o (txt% "(")) (match closed (types 64) r with
        | some (t, m :: n :: r) => cond (Nat.beq m (txt% "-") && Nat.beq n (txt% ">"))
            (match resultTypes r with
              | some (u, []) => some (g, a, t, u)
              | _ => none) none
        | _ => none) none
    | _ => none
  | _ => none

/-- `%s7_0 = %5, %s7_1 = %6) : tensor<i32>, !d` for the loop `n`, from part `i` on. -/
def state (n : Nat) : Nat → List Nat → Option (List Ref × List Ty)
  | i, a :: e :: b :: c :: r =>
    match ref a, ref b with
    | some a, some b => cond (Nat.beq e (txt% "=") && decide (a = .st n i))
      (cond (Nat.beq c (txt% ",")) ((state n (i+1) r).map fun (l, t) => (b :: l, t))
        (cond (Nat.beq c (txt% ")")) (match r with
          | k :: r => cond (Nat.beq k (txt% ":")) (match types 64 r with
              | some (t, []) => some ([b], t)
              | _ => none) none
          | [] => none) none)) none
    | _, _ => none
  | _, _ => none

/-- The block that starts here, and the tokens after its `return`. `n` limits the number of lines. -/
def block : Nat → List Nat → Option (Block × List Nat)
  | 0, _ => none
  | n+1, l =>
    let (l, r) := line l
    match l with
    | [] => none
    | a :: l =>
      cond (Nat.beq a (txt% "return") || Nat.beq a (txt% "stablehlo.return"))
        (match refs l with
          | some (v, c :: l) => cond (Nat.beq c (txt% ":")) (match types 64 l with
              | some (t, []) => some (.ret v t, r)
              | _ => none) none
          | _ => none) <|
      match result a, l with
      | some i, e :: o :: l =>
        cond (Nat.beq e (txt% "="))
          (cond (Nat.beq o (txt% "func.call"))
            (match callee l with
              | some (g, a, t, u) => (block n r).map fun (k, r) => (.call i 1 g a t u k, r)
              | none => none)
            (match operation o l with
              | some o => (block n r).map fun (k, r) => (.op i o k, r)
              | none => none)) <|
        cond (Nat.beq e (txt% ":")) (match number o, l with
          | some m, e :: o :: l => cond (!Nat.beq e (txt% "=")) none <|
            cond (Nat.beq o (txt% "func.call"))
              (match callee l with
                | some (g, a, t, u) => (block n r).map fun (k, r) => (.call i m g a t u k, r)
                | none => none) <|
            cond (Nat.beq o (txt% "stablehlo.while")) (match l with
              | o :: l => cond (!Nat.beq o (txt% "(")) none <| match state i 0 l, line r with
                | some (a, t), (h, r) => match holes (pat% "cond {") h, block n r with
                  | some _, some (c, r) => match line r with
                    | (h, r) => match holes (pat% "} do {") h, block n r with
                      | some _, some (s, r) => match line r with
                        | (h, r) => match holes (pat% "}") h, block n r with
                          | some _, some (k, r) => some (.loop i m a t c s k, r)
                          | _, _ => none
                      | _, _ => none
                  | _, _ => none
                | _, _ => none
              | [] => none) none
          | _, _ => none) none
      | _, _ => none

/-- `%arg0: !d, %arg1: !w` from argument `i` on, and the tokens after it. -/
def params : Nat → List Nat → Option (List Ty × List Nat)
  | i, a :: k :: t :: c :: r =>
    match ref a, ty t with
    | some a, some t => cond (Nat.beq k (txt% ":") && decide (a = .arg i))
      (cond (Nat.beq c (txt% ",")) ((params (i+1) r).map fun (l, r) => (t :: l, r))
        (some ([t], c :: r))) none
    | _, _ => none
  | _, _ => none

/-- One function. It ends with a `}` and a line feed. -/
def function (text : List Nat) : Option Func :=
  match line (tokens text 0) with
  | (f :: p :: g :: o :: h, r) =>
    cond (Nat.beq f (txt% "func.func") && Nat.beq p (txt% "private") && Nat.beq o (txt% "("))
      (match closed (params 0) h with
        | some (t, m :: n :: h) => cond (Nat.beq m (txt% "-") && Nat.beq n (txt% ">"))
          (match resultTypes h with
            | some (u, [o]) => cond (Nat.beq o (txt% "{")) (match block r.length r with
                | some (b, r) => match holes [txt% "}", 10] r with
                  | some _ => some ⟨g, t, u, b⟩
                  | none => none
                | none => none) none
            | _ => none) none
        | _ => none) none
  | _ => none

end AsIf.TPU.HLO
