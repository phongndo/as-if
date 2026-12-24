import AsIf.GPU.PTX64.Insn

/-!
From the text of a PTX function to its statements.

`func tables size text` reads `.func` with its parameters and its body. The first statement makes
the copies of parameters. A label is a statement that does nothing, and a branch goes to the number
of a statement. This file is trusted.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine

inductive Stmt where
  | op (ms : List Micro)
  /-- `l` is the name of a label in the text, and the number of a statement in a `Func`. -/
  | label (l : Nat)
  | jump (l : Nat)
  /-- Go to `l` if the predicate `p` is set, or with `neg` if it is not. -/
  | branch (neg : Bool) (p l : Nat)
  /-- Call `g`. `sizes` has the bytes of each parameter that the text declares, and `res` those of
  the result, or 0. -/
  | call (g : Nat) (sizes : List Nat) (res : Nat)
  | ret
  /-- The thread ends. -/
  | exit | trap
  /-- Text that this file does not know. -/
  | bad (l : List Nat)
  deriving DecidableEq, Repr, Inhabited

structure Func where
  name : Nat
  /-- The bytes of the result, or 0, and of each parameter. -/
  res : Nat
  params : List Nat
  /-- The names of the tables that it uses. -/
  tables : List Nat
  /-- The bytes of the memory in `.local`, and its alignment. -/
  size : Nat
  align : Nat
  code : List Stmt
  deriving DecidableEq, Repr, Inhabited

/-- A declaration after `.param` or `.local`, such as `.align 8 .b8 x[16]` or `.b64 x`: its bytes,
its alignment, its name and the tokens after it. -/
def declared (l : List Nat) : Option (Nat × Nat × Nat × List Nat) :=
  match l with
  | dot :: a :: n :: r => cond (!Nat.beq dot (ptx% ".")) none <|
    cond (Nat.beq a (ptx% "b64")) (some (8, 8, n, r)) <|
    cond (Nat.beq a (ptx% "b32")) (some (4, 4, n, r)) <|
    cond (Nat.beq a (ptx% "align"))
      (match r with
        | dot :: b :: x :: open' :: k :: close :: r =>
          cond (Nat.beq dot (ptx% ".") && Nat.beq b (ptx% "b8") && Nat.beq open' (ptx% "[") &&
              Nat.beq close (ptx% "]"))
            (match word n, word k with
              | .int n, .int k => some (k, n, x, r)
              | _, _ => none) none
        | _ => none) none
  | _ => none

/-- What the parser knows at a place in the body: the names, and the `.param` variables of the
current call with their bytes. -/
structure Scope where
  names : Names
  vars : List (Nat × Nat)

def bytesOf (v : List (Nat × Nat)) (n : Nat) : Option Nat :=
  match v with
  | [] => none
  | (m, b) :: v => cond (Nat.beq m n) (some b) (bytesOf v n)

/-- The bytes of the arguments, which have the names `param0`, `param1`, ... in this order. -/
def argBytes (v : List (Nat × Nat)) : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | i, a :: l => cond (Nat.beq a (256 * ptx% "param" + 48 + i) && Nat.blt i 8)
      (match bytesOf v a, argBytes v (i+1) l with
        | some b, some l => some (b :: l)
        | _, _ => none) none

/-- The registers of a new variable have no known value. -/
def unknown (p : Nat → Nat) : Nat → Nat → List Micro
  | 0, _ => []
  | n+1, off => .junk (p off) :: unknown p n (off+4)

/-- `call.uni (retval0), g, (param0, param1)` after the name `call`. -/
def callOf (S : Scope) (l : List Nat) : Option Stmt :=
  let rest (res : Nat) : List Nat → Option Stmt
    | g :: c :: o :: r => cond (Nat.beq c (ptx% ",") && Nat.beq o (ptx% "("))
        (match names r with
          | some (l, []) => (argBytes S.vars 0 l).map (.call g · res)
          | _ => none) none
    | _ => none
  match l with
  | dot :: u :: o :: r => cond (Nat.beq dot (ptx% ".") && Nat.beq u (ptx% "uni"))
    (cond (Nat.beq o (ptx% "("))
      (match r with
        | v :: c :: c' :: r =>
          cond (Nat.beq v (ptx% "retval0") && Nat.beq c (ptx% ")") && Nat.beq c' (ptx% ","))
            ((bytesOf S.vars v).bind (rest · r)) none
        | _ => none)
      (rest 0 (o :: r))) none
  | _ => none

/-- One statement, without its `;`. -/
def statement (S : Scope) (l : List Nat) : Stmt :=
  let target : List Nat → Option Nat
    | [b, dot, u, l] => cond (Nat.beq b (ptx% "bra") && Nat.beq dot (ptx% ".") &&
        Nat.beq u (ptx% "uni")) (some l) none
    | [b, l] => cond (Nat.beq b (ptx% "bra")) (some l) none
    | _ => none
  let r : Option Stmt := match l with
    | [] => none
    | a :: r =>
      cond (Nat.beq a (ptx% "@")) (match r with
        | [] => none
        | p :: r => cond (Nat.beq p (ptx% "!"))
          (match r with
            | p :: r => match word p, target r with
              | .p p, some l => some (.branch true p l)
              | _, _ => none
            | [] => none)
          (match word p, target r with
            | .p p, some l => some (.branch false p l)
            | _, _ => none)) <|
      cond (Nat.beq a (ptx% "bra")) ((target l).map .jump) <|
      cond (Nat.beq a (ptx% "call")) (callOf S r) <|
      match r with
      | [] => cond (Nat.beq a (ptx% "ret")) (some .ret) <|
          cond (Nat.beq a (ptx% "exit")) (some .exit) <|
          cond (Nat.beq a (ptx% "trap")) (some .trap) none
      | _ =>
        let (m, r) := dotted l
        (operands 6 r).bind fun a => match m with
          | o :: m => (instruction S.names o m a).map .op
          | [] => none
  match r with
  | some s => s
  | none => .bad l

/-- The declarations that a body can have beside `.param` and `.local`. A register has the type of
its name: `%rdN`, `%SP` and `%SPL` have 64 bits, `%rN` and `tmp` 32 bits, and `%pN` is a predicate.
The number of registers is not compared, because `ptxas` refuses a register that is not declared.
-/
def declares (l : List Nat) : Bool :=
  let are (a b x y : Nat) : Bool := Nat.beq a x && Nat.beq b y
  match l with
  | [_, p, x] => are p x (ptx% "pragma") (ptx% "\"nounroll\"")
  | [_, reg, dot, t, x] => are reg dot (ptx% "reg") (ptx% ".") &&
      (are t x (ptx% "b64") (ptx% "%SP") || are t x (ptx% "b64") (ptx% "%SPL") ||
        are t x (ptx% "b32") (ptx% "tmp"))
  | [_, reg, dot, t, x, open', n, close] => are reg dot (ptx% "reg") (ptx% ".") &&
      are open' close (ptx% "<") (ptx% ">") &&
      (match word n with | .int _ => true | _ => false) &&
      (are t x (ptx% "b64") (ptx% "%rd") || are t x (ptx% "b32") (ptx% "%r") ||
        are t x (ptx% "pred") (ptx% "%p"))
  | _ => false

/-- The statements of a body after its `{`, up to the last `}`. The fuel is the number of tokens. -/
def body : Nat → Scope → List Nat → List Stmt
  | 0, _, l => [.bad l]
  | _+1, _, [] => [.bad []]
  | n+1, S, a :: r =>
    -- the braces around a call
    cond (Nat.beq a (ptx% "{")) (body n { S with vars := [] } r) <|
    cond (Nat.beq a (ptx% "}")) (match r with
      | [] => []
      | r => body n { S with vars := [] } r) <|
    match r with
    | [] => [.bad [a]]
    | b :: r' =>
      cond (Nat.beq b (ptx% ":")) (.label a :: body n S r') <|
      match sentence (a :: r) with
      | none => [.bad (a :: r)]
      | some (s, k) =>
        cond (Nat.beq a (ptx% "."))
          (cond (declares s) (body n S k) <|
           match s with
           | _ :: _ :: l =>
             match declared l with
             | some (size, _, x, []) =>
               cond (Nat.beq b (ptx% "local") && Nat.beq S.names.depot 0)
                 (body n { S with names := { S.names with depot := x } } k) <|
               cond (Nat.beq b (ptx% "param")) (match place S.names.fn x with
                 | some p => .op (unknown p (size/4) 0) ::
                     body n { S with vars := (x, size) :: S.vars } k
                 | none => [.bad s]) [.bad s]
             | _ => [.bad s]
           | _ => [.bad s])
          (statement S s :: body n S k)

/-- The parameters of the function `f` up to `)`, from number `i` on: bytes and alignment. -/
def header (f : Nat) : Nat → Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, _, _ => none
  | n+1, i, l => match l with
    | dot :: p :: r => cond (Nat.beq dot (ptx% ".") && Nat.beq p (ptx% "param") && Nat.blt i 8)
      (match declared r with
        | some (b, al, x, c :: r) =>
          cond (!Nat.beq x (256^8 * f + 256 * ptx% "_param_" + 48 + i)) none <|
          cond (Nat.beq c (ptx% ")")) (some ([(b, al)], r)) <|
          cond (Nat.beq c (ptx% ","))
            ((header f n (i+1) r).map fun (l, r) => ((b, al) :: l, r)) none
        | _ => none) none
    | _ => none

/-- The number of the statement with the label `l`. -/
def find (l : Nat) : Nat → List Stmt → Option Nat
  | _, [] => none
  | i, .label m :: r => cond (Nat.beq l m) (some i) (find l (i+1) r)
  | i, _ :: r => find l (i+1) r

/-- Replace the labels in branches by numbers. -/
def link (all : List Stmt) : List Stmt → List Stmt
  | [] => []
  | .jump l :: r => (match find l 0 all with | some i => .jump i | none => .bad [l]) :: link all r
  | .branch b p l :: r =>
    (match find l 0 all with | some i => .branch b p i | none => .bad [l]) :: link all r
  | s :: r => s :: link all r

/-- The end of the memory in `.local`, if a body declares it: its bytes and its alignment. -/
def localOf : List Nat → Nat × Nat
  | a :: b :: r => cond (Nat.beq a (ptx% ".") && Nat.beq b (ptx% "local"))
      (match declared r with
        | some (size, align, _) => (size, align)
        | none => (0, 1)) (localOf (b :: r))
  | _ => (0, 1)

/-- The parameters whose address a body takes with `mov.b64 %rdN, f_param_i`. -/
def taken (f : Nat) : List Nat → List Nat
  | a :: r =>
    let l := taken f r
    match r with
    | dot :: b :: _ :: comma :: n :: _ =>
      cond (Nat.beq a (ptx% "mov") && Nat.beq dot (ptx% ".") && Nat.beq b (ptx% "b64") &&
          Nat.beq comma (ptx% ",") && Nat.beq (n / 256^8) f &&
          Nat.beq (n / 256 % 256^7) (ptx% "_param_")) ((n % 256 - 48) :: l) l
    | _ => l
  | [] => []

/-- The copies of the parameters with the numbers `l`, from the offset `off` on: number, bytes and
offset of each, the end, and the largest alignment. `i` is the number of the first of `ps`. -/
def places (l : List Nat) : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat × Nat) × Nat × Nat
  | _, off, al, [] => ([], off, al)
  | i, off, al, (b, a) :: ps => cond (l.any (Nat.beq i))
      (let o := (off + a - 1) / a * a
       let (c, r) := places l (i+1) (o + b) (Nat.max al a) ps
       ((i, b, o) :: c, r)) (places l (i+1) off al ps)

/-- Copy `n` words of parameter `i` to the offset `off`. -/
def Names.copy (N : Names) (i off : Nat) : Nat → List Micro
  | 0 => []
  | n+1 => N.copy i off n ++ [.store 8 (N.byte (off + 8*n)) (R (inSlot i (8*n)))]

/-- Read a function that uses the tables with the names `tables`. -/
def func (tables : List Nat) (size text : Nat) : Option Func :=
  let l := tokens size text 0 false
  let start : List Nat → Option (Nat × List Nat)
    | o :: dot :: p :: r => cond (Nat.beq o (ptx% "(") && Nat.beq dot (ptx% ".") &&
        Nat.beq p (ptx% "param"))
      (match declared r with
        | some (b, _, x, c :: r) => cond (Nat.beq x (ptx% "func_retval0") && Nat.beq c (ptx% ")"))
            (some (b, r)) none
        | _ => none) (some (0, o :: dot :: p :: r))
    | _ => none
  let main (r : List Nat) : Option Func := match start r with
    | some (res, f :: o :: r) => cond (!Nat.beq o (ptx% "(")) none <|
      let ps := match r with
        | c :: r' => cond (Nat.beq c (ptx% ")")) (some ([], r')) (header f 8 0 r)
        | [] => none
      match ps with
      | some (ps, b :: r) => cond (!Nat.beq b (ptx% "{")) none <|
        let (depot, align) := localOf r
        let (copies, size', align) := places (taken f r) 0 depot align ps
        -- only parameters of whole words have a copy
        cond (copies.any fun c => !Nat.beq (c.2.1 % 8) 0) none <|
        let N : Names := { fn := f, tables, size := size', copies }
        let code := .op (copies.flatMap fun (i, b, o) => N.copy i o (b/8)) :: body size ⟨N, []⟩ r
        some ⟨f, res, ps.map (·.1), tables, size', align, link code code⟩
      | _ => none
    | _ => none
  match l with
  | dot :: v :: dot' :: k :: r =>
    cond (!Nat.beq dot (ptx% ".")) none <|
    cond (Nat.beq v (ptx% "func")) (main (dot' :: k :: r)) <|
    cond ((Nat.beq v (ptx% "visible") || Nat.beq v (ptx% "weak")) && Nat.beq dot' (ptx% ".") &&
      Nat.beq k (ptx% "func")) (main r) none
  | _ => none

/-- A function without an unknown statement. -/
def Func.known (f : Func) : Bool :=
  f.code.all fun | .bad _ => false | _ => true

end AsIf.GPU.PTX64
