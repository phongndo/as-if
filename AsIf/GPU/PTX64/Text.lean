import Lean

/-!
From the text of a PTX module to tokens and statements.

A text is one number, with its first byte in the lowest 8 bits, because the kernel computes fast
with numbers. A token is the number of its bytes in base 256, the first one highest. So `add` is
`0x616464`, and `ptx% "add"` writes that. White space and comments separate tokens. Each of the
characters `. , ; : @ ! + - = [ ] { } ( ) < >` is a token of its own, and letters, digits, `_`, `$`,
`%` and `"` form words. The parts of `ld.param.b64` are thus separate tokens.

This file is trusted, because it says what the text is. A text that it does not know gives `none`.
-/

namespace AsIf.GPU.PTX64

open Lean in
/-- The number of a word: `ptx% "add"` is `0x616464`. -/
elab "ptx% " s:str : term =>
  return mkRawNatLit (s.getString.toUTF8.foldl (fun n b => 256*n + b.toNat) 0)

example : ptx% "add" = 0x616464 := rfl

/-! ## Tokens -/

/-- The bits of a set of characters. -/
def has (set c : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight set c) 1) 1

/-- Letters, digits, `_`, `$`, `%` and `"`. -/
def wordSet : Nat := 0x7fffffe87fffffe03ff003400000000
/-- Tab, line feed and space. -/
def blankSet : Nat := 0x100000600
/-- `! ( ) + , - . : ; < = > @ [ ] { }` -/
def markSet : Nat := 0x28000000280000017c007b0200000000

/-- A finished word before the other tokens. -/
def flush (w : Nat) (l : List Nat) : List Nat := cond (Nat.beq w 0) l (w :: l)

/-- The tokens of the first `n` bytes of `t`. `w` is the word so far, and `quiet` is set in a
comment, which goes to the end of its line. An unknown character is the token 0. -/
def tokens : Nat → Nat → Nat → Bool → List Nat
  | 0, _, w, _ => flush w []
  | n+1, t, w, quiet =>
    let c := t % 256
    let r := Nat.shiftRight t 8
    cond quiet (tokens n r 0 (!Nat.beq c 10)) <|
    cond (has wordSet c) (tokens n r (256*w + c) false) <|
    cond (has blankSet c) (flush w (tokens n r 0 false)) <|
    cond (has markSet c) (flush w (c :: tokens n r 0 false)) <|
    cond (Nat.beq (t % 65536) 0x2f2f) (flush w (tokens n r 0 true)) (0 :: [])

/-! ## Words with numbers -/

/-- `w` without the decimal digits at its end, the number they form, and how many there are. -/
def digits : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, w, _, v, k => (w, v, k)
  | n+1, w, m, v, k =>
    let c := w % 256
    cond (Nat.ble 48 c && Nat.ble c 57) (digits n (w/256) (10*m) (v + m*(c-48)) (k+1)) (w, v, k)

/-- The number of `n` hexadecimal digits, with capital letters. -/
def hex : Nat → Nat → Option Nat
  | 0, _ => some 0
  | n+1, w =>
    let c := w % 256
    let d := cond (Nat.ble 48 c && Nat.ble c 57) (some (c-48))
      (cond (Nat.ble 65 c && Nat.ble c 70) (some (c-55)) none)
    match d, hex n (w/256) with
    | some d, some v => some (16*v + d)
    | _, _ => none

/-! ## Operands

The registers of a function, its parameters and those of its calls are the registers of the machine
in `AsIf/Machine/Basic.lean`. The numbers below 112 are what a function has at its start: first the
parameters, 8 numbers for each, one for every 4 bytes, then the end of its memory in `.local`, and
the addresses of its tables but the first. The numbers from 128 on have no known value at the start.

A parameter of 8 bytes is in the register of its first 4 bytes, and the next register is not used.
-/

/-- The bytes from `off` on of parameter `i` of this function. -/
def inSlot (i off : Nat) : Nat := 8*i + off/4
/-- The end of the memory in `.local`. -/
def localEnd : Nat := 64
/-- The address of table `k` of the function, for `k > 0`. -/
def tableAt (k : Nat) : Nat := 65 + k

/-- `%rdN`, `%rN` and `%pN`. -/
def wide (n : Nat) : Nat := 128 + 4*n
def narrow (n : Nat) : Nat := 129 + 4*n
def pred (n : Nat) : Nat := 130 + 4*n
/-- The rest: parameter `i` of a call, the result of this function, that of a call, the carry flag,
two registers for steps of an instruction, `%SP` and `%SPL`. -/
def outSlot (i off : Nat) : Nat := 131 + 4*(8*i + off/4)
def retSlot (off : Nat) : Nat := 131 + 4*(64 + off/4)
def gotSlot (off : Nat) : Nat := 131 + 4*(72 + off/4)
def carryFlag : Nat := 131 + 4*80
def t1 : Nat := 131 + 4*81
def t2 : Nat := 131 + 4*82
def stackPtr : Nat := 131 + 4*83
def localPtr : Nat := 131 + 4*84
/-- The register `tmp` that inline assembly in the C headers declares in a block of its own. -/
def tmp : Nat := 131 + 4*85

inductive Arg where
  /-- A register of 64 bits, 32 bits or 1 bit, by its number in the machine. -/
  | d (r : Nat) | r (r : Nat) | p (r : Nat)
  /-- An integer modulo `2^64`, and the bits of a number of 64 or 32 bits. -/
  | int (n : Nat) | f64 (n : Nat) | f32 (n : Nat)
  | name (n : Nat)
  /-- `[a+off]`, for a register or a name. The offset is modulo `2^64`. -/
  | mem (a : Arg) (off : Nat)
  /-- `{a, b}` -/
  | two (a b : Arg)
  deriving DecidableEq, Repr, Inhabited

/-- `k` digits with the value `n` are a decimal number of 64 bits. A 0 before other digits makes an
octal number in PTX (4.5.1), and `%r01` is not `%r1`. -/
def decimal (n k : Nat) : Bool :=
  Nat.blt 0 k && (Nat.beq k 1 || Nat.ble (10^(k-1)) n) && Nat.blt n (2^64)

/-- One word as an operand. -/
def word (w : Nat) : Arg :=
  let (stem, n, k) := digits 24 w 1 0 0
  let number := decimal n k
  cond (Nat.beq stem (ptx% "%rd") && number) (.d (wide n)) <|
  cond (Nat.beq stem (ptx% "%r") && number) (.r (narrow n)) <|
  cond (Nat.beq stem (ptx% "%p") && number) (.p (pred n)) <|
  cond (Nat.beq stem 0 && number) (.int n) <|
  cond (Nat.beq w (ptx% "%SP")) (.d stackPtr) <|
  cond (Nat.beq w (ptx% "%SPL")) (.d localPtr) <|
  cond (Nat.beq w (ptx% "tmp")) (.r tmp) <|
  cond (Nat.beq (w / 256^16) (ptx% "0d"))
    (match hex 16 w with | some v => .f64 v | none => .name w) <|
  cond (Nat.beq (w / 256^8) (ptx% "0f"))
    (match hex 8 w with | some v => .f32 v | none => .name w) (.name w)

example : word (ptx% "0") = .int 0 ∧ word (ptx% "10") = .int 10 ∧
    word (ptx% "18446744073709551615") = .int (2^64 - 1) ∧ word (ptx% "%rd10") = .d 168 := by
  decide +kernel
example : [ptx% "021", ptx% "00", ptx% "18446744073709551616", ptx% "%rd01", ptx% "%rd"].all
    (fun w => word w == .name w) = true := by decide +kernel

/-- The number after a sign. -/
def signed (minus : Bool) (w : Nat) : Option Nat :=
  match word w with
  | .int n => some (cond minus ((2^64 - n) % 2^64) n)
  | _ => none

/-- What follows a `+` in an address: a number, perhaps with a sign, and `]`. -/
def offset : List Nat → Option (Nat × List Nat)
  | a :: b :: r =>
    cond (Nat.beq a (ptx% "-"))
      (match r with
        | c :: r => cond (Nat.beq c (ptx% "]")) ((signed true b).map (·, r)) none
        | [] => none)
      (cond (Nat.beq b (ptx% "]")) ((signed false a).map (·, r)) none)
  | _ => none

/-- An operand and the tokens after it. -/
def operand : List Nat → Option (Arg × List Nat)
  | [] => none
  | a :: r =>
    cond (Nat.beq a (ptx% "-")) (match r with
      | n :: r => (signed true n).map fun n => (.int n, r)
      | [] => none) <|
    cond (Nat.beq a (ptx% "[")) (match r with
      | x :: b :: r => cond (Nat.beq b (ptx% "]")) (some (.mem (word x) 0, r))
          (cond (Nat.beq b (ptx% "+")) ((offset r).map fun (n, r) => (.mem (word x) n, r)) none)
      | _ => none) <|
    cond (Nat.beq a (ptx% "{")) (match r with
      | x :: c :: y :: b :: r =>
        cond (Nat.beq c (ptx% ",") && Nat.beq b (ptx% "}")) (some (.two (word x) (word y), r)) none
      | _ => none)
    (some (word a, r))

/-- Operands with commas between them, at most `n`. -/
def operands : Nat → List Nat → Option (List Arg)
  | 0, _ => none
  | n+1, l => match operand l with
    | none => none
    | some (a, []) => some [a]
    | some (a, c :: r) => cond (Nat.beq c (ptx% ",")) ((operands n r).map (a :: ·)) none

/-- The parts of `ld.param.b64`, and the tokens after them. -/
def dotted : List Nat → List Nat × List Nat
  | w :: c :: r => cond (Nat.beq c (ptx% ".")) (let (m, r) := dotted r; (w :: m, r)) ([w], c :: r)
  | l => (l, [])

/-- The tokens before the first `;`, and those after it. -/
def sentence : List Nat → Option (List Nat × List Nat)
  | [] => none
  | a :: r => cond (Nat.beq a (ptx% ";")) (some ([], r))
      ((sentence r).map fun (s, r) => (a :: s, r))

/-- Words with commas between them, up to `)`. -/
def names : List Nat → Option (List Nat × List Nat)
  | [] => none
  | a :: r => cond (Nat.beq a (ptx% ")")) (some ([], r)) <| match r with
    | [] => none
    | c :: r' => cond (Nat.beq c (ptx% ")")) (some ([a], r'))
        (cond (Nat.beq c (ptx% ",")) ((names r').map fun (l, r) => (a :: l, r)) none)

end AsIf.GPU.PTX64
