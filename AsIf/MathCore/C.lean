import AsIf.Float.Real32
import AsIf.Float.IEEE754

/-!
The C operations that `kernels/x86_64/math_core_cr.h` uses, on machine words.
`float`, `uint32_t` and `int` are 32-bit words, so the two casts between a float and
its encoding are the identity. Arithmetic is nearest-even with gradual underflow, and
every NaN result is the word `0x7fc00000`. Signed overflow wraps here and is undefined
in C. `tests/oracle/lean_core.py` writes `Source.lean` in these terms.
-/

namespace AsIf.MathCore
open Grid EFT EFT.Lane

abbrev W := BitVec 32
abbrev W64 := BitVec 64

/-- `AsIfDF`: an unevaluated sum of two binary32 values. -/
structure DF where
  hi : W
  lo : W
  deriving DecidableEq, Repr

instance : Inhabited DF := ⟨⟨0, 0⟩⟩

/-! Binary32 arithmetic -/

def fadd (a b : W) : W := EFT.Lane.add a b
def fsub (a b : W) : W := EFT.Lane.sub a b
def fmul (a b : W) : W := EFT.Lane.mul a b
def fdiv (a b : W) : W := Real32.div a b
def fmaf (a b c : W) : W := EFT.Lane.fused a b c
def fneg (a : W) : W := EFT.Lane.neg a
def fabsf (a : W) : W := a &&& 0x7fffffff#32
def sqrtf (a : W) : W := BitVec.ofNat 32 (IEEE754.fsqrt F .rn 0x7fc00000 a.toNat)

def flt (a b : W) : Bool := Ordered.ordLt F a.toNat b.toNat
def fle (a b : W) : Bool := Ordered.ordLe F a.toNat b.toNat
def feq (a b : W) : Bool := Ordered.ordEq F a.toNat b.toNat

/-- The integer nearest to `x/d`, ties to even. -/
def nearestInt (x : Int) (d : Nat) : Int :=
  let q := x / d
  let r := x % d
  if d < 2*r ∨ (2*r = d ∧ q % 2 = 1) then q+1 else q

/-- The binary32 value of an integer. -/
def ofInteger (n : Int) (minusZero : Bool) : W := store (n * 2^149) minusZero

/-- Round to an integral value. NaNs, infinities and the sign of a zero are kept. -/
def integral (f : Int → Int) (a : W) : W :=
  if a.toNat % F.sign < F.inf then ofInteger (f (val a)) (decide (F.sign ≤ a.toNat))
  else if a.toNat % F.sign = F.inf then a
  else 0x7fc00000#32

def rintf (a : W) : W := integral (nearestInt · (2^149)) a
def floorf (a : W) : W := integral (· / 2^149) a

/-- `(int)a`, which C defines only when the truncated value fits. -/
def toInt (a : W) : W := BitVec.ofInt 32 ((val a).tdiv (2^149))
def ofInt (i : W) : W := ofInteger i.toInt false
def ofUInt (i : W) : W := ofInteger i.toNat false

/-! Integers -/

def clz (a : W) : W := BitVec.ofNat 32 (31 - a.toNat.log2)
def clzll (a : W64) : W := BitVec.ofNat 32 (63 - a.toNat.log2)
def bit (b : Bool) : W := cond b 1#32 0#32

/-- An element of a table. C has no meaning for an index outside it. -/
def at1 (t : List W) (i : W) : W := t.getD i.toNat 0
def at64 (t : List W64) (i : W) : W64 := t.getD i.toNat 0
def at2 (t : List (List W)) (i : W) : List W := t.getD i.toNat []
def put (t : List W) (i : W) (x : W) : List W := t.set i.toNat x

/-! Loops with a fixed number of steps -/

/-- The number of `int` values `i` with `a ≤ i < b`, and with `a ≤ i ≤ b`. -/
def steps (a b : W) : Nat := (b.toInt - a.toInt).toNat
def stepsTo (a b : W) : Nat := (b.toInt - a.toInt + 1).toNat

/-- `s := f k s` for `k = 0, ..., n-1`. -/
def loop {σ : Type} (f : Nat → σ → σ) : Nat → σ → σ
  | 0, s => s
  | n+1, s => f n (loop f n s)

/-- The first result among `f 0, ..., f (n-1)`. -/
def search {ρ : Type} (f : Nat → Option ρ) : Nat → Option ρ
  | 0 => none
  | n+1 => match search f n with
    | some r => some r
    | none => f n

/-- `while (c s) s := f s`, stopped after `n` steps. `none` if it is still running. -/
def whileLoop {σ : Type} (c : σ → Bool) (f : σ → σ) : Nat → σ → Option σ
  | 0, s => cond (c s) none (some s)
  | n+1, s => cond (c s) (whileLoop c f n (f s)) (some s)

end AsIf.MathCore
