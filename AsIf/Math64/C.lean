import AsIf.Float64.Ops
import AsIf.MathCore.C

/-!
The C operations that the headers in `kernels/math64` use, on machine words.
`double` and `uint64_t` are 64-bit words, `float`, `uint32_t` and `int` are 32-bit words, and
`unsigned __int128` is a 128-bit word. The casts between a floating-point number and its encoding
are the identity. Arithmetic is nearest-even with gradual underflow, and every NaN result is the
word `0x7ff8000000000000` or `0x7fc00000`. Unsigned arithmetic wraps. Signed overflow wraps here
and is undefined in C. `tests/oracle/lean_core64.py` writes the modules in `Source` in these terms.
-/

namespace AsIf.Math64
open Grid Format Fused

set_option exponentiation.threshold 2200

export AsIf.MathCore (W W64 fadd fsub fmul fdiv fmaf fneg fabsf sqrtf flt fle feq rintf floorf
  nearestInt clz clzll bit steps stepsTo loop)

abbrev W128 := BitVec 128

/-! Binary64 arithmetic -/

def dadd (a b : W64) : W64 := Float64.add a b
def dsub (a b : W64) : W64 := Float64.sub a b
def dmul (a b : W64) : W64 := Float64.mul a b
def ddiv (a b : W64) : W64 := Float64.div a b
def dfma (a b c : W64) : W64 := Float64.fused a b c
def dneg (a : W64) : W64 := Float64.neg a
def dabs (a : W64) : W64 := a &&& 0x7fffffffffffffff#64
def dsqrt (a : W64) : W64 := Float64.sqrt a

def dlt (a b : W64) : Bool := Ordered.ordLt binary64 a.toNat b.toNat
def dle (a b : W64) : Bool := Ordered.ordLe binary64 a.toNat b.toNat
def deq (a b : W64) : Bool := Ordered.ordEq binary64 a.toNat b.toNat

/-- The binary64 value of an integer. -/
def dofInteger (n : Int) (minusZero : Bool) : W64 := Float64.store (n * 2^1074) minusZero

/-- Round to an integral value. NaNs, infinities and the sign of a zero are kept. -/
def dintegral (f : Int → Int) (a : W64) : W64 :=
  if a.toNat % binary64.sign < binary64.inf then
    dofInteger (f (Float64.val a)) (decide (binary64.sign ≤ a.toNat))
  else if a.toNat % binary64.sign = binary64.inf then a
  else 0x7ff8000000000000#64

def drint (a : W64) : W64 := dintegral (nearestInt · (2^1074)) a
def dfloor (a : W64) : W64 := dintegral (· / 2^1074) a
def dtrunc (a : W64) : W64 := dintegral (·.tdiv (2^1074)) a

/-! Conversions. C defines the ones to an integer only when the truncated value fits. -/

def d2i32 (a : W64) : W := BitVec.ofInt 32 ((Float64.val a).tdiv (2^1074))
def d2i64 (a : W64) : W64 := BitVec.ofInt 64 ((Float64.val a).tdiv (2^1074))
def i32d (i : W) : W64 := dofInteger i.toInt false
def u32d (i : W) : W64 := dofInteger i.toNat false
def i64d (i : W64) : W64 := dofInteger i.toInt false
def u64d (i : W64) : W64 := dofInteger i.toNat false

/-- `(double)a` for a `float`, which is exact. -/
def f2d (a : W) : W64 :=
  match read binary32 a.toNat with
  | .nan => 0x7ff8000000000000#64
  | e => BitVec.ofNat 64 (write binary64 .nearest 0x7ff8000000000000
      ((e.scale (1074 - 149)).scale 1074))

/-- `(float)a` for a `double`: one rounding, from the exact value. -/
def d2f (a : W64) : W :=
  match read binary64 a.toNat with
  | .nan => 0x7fc00000#32
  | .infinity s => BitVec.ofNat 32 (binary32.pack s binary32.inf)
  | .finite v z => BitVec.ofNat 32
      (binary32.pack (negative v z) (round binary32 (2^(1074 - 149)) v.natAbs))

/-! Integers -/

/-- `__builtin_ctzll`, which C defines for a nonzero argument. -/
def ctzll (a : W64) : W :=
  BitVec.ofNat 32 (((List.range 64).find? a.toNat.testBit).getD 0)

/-- `x / y` and `x % y` for unsigned operands. C has no meaning for `y = 0`. -/
def udiv {w : Nat} (x y : BitVec w) : BitVec w := x / y
def urem {w : Nat} (x y : BitVec w) : BitVec w := x % y

/-! Arrays. C has no meaning for an index outside them. -/

def get {α : Type} [Inhabited α] {m : Nat} (t : List α) (i : BitVec m) : α := t.getD i.toNat default
def set {α : Type} {m : Nat} (t : List α) (i : BitVec m) (x : α) : List α := t.set i.toNat x

/-! Sizes. A number of limbs or of steps is a natural number here and `size_t` in C, where the
program stops before one overflows, as it does when it finds no memory. So this model describes a
machine with unbounded memory. -/

def nth {α : Type} [Inhabited α] (t : List α) (i : Nat) : α := t.getD i default
def setNth {α : Type} (t : List α) (i : Nat) (x : α) : List α := t.set i x

/-- Fresh memory of `n` zero limbs. -/
def limbs (n : Nat) : List W64 := List.replicate n 0#64

/-- The number that an array of limbs holds, least limb first. -/
def big : List W64 → Nat
  | [] => 0
  | x::l => x.toNat + 2^64 * big l

/-- The `n` low limbs of a number. -/
def ofBig : Nat → Nat → List W64
  | 0, _ => []
  | n+1, v => BitVec.ofNat 64 v :: ofBig n (v / 2^64)

/-- `asif_m64_div_size(r, n, d)`: divide the number in the `n` limbs of `r` by a size. -/
def divSize (r : List W64) (n d : Nat) : List W64 := ofBig n (big (r.take n) / d) ++ r.drop n

/-! Loops without a fixed number of steps. `none` means that `fuel` steps were not enough. The
theorems about such a function name a number of steps that suffices, for every input. -/

/-- `while (c s) s := f s`. -/
def whileM {σ : Type} (c : σ → Bool) (f : σ → σ) : Nat → σ → Option σ
  | 0, _ => none
  | n+1, s => cond (c s) (whileM c f n (f s)) (some s)

/-- `for (;; s := next s) if (body s) return r;` -/
def searchM {σ ρ : Type} (body : σ → Option (Option ρ)) (next : σ → σ) : Nat → σ → Option ρ
  | 0, _ => none
  | n+1, s => match body s with
    | none => none
    | some (some r) => some r
    | some none => searchM body next n (next s)

/-- More steps do not change a result. -/
theorem whileM_mono {σ : Type} {c : σ → Bool} {f : σ → σ} {n m : Nat} {s r : σ}
    (h : whileM c f n s = some r) (le : n ≤ m) : whileM c f m s = some r := by
  induction n generalizing m s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    unfold whileM at h ⊢
    cases e : c s
    · simpa [e] using h
    · simp only [e, Bool.cond_true] at h ⊢
      exact ih h (by omega)

theorem searchM_mono {σ ρ : Type} {body : σ → Option (Option ρ)} {next : σ → σ} {n m : Nat}
    {s : σ} {r : ρ} (h : searchM body next n s = some r) (le : n ≤ m) :
    searchM body next m s = some r := by
  induction n generalizing m s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    unfold searchM at h ⊢
    cases e : body s with
    | none => simp [e] at h
    | some o =>
      cases o with
      | some r' => simpa [e] using h
      | none => simp only [e] at h ⊢; exact ih h (by omega)

end AsIf.Math64
