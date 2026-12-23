import AsIf.MathCore.TrigSincDeep

/-!
The small branch of `sincf`, `2^-13 ≤ x < 2^-5`, `x = M/2^t`, `t = 29..36`: a walk over the midpoints.

With `u = πx`, `v = u^2` and `Y = 2^25*(1 - sin u/u)`, the midpoints next to the results lie at odd `Y`. The series
gives `1 - sin u/u` within `2v^5/11!` of `g(v) = v/6 - v^2/120 + v^3/5040 - v^4/9!`, and `π*2^64` lies between
`piL` and `piH`. Both bounds grow with `M`. The walk goes from level `k` (`Y` between `2k-1` and `2k+1`) to the next:
it guesses the crossing `c` of `Y = 2k+1` by Newton steps, takes the last input at or below `c` that stays `D` below
`2k+1` and the first one above that stays `D` above it, and runs every input in between exactly (`deep`).
-/

namespace AsIf.TrigSinc
open MathCore Stage Program EFT.Lane Real32 Model Poly Sincos Alg

/-- `π*2^64` lies between `piL` and `piH`. -/
def piL : Nat := Trig.pi330 / 2^266 - 1
def piH : Nat := Trig.pi330 / 2^266 + 1

/-- The distance `D` from the midpoints, in units of `2^-40` of `Y`. -/
def margin (t : Nat) : Nat := cond (Nat.beq t 29) (2^22) (2^19)

/-- The positive and the negative part of `11!*2^(5E)*g(z/2^E)`. -/
def posP (E z : Nat) : Nat := 6652800*z*2^(4*E) + 7920*z^3*2^(2*E)
def negP (E z : Nat) : Nat := 332640*z^2*2^(3*E) + 110*z^4*2^E

/-- The lower bound of `Y(M)` is at least `2k-1+D`. -/
noncomputable def lowOk (t k M : Nat) : Bool :=
  Nat.beq k 0 || Program.forceNat ((piL*M)^2) fun z =>
    Nat.ble (((2*k-1)*2^40 + margin t)*39916800*2^(5*(128+2*t)) + 2^65*(negP (128+2*t) z + 2*z^5))
      (2^65*posP (128+2*t) z)

/-- The upper bound of `Y(M)` is at most `2k+1-D`. -/
noncomputable def highOk (t k M : Nat) : Bool :=
  Program.forceNat ((piH*M)^2) fun z =>
    Nat.ble (2^65*(posP (128+2*t) z + 2*z^5))
      (((2*k+1)*2^40 - margin t)*39916800*2^(5*(128+2*t)) + 2^65*negP (128+2*t) z)

/-- Newton steps towards `Y(M) = 2k+1`. Only a guess: nothing depends on it. -/
noncomputable def cand (t k : Nat) : Nat → Nat → Nat
  | 0, M => M
  | f+1, M => Program.forceNat ((piL*M)^2) fun z =>
    Program.forceNat (2^25*(posP (128+2*t) z - negP (128+2*t) z)) fun Y =>
    Program.forceNat ((2*k+1)*39916800*2^(5*(128+2*t))) fun T =>
    cond (Nat.ble Y T)
      (Program.forceNat ((T - Y)*M/(2*Y)) fun s => cond (Nat.beq s 0) M (cand t k f (M + s)))
      (cand t k f (M - ((Y - T)*M + 2*Y - 1)/(2*Y)))

/-- Down from `m` to the first input below `2k+1-D`; the inputs passed on the way are `deep`. -/
noncomputable def downFrom (t k : Nat) (deep : Nat → Bool) (cont : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, m => cond (highOk t k m) (cont m) (deep m && downFrom t k deep cont f (m-1))

/-- Up from `m` to the first input above `2k-1+D` (or the end of the binade); the inputs passed are `deep`. -/
noncomputable def upFrom (t k : Nat) (deep : Nat → Bool) (cont : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, m => cond (Nat.ble (2^24) m || lowOk t k m) (cont m) (deep m && upFrom t k deep cont f (m+1))

/-- The walk from input `a` of level `k` (`lowOk t k a`) up to `stop`. -/
noncomputable def walk (t : Nat) (deep : Nat → Bool) (stop : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, k, a => Nat.ble stop a || highOk t k (2^24-1) ||
      Program.forceNat (cand t k 40 a) fun c =>
        downFrom t k deep (fun b => Nat.ble a b && Nat.blt b (2^24) &&
          upFrom t (k+1) deep (walk t deep stop f (k+1)) 64 (c+1)) 64 c

/-- The words of the table of the C code in the small branch: `(t, M, result)`. -/
def hardSmall : List (Nat × Nat × Nat) := [(33, 13826395, 0x3f7fffb9), (29, 12360836, 0x3f7fc6de),
  (29, 13027226, 0x3f7fc08b), (29, 14157094, 0x3f7fb510), (29, 15029429, 0x3f7fab8c), (29, 16129429, 0x3f7f9ebd)]

def hardSmallList (t : Nat) : List Nat := (hardSmall.filter fun e => e.1 == t).map fun e => e.2.1

/-- The small branch, run on `fx`. -/
noncomputable def smallF (fx : W) (k : W → Bool) : Bool :=
  dfMulWordF piDF fx fun u => dfMulF u u fun u2 => dfMulWordF u2 0xb9500d01#32 fun a =>
  dfAddWordF a 0x3c088889#32 fun p => dfMulF p u2 fun b => dfAddF b ⟨0xbe2aaaab#32, 0x31aaaab0#32⟩ fun p =>
  dfMulF p u2 fun c => dfAddWordF c 0x3f800000#32 fun r => addF r.hi r.lo k

/-- The exact value of `x = M/2^t` (`2^-13 ≤ x < 2^-5`) against the word that `k` gives. -/
noncomputable def smallExact (t M : Nat) (k : (W → Bool) → Bool) : Bool :=
  forceInt (Trig.taylor ((Trig.pi330 * M) >>> t) false 44 false 44) fun S => k (inside t M S.toNat false)

/-- One input that the walk could not decide: the C code rounds it correctly. -/
noncomputable def smallOk (t M : Nat) : Bool := smallExact t M fun k => smallF (word t M) k

/-- The inputs that the walk may pass: those of the table, and those that `smallOk` accepts. -/
noncomputable def smallDeep (t M : Nat) : Bool := (hardSmallList t).contains M || smallOk t M

/-- A piece of the walk of binade `t`, from level `k` at input `a` to `stop`. -/
noncomputable def piece (t k a stop fuel : Nat) : Bool := lowOk t k a && walk t (smallDeep t) stop fuel k a

/-- The table word of the small branch rounds the exact value. -/
noncomputable def hardSmallOk (t M : Nat) (w : W) : Bool := smallExact t M fun k => k w

end AsIf.TrigSinc
