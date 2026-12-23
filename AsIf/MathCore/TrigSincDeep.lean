import AsIf.MathCore.TrigSincCore
import AsIf.MathCore.TrigSincReduce
import AsIf.MathCore.TrigCis

/-!
The kernel runs the main branch of `sincf` on one input `x = M/2^t` and compares the result with the exact value,
`sin(πr/2^t)` from 44 terms of the Taylor series (TrigCis) over `π*M/2^t`.
-/

namespace AsIf.TrigSinc
open MathCore Stage Program EFT.Lane Real32 Model Poly Sincos Alg

/-- `±(h, l)`. -/
noncomputable def signF (flip : Bool) (h l : W) (f : DF → Bool) : Bool :=
  cond flip (negF h fun a => negF l fun b => f ⟨a, b⟩) (f ⟨h, l⟩)

/-- `sv/(π_df*x)`, rounded to a word. -/
noncomputable def quotF (fx : W) (k : W → Bool) (sv : DF) : Bool :=
  dfMulWordF piDF fx fun den => dfDivF sv den fun q => addF q.hi q.lo k

/-- `w` is finite. -/
def finB (w : W) : Bool := Nat.blt (w.toNat % 2^31) 0x7f800000

/-- The main branch on `x = M/2^t` from `r = M - n*2^t` on, `r ≠ 0`. -/
noncomputable def codeF (t M n : Nat) (r : Int) (k : W → Bool) : Bool :=
  forceWord (word t M) fun fx =>
  forceWord (BitVec.ofNat 32 (codeOf 23 t r.natAbs)) fun ar =>
  cond (fle ar 0x3e800000#32)
    (dfMulWordF piDF ar fun th => finB th.hi && coreAll th.hi th.lo fun sh sl _ _ =>
      signF ((n % 2 == 1) != decide (r < 0)) sh sl (quotF fx k))
    (subF 0x3f000000#32 ar fun s => dfMulWordF piDF s fun th => finB th.hi && coreAll th.hi th.lo fun _ _ ch cl =>
      signF ((n % 2 == 1) != decide (r < 0)) ch cl (quotF fx k))

/-- `w` is finite, not zero, of sign `neg`, and `S*2^t/(T*π*M)` (`π` within `2^-320` of `pi330/2^330`, the sine within
`2^-149` of `S/T`) lies strictly between the two midpoints next to `|w|`. -/
def inside (t M S : Nat) (neg : Bool) (w : W) : Bool :=
  (decide (2^31 ≤ w.toNat) == neg) && Nat.blt 0 (w.toNat % 2^31) && Nat.blt (w.toNat % 2^31) 0x7f800000 &&
  Nat.blt (mid (w.toNat % 2^31 - 1) * Trig.tscale 44 * (Trig.pi330 + 2^10) * M) ((S - Trig.tscale 44 / 2^149) * 2^(t+480)) &&
  Nat.blt ((S + Trig.tscale 44 / 2^149) * 2^(t+480)) (mid (w.toNat % 2^31) * Trig.tscale 44 * (Trig.pi330 - 2^10) * M)

/-- The exact value of `x = M/2^t` against the word that `k` gives for `n` and `r = M - n*2^t`. -/
noncomputable def exactF (t M : Nat) (k : Nat → Int → (W → Bool) → Bool) : Bool :=
  forceNat (nOf t M).toNat fun n => forceInt ((M:Int) - (n:Int)*2^t) fun r =>
    forceInt (Trig.taylor ((Trig.pi330 * r.natAbs) >>> t) false 44 false 44) fun S =>
    k n r (inside t M S.toNat ((n % 2 == 1) != decide (r < 0)))

/-- The check of one input `M/2^t`, not an integer, that the sweep could not decide: the run of the C code rounds the
exact value correctly. -/
noncomputable def deepOk (t M : Nat) : Bool := exactF t M fun n r k => codeF t M n r k

/-- The word `w` of the table of the C code rounds the exact value of `M/2^t` correctly. -/
noncomputable def hardOk (t M : Nat) (w : W) : Bool := exactF t M fun _ _ k => k w

end AsIf.TrigSinc
