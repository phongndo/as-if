import AsIf.Float.TwoSum

/-!
The one possible later overflow in the RNE TwoSum execution order
s = fl(a+b), v = fl(s-a) is at v. Its preimage is a sharp half-ulp
condition, with a sign fixed by the second operand.
-/

namespace AsIf.EFT
open Grid

def Overflow (f : Format) (x : Int) := round f 1 x.natAbs = f.inf

def Boundary (f : Format) (a b s : Int) :=
  let top : Int := ↑(value f.n f.last)
  let ulp : Int := ↑(spacing f.n f.last)
  (b = top ∧ 2 * (s-(a+b)) = ulp) ∨ (b = -top ∧ 2 * ((a+b)-s) = ulp)

variable {f : Format} {x a b s : Int}

theorem overflow_cut (odd : f.last % 2 = 1) :
    Overflow f x ↔ 2 * value f.n f.last + spacing f.n f.last ≤ 2 * x.natAbs := by
  obtain ⟨bound,cut⟩ := round_correct f (by decide : 0 < 1) x.natAbs
  have endp := f.endpoint
  have h := cut f.last (by omega)
  rw [step f.nt, Above, odd, Nat.one_mul, Nat.one_mul] at h
  unfold Overflow
  omega

theorem RN.overflow_iff (h : RN f (a+b) s) (hb : Fits f b) (odd : f.last % 2 = 1) :
    Overflow f (s-a) ↔ Boundary f a b s := by
  have le : b.natAbs ≤ value f.n f.last := hb.bound
  have fin := h.fin
  have endp := f.endpoint
  have cap : round f 1 (a+b).natAbs ≤ f.last := by omega
  have err := Nat.le_trans h.error (spacing_mono cap)
  rw [overflow_cut odd]
  unfold Boundary
  dsimp
  omega

theorem no_overflow (fit : Fits f x) : ¬ Overflow f x := by
  obtain ⟨i,hi,eq⟩ := fit
  unfold Overflow
  rw [← eq, ← Nat.one_mul (value f.n i), round_exact f (by decide) (Nat.le_of_lt hi)]
  omega

theorem RN.ordered_safe (h : RN f (a+b) s) (ha : Fits f a) (hb : Fits f b)
    (ba : b.natAbs ≤ a.natAbs) : ¬ Overflow f (s-a) :=
  no_overflow (h.difference ha hb ba)

end AsIf.EFT
