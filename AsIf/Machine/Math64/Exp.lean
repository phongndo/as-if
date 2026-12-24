import AsIf.Machine.Arith
import AsIf.Machine.Convert
import AsIf.Machine.Float
import AsIf.Machine.Places
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Shared
import AsIf.Math64.DefinedPowerRound
import AsIf.Math64.Source.Exp
import AsIf.Math64.Source.Exp2
import AsIf.Math64.Source.Exp10
import AsIf.Math64.Source.HyperNear

/-!
The contracts of the functions behind the exponentials, for any registers, and what their proofs on
both machines share. The functions with a slow path have no bound on its steps: their contracts are
about the result for enough steps, see `Fuel.lean`. The public functions have the contract
`Math64.unary`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_exp_core(rh, rl, j)` for an index of the table. -/
def exp_core (c : Call) : Callee where
  call := c
  pre
    | [_, _, j] => (lo j).toNat < 128
    | _ => False
  f
    | 0, [a, b, j] => (asif_m64_exp_core a b (lo j)).hi
    | 1, [a, b, j] => (asif_m64_exp_core a b (lo j)).lo
    | _, _ => 0#64

/-- `asif_m64_power_near(c, y, mb, eb)`. The base has the mantissa `mb`, or is e if `mb` is 0, as in
`ln_side`. -/
noncomputable def power_near (c : Call) : Callee where
  call := c
  pre
    | [v, y, mb, eb] => (mb = 0#64 ∨ Mantissa mb) ∧
      Ends fun n => asif_m64_power_near n v y mb (lo eb)
    | _ => False
  f
    | 0, [v, y, mb, eb] => limit fun n => asif_m64_power_near n v y mb (lo eb)
    | _, _ => 0#64

/-- `asif_m64_power_hard(p, k, y, mb, eb)` for a finite pair, an exponent far from the ends of
`int`, and a base as in `power_near`. -/
noncomputable def power_hard (c : Call) : Callee where
  call := c
  pre
    | [h, l, k, y, mb, eb] => Float64.finite h ∧ Float64.finite l ∧
      -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30 ∧ (mb = 0#64 ∨ Mantissa mb) ∧
      Ends fun n => asif_m64_power_hard n ⟨h, l⟩ (lo k) y mb (lo eb)
    | _ => False
  f
    | 0, [h, l, k, y, mb, eb] => limit fun n => asif_m64_power_hard n ⟨h, l⟩ (lo k) y mb (lo eb)
    | _, _ => 0#64

/-- `asif_m64_power_round(p, k, y, mb, eb)` for a finite pair, an exponent far from the ends of
`int`, and a base as in `power_near`. -/
noncomputable def power_round (c : Call) : Callee where
  call := c
  pre
    | [h, l, k, y, mb, eb] => Float64.finite h ∧ Float64.finite l ∧
      -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30 ∧ (mb = 0#64 ∨ Mantissa mb) ∧
      Ends fun n => asif_m64_power_round n ⟨h, l⟩ (lo k) y mb (lo eb)
    | _ => False
  f
    | 0, [h, l, k, y, mb, eb] => limit fun n => asif_m64_power_round n ⟨h, l⟩ (lo k) y mb (lo eb)
    | _, _ => 0#64

/-- What holds for the numbers below `n` holds for a word below `n`. -/
theorem word_below {n : Nat} {P : W → Prop} (h : ∀ i < n, P (BitVec.ofNat 32 i)) {j : W}
    (l : j.toNat < n) : P j := by
  have := h j.toNat l
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-! More steps do not change a result. -/

theorem power_near_eq (n : Nat) (c y mb : W64) (eb : W) : asif_m64_power_near n c y mb eb =
    (asif_m64_ln_side n (BitVec.setWidth 32 (y >>> 63))
      (cond (BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32 == 0#32) (y &&& 0xfffffffffffff#64)
        (y &&& 0xfffffffffffff#64 ||| 0x10000000000000#64))
      (cond (BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32 == 0#32) 0x432#32
        (0x433#32 - (BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32))) mb eb
      ((asif_m64_mid c).m >>> 6) ((asif_m64_mid c).e + 63#32)).bind
      fun side => some (c + BitVec.setWidth 64 side) := by
  unfold asif_m64_power_near
  dsimp only
  cases asif_m64_ln_side n _ _ _ _ _ _ _ <;> rfl

theorem power_near_mono (c y mb : W64) (eb : W) :
    Mono fun n => asif_m64_power_near n c y mb eb := by
  simp only [power_near_eq]
  exact Mono.bind (ln_side_mono ..) fun _ => Mono.some _

theorem power_hard_mono (p : Sdd) (k : W) (y mb : W64) (eb : W) :
    Mono fun n => asif_m64_power_hard n p k y mb eb :=
  Mono.cond (Mono.some _) (power_near_mono ..)

theorem power_round_mono (p : Sdd) (k : W) (y mb : W64) (eb : W) :
    Mono fun n => asif_m64_power_round n p k y mb eb :=
  Mono.cond (Mono.some _) (power_hard_mono ..)

theorem exp_mono (x : W64) : Mono (as_if_exp_cr · x) :=
  Mono.cond (Mono.cond (Mono.some _) (Mono.cond (Mono.some _) (Mono.some _)))
    (power_round_mono ..)

theorem exp2_mono (x : W64) : Mono (as_if_exp2_cr · x) :=
  Mono.cond (Mono.cond (Mono.some _) (Mono.cond (Mono.some _) (Mono.some _)))
    (power_round_mono ..)

theorem exp10_mono (x : W64) : Mono (as_if_exp10_cr · x) :=
  Mono.cond (Mono.cond (Mono.some _) (Mono.cond (Mono.some _) (Mono.some _)))
    (Mono.cond (Mono.some _) (power_round_mono ..))

end AsIf.Machine.Math64
