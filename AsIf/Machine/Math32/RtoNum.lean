import AsIf.Machine.Math32.ExpZero
import AsIf.Machine.Math32.Scales

/-!
`asif_mc_rto_add3` gives a number if its three operands are not large. `coshm1f` adds to the
exponent of the result as a word, so both machines need this.
-/

namespace AsIf.Machine.Math32.Exps

open AsIf.MathCore Range32

/-- Both words next to `s` are small too, if `s` is not a zero. -/
theorem rto_not_nan {hi low c : W} (a : hi.toNat % 2^31 ≤ 0x7d000000)
    (b : low.toNat % 2^31 ≤ 0x7d000000) (d : c.toNat % 2^31 ≤ 0x7d000000) :
    isNaN32 (asif_mc_rto_add3 hi low c) = false := by
  have bx {w : W} (h : w.toNat % 2^31 ≤ 0x7d000000) :
      (Abs.num (-0x7d000000) 0x7d000000).Has w := by
    have m := key_abs w
    exact ⟨decide_eq_false (by omega), by omega, by omega⟩
  have by1 {w : W} (h : w.toNat % 2^31 ≤ 0x7d800001) :
      (Abs.num (-0x7d800001) 0x7d800001).Has w := by
    have m := key_abs w
    exact ⟨decide_eq_false (by omega), by omega, by omega⟩
  have s : (fadd low c).toNat % 2^31 ≤ 0x7d800000 := by
    have r := addRange_has (bx b) (bx d)
    rw [show addRange (.num (-0x7d000000) 0x7d000000) (.num (-0x7d000000) 0x7d000000) =
      .num (-0x7d800000) 0x7d800000 by decide +kernel] at r
    have := r.2
    have := key_abs (fadd low c)
    omega
  have done (u : W) (h : u.toNat % 2^31 ≤ 0x7d800001) : isNaN32 (fadd hi u) = false := by
    have r := addRange_has (bx a) (by1 h)
    have f : (fadd hi u).toNat % 2^31 < 0x7f800000 := ExpZero.finite_of r (by decide +kernel)
    exact decide_eq_false (by omega)
  unfold asif_mc_rto_add3
  dsimp only
  cases (!(feq (asif_df_2sum low c).lo 0x00000000#32))
  · exact done (fadd low c) (Nat.le_trans s (by decide))
  · dsimp only [Bool.cond_true]
    cases z : ((((asif_df_2sum low c).hi &&& 1#32) == 0#32) &&
      (((asif_df_2sum low c).hi &&& 0x7fffffff#32) != 0#32))
    · exact done (fadd low c) (Nat.le_trans s (by decide))
    · dsimp only [Bool.cond_true]
      have z : ((fadd low c &&& 0x7fffffff#32) != 0#32) = true := by
        rw [Bool.and_eq_true] at z
        exact z.2
      have pos : (fadd low c).toNat % 2^31 ≠ 0 := fun e => by
        rw [← magnitude'] at e
        have : fadd low c &&& 0x7fffffff#32 = 0#32 := BitVec.eq_of_toNat_eq e
        rw [this] at z
        exact absurd z (by decide)
      have lt := (fadd low c).isLt
      cases (flt 0x00000000#32 (asif_df_2sum low c).hi == flt 0x00000000#32 (asif_df_2sum low c).lo)
      · refine done (fadd low c - 1#32) ?_
        rw [BitVec.toNat_sub, show (1#32 : W).toNat = 1 from rfl]
        omega
      · refine done (fadd low c + 1#32) ?_
        rw [BitVec.toNat_add, show (1#32 : W).toNat = 1 from rfl]
        omega

theorem small_of {x y : Int} {w : W} (h : (Abs.num x y).Has w) (lo : -0x7d000000 ≤ x)
    (hi : y ≤ 0x7d000000) : w.toNat % 2^31 ≤ 0x7d000000 := by
  have k := key_abs w
  have := h.2
  omega

open Lean Meta Cases in
/-- A proof that `|a|` is at most `2^123`, from its interval. -/
def small? (a : Expr) : BoundM (Option Expr) := do
  let some (h, .num x y) ← bound a | return none
  unless -0x7d000000 ≤ x && y ≤ 0x7d000000 do return none
  let e ← mkAppM ``small_of #[h]
  let .forallE _ s t _ ← inferType e | return none
  let .forallE _ t _ _ := t | return none
  return some (mkApp2 e (← mkDecideProof s) (← mkDecideProof t))

open Lean Meta Cases in
simproc_decl rtoNumber (isNaN32 (asif_mc_rto_add3 _ _ _)) := fun e => do
  if e.hasLooseBVars then return .continue
  let #[a, b, c] := e.appArg!.getAppArgs | return .continue
  let some l ← find do
    let some a ← small? a | return none
    let some b ← small? b | return none
    let some c ← small? c | return none
    return some #[a, b, c] | return .continue
  return .done { expr := mkConst ``Bool.false, proof? := ← mkAppM ``rto_not_nan l }

end AsIf.Machine.Math32.Exps
