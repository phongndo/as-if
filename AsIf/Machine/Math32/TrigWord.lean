import AsIf.Machine.Math32.Cases

/-!
Rules for the table index of `asif_mc_sincos_reduced`: the absolute value of an integer `j`, which
the machine code computes with one negation and one conditional move, and then compares without a
sign.
-/

namespace AsIf.Machine

open AsIf.MathCore

namespace TrigWord

theorem zero_sub (j : W) : 0#32 - j = -j := by simp

theorem neg_slt {j : W} (h : Span.Is j [(0x80000001, 0xffffffff)]) :
    BitVec.slt (-j) 33#32 = BitVec.ult (-j) 33#32 := by
  unfold Span.Is Span.mem at h
  simp only [Span.mem, Bool.or_false, Span.within_iff] at h
  rw [Bool.eq_iff_iff]
  simp only [BitVec.slt, BitVec.ult, BitVec.toInt, BitVec.toNat_neg, BitVec.toNat_ofNat,
    decide_eq_true_eq]
  omega

/-- The absolute value on x86-64, as on AArch64. Both are right for zero and for `-2^31` too. -/
theorem select (j : W) :
    cond (BitVec.slt (-j) 0#32) j (-j) = cond (BitVec.slt j 0#32) (-j) j := by
  have e : j.toNat = 0 → -j = j := fun h => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, h]
  have m : j.toNat = 2^31 → -j = j := fun h => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, h]
  have t : ∀ i : W, BitVec.slt i 0#32 = decide (2^31 ≤ i.toNat) := fun i => by
    rw [Bool.eq_iff_iff]
    simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat, decide_eq_true_eq]
    have := i.isLt
    omega
  rw [t, t, BitVec.toNat_neg]
  have := j.isLt
  by_cases h : j.toNat = 0 ∨ j.toNat = 2^31
  · rw [h.elim e m, Bool.cond_self, Bool.cond_self]
  · by_cases k : 2^31 ≤ j.toNat
    · rw [decide_eq_true k, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false k, decide_eq_true (by omega)]
      rfl

theorem both {i : W} {S T : Span} (h : Span.Is i S) (g : Span.Is i T) :
    Span.Is i (Span.inter S T) := by
  unfold Span.Is at h g ⊢
  rw [Span.mem_inter, h, g]
  rfl

theorem point {i : W} {S : Span} {k : Nat} (h : Span.Is i S) (e : S = [(k, k)]) :
    i = BitVec.ofNat 32 k := by
  subst e
  unfold Span.Is Span.mem at h
  simp only [Span.mem, Bool.or_false, Span.within_iff] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have := i.isLt
  omega

end TrigWord

namespace Cases
open Lean Meta Simproc

/-- `e = k` if `k` is the only value that fits all hypotheses about `e`. -/
def onlyValue (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e' ← plain e
  let mut found : Option (Expr × Span) := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let (``Span.Is, #[x, S]) := (← instantiateMVars d.type).getAppFnArgs | continue
    unless (← plain x) == e' do continue
    let s ← setOf S
    found := some (← match found with
      | none => pure (d.toExpr, s)
      | some (h, t) => do pure (← mkAppM ``TrigWord.both #[h, d.toExpr], Span.inter t s))
  let some (h, [(a, b)]) := found | return none
  unless a == b do return none
  let S := (← instantiateMVars (← inferType h)).appArg!
  let one ← mkDecideProof (← mkEq S (toExpr ([(a, a)] : Span)))
  return some (← mkAppM ``TrigWord.point #[h, one], toExpr (BitVec.ofNat 32 a))

/-- The index of a table that has only one possible value on this path, or is the negation of such a
word. The rule does not touch the hypotheses about the word itself. -/
simproc_decl pointAt (MathCore.at1 _ _) := fun e => do
  let #[T, i] := e.getAppArgs | return .continue
  if i.hasLooseBVars then return .continue
  if let some (h, k) ← onlyValue i then
    let f := mkApp (mkConst ``MathCore.at1) T
    return .visit { expr := mkApp f k, proof? := ← mkCongrArg f h }
  let (``Neg.neg, #[_, _, j]) := i.getAppFnArgs | return .continue
  let some (h, k) ← onlyValue j | return .continue
  let f ← withLocalDeclD `j (← inferType j) fun x => do
    mkLambdaFVars #[x] (mkApp2 (mkConst ``MathCore.at1) T (← mkAppM ``Neg.neg #[x]))
  return .visit { expr := (mkApp f k).headBeta, proof? := ← mkCongrArg f h }

end Cases

end AsIf.Machine
