import AsIf.Machine.Math64.LimbBlocks
import AsIf.Machine.Math64.SeriesBlocks

/-!
Steps for functions that call the limb functions in a straight line, on both machines. The rule `t`
of `limb_call e v l := t` is a lemma `NAME.on` of `LimbBlocks.lean` or `SeriesBlocks.lean`, `l` are
the arguments of the call, `v` is the `Blocks` of the heap and `e` says which functions are known.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

open Lean Meta Simp in
/-- How two places in the stack are related, if no variable stands in them. -/
dsimproc_decl closedRelate (relate _ _ _ _) := fun e => do
  if e.hasFVar then return .continue
  let r ← withTransparency .all (whnf e)
  return if r.isConst then .done r else .continue

/-- `wp_ends` at a head with stack slots. -/
macro "wp_slots" : tactic => `(tactic| (
  wp_ends
  simp only [closedRelate, valOf, Bool.cond_true, Bool.cond_false]
  wp_defs))

/-- `cmoveq` and `csel eq` after a comparison of an `int` with 0. -/
theorem Limb.pick (i s t : W64) :
    Tr.sel.eval (Bi.eq.eval ((Un.zext 32).eval i) 0#64) s t = cond (lo i != 0#32) t s := by
  have e : ((Un.zext 32).eval i == 0#64) = (lo i == 0#32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    show up (lo i) = 0#64 ↔ _
    exact ⟨fun h => by rw [← AsIf.Machine.lo_up (lo i), h]; rfl, fun h => by rw [h]; rfl⟩
  show (cond (cond ((Un.zext 32).eval i == 0#64) 1#64 0#64 == 0#64) t s : W64) = _
  unfold bne
  rw [e]
  cases lo i == 0#32 <;> rfl

/-- The registers hold the arguments of a call. -/
macro "limb_args" : tactic => `(tactic| (
  (try simp only [List.map]) <;> (try wp_vals) <;> (try simp only [Limb.pick]) <;> try rfl))

/-- A call that `t` describes: its precondition, and the new `Blocks` from its postcondition. -/
macro "limb_call " e:ident v:ident l:term " := " t:term : tactic => `(tactic| (
  repeat wp_step
  have c := $t
  refine Prog.heap0 $e rfl $l ?_ c.1 fun K p => ?_
  · limb_args
  replace $v := c.2 _ p
  clear c p
  simp only [AsIf.Machine.lo_up, List.set_cons_zero, List.set_cons_succ,
    List.eraseIdx_cons_zero] at $v:ident))

/-- The same with a result, which nothing uses. -/
macro "limb_call1 " e:ident v:ident l:term " := " t:term : tactic => `(tactic| (
  repeat wp_step
  have c := $t
  refine Prog.heap1 $e rfl $l ?_ c.1 fun u K p => ?_
  · limb_args
  replace $v := (c.2 _ _ p).2
  clear c p
  simp only [List.set_cons_zero, List.set_cons_succ] at $v:ident))

/-- A new array `p`. -/
macro "limb_new " e:ident v:ident p:ident p0:ident l:term " := " t:term : tactic => `(tactic| (
  repeat wp_step
  have c := $t
  refine Prog.heap1 $e rfl $l ?_ c.1 fun $p K q => ?_
  · limb_args
  obtain ⟨$p0, w⟩ := c.2 _ _ q
  replace $v := w
  clear c q w
  dsimp only [List.cons_append, List.nil_append] at $v:ident))

macro "limb_len" : tactic => `(tactic| simp only [Defined.shr_length, Defined.whole_length,
  Defined.sin_rest_length, Defined.cos_rest_length, Defined.mul_limb_length, Defined.add_length,
  Defined.pi_length, Blocks.limbs_len])

end AsIf.Machine
