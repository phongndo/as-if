import AsIf.Machine.Link
import AsIf.Machine.Step
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Hypot

/-!
The bytes of `asif_m64_hypot_search` in the AArch64 image compute `asif_m64_hypot_search`, for every
argument.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Bisect

namespace HypotSearch

set_option maxRecDepth 100000

abbrev call : Call := Calls64.asif_m64_hypot_search

/-- The registers at the loop: the number in `x8`, the bit in `x9`, the counter in `x10`, and the
arguments in `x0` to `x3`. -/
def head : Head where
  vars := [(8, .word, 64), (9, .word, 64), (10, .word, 64)]
  regs := (0, .node 0) :: (1, .node 1) :: (2, .node 2) :: (3, .node 3) :: (31, .node 31) ::
    (30, .node 30) :: A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x6b68, head)]
def cfg : Cfg := A64.cfg [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x6b68 (head.state cfg)

abbrev result := (Math64.hypot_search call).f

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [l, h, r, g], [y, b, n] =>
    Going (fun y => asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) y b n
  | _, _ => False

/-- The counter. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 2 0).toNat

theorem first_wp (X : Ctx) (l h r g a : W64) (regs : Defs) :
    first.wp X (Meets cfg heads X.base call result [l, h, r, g] (Inv [l, h, r, g]))
      (Defs.start regs a call.args [l, h, r, g]) := by
  unfold first call Calls64.asif_m64_hypot_search A64.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact going_first _

theorem body_wp (X : Ctx) (l h r g a b n y : W64) (regs : Defs)
    (hg : g.toNat ≤ 1) (i : Inv [l, h, r, g] 0x6b68 [y, b, n]) :
    body.wp X (Meets cfg heads X.base call result [l, h, r, g] fun off us =>
        Inv [l, h, r, g] off us ∧ left [l, h, r, g] off us < left [l, h, r, g] 0x6b68 [y, b, n])
      ((Defs.start regs a call.args [l, h, r, g]).loop 128 [y, b, n]) := by
  unfold body call Calls64.asif_m64_hypot_search A64.call
  repeat wp_step
  all_goals repeat' (first | (wp_branch <;> skip) | wp_step)
  all_goals unfold Prog.wp
  all_goals first
    | (refine Meets.back rfl ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩; wp_ends; wp_prune; wp_inline)
    | (refine Meets.head rfl rfl ?_; unfold head; wp_ends; wp_prune; wp_inline)
  all_goals simp only [Math64.Hypot.odd_arm hg,
    Math64.Hypot.below_arm,
    Math64.Hypot.same_arm,
    Math64.Hypot.even_arm]
    at *
  all_goals have i' : Going (fun y => asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) y b n := i
  all_goals first
    | rename_i z k f e
      first
        | (have z' := (Math64.Hypot.count_out _).1 z
           refine Eq.trans (Eq.symm ?_) (Math64.Hypot.search_done ⟨h ++ l, r, g⟩)
           refine going_last i' z' ?_)
        | (have z' := (Math64.Hypot.count_out _).2 z
           refine ⟨(?_ : Going _ _ _ _), going_less i'⟩
           refine going_step i' z' ?_)
      first
        | (have k' : Math64.Hypot.even r (y + b) = false := k
           exact Math64.Hypot.step_odd e k')
        | (have k' : Math64.Hypot.even r (y + b) = true := k
           exact (BitVec.add_comm b y).trans (Math64.Hypot.step_even f k'))
    | rename_i z f e
      first
        | (have z' := (Math64.Hypot.count_out _).1 z
           refine Eq.trans (Eq.symm ?_) (Math64.Hypot.search_done ⟨h ++ l, r, g⟩)
           refine going_last i' z' ?_)
        | (have z' := (Math64.Hypot.count_out _).2 z
           refine ⟨(?_ : Going _ _ _ _), going_less i'⟩
           refine going_step i' z' ?_)
      exact Math64.Hypot.step_apart e f
    | rename_i z e
      first
        | (have z' := (Math64.Hypot.count_out _).1 z
           refine Eq.trans (Eq.symm ?_) (Math64.Hypot.search_done ⟨h ++ l, r, g⟩)
           refine going_last i' z' ?_)
        | (have z' := (Math64.Hypot.count_out _).2 z
           refine ⟨(?_ : Going _ _ _ _), going_less i'⟩
           refine going_step i' z' ?_)
      exact (BitVec.add_comm b y).trans (Math64.Hypot.step_below e)

/-- **The machine code of `asif_m64_hypot_search` is right.** -/
theorem search {E : Env} {Ab : State → Prop} : A64.Fn₀ E Ab (Math64.hypot_search call) := by
  refine implements_cut (C := cfg) (H := heads) (q := fun _ => body) (cpre := fun _ _ => True)
    (fn := fun _ _ _ => 0#64) Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel)
    (by decide +kernel) ?_ (.head _) (.tail _ (.head _)) (fun _ _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X args regs ret _ _ _ hl _
    match args, hl with
    | [l, h, r, g], _ => exact first_wp X l h r g ret regs
  · intro X args regs ret _ _ _ hl hp d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv, hp with
    | [l, h, r, g], _, [y, b, n], _, hg => exact body_wp X l h r g ret b n y regs hg i

end HypotSearch

theorem hypot_search {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.hypot_search Calls64.asif_m64_hypot_search) := HypotSearch.search

end AsIf.AArch64.Machine64
