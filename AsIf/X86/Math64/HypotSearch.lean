import AsIf.Machine.Link
import AsIf.Machine.Step
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Hypot

/-!
The bytes of `asif_m64_hypot_search` in the X86 image compute `asif_m64_hypot_search`, for every
argument.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Bisect

namespace HypotSearch

set_option maxRecDepth 100000

abbrev call : Call := Calls64.asif_m64_hypot_search

/-- The registers at the loop: the number in `rax`, the bit in `r9`, the counter in `r10`, and the
arguments in `rdi`, `rsi`, `r8` and `rcx`. `r14` and `rbx` are on the stack. -/
def head : Head where
  vars := [(0, .word, 64), (9, .word, 64), (10, .word, 64)]
  regs := [(4, .plus 4 (2^64-16)), (5, .node 5), (7, .node 7), (6, .node 6), (8, .node 2),
    (1, .node 1), (12, .node 12), (13, .node 13), (15, .node 15)]
  saved := [(2^64-16, .node 3), (2^64-8, .node 14), (0, .node 127)]

def heads : Heads := [(0x5ea5, head)]
def cfg : Cfg := X64.cfg [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x5ea5 (head.state cfg)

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
  unfold first call Calls64.asif_m64_hypot_search X64.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact going_first _

theorem body_wp (X : Ctx) (l h r g a b n y : W64) (regs : Defs)
    (hg : g.toNat ≤ 1) (i : Inv [l, h, r, g] 0x5ea5 [y, b, n]) :
    body.wp X (Meets cfg heads X.base call result [l, h, r, g] fun off us =>
        Inv [l, h, r, g] off us ∧ left [l, h, r, g] off us < left [l, h, r, g] 0x5ea5 [y, b, n])
      ((Defs.start regs a call.args [l, h, r, g]).loop 128 [y, b, n]) := by
  unfold body call Calls64.asif_m64_hypot_search X64.call
  repeat wp_step
  all_goals repeat' (first | (wp_branch <;> skip) | wp_step)
  all_goals unfold Prog.wp
  all_goals first
    | (refine Meets.back rfl ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩; wp_ends; wp_prune; wp_inline)
    | (refine Meets.head rfl rfl ?_; unfold head; wp_ends; wp_prune; wp_inline)
  all_goals simp only [Math64.Hypot.odd_x86 hg,
    Math64.Hypot.below_x86,
    Math64.Hypot.same_x86,
    Math64.Hypot.even_x86]
    at *
  all_goals have i' : Going (fun y => asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) y b n := i
  all_goals first
    | rename_i z k f e
      first
        | (have z' := (count_x86 _).1 z
           refine Eq.trans (Eq.symm ?_) (Math64.Hypot.search_done ⟨h ++ l, r, g⟩)
           refine going_last i' z' ?_)
        | (have z' := (count_x86 _).2 z
           refine ⟨(?_ : Going _ _ _ _), going_less i'⟩
           refine going_step i' z' ?_)
      first
        | (have k' : Math64.Hypot.even r (y + b) = false := k
           exact Math64.Hypot.step_odd e k')
        | (have k' : Math64.Hypot.even r (y + b) = true := k
           exact (Math64.Hypot.step_even f k'))
    | rename_i z f e
      first
        | (have z' := (count_x86 _).1 z
           refine Eq.trans (Eq.symm ?_) (Math64.Hypot.search_done ⟨h ++ l, r, g⟩)
           refine going_last i' z' ?_)
        | (have z' := (count_x86 _).2 z
           refine ⟨(?_ : Going _ _ _ _), going_less i'⟩
           refine going_step i' z' ?_)
      exact Math64.Hypot.step_apart e f
    | rename_i z e
      first
        | (have z' := (count_x86 _).1 z
           refine Eq.trans (Eq.symm ?_) (Math64.Hypot.search_done ⟨h ++ l, r, g⟩)
           refine going_last i' z' ?_)
        | (have z' := (count_x86 _).2 z
           refine ⟨(?_ : Going _ _ _ _), going_less i'⟩
           refine going_step i' z' ?_)
      exact (Math64.Hypot.step_below e)

/-- **The machine code of `asif_m64_hypot_search` is right.** -/
theorem search {E : Env} {Ab : State → Prop} : X64.Fn₀ E Ab (Math64.hypot_search call) := by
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
    X64.Fn₀ E Ab (Math64.hypot_search Calls64.asif_m64_hypot_search) := HypotSearch.search

end AsIf.X86.Machine64
