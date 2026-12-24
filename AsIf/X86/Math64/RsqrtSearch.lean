import AsIf.Machine.Link
import AsIf.Machine.Step
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Rsqrt

/-!
The bytes of `asif_m64_rsqrt_search` in the X86 image compute `asif_m64_rsqrt_search`, for every
argument.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Bisect

namespace RsqrtSearch

set_option maxRecDepth 100000

abbrev call : Call := Calls64.asif_m64_rsqrt_search

/-- The registers at the loop: the number in `rax`, the bit in `rsi`, the counter in `r8`. -/
def head : Head where
  vars := [(0, .word, 64), (6, .word, 64), (8, .word, 64)]
  regs := [(3, .node 3), (4, .node 4), (5, .node 5), (7, .node 7), (12, .node 12), (13, .node 13),
    (14, .node 14), (15, .node 15)]
  saved := [(0, .node 127)]

def heads : Heads := [(0x753c, head)]
def cfg : Cfg := X64.cfg [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x753c (head.state cfg)

abbrev result := (Math64.rsqrt_search call).f

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [m], [y, b, n] => Going (fun y => asif_m64_rsqrt_above m y != 0) y b n
  | _, _ => False

/-- The counter. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 2 0).toNat

theorem first_wp (X : Ctx) (m r : W64) (regs : Defs) :
    first.wp X (Meets cfg heads X.base call result [m] (Inv [m]))
      (Defs.start regs r call.args [m]) := by
  unfold first call Calls64.asif_m64_rsqrt_search X64.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact going_first _

theorem body_wp (X : Ctx) (m r b n y : W64) (regs : Defs)
    (i : Inv [m] 0x753c [y, b, n]) :
    body.wp X (Meets cfg heads X.base call result [m] fun off us =>
        Inv [m] off us ∧ left [m] off us < left [m] 0x753c [y, b, n])
      ((Defs.start regs r call.args [m]).loop 128 [y, b, n]) := by
  unfold body call Calls64.asif_m64_rsqrt_search X64.call
  repeat wp_step
  wp_branch
  all_goals repeat wp_step
  all_goals wp_branch
  all_goals unfold Prog.wp
  case refine_1.refine_1 | refine_2.refine_1 =>
    refine Meets.back rfl ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩
    wp_ends
    wp_prune
    wp_inline
    rename_i z t
    refine Eq.trans (Eq.symm ?_) (Math64.Rsqrt.search_done m)
    refine going_last i ((count_x86 _).1 z) ?_
    rw [← Math64.Rsqrt.rsqrt_x86_test, t]
    first | exact BitVec.add_comm _ _ | rfl
  case refine_1.refine_2 | refine_2.refine_2 =>
    refine Meets.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rename_i z t
    refine ⟨going_step i ((count_x86 _).2 z) ?_, going_less i⟩
    rw [← Math64.Rsqrt.rsqrt_x86_test, t]
    first | exact BitVec.add_comm _ _ | rfl

/-- **The machine code of `asif_m64_rsqrt_search` is right.** -/
theorem search {E : Env} {Ab : State → Prop} : X64.Fn₀ E Ab (Math64.rsqrt_search call) := by
  refine implements_cut (C := cfg) (H := heads) (q := fun _ => body) (cpre := fun _ _ => True)
    (fn := fun _ _ _ => 0#64) Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel)
    (by decide +kernel) ?_ (.head _) (.tail _ (.head _)) (fun _ _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X args regs ret _ _ _ hl _
    match args, hl with
    | [m], _ => exact first_wp X m ret regs
  · intro X args regs ret _ _ _ hl _ d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [m], _, [y, b, n], _ => exact body_wp X m ret b n y regs i

end RsqrtSearch

theorem rsqrt_search {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.rsqrt_search Calls64.asif_m64_rsqrt_search) := RsqrtSearch.search

end AsIf.X86.Machine64
