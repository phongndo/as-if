import AsIf.Machine.Config
import AsIf.Machine.Step
import AsIf.Machine.Math64.CbrtSearch
import AsIf.AArch64.Image64

/-!
The bytes of `asif_m64_cbrt_search` in the AArch64 image compute `asif_m64_cbrt_search`, for every
argument and in every state that `Ready` describes. The function always returns. It does not use the stack.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.CbrtSearch

namespace CbrtSearch

set_option maxRecDepth 100000

def call : Call := A64.call 0x4d48 [(0, .word)] [(0, .word, 64)]

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.asif_m64_cbrt_search.offset := rfl

/-- The registers at the loop: the root in `x0`, `m <<< 43` in `x8`, `m >>> 21` in `x9`, the bit in
`x10` and the counter in `x11`. -/
def head : Head where
  vars := [(0, .word, 64), (8, .word, 64), (9, .word, 64), (10, .word, 64), (11, .word, 64)]
  regs := (31, .node 31) :: (30, .node 30) :: A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x4d60, head)]
def cfg : Cfg := A64.cfg [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x4d60 (head.state cfg)

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [m], [y, lo, hi, b, n] => Loop m lo hi b n y
  | _, _ => False

/-- The counter. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 4 0).toNat

theorem first_wp (X : Ctx) (m r : W64) (regs : Defs) :
    first.wp X (Meets cfg heads X.base call result [m] (Inv [m]))
      (Defs.start regs r call.args [m]) := by
  unfold first call A64.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact ⟨shl_43 m, shr_21 m, going_first m⟩

theorem body_wp (X : Ctx) (m r lo hi b n y : W64) (regs : Defs)
    (i : Inv [m] 0x4d60 [y, lo, hi, b, n]) :
    body.wp X (Meets cfg heads X.base call result [m] fun off us =>
        Inv [m] off us ∧ left [m] off us < left [m] 0x4d60 [y, lo, hi, b, n])
      ((Defs.start regs r call.args [m]).loop 128 [y, lo, hi, b, n]) := by
  obtain ⟨h1, h2, g⟩ := i
  have key := arm_test (y := y) (b := b) h1 h2
  dsimp only at key
  unfold body call A64.call
  repeat wp_step
  wp_branch
  all_goals unfold Prog.wp
  case refine_1 =>
    refine Meets.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rename_i z
    refine ⟨⟨rfl, rfl, going_step g ((count_arm _).1 z) (shr_one b) ?_⟩, going_less g⟩
    rw [sel_zero, key, add_ev, BitVec.add_comm]
  case refine_2 =>
    refine Meets.back rfl ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩
    wp_ends
    wp_prune
    wp_inline
    rename_i z
    refine going_last (m := m) g ((count_arm _).2 z) ?_
    rw [sel_zero, key, add_ev, BitVec.add_comm]


/-- **The machine code of `asif_m64_cbrt_search` is right.** -/
theorem implements (E : Env) (Ab : State → Prop) :
    Implements cfg.abi [A64.text, A64.rodata] E Ab call.id call (fun _ => True) result := by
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
    | [m], _, [y, lo, hi, b, n], _ => exact body_wp X m ret lo hi b n y regs i

end CbrtSearch

end AsIf.AArch64.Machine64
