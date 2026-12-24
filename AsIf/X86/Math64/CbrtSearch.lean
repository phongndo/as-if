import AsIf.Machine.Config
import AsIf.Machine.Step
import AsIf.Machine.Math64.CbrtSearch
import AsIf.X86.Image64

/-!
The bytes of `asif_m64_cbrt_search` in the x86-64 image compute `asif_m64_cbrt_search`, for every
argument and in every state that `Ready` describes. The function always returns. It uses 8 bytes of the
stack below the return address.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.CbrtSearch

namespace CbrtSearch

set_option maxRecDepth 100000

def call : Call := X64.call 0x3f70 [(7, .word)] [(0, .word, 64)] 8

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.asif_m64_cbrt_search.offset := rfl

/-- The registers at the loop: `m <<< 43` in `rdi`, `m >>> 21` in `r8`, the bit in `r9`, the counter
in `r10` and the root in `r11`. `rbx` is on the stack. -/
def head : Head where
  vars := [(7, .word, 64), (8, .word, 64), (9, .word, 64), (10, .word, 64), (11, .word, 64)]
  regs := [(4, .plus 4 (2^64-8)), (5, .node 5), (12, .node 12), (13, .node 13), (14, .node 14),
    (15, .node 15)]
  saved := [(2^64-8, .node 3), (0, .node 127)]

def heads : Heads := [(0x3f9c, head)]
def cfg : Cfg := X64.cfg [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x3f9c (head.state cfg)

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [m], [lo, hi, b, n, y] => Loop m lo hi b n y
  | _, _ => False

/-- The counter. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 3 0).toNat

theorem first_wp (X : Ctx) (m r : W64) (regs : Defs) :
    first.wp X (Meets cfg heads X.base call result [m] (Inv [m]))
      (Defs.start regs r call.args [m]) := by
  unfold first call X64.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact ⟨shl_43 m, shr_21 m, going_first m⟩

theorem body_wp (X : Ctx) (m r lo hi b n y : W64) (regs : Defs)
    (i : Inv [m] 0x3f9c [lo, hi, b, n, y]) :
    body.wp X (Meets cfg heads X.base call result [m] fun off us =>
        Inv [m] off us ∧ left [m] off us < left [m] 0x3f9c [lo, hi, b, n, y])
      ((Defs.start regs r call.args [m]).loop 128 [lo, hi, b, n, y]) := by
  obtain ⟨h1, h2, g⟩ := i
  have key := x86_test (y := y) (b := b) h1 h2
  dsimp only at key
  unfold body call X64.call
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
    refine going_last (m := m) g ((count_x86 _).1 z) ?_
    rw [← key, bne, t]
    first | exact BitVec.add_comm _ _ | rfl
  case refine_1.refine_2 | refine_2.refine_2 =>
    refine Meets.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rename_i z t
    refine ⟨⟨rfl, rfl, going_step g ((count_x86 _).2 z) (shr_one b) ?_⟩, going_less g⟩
    rw [← key, bne, t]
    first | exact BitVec.add_comm _ _ | rfl


/-- **The machine code of `asif_m64_cbrt_search` is right.** -/
theorem implements (E : Env) (Ab : State → Prop) :
    Implements cfg.abi [X64.text, X64.rodata] E Ab call.id call (fun _ => True) result := by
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
    | [m], _, [lo, hi, b, n, y], _ => exact body_wp X m ret lo hi b n y regs i

end CbrtSearch

end AsIf.X86.Machine64
