import AsIf.Machine.Config
import AsIf.Machine.Step
import AsIf.Machine.Math64.Add
import AsIf.X86.Image64

/-!
The bytes of `asif_m64_add` in the x86-64 image do what `asif_m64_add` does, for every pair of
arrays that do not meet or are the same, and in every state that `Ready` describes. The function always
returns. It uses no stack below the return address.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Add

namespace Add

set_option maxRecDepth 100000

def call : Call :=
  { X64.call 0x1610 [(7, .word), (6, .word), (2, .word)] [(0, .word, 64)] with heap := true }

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.asif_m64_add.offset := rfl

/-- The registers at the loop: the index in `rcx` and the carry in `r8`. -/
def head : Head where
  vars := [(1, .word, 64), (8, .word, 64)]
  regs := [(2, .node 2), (3, .node 3), (4, .node 4), (5, .node 5), (6, .node 6), (7, .node 7),
    (12, .node 12), (13, .node 13), (14, .node 14), (15, .node 15)]
  saved := [(0, .node 127)]

def heads : Heads := [(0x161a, head)]
def cfg : Cfg := { X64.cfg [] call heads.cut with heap := true }

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x161a (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, n], [i, c] => i.toNat < n.toNat ∧ At h r a n i.toNat c K
  | _, _ => False

/-- The number of steps to do. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 2 0).toNat - (vs.getD 0 0).toNat

/-- The test after a step. -/
theorem x86_more {n m : W64} : (Bi.xor.eval (Bi.eq.eval n m) 1#64 == 0#64) = false ↔ n ≠ m := by
  show ((cond (n == m) 1#64 0#64 : W64) ^^^ 1#64 == 0#64) = false ↔ _
  rw [ne_eq, ← beq_iff_eq (a := n)]
  cases n == m <;> decide

theorem x86_last {n m : W64} : (Bi.xor.eval (Bi.eq.eval n m) 1#64 == 0#64) = true ↔ n = m := by
  rw [← Bool.not_eq_false, x86_more, Decidable.not_not]

theorem first_wp (X : HCtx) (h : Heap) (r a n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (post [r, a, n] h) (Inv [r, a, n] h)) h
      (Defs.start regs ret call.args [r, a, n]) := by
  unfold first call X64.call
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.back rfl ⟨[0], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    have e : n = 0#64 := by
      wp_vals
      exact zero_iff.1 z
    subst e
    exact (At.start h r a 0#64).done
  · refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨zero_not.1 z, At.start h r a n⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a n ret i c : W64) (regs : Defs) (p : pre [r, a, n] h)
    (inv : Inv [r, a, n] h 0x161a [i, c] K) :
    body.wpH X (MeetsH cfg heads X.base call (post [r, a, n] h) fun off us K' =>
        Inv [r, a, n] h off us K' ∧
          left [r, a, n] h off us K' < left [r, a, n] h 0x161a [i, c] K) K
      ((Defs.start regs ret call.args [r, a, n]).loop 128 [i, c]) := by
  obtain ⟨lt, t⟩ := inv
  have ⟨wr, rd, ra⟩ := t.room p lt
  have ⟨lr, la⟩ := limits p lt
  unfold body call X64.call
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ rd fun x hx => ?_
  · wp_vals
    exact limb_at lr
  repeat wp_step
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ ra fun y hy => ?_
  · wp_vals
    exact limb_at la
  have next := t.step p lt hx hy (carries x y c)
  clear hx hy
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat) (c + x + y) ?_ ?_ wr ?_
  · wp_vals
    exact limb_at lr
  · wp_vals
    rfl
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have ⟨lt', next⟩ := next.more (x86_more.1 z)
    exact ⟨⟨lt', next⟩, Nat.sub_lt_sub_left lt (succ (n := n) lt ▸ Nat.lt_succ_self _)⟩
  · refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact next.last (x86_last.1 z)

/-- **The machine code of `asif_m64_add` is right.** -/
theorem transforms (E : Env) (Ab : State → Prop) :
    Transforms cfg.abi [X64.text, X64.rodata] E Ab (E.base + BitVec.ofNat 64 call.id) call
      pre post := by
  refine transforms_cut (C := cfg) (H := heads) (q := fun _ => body) (S := .none) Nat.lt_wfRel.wf
    Inv left first.eq (by decide +kernel) (by decide +kernel) ?_ (.head _) (.tail _ (.head _))
    (fun _ _ h => nomatch h) (.none rfl) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, a, n], _ => exact first_wp X K r a n ret regs
  · intro X h K args regs ret _ _ _ hl p d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, n], _, [i', c], _ => exact body_wp X h K r a n ret i' c regs p i


end Add

end AsIf.X86.Machine64
