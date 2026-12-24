import AsIf.Machine.Math64.LimbSteps
import AsIf.Machine.Math64.LnSideSearch
import AsIf.X86.Math64.More

/-!
The bytes of `asif_m64_ln_side` in the x86-64 image. It returns the result of the Lean definition
for enough steps, or the program stops in `abort`: without memory, or from `2^54` limbs on.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace LnSearch

open Machine.LnSearch

noncomputable abbrev self : Callee := Math64.ln_side Calls64.asif_m64_ln_side
abbrev call : Call := { Calls64.asif_m64_ln_side with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  LnTry.callee Calls64.asif_m64_ln_try]

/-- The registers and the stack at the call of `ln_try`. The four arguments of 32 bits are in slots
too, and `n` is in `rcx` and `rbp`. -/
def head : Head where
  vars := [(12, .half, 64), (14, .half, 64), (7, .half, 64), (2, .half, 64), (1, .word, 64),
    (5, .word, 64)]
  slots := [(2^64-48, .half, 32), (2^64-44, .half, 32), (2^64-40, .half, 32), (2^64-36, .half, 32)]
  regs := [(4, .plus 4 (2^64-56)), (6, .node 6), (13, .node 13), (15, .node 15)]
  saved := [(0, .node 127), (2^64-32, .node 13), (2^64-24, .node 15), (2^64-16, .node 6),
    (2^64-8, .node 5)]

def heads : Heads := [(0x50c0, head)]

machine_literal first := (X64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (X64.hcfg [] callees call heads.cut) 100 0x50c0
  (head.state (X64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [i, y, s, mb, eb, mz, ez], [i1, s1, b1, z1, n, n1, i2, s2, b2, z2] =>
    n1 = n ∧ Same i s eb ez i1 s1 b1 z1 ∧ Same i s eb ez i2 s2 b2 z2 ∧
      Going (tried i y s mb eb mz ez) (answer i y s mb eb mz ez) n ∧ K = h
  | _, _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 4 0).toNat

/-- The bytes keep the contract, if the functions that they call do. -/
theorem right {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.HFn E Ab d) :
    X64.Fn E Ab self := by
  refine X64.fn_of_heap ?_
  refine X64.hfn_cut (H := heads) (q := fun _ => body) (l := []) Nat.lt_wfRel.wf Inv left
    first.eq (by decide +kernel) ?_ rfl (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [i, y, s, mb, eb, mz, ez], _ => ?_
    unfold first
    dsimp only [self, Callee.heap, Math64.ln_side, Calls64.asif_m64_ln_side, X64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_slots
    wp_prune
    wp_inline
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .clear i s eb ez,
      .of_ends p.2.2 (Math64.ln_side_mono ..) (fun _ => ln_side_eq ..), rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [i, y, s, mb, eb, mz, ez], _, [i1, s1, b1, z1, n, n1, i2, s2, b2, z2], _ => ?_
    obtain ⟨rfl, a1, a2, g, rfl⟩ := inv
    unfold body
    dsimp only [self, Callee.heap, Math64.ln_side, Calls64.asif_m64_ln_side, X64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := tried_on p.1 p.2.1 g.1 g.2.1 a1
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [x86_again] at z
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [x86_answer g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (x86_answer g z)
    · heap_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_slots
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨rfl, a2, a2, t.1, rfl⟩, t.2⟩

end LnSearch

/-- **The machine code of `asif_m64_ln_side` is right**, for all arguments for which the search
ends and the mantissas are ones. This assumes what `Library` says about the C library, and the
contract of `ln_try`. -/
theorem ln_side {E : Env} {Ab : State → Prop}
    (ln_try : X64.HFn E Ab (LnTry.callee Calls64.asif_m64_ln_try)) :
    X64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side) :=
  LnSearch.right fun d hd => by
    simp only [LnSearch.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact more
    · exact ln_try

end AsIf.X86.Machine64
