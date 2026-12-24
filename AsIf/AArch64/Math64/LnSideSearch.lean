import AsIf.AArch64.Math64.More
import AsIf.Machine.Math64.LnSideSearch

/-!
The bytes of `asif_m64_ln_side` in the AArch64 image. It returns the result of the Lean definition
for enough steps, or the program stops in `abort`: without memory, or from `2^54` limbs on.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace LnSearch

open Machine.LnSearch

noncomputable abbrev self : Callee := Math64.ln_side Calls64.asif_m64_ln_side
abbrev call : Call := { Calls64.asif_m64_ln_side with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  LnTry.callee Calls64.asif_m64_ln_try]

/-- The registers and the stack at the call of `more`. The compiler has moved the first call of
`ln_try` out of the loop, so its result for `n` limbs, in `x26`, is 0 here. -/
def head : Head where
  vars := [(25, .word, 32), (23, .word, 32), (21, .word, 32), (19, .word, 32), (26, .word, 64)]
  regs := [(20, .node 5), (22, .node 3), (24, .node 1), (31, .plus 31 (2^64-80))] ++
    [27, 28, 48, 50, 52, 54, 56, 58, 60, 62].map fun r => (r, .node r)
  saved := [(2^64-80, .node 26), (2^64-72, .node 25), (2^64-64, .node 24), (2^64-56, .node 23),
    (2^64-48, .node 22), (2^64-40, .node 21), (2^64-32, .node 20), (2^64-24, .node 19),
    (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x5e24, head)]

machine_literal first := (A64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (A64.hcfg [] callees call heads.cut) 100 0x5e24
  (head.state (A64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [i, y, s, mb, eb, mz, ez], [i1, s1, b1, z1, n] =>
    Same i s eb ez i1 s1 b1 z1 ∧ Going (tried i y s mb eb mz ez) (answer i y s mb eb mz ez) n ∧
      tried i y s mb eb mz ez n.toNat = 0#64 ∧ K = h
  | _, _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 4 0).toNat

/-- The bytes keep the contract, if the functions that they call do. -/
theorem right {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.HFn E Ab d) :
    A64.Fn E Ab self := by
  refine A64.fn_of_heap ?_
  refine A64.hfn_cut (H := heads) (q := fun _ => body) (l := []) Nat.lt_wfRel.wf Inv left
    first.eq (by decide +kernel) ?_ rfl (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ e hl p
    match args, hl with
    | [i, y, s, mb, eb, mz, ez], _ => ?_
    have g : Going (tried i y s mb eb mz ez) (answer i y s mb eb mz ez) 7#64 :=
      .of_ends p.2.2 (Math64.ln_side_mono ..) (fun _ => ln_side_eq ..)
    unfold first
    dsimp only [self, Callee.heap, Math64.ln_side, Calls64.asif_m64_ln_side, A64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := tried_on p.1 p.2.1 g.1 g.2.1 ⟨rfl, rfl, rfl, rfl⟩
    wp_branch
    all_goals
      rename_i z
      wp_inline
      repeat wp_step
    · unfold Prog.wpH
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [arm_answer g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (arm_answer g z)
    · unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact ⟨.clear i s eb ez, g, beq_iff_eq.1 z, rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [i, y, s, mb, eb, mz, ez], _, [i1, s1, b1, z1, n], _ => ?_
    obtain ⟨a1, g, z0, rfl⟩ := inv
    unfold body
    dsimp only [self, Callee.heap, Math64.ln_side, Calls64.asif_m64_ln_side, A64.call]
    repeat wp_step
    heap_call e [⟨rfl, lt, rfl⟩] := More.on
    have t := g.more z0 lt
    heap_call e [⟨r, rfl⟩] := tried_on p.1 p.2.1 t.1.1 t.1.2.1 a1
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [arm_again] at z
      repeat wp_step
    rotate_left
    · unfold Prog.wpH
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [arm_answer t.1 z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (arm_answer t.1 z)
    · unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨a1, t.1, beq_iff_eq.1 z, rfl⟩, t.2⟩

end LnSearch

/-- **The machine code of `asif_m64_ln_side` is right**, for all arguments for which the search
ends and the mantissas are ones. This assumes what `Library` says about the C library, and the
contract of `ln_try`. -/
theorem ln_side {E : Env} {Ab : State → Prop}
    (ln_try : A64.HFn E Ab (LnTry.callee Calls64.asif_m64_ln_try)) :
    A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side) :=
  LnSearch.right fun d hd => by
    simp only [LnSearch.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact more
    · exact ln_try

end AsIf.AArch64.Machine64
