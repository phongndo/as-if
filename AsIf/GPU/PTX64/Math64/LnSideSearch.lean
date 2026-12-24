import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Loop
import AsIf.Machine.Math64.LimbSteps
import AsIf.Machine.Math64.LnSideSearch

/-!
The PTX text of `asif_m64_ln_side`. It returns the result of the Lean definition for enough steps,
or the thread stops: without memory, or from `2^54` limbs on.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace LnSearch

open Machine.LnSearch

abbrev callees : List HCallee := [Lib.asif_m64_ln_try.hcallee HSpecs.asif_m64_ln_try,
  Lib.asif_m64_more.hcallee HSpecs.asif_m64_more]

/-- The registers at the loop: the arguments and the number of limbs. -/
def head : Head where
  vars := [(133, .word, 64), (137, .word, 64), (141, .word, 64), (145, .word, 64), (148, .word, 64)]
  regs := [(132, .node 8), (136, .node 24), (140, .node 40), (localEnd, .node localEnd),
    (goBack, .node back)]

def heads : Heads := [(9, head)]
def cfg : Cfg := Lib.asif_m64_ln_side.hcfg [] callees Lib.asif_m64_ln_side.keep noTable
  heads.cut 10 (Lib.asif_m64_ln_side.call (Calls64.asif_m64_ln_side Math64.regs))

machine_literal first := cfg.prog (Calls64.asif_m64_ln_side Math64.regs).args 100
machine_literal body := run cfg 100 9 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [i, y, s, mb, eb, mz, ez], [i', s', eb', ez', n] => Same i s eb ez i' s' eb' ez' ∧
      Going (tried i y s mb eb mz ez) (answer i y s mb eb mz ez) n ∧ K = h
  | _, _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 4 0).toNat

/-- `setp.eq` and `selp.b32`. -/
theorem ptx_answer {side : Nat → W64} {r : W} {n : W64} (g : Going side r n)
    (z : (side n.toNat == 0#64) = false) :
    Tr.sel.eval (Bi.eq.eval (side n.toNat) 1#64) 1#64 0#64 = up r := by
  rw [← g.stop (beq_eq_false_iff_ne.1 z)]
  show cond ((cond (side n.toNat == 1#64) 1#64 0#64 : W64) == 0#64) 0#64 1#64 = _
  cases side n.toNat == 1#64 <;> rfl

/-- The text keeps the contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (ln_try : HFulfils W Lib.asif_m64_ln_try HSpecs.asif_m64_ln_try)
    (more : HFulfils W Lib.asif_m64_more HSpecs.asif_m64_more) :
    Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := callees) (H := heads) (q := fun _ => body)
    Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel) ?_ (by decide +kernel) .nil
    (.cons (h.find _ Lib.asif_m64_ln_try.mem) ln_try
      (.cons (h.find _ Lib.asif_m64_more.mem) more .nil)) rfl ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [i, y, s, mb, eb, mz, ez], _ => ?_
    unfold first
    dsimp only [Specs.asif_m64_ln_side, Spec.heap, Calls64.asif_m64_ln_side, Spec.of]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨.clear i s eb ez, .of_ends p.2.2 (Math64.ln_side_mono ..) (fun _ => ln_side_eq ..), rfl⟩
  · intro X K₀ K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [i, y, s, mb, eb, mz, ez], _, [i', s', eb', ez', n], _ => ?_
    obtain ⟨a, g, rfl⟩ := inv
    unfold body
    dsimp only [Specs.asif_m64_ln_side, Spec.heap, Calls64.asif_m64_ln_side, Spec.of]
    repeat wp_step
    ptx_call e [⟨r, rfl⟩] := tried_on p.1 p.2.1 g.1 g.2.1 a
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
        rw [ptx_answer g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (ptx_answer g z)
    · ptx_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨a, t.1, rfl⟩, t.2⟩

end LnSearch

end AsIf.GPU.PTX64.Machine64
