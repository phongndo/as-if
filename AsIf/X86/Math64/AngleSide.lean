import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.Series
import AsIf.X86.Math64.Copy
import AsIf.X86.Math64.CosRest
import AsIf.X86.Math64.Free
import AsIf.X86.Math64.Limbs
import AsIf.X86.Math64.Add
import AsIf.X86.Math64.Order
import AsIf.X86.Math64.Shr
import AsIf.X86.Math64.SinRest
import AsIf.X86.Math64.Whole

/-!
The bytes of `asif_m64_angle_side` in the x86-64 image compare the sine or the cosine of an angle
with a number of 53 bits, with the contracts of the functions that they call.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

variable {E : Env} {Ab : State → Prop}

namespace AngleSide

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs, Whole.callee Calls64.asif_m64_whole,
  Shr.callee Calls64.asif_m64_shr, CosRest.callee Calls64.asif_m64_cos_rest,
  Copy.callee Calls64.asif_m64_copy, SinRest.callee Calls64.asif_m64_sin_rest,
  Add.callee Calls64.asif_m64_add, Order.callee Calls64.asif_m64_order,
  Free.callee Calls64.asif_m64_free]

def self : HCallee := Machine.AngleSide.callee Calls64.asif_m64_angle_side

machine_literal prog := (X64.hcfg [] callees self.call).prog self.call.args 100

/-- **The machine code of `asif_m64_angle_side` is right**, if that of its callees is. -/
theorem right (hs : ∀ d ∈ callees, X64.HFn E Ab d) : X64.HFn E Ab self := by
  refine X64.hfn_line prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) hs ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [c, t, ym, yk, n], _ => ?_
  obtain ⟨at', n0, n1⟩ := hp
  have v := Blocks.start K
  have kt {bs K' i} (v : Blocks K bs K') (o : ∀ b ∈ bs, b.own = false →
      Apart b.pos b.size t.toNat (8*n.toNat)) := v.kept (i := i) at' n0 o
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog
  dsimp only [self, Machine.AngleSide.callee, Calls64.asif_m64_angle_side, X64.call]
  repeat wp_step
  wp_call1 e (Limbs.on v (n := n) rfl n0) => a ⟨a0, v⟩
  wp_call1 e (Limbs.on v (n := n) rfl n0) => b ⟨b0, v⟩
  wp_call1 e (Limbs.on v (n := n) rfl n0) => y ⟨y0, v⟩
  wp_call0 e (Whole.on v 2 (c := ym) (n := n) rfl (by simp) n0) => v
  wp_call0 e (Shr.on v 2 (s := (Un.zext 32).eval yk) (n := n) rfl (by simp)) => v
  wp_branch
  · rename_i z
    repeat wp_step
    replace z : (lo c != 0#32) = false := by
      wp_vals
      exact (Half.ne c).symm.trans z
    wp_call0 e (Copy.on v 0 (n := n) rfl (by simp) (kt v (by simp))) => v
    wp_call0 e (SinRest.on v 1 (n := n) rfl (by simp) (kt v (by simp)) n0 n1) => v
    wp_call1 e (Add.on v 1 (n := n) rfl (by simp) (v.source 2 rfl (by decide) (by simp)))
      => s ⟨-, v⟩
    wp_call1 e (Order.on (n := n) (v.source (i := 3) 0 rfl (by decide) (by simp))
      (v.source (i := 3) 1 rfl (by decide) (by simp)) n0) => s ⟨eq, same⟩
    subst same
    wp_call0 e (Free.on v 0 rfl a0) => v
    wp_call0 e (Free.on v 0 rfl b0) => v
    wp_call0 e (Free.on v 0 rfl y0) => v
    subst hQ
    refine MeetsH.back rfl ⟨[up _], rfl, ⟨⟨?_, Half.small _⟩, trivial⟩, rfl, v.nil⟩
    refine congrArg lo (?_ : _ = up _)
    wp_vals
    rw [Half.clear_up, Half.lo_clear]
    refine congrArg up ?_
    unfold asif_m64_angle_side
    rw [z]
    rfl
  · rename_i z
    repeat wp_step
    replace z : (lo c != 0#32) = true := by
      wp_vals
      exact (Half.ne c).symm.trans z
    wp_call0 e (Whole.on v 0 (c := 1#64) (n := n) rfl (by simp) n0) => v
    wp_call0 e (CosRest.on v 1 (n := n) rfl (by simp) (kt v (by simp)) n0 n1) => v
    wp_call1 e (Add.on v 1 (n := n) rfl (by simp) (v.source 2 rfl (by decide) (by simp)))
      => s ⟨-, v⟩
    wp_call1 e (Order.on (n := n) (v.source (i := 3) 0 rfl (by decide) (by simp))
      (v.source (i := 3) 1 rfl (by decide) (by simp)) n0) => s ⟨eq, same⟩
    subst same
    wp_call0 e (Free.on v 0 rfl a0) => v
    wp_call0 e (Free.on v 0 rfl b0) => v
    wp_call0 e (Free.on v 0 rfl y0) => v
    subst hQ
    refine MeetsH.back rfl ⟨[up _], rfl, ⟨⟨?_, Half.small _⟩, trivial⟩, rfl, v.nil⟩
    refine congrArg lo (?_ : _ = up _)
    wp_vals
    rw [Half.clear_up, Half.lo_clear]
    refine congrArg up ?_
    unfold asif_m64_angle_side
    rw [z]
    rfl

end AngleSide

@[inherit_doc AngleSide.right]
theorem angle_side : X64.HFn E Ab (Machine.AngleSide.callee Calls64.asif_m64_angle_side) :=
  AngleSide.right fun d hd => by
    simp only [AngleSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact whole E Ab
    · exact shr E Ab
    · exact cos_rest
    · exact copy E Ab
    · exact sin_rest
    · exact X64.HFn₀.fn (d := Machine.Add.callee Calls64.asif_m64_add) (Add.transforms E Ab)
    · exact order
    · exact free

end AsIf.X86.Machine64
