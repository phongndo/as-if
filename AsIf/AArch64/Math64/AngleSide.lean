import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.SeriesBlocks
import AsIf.AArch64.Math64.Add
import AsIf.AArch64.Math64.Copy
import AsIf.AArch64.Math64.CosRest
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.Order
import AsIf.AArch64.Math64.Shr
import AsIf.AArch64.Math64.SinRest
import AsIf.AArch64.Math64.Whole

/-!
The bytes of `asif_m64_angle_side` in the AArch64 image keep the contract `AngleSide`: the code
compares the sine or the cosine of an angle with a number and gives the heap back. `right` proves
this from the contracts of the functions that it calls, and `angle_side` for the image.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace AngleSide

set_option maxRecDepth 100000

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs, Whole.callee Calls64.asif_m64_whole,
  Shr.callee Calls64.asif_m64_shr, CosRest.callee Calls64.asif_m64_cos_rest,
  Copy.callee Calls64.asif_m64_copy, SinRest.callee Calls64.asif_m64_sin_rest,
  Add.callee Calls64.asif_m64_add, Order.callee Calls64.asif_m64_order,
  Free.callee Calls64.asif_m64_free]

def self : HCallee := Machine.AngleSide.callee Calls64.asif_m64_angle_side

/-- The result of the function is a 32-bit number. -/
theorem low_bits (x : W64) : ((Un.zext 32).eval x).toNat < 2^32 := by
  show (up (lo x)).toNat < _
  unfold up
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (lo x).isLt

machine_literal prog := (A64.hcfg [] callees self.call).prog self.call.args 100

/-- **The machine code of `asif_m64_angle_side` is right**, if that of its callees is. -/
theorem right {E : Env} {Ab : State → Prop} (hs : ∀ d ∈ callees, A64.HFn E Ab d) :
    A64.HFn E Ab self := by
  refine A64.hfn_line prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) hs ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [c, t, ym, yk, n], _ => ?_
  obtain ⟨at', n0, n1⟩ := hp
  have v := Blocks.start K
  have kt {bs K' i} (v : Blocks K bs K') (o : ∀ b ∈ bs, b.own = false →
      Apart b.pos b.size t.toNat (8*n.toNat)) := v.kept (i := i) at' n0 o
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog
  dsimp only [self, Machine.AngleSide.callee, Calls64.asif_m64_angle_side, A64.call]
  wp_call1 e (Limbs.on v (n := n) rfl n0) => a ⟨a0, v⟩
  wp_call1 e (Limbs.on v (n := n) rfl n0) => b ⟨b0, v⟩
  wp_call1 e (Limbs.on v (n := n) rfl n0) => y ⟨y0, v⟩
  wp_call0 e (Whole.on v 2 (c := ym) (n := n) rfl (by simp) n0) => v
  wp_call0 e (Shr.on v 2 (s := up (lo yk)) (n := n) rfl (by simp)) => v
  rw [AsIf.Machine.lo_up] at v
  wp_branch
  case' refine_1 =>
    rename_i z
    wp_vals
    have cos : (lo c != 0#32) = false := by
      have c0 : lo c = 0#32 := (AsIf.Machine.lo_up _).symm.trans (congrArg lo (Limb.zero_iff.1 z))
      rw [c0]; rfl
    wp_call0 e (Copy.on v 0 (n := n) rfl (by simp) (kt v (by simp))) => v
    wp_call0 e (SinRest.on v 1 (n := n) rfl (by simp) (kt v (by simp)) n0 n1) => v
  case' refine_2 =>
    rename_i z
    wp_vals
    have cos : (lo c != 0#32) = true := bne_iff_ne.2 fun g => Limb.zero_ne.1 z (congrArg up g)
    wp_call0 e (Whole.on v 0 (c := 1#64) (n := n) rfl (by simp) n0) => v
    wp_call0 e (CosRest.on v 1 (n := n) rfl (by simp) (kt v (by simp)) n0 n1) => v
  all_goals
    wp_call1 e (Add.on v 1 (n := n) rfl (by simp) (v.source 2 rfl (by decide) (by simp)))
      => u ⟨-, v⟩
    wp_call1 e (Order.on (n := n) (v.source (i := 1) 0 rfl (by decide) (by simp))
      (v.source (i := 0) 1 rfl (by decide) (by simp)) n0) => r ⟨eq, same⟩
    subst same
    wp_call0 e (Free.on v 0 rfl a0) => v
    wp_call0 e (Free.on v 0 rfl b0) => v
    wp_call0 e (Free.on v 0 rfl y0) => v
    subst hQ eq
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
    · wp_vals
      exact low_bits _
    wp_vals
    refine congrArg (fun x => [up x]) ((AsIf.Machine.lo_up _).trans ?_)
    unfold asif_m64_angle_side
    rw [cos]
    rfl

end AngleSide

@[inherit_doc AngleSide.right]
theorem angle_side {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (Machine.AngleSide.callee Calls64.asif_m64_angle_side) :=
  AngleSide.right fun d hd => by
    simp only [AngleSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact whole E Ab
    · exact shr E Ab
    · exact cos_rest
    · exact copy E Ab
    · exact sin_rest
    · exact A64.HFn₀.fn (d := Add.callee Calls64.asif_m64_add) (Add.transforms E Ab)
    · exact order
    · exact free

end AsIf.AArch64.Machine64
