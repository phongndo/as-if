import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.Math64.Arctan
import AsIf.GPU.PTX64.Math64.MulLimb
import AsIf.Machine.Math64.Series

/-!
The PTX text of `asif_m64_pi`: it computes pi as `16*atan(1/5) - 4*atan(1/239)` and gives back all
memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

ptx_hlift asif_m64_pi

/-- The text of `asif_m64_pi` keeps its contract, if the functions that it calls do. -/
theorem Pi.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (arctan : HFulfils W Lib.asif_m64_arctan HSpecs.asif_m64_arctan)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (div_limb : HFulfils W Lib.asif_m64_div_limb HSpecs.asif_m64_div_limb)
    (sub : HFulfils W Lib.asif_m64_sub HSpecs.asif_m64_sub)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_pi HSpecs.asif_m64_pi := by
  ptx_hstart asif_m64_pi []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [p, n], _ => ?_
  obtain ⟨⟨a, n0, n1⟩, p8, -⟩ := hp
  have v := (Blocks.start K).borrow a n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_pi.prog
  dsimp only [HSpecs.asif_m64_pi, HSpec.on, Calls64.asif_m64_pi, Spec.of]
  repeat wp_step
  heap_call e [⟨u0, u8, v⟩] := limbs_on v n0
  blocks_list v
  rename_i m hm
  subst hm
  ptx_call e v := Arctan.on v 0 (q2 := 25#64) (terms := n * 14#64) (n := n) rfl (by simp) n0
    (by decide) (by rw [Pi.terms14 n1]; omega)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 (n := n) rfl (by simp)
  ptx_call e [⟨-, v⟩] := DivLimb.on v 0 (d := 5#64) (n := n) rfl (by simp) (by decide)
  rename_i m hm
  subst hm
  ptx_call e v := Arctan.on v 1 (q2 := 57121#64) (terms := n * 5#64) (n := n) rfl (by simp) n0
    (by decide) (by rw [Pi.terms5 n1]; omega)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 1 (n := n) rfl (by simp)
  ptx_call e [⟨-, v⟩] := DivLimb.on v 1 (d := 239#64) (n := n) rfl (by simp) (by decide)
  ptx_call e [⟨-, v⟩] := Sub.on v 0 (n := n) rfl (by simp) (v.source 1 rfl (by decide) (by simp))
  ptx_call e v := Free.on v 1 rfl u0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
  rw [v.back, Pi.terms14 n1, Pi.terms5 n1]
  rfl

@[inherit_doc Pi.right]
theorem pi {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_pi HSpecs.asif_m64_pi :=
  Pi.right h limbs (arctan h limbs free) mul_limb div_limb sub free

end AsIf.GPU.PTX64.Machine64
