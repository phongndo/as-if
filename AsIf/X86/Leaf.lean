import AsIf.Machine.Proof
import AsIf.X86.ImageLeaf
import AsIf.AArch64.LeafSpec

/-!
**The bytes of the leaves of `kernels/leaf_image` in the image for x86-64 Linux compute their Lean
definitions**, for all words that `meanGuardC` and `tryScaleC` allow. What the results mean for the
serial loops is in `AsIf/AArch64/LeafSpec.lean`.
-/

namespace AsIf.X86.Leaf

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.Leaf

/-- The code and the constants of the image. -/
def text : Chunk := ⟨ImageLeaf.textOffset, ImageLeaf.textSize, ImageLeaf.text⟩
def rodata : Chunk := ⟨ImageLeaf.rodataOffset, ImageLeaf.rodataSize, ImageLeaf.rodata⟩

abbrev cfg (c : Call) : Cfg := X64.cfgOf text rodata [] c

/-- The function at `c.call.id` in the image has the contract `c`. -/
def Fn (E : Env) (c : Callee) : Prop :=
  Implements X64.abi [text, rodata] E (fun _ => False) c.call.id c.call c.pre c.f

theorem fn_of {E : Env} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg c.call).prog c.call.args fuel = p) (hc : (cfg c.call).checks c.call p = true)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = Callees.fn [] → X.pre = Callees.need [] →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) : Fn E c :=
  implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls nofun) h

abbrev meanGuardCall : Call :=
  X64.call ImageLeaf.as_if_mean_guard_leaf.offset [(16, .word), (7, .half)] [(0, .word, 64)]
abbrev tryScaleCall : Call :=
  X64.call ImageLeaf.as_if_try_scale_leaf.offset
    [(16, .word), (7, .half), (20, .d), (24, .s)] [(0, .word, 64)]

lift_program MeanGuard cfg meanGuardCall 100
lift_program TryScale cfg tryScaleCall 100

theorem mean_guard {E : Env} : Fn E (meanGuardC meanGuardCall) := by
  refine fn_of MeanGuard.prog_eq MeanGuard.checks ?_
  machine_goal [t, n]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [meanGuard_none (by machine_norm [inf]; exact h)]; rfl
  rw [meanGuard_some (by machine_norm [inf]; exact h), below_code]
  extract_lets a b
  have ea : a = d2f (ddiv (bif BitVec.ult t (up (lo n) - 1#64) then 0#64
      else t - (up (lo n) - 1#64)) (u32d (lo n))) := by
    show d2f _ = _
    rw [i2d64_up]; machine_norm
  have eb : b = d2f (ddiv (above t (up (lo n) - 1#64)) (u32d (lo n))) := by
    show d2f _ = _
    rw [i2d64_up]; machine_norm [above, inf]
  rw [← ea, ← eb, feq_flags]
  refine ⟨fun h => ?_, fun h => ⟨fun k => ?_, fun k => ?_⟩⟩
  · rw [h]; rfl
  · rw [h, k]; rfl
  · rw [h, k]; exact ⟨(Bool.or_eq_false_iff.mp k).1, (pack_some a).symm⟩

theorem try_scale {E : Env} : Fn E (tryScaleC tryScaleCall) := by
  refine fn_of TryScale.prog_eq TryScale.checks ?_
  machine_goal [t, n, r, eps]
  refine ⟨fun c => ?_, fun c => ?_⟩
  case refine_2 => rw [tryScale_none (by rw [c]; rfl)]; rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  case refine_2 =>
    rw [tryScale_none (by rw [c, Bool.true_and]; exact h)]; rfl
  rw [tryScale_some c h, below_code]
  refine ⟨dmul_number (hp (pos_ne (range_word c).1)) h, ?_⟩
  extract_lets x a b
  have ea : a = scale (lo eps) (d2f (bif BitVec.ult (dmul t r) (up (lo n) <<< 1 - 1#64) then 0#64
      else dmul t r - (up (lo n) <<< 1 - 1#64))) := by
    refine (scale_code _ _).trans ?_
    machine_norm
  have eb : b = scale (lo eps) (d2f (above (dmul t r) (up (lo n) <<< 1 - 1#64))) := by
    refine (scale_code _ _).trans ?_
    machine_norm [above, inf, x]
  rw [← ea, ← eb, feq_flags]
  refine ⟨fun h => ?_, fun h => ⟨fun k => ?_, fun k => ?_⟩⟩
  · rw [h]; rfl
  · rw [h, k]; rfl
  · rw [h, k]; exact ⟨(Bool.or_eq_false_iff.mp k).1, (pack_some a).symm⟩

end AsIf.X86.Leaf
