import AsIf.Machine.Proof
import AsIf.AArch64.ImageLeaf
import AsIf.AArch64.LeafSpec
import AsIf.Kernels.BF16

/-!
**The bytes of the leaves of `kernels/leaf_image` in the image for macOS on Apple silicon compute
their Lean definitions**, for all words that `meanGuardC`, `tryScaleC` and `bf16C` allow. What the
results of the first two mean for the serial loops is in `LeafSpec.lean`.
-/

namespace AsIf.AArch64.Leaf

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.Leaf

/-- The code and the constants of the image. -/
def text : Chunk := ⟨ImageLeaf.textOffset, ImageLeaf.textSize, ImageLeaf.text⟩
def rodata : Chunk := ⟨ImageLeaf.rodataOffset, ImageLeaf.rodataSize, ImageLeaf.rodata⟩

abbrev cfg (c : Call) : Cfg := A64.cfgOf text rodata [] c

/-- The function at `c.call.id` in the image has the contract `c`. -/
def Fn (E : Env) (c : Callee) : Prop :=
  Implements A64.abi [text, rodata] E (fun _ => False) c.call.id c.call c.pre c.f

theorem fn_of {E : Env} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg c.call).prog c.call.args fuel = p) (hc : (cfg c.call).checks c.call p = true)
    (h : ∀ X args regs ret, X.rom = rodata → X.fn = Callees.fn [] → X.pre = Callees.need [] →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) : Fn E c :=
  implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls nofun) h

abbrev meanGuardCall : Call :=
  A64.call ImageLeaf.as_if_mean_guard_leaf.offset [(32, .word), (0, .half)] [(0, .word, 64)]
abbrev tryScaleCall : Call :=
  A64.call ImageLeaf.as_if_try_scale_leaf.offset
    [(32, .word), (0, .half), (34, .d), (36, .s)] [(0, .word, 64)]

lift_program MeanGuard cfg meanGuardCall 100
lift_program TryScale cfg tryScaleCall 100

theorem mean_guard {E : Env} : Fn E (meanGuardC meanGuardCall) := by
  refine fn_of MeanGuard.prog_eq MeanGuard.checks ?_
  machine_goal [t, n]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [meanGuard_none (by machine_norm [inf]; exact h)]; rfl
  rw [meanGuard_some (by machine_norm [inf]; exact h), below_code]
  extract_lets x a
  have ea : a = d2f (ddiv (bif BitVec.ult t (up (lo n) - 1#64) then 0#64
      else t - (up (lo n) - 1#64)) (u32d (lo n))) := by
    show d2f _ = _
    machine_norm
  have eb : d2f (ddiv (bif BitVec.ult x 0x7ff0000000000000#64 then x else 0x7ff0000000000000#64)
      (u32d (lo n))) = d2f (ddiv (above t (up (lo n) - 1#64)) (u32d (lo n))) := by
    machine_norm [above, inf, x]
  rw [← ea, eb]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    rw [feq_flags, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
    exact ⟨(Bool.or_eq_false_iff.mp h.2).1, (pack_some a).symm⟩
  · rw [h]; rfl

theorem try_scale {E : Env} : Fn E (tryScaleC tryScaleCall) := by
  refine fn_of TryScale.prog_eq TryScale.checks ?_
  machine_goal [t, n, r, eps]
  rw [range_high]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [tryScale_none (by rw [(Bool.not_eq_true' _).mp c]; rfl)]; rfl
  have c := (Bool.not_eq_false' _).mp c
  refine ⟨fun h => ?_, fun h => ?_⟩
  case refine_2 =>
    rw [tryScale_none (by rw [c, Bool.true_and]; exact h)]; rfl
  rw [tryScale_some c h, below_code, up_twice (range_word c).2]
  refine ⟨dmul_number (hp (pos_ne (range_word c).1)) h, ?_⟩
  extract_lets x a
  have ea : a = scale (lo eps) (d2f (bif BitVec.ult (dmul t r) (up (lo n) <<< 1 - 1#64) then 0#64
      else dmul t r - (up (lo n) <<< 1 - 1#64))) := by
    refine (scale_code _ _).trans ?_
    machine_norm
  have eb : fdiv 0x3f800000#32 (sqrtf (fadd (lo eps) (d2f (bif BitVec.ult x 0x7ff0000000000000#64
      then x else 0x7ff0000000000000#64)))) =
      scale (lo eps) (d2f (above (dmul t r) (up (lo n) <<< 1 - 1#64))) := by
    refine (scale_code _ _).trans ?_
    machine_norm [above, inf, x]
  rw [← ea, eb]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    rw [feq_flags, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
    exact ⟨(Bool.or_eq_false_iff.mp h.2).1, (pack_some a).symm⟩
  · rw [h]; rfl

abbrev bf16Call : Call := A64.call ImageLeaf.as_if_bf16.offset [(0, .half)] [(0, .word, 64)]

/-- The contract of `as_if_bf16`, for all words. -/
def bf16C (c : Call) : Callee where
  call := c
  f
    | _, [x] => BitVec.ofNat 64 (BF16.spec (lo x))
    | _, _ => 0#64

/-- The instructions compute the integer form of the rounding. -/
theorem bf16_code (x : W64) :
    up (bif BitVec.ult (x &&& 0x7fffffff#64) 0x7f800001#64 then
        (lo x + lo (BitVec.setWidth 64 (BitVec.setWidth 1 (up (lo x >>> 16)))) + 0x7fff#32) >>> 16
      else lo x >>> 16 ||| 64#32) = BitVec.ofNat 64 (BF16.spec (lo x)) := by
  have l := (lo x).isLt
  have m : (x &&& 0x7fffffff#64).toNat = (lo x).toNat % 2^31 := by
    rw [BitVec.toNat_and, show (0x7fffffff#64).toNat = 2^31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, lo_toNat]
    omega
  have odd : (lo (BitVec.setWidth 64 (BitVec.setWidth 1 (up (lo x >>> 16))))).toNat =
      (lo x).toNat / 65536 % 2 := by
    rw [lo_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_up, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [← BF16.biasShift_eq_spec]
  unfold BF16.biasShift
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, BitVec.ult_eq_decide, m, show (0x7f800001#64).toNat = 0x7f800001 from rfl]
  by_cases c : (lo x).toNat % 2^31 < 0x7f800001
  · rw [decide_eq_true c, Bool.cond_true, ite_eq_right (by omega), BitVec.toNat_ushiftRight,
      BitVec.toNat_add, BitVec.toNat_add, odd, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  · have small : (lo x).toNat / 65536 ||| 64 < 2^16 := Nat.or_lt_two_pow (by omega) (by decide)
    rw [decide_eq_false c, Bool.cond_false, ite_eq_left (by omega), BitVec.toNat_or,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]

lift_program Bf16 cfg bf16Call 100

theorem bf16 {E : Env} : Fn E (bf16C bf16Call) := by
  refine fn_of Bf16.prog_eq Bf16.checks ?_
  machine_goal [x]
  exact bf16_code x

end AsIf.AArch64.Leaf
