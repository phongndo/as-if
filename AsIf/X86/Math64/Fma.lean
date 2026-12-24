import AsIf.X86.Math64.Cbrt
import AsIf.X86.Math64.Exact
import AsIf.Machine.Math64.Fma

/-!
**The bytes of `as_if_fma_cr` in the image for x86-64 Linux compute the Lean definition**, for all
words.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Fma

abbrev callees : Callees := [Math64.normalize Calls64.asif_m64_normalize,
  Math64.round_even Calls64.asif_m64_round_even]

theorem calls {E : Env} {Ab : State → Prop} : ∀ d ∈ callees, X64.Fn₀ E Ab d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact normalize
  · exact round_even

end Fma

lift_program FmaCr (X64.cfg Fma.callees) Calls64.as_if_fma_cr 400

open Math64.Fma in
/-- **The machine code of `as_if_fma_cr` is right**, for all words. -/
theorem fma_cr {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.ternary' as_if_fma_cr Calls64.as_if_fma_cr) := by
  refine X64.fn₀_of FmaCr.prog_eq FmaCr.checks Fma.calls ?_
  machine_goal [x, y, z]
  refine ⟨fun a => ?_, fun a => (special_product fun c => ?_).symm⟩
  case refine_2 => rw [Math64.number_x86.mpr c.1] at a; cases a
  have hx := Math64.number_x86.mp a
  refine ⟨fun a => ?_, fun a => (special_product fun c => ?_).symm⟩
  case refine_2 => rw [Math64.number_x86.mpr c.2] at a; cases a
  have hy := Math64.number_x86.mp a
  refine ⟨fun a => ?_, fun a => (special_third hx hy fun c => ?_).symm⟩
  case refine_2 => rw [(exponent_test z).mpr c] at a; cases a
  have lt := (exponent_test z).mp a
  refine ⟨fun a => (special_zero hx hy a).symm, fun a => ?_⟩
  have hz := number_third lt a
  refine ⟨Number.call hx, ?_⟩
  intro m1
  refine ⟨Number.call hy, ?_⟩
  intro m2
  refine ⟨Number.call hz, ?_⟩
  intro f ph pl e s qh d'
  have st : Start ph pl qh (e + 52#64) (f + 0x466#64) s (z &&& 0x8000000000000000#64)
      (as_if_fma_cr x y z) := start hx hy hz
  have hd' : d' = e + 52#64 - (f + 0x466#64) := count_product e f
  clear_value d' s qh ph pl e f
  generalize as_if_fma_cr x y z = out at st ⊢
  generalize z &&& 0x8000000000000000#64 = t at st ⊢
  refine ⟨fun c => ?_, fun c => ?_⟩
  · intro d
    have hd : d = f + 0x466#64 - (e + 52#64) := count_third e f
    clear_value d
    refine ⟨fun n => ?_, fun n => ?_⟩
    · intro k ml
      have m : asif_m64_shift_odd (wide ph pl) d = wide (ph >>> (d.toNat % 128)) ml :=
        ((shift_near n rfl).trans (congrArg (wide _) (BitVec.or_comm _ _)))
      clear_value ml
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · exact exit_x86 (third_same st c hd m g) rfl rfl (exponent_third f)
      · exact exit_x86 (third_less st c hd m g o) rfl rfl (exponent_third f)
      · exact exit_x86 (third_more st c hd m g o) (by rw [zero_sub_beq]) rfl (exponent_third f)
    · have m := shift_far (m := wide ph pl) n
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · have r := third_same st c hd m g
        rw [BitVec.zero_add] at r
        exact exit_x86_one r rfl (exponent_third f)
      · have r := third_less st c hd m g ((far_third qh).trans o)
        exact exit_x86_one r (zero_sub_beq qh).symm (exponent_third f)
      · have r := third_more st c hd m g ((far_third qh).trans o)
        rw [BitVec.sub_zero] at r
        exact exit_x86_ones r (sub_beq qh 1#64).symm (exponent_third f)
  · refine ⟨fun n => ?_, fun n => ?_⟩
    · intro k ml
      have m : asif_m64_shift_odd (wide qh 0#64) d' = wide (qh >>> (d'.toNat % 128)) ml :=
        ((shift_near n rfl).trans (congrArg (wide _) (by rw [BitVec.or_comm, Bool.and_comm])))
      clear_value ml
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · exact exit_x86 (product_same st c hd' m g) rfl rfl (exponent_product e)
      · exact exit_x86 (product_less st c hd' m g o) (by rw [sub_beq, sub_beq]) rfl
          (exponent_product e)
      · exact exit_x86 (product_more st c hd' m g o) (by rw [sub_beq, sub_beq]) rfl
          (exponent_product e)
    · have m := shift_far (m := wide qh 0#64) n
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · have r := product_same st c hd' m g
        rw [BitVec.zero_add, BitVec.add_comm 1#64] at r
        exact exit_x86 r (by rw [ones_beq]) rfl (exponent_product e)
      · have r := product_less st c hd' m g ((far_product ph pl).trans o)
        rw [one_ult] at r
        exact exit_x86 r (by rw [sub_beq, sub_beq, one_beq]) rfl (exponent_product e)
      · have r := product_more st c hd' m g ((far_product ph pl).trans o)
        rw [BitVec.sub_zero, ult_one] at r
        exact exit_x86 r (by rw [sub_beq, sub_beq]) rfl (exponent_product e)

end AsIf.X86.Machine64
