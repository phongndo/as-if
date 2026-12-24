import AsIf.Machine.Link
import AsIf.AArch64.Calls64
import AsIf.AArch64.Math64.Cbrt
import AsIf.AArch64.Math64.RsqrtSearch

/-! The functions behind the reciprocal square root in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program RsqrtGuess (A64.cfg []) Calls64.asif_m64_rsqrt_guess 100

theorem rsqrt_guess {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.rsqrt_guess Calls64.asif_m64_rsqrt_guess) := by
  refine A64.fn₀_of RsqrtGuess.prog_eq RsqrtGuess.checks nofun ?_
  machine_goal [m, r]
  obtain ⟨h0, h1, h2⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ r.toNat ≤ 1 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) h2
  extract_lets x1 x2 x3
  refine ⟨by num64_range, ?_⟩
  unfold asif_m64_rsqrt_guess
  rw [Math64.Rsqrt.add_swap m]
  exact congrArg (· - 0x3fd0000000000000#64) (Math64.Rsqrt.guess_step _ x2).2

/-! ### The public function -/

namespace Rsqrt

abbrev callees : Callees := [Math64.normalize Calls64.asif_m64_normalize,
  Math64.rsqrt_guess Calls64.asif_m64_rsqrt_guess,
  Math64.rsqrt_search Calls64.asif_m64_rsqrt_search]

theorem calls {E : Env} {Ab : State → Prop} : ∀ d ∈ callees, A64.Fn₀ E Ab d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact normalize
  · exact rsqrt_guess
  · exact rsqrt_search

end Rsqrt

lift_program RsqrtCr (A64.cfg Rsqrt.callees) Calls64.as_if_rsqrt_cr 200

open Math64.Rsqrt in
/-- **The machine code of `as_if_rsqrt_cr` is right.** -/
theorem rsqrt_cr {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.unary' as_if_rsqrt_cr Calls64.as_if_rsqrt_cr) := by
  refine A64.fn₀_of RsqrtCr.prog_eq RsqrtCr.checks Rsqrt.calls ?_
  machine_goal [x]
  have test := rsqrt_test_arm x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at test
    have c := rsqrt_calls test
    refine ⟨c.1, ?_⟩
    intro x1 x2
    refine ⟨c.2, ?_⟩
    intro x3
    have e : x2 = (asif_m64_normalize x).m <<< ((asif_m64_normalize x).e &&& 1#64).toNat :=
      congrArg ((asif_m64_normalize x).m <<< ·) (toNat_mod_64
        (Nat.lt_of_le_of_lt c.2.2.2 (by decide)))
    rw [rsqrt_cr_finite test, ← e]
    refine ⟨fun a => ?_, fun a => exit_arm _ (rsqrtPick_big a)⟩
    intro x4
    refine ⟨fun b => ?_, fun b => exit_arm _ (rsqrtPick_below
      ((below_arm x2 x3).trans (lowSwap b)))⟩
    intro x5 x6
    exact ⟨fun k => exit_arm _ (rsqrtPick_next ((next_arm x2 a).trans (lowSwap k))),
      fun k => exit_arm _ (rsqrtPick_good a ((below_arm x2 x3).trans (lowSwap b))
        ((next_arm x2 a).trans (lowSwap k)))⟩
  · rw [h] at test
    exact (rsqrt_cr_special test).symm

end AsIf.AArch64.Machine64
