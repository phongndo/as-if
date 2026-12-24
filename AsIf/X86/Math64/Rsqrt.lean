import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.X86.Math64.Cbrt
import AsIf.X86.Math64.RsqrtSearch

/-! The functions behind the reciprocal square root in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program RsqrtGuess (X64.cfg []) Calls64.asif_m64_rsqrt_guess 100

theorem rsqrt_guess {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.rsqrt_guess Calls64.asif_m64_rsqrt_guess) := by
  refine X64.fn₀_of RsqrtGuess.prog_eq RsqrtGuess.checks nofun ?_
  machine_goal [m, r]
  obtain ⟨h0, h1, h2⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ r.toNat ≤ 1 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) h2
  extract_lets x1 x2 x3
  refine ⟨by num64_range, ?_⟩
  have e : x1 = m + r <<< 52 := BitVec.add_comm ..
  unfold asif_m64_rsqrt_guess
  rw [Math64.Rsqrt.add_swap m, ← e]
  exact congrArg (· - 0x3fd0000000000000#64) (Math64.Rsqrt.guess_step _ x2).1

/-! ### The public function -/

namespace Rsqrt

abbrev callees : Callees := [Math64.normalize Calls64.asif_m64_normalize,
  Math64.rsqrt_guess Calls64.asif_m64_rsqrt_guess,
  Math64.rsqrt_search Calls64.asif_m64_rsqrt_search]

theorem calls {E : Env} {Ab : State → Prop} : ∀ d ∈ callees, X64.Fn₀ E Ab d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact normalize
  · exact rsqrt_guess
  · exact rsqrt_search

end Rsqrt

lift_program RsqrtCr (X64.cfg Rsqrt.callees) Calls64.as_if_rsqrt_cr 200

open Math64.Rsqrt in
/-- **The machine code of `as_if_rsqrt_cr` is right.** -/
theorem rsqrt_cr {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.unary' as_if_rsqrt_cr Calls64.as_if_rsqrt_cr) := by
  refine X64.fn₀_of RsqrtCr.prog_eq RsqrtCr.checks Rsqrt.calls ?_
  machine_goal [x]
  have test := rsqrt_test_x86 x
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
    refine ⟨fun a => ?_, fun a => exit_x86 _ (rsqrtPick_big a)⟩
    intro x4
    refine ⟨fun b => ?_, fun b => exit_x86 _ (rsqrtPick_below ((below_x86 x2 x3).trans b))⟩
    intro x5 x6
    exact ⟨fun k => exit_x86 _ (rsqrtPick_next ((next_x86 x2 x3).trans k)),
      fun k => exit_x86 _ (rsqrtPick_good a ((below_x86 x2 x3).trans b) ((next_x86 x2 x3).trans k))⟩
  · rw [h] at test
    exact (rsqrt_cr_special test).symm

end AsIf.X86.Machine64
