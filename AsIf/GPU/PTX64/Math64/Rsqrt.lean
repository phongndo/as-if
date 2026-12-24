import AsIf.GPU.PTX64.Math64.Bisect
import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.RsqrtSearch

/-!
**The PTX text of `asif_m64_rsqrt_guess` and `as_if_rsqrt_cr` computes the Lean definitions**, the
public function for all words.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_rsqrt_guess

theorem rsqrtGuess {W : World} : Fulfils W Lib.asif_m64_rsqrt_guess Specs.asif_m64_rsqrt_guess := by
  ptx_start asif_m64_rsqrt_guess [] [m, r]
  obtain ⟨h0, h1, h2⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ r.toNat ≤ 1 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) h2
  extract_lets x1 x2 x3
  refine ⟨by num64_range, ?_⟩
  unfold asif_m64_rsqrt_guess
  rw [Math64.Rsqrt.add_swap m]
  exact congrArg (· - 0x3fd0000000000000#64) (Math64.Rsqrt.guess_step _ x2).2

ptx_lift as_if_rsqrt_cr

open Math64.Rsqrt in
theorem rsqrt {W : World} (h : HasMath64 W) :
    Fulfils W Lib.as_if_rsqrt_cr Specs.as_if_rsqrt_cr := by
  ptx_start as_if_rsqrt_cr [normalize, rsqrtGuess, rsqrtSearch] [x]
  have test := rsqrt_test_x86 x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Bool.not_true] at test
    have c := rsqrt_calls test
    refine ⟨c.1, ?_⟩
    intro x1 x2 x3
    refine ⟨c.2, ?_⟩
    have e : x3 = (asif_m64_normalize x).m <<< ((asif_m64_normalize x).e &&& 1#64).toNat :=
      Bisect.shl_word (Nat.lt_of_le_of_lt c.2.2.2 (by decide))
    rw [rsqrt_cr_finite test, ← e]
    intro x4
    have t0 := below_x86 x3 x4
    have t1 := rsqrt_above_eq x3 (x4 + 1#64)
    rw [← squareHigh_swap] at t0
    rw [← (odd_above x4).2, ← squareHigh_swap] at t1
    refine ⟨fun a => ?_, fun a => ⟨trivial, exit_x86 _ (rsqrtPick_big a)⟩⟩
    intro x5
    refine ⟨fun b => ?_, fun b => ⟨trivial, exit_x86 _ (rsqrtPick_below (t0.trans b))⟩⟩
    intro x6
    exact ⟨fun k => ⟨trivial, exit_x86 _ (rsqrtPick_next (t1.trans k))⟩,
      fun k => exit_x86 _ (rsqrtPick_good a (t0.trans b) (t1.trans k))⟩
  · rw [h, Bool.not_false] at test
    exact (rsqrt_cr_special test).symm

end AsIf.GPU.PTX64.Machine64
