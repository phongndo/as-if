import AsIf.AArch64.Math64.Hypot
import AsIf.AArch64.Math64.HypotSearch
import AsIf.Machine.Math64.HypotPublic

/-!
**The bytes of `as_if_hypot_cr` in the image for AArch64 macOS compute the Lean definition**,
for all words.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Hypot

abbrev callees : Callees := [Math64.hypot_guess Calls64.asif_m64_hypot_guess,
  Math64.hypot_search Calls64.asif_m64_hypot_search]

theorem calls {E : Env} {Ab : State → Prop} : ∀ d ∈ callees, A64.Fn₀ E Ab d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact hypot_guess
  · exact hypot_search

end Hypot

lift_program HypotCr (A64.cfg Hypot.callees) Calls64.as_if_hypot_cr 300

open Math64.Hypot in
/-- **The machine code of `as_if_hypot_cr` is right**, for all words. -/
theorem hypot_cr {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.binary' as_if_hypot_cr Calls64.as_if_hypot_cr) := by
  refine A64.fn₀_of HypotCr.prog_eq HypotCr.checks Hypot.calls ?_
  machine_goal [x, y]
  intro a b
  rw [exponent_test]
  refine ⟨fun e => ?_, fun e => (congrArg (cond · _ _) (Bool.or_comm _ _)).trans
    (hypot_special e).symm⟩
  have number := hypot_number e
  intro i d
  refine ⟨fun f => ?_, fun f => ?_⟩
  case refine_1 =>
    refine (number.trans (main_far ?_)).symm
    rwa [far_test]
  have near : (BitVec.ult 26#64 d || b == 0#64) = false := by rwa [far_test]
  have source := number.trans (main_near near)
  obtain ⟨hd, hb⟩ := near_le near
  intro n m
  have hm : m.toNat < 2^53 := digits_lt a
  have hn : n.toNat < 2^53 := digits_lt b
  have m0 : 1 ≤ m.toNat := digits_pos (Nat.lt_of_lt_of_le hb (smaller_le x y))
  have small := sum_small hm hn hd
  have halves := sum_arm (m := m) (n := n) (d := d) hd
  intro h0 l0 k0 c l h r
  change _ = (⟨h ++ (l + k0), r, h >>> 44⟩ : Sradicand) at halves
  change _ = clamp i (asif_m64_hypot_sum m n d).g (pick (asif_m64_hypot_sum m n d)
    (asif_m64_hypot_guess m n d (asif_m64_hypot_sum m n d).g)) at source
  rw [halves] at source small
  replace source : as_if_hypot_cr x y = clamp i (h >>> 44) (pick ⟨h ++ (l + k0), r, h >>> 44⟩
    (asif_m64_hypot_guess m n d (h >>> 44))) := source
  replace small : (h >>> 44).toNat ≤ 1 := small
  refine ⟨⟨m0, hm, hn, hd⟩, ?_⟩
  clear_value h l k0 r
  generalize h >>> 44 = g at source small ⊢
  intro z
  have take {q} := exit_arm (z := q) source
  refine ⟨fun big => ?_, fun big => ⟨small, take (pick_big big)⟩⟩
  intro t
  have ot : t = odd z g := odd_low small
  clear_value t
  refine ⟨fun c => have first := above_below (r := r) ot c; ?_, fun c => ⟨fun s => ⟨fun p =>
      have first := above_even ot s ((even_low_arm r z).symm.trans p); ?_,
        fun p => ⟨small, take (pick_low (above_odd ot c ((even_low_arm r z).symm.trans p)))⟩⟩,
    fun s => ⟨small, take (pick_low (above_apart ot c s))⟩⟩⟩
  all_goals
    intro t'
    have ot' : t' = odd (z + 1#64) g := odd_next small
    clear_value t'
    refine ⟨fun c' => ⟨small, take (pick_next (above_below ot' c'))⟩, fun c' => ?_⟩
    refine ⟨fun s' => ⟨fun p' => ?_, fun p' => ⟨small, ?_⟩⟩,
      fun s' => take (pick_good big first (above_apart ot' c' s'))⟩
    · exact take (pick_good big first (above_odd ot' c'
        (below_false ((even_next_arm r z).symm.trans p'))))
    · exact take (pick_next (above_even ot' s'
        (below_true ((even_next_arm r z).symm.trans p'))))

end AsIf.AArch64.Machine64
