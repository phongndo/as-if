import AsIf.X86.Math64.Hypot
import AsIf.X86.Math64.HypotSearch
import AsIf.Machine.Math64.HypotPublic

/-!
**The bytes of `as_if_hypot_cr` in the image for x86-64 Linux compute the Lean definition**,
for all words.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Hypot

abbrev callees : Callees := [Math64.hypot_guess Calls64.asif_m64_hypot_guess,
  Math64.hypot_search Calls64.asif_m64_hypot_search]

theorem calls {E : Env} {Ab : State → Prop} (al : E.base.toNat % 16 = 0) :
    ∀ d ∈ callees, X64.Fn₀ E Ab d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact hypot_guess al
  · exact hypot_search

end Hypot

lift_program HypotCr (X64.cfg Hypot.callees) Calls64.as_if_hypot_cr 300

open Math64.Hypot in
/-- **The machine code of `as_if_hypot_cr` is right**, for all words, if the program is loaded at a
multiple of 16. The callee `asif_m64_hypot_guess` needs `al`: its instruction at 0x5db1,
`vmovapd 0x9400(%rip), %xmm2`, faults for an address that is not aligned. -/
theorem hypot_cr {E : Env} {Ab : State → Prop} (al : E.base.toNat % 16 = 0) :
    X64.Fn₀ E Ab (Math64.binary' as_if_hypot_cr Calls64.as_if_hypot_cr) := by
  refine X64.fn₀_of HypotCr.prog_eq HypotCr.checks (Hypot.calls al) ?_
  machine_goal [x, y]
  intro a b
  refine ⟨fun e => ?_, fun e => ?_⟩
  case refine_2 =>
    have s := hypot_special e
    refine ⟨fun p => ⟨fun q => ?_, fun q => ?_⟩, fun p => ⟨fun q => ?_, fun q => ?_⟩⟩
    all_goals
      rw [s, show (larger x y == _) = _ from q, show (smaller x y == _) = _ from p]
      rfl
  have number := hypot_number e
  intro i j
  refine ⟨fun f => ?_, fun f => ?_⟩
  case refine_2 =>
    refine (number.trans (main_far ?_)).symm
    rw [Bool.and_eq_false_iff, Bool.not_eq_false'] at f
    rw [far_test, Bool.or_eq_true, Bool.not_eq_true']
    exact f.symm
  have near : (BitVec.ult 26#64 (i - j) || b == 0#64) = false := by
    rw [Bool.and_eq_true, Bool.not_eq_true'] at f
    rw [far_test, f.1, f.2]; rfl
  have source := number.trans (main_near near)
  obtain ⟨hd, hb⟩ := near_le near
  intro n m
  have hm : m.toNat < 2^53 := digits_lt a
  have hn : n.toNat < 2^53 := digits_lt b
  have m0 : 1 ≤ m.toNat := digits_pos (Nat.lt_of_lt_of_le hb (smaller_le x y))
  have small := sum_small hm hn hd
  have halves := sum_x86 (m := m) (n := n) (i := i) (j := j) hd
  intro l0 h0 k0 w l h r
  change _ = (⟨h ++ (l + k0), r, h >>> 44⟩ : Sradicand) at halves
  change _ = clamp i (asif_m64_hypot_sum m n (i - j)).g (pick (asif_m64_hypot_sum m n (i - j))
    (asif_m64_hypot_guess m n (i - j) (asif_m64_hypot_sum m n (i - j)).g)) at source
  rw [halves] at source small
  replace source : as_if_hypot_cr x y = clamp i (h >>> 44) (pick ⟨h ++ (l + k0), r, h >>> 44⟩
    (asif_m64_hypot_guess m n (i - j) (h >>> 44))) := source
  replace small : (h >>> 44).toNat ≤ 1 := small
  refine ⟨⟨m0, hm, hn, hd⟩, ?_⟩
  clear_value h l k0 r
  generalize h >>> 44 = g at source small ⊢
  intro z
  have take {q} := exit_x86 (z := q) source
  refine ⟨fun big => ?_, fun big => ⟨small, take (pick_big big)⟩⟩
  intro t
  have ot : t = odd z g := odd_low small
  clear_value t
  refine ⟨fun c => have first := above_below (r := r) ot c; ?_, fun c => ⟨fun s => ⟨fun p =>
      have first := above_even ot s ((even_low_x86 r z).symm.trans p); ?_,
        fun p => ⟨small, take (pick_low (above_odd ot c ((even_low_x86 r z).symm.trans p)))⟩⟩,
    fun s => ⟨small, take (pick_low (above_apart ot c s))⟩⟩⟩
  all_goals
    intro t'
    have ot' : t' = odd (z + 1#64) g := odd_next' small
    clear_value t'
    refine ⟨fun c' => ⟨small, take (pick_next (above_below ot' c'))⟩, fun c' => ?_⟩
    intro v
    refine ⟨fun s' => ⟨fun p' => ?_, fun p' => ⟨small, ?_⟩⟩,
      fun s' => take (pick_good big first (above_apart ot' c' s'))⟩
    · exact take (pick_good big first (above_odd ot' c'
        (below_false ((even_next_x86 _ r z).symm.trans p'))))
    · exact take (pick_next (above_even ot' s'
        (below_true ((even_next_x86 _ r z).symm.trans p'))))

end AsIf.X86.Machine64
