import AsIf.MathCore.RsqrtPick
import AsIf.MathCore.RsqrtRight

/-!
The core of `as_if_rsqrtf_cr` returns the word nearest to `1/sqrt a` for every reduced argument
`a = 2^r*m/2^23` in `[1,4)`. The listed arguments and `a = 1` are evaluated. For the others the
error bounds of `RsqrtNear`, the separation of `RsqrtCells` and the tests of `RsqrtPick` apply.
-/

namespace AsIf.Rsqrt
open MathCore Real32 Model EFT.Lane Grid

/-- The arithmetic, for an argument that `Far` separates from all midpoints. -/
theorem core_far {r m : Nat} (hr : r < 2) (lo : 2^23 ≤ m) (hi : m < 2^24)
    (one : ¬ (r = 0 ∧ m = 2^23)) (far : Far (((2^r*m : Nat) : Rat)/2^23)) : ∃ n, Right r m n := by
  obtain ⟨fa, ta, ra⟩ := unit_spec hr lo hi
  have b1 : 2^23 + 1 ≤ 2^r*m ∧ 2^r*m ≤ 2^25 - 2 := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [Nat.pow_zero, Nat.one_mul]; omega
    · rw [Nat.pow_one]; omega
  have c1 : (2^23 + 1 : Rat) ≤ ((2^r*m : Nat) : Rat) := by exact_mod_cast b1.1
  have c2 : ((2^r*m : Nat) : Rat) ≤ 2^25 - 2 := by
    have : ((2^r*m : Nat) : Rat) ≤ ((2^25 - 2 : Nat) : Rat) := Rat.natCast_le_natCast.mpr b1.2
    rw [show ((2^25 - 2 : Nat) : Rat) = 2^25 - 2 by decide +kernel] at this
    exact this
  have a1 : 1 + 1/2^23 ≤ rv (unit r m) := by rw [ra]; grind
  have a4 : rv (unit r m) ≤ 4 - 1/2^22 := by rw [ra]; grind
  obtain ⟨fs, s0, sn⟩ := seed_near (a := unit r m) (by rw [ta]; omega) (by rw [ta]; omega)
  obtain ⟨f1, p1, n1⟩ := newton_step fa fs (by grind) (by grind) s0 sn (by decide +kernel)
  obtain ⟨f2, p2, n2⟩ := newton_step fa f1 (by grind) (by grind) p1 n1 (by decide +kernel)
  obtain ⟨x, fp, hp, x0, np⟩ := polish_near fa f2 (by grind) (by grind) p2
    (n2.mono (by decide +kernel))
  obtain ⟨n, ey, nlo, nhi, close, Y1, Y2⟩ := polish_word (by grind) a4 fp hp x0 np
  obtain ⟨k, ek, klo, khi, kr⟩ := pick_right fa a1 a4 (by rw [ra]; exact far) nlo nhi np close Y1 Y2
  refine ⟨k, ?_, klo, khi, ?_, ?_⟩
  · unfold core
    rw [ey]
    exact ek
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [show 2*(j+1)-1 = 2*j+1 by omega]
    have h := kr.1
    have e : ((j+1 : Nat) : Rat) = (j:Rat) + 1 := by push_cast; try rfl
    rw [ra, e] at h
    have : ((2^r*m : Nat) : Rat)*((2*(j:Rat)+1)*(2*(j:Rat)+1)) < 2^73 := by grind
    exact_mod_cast this
  · have h := kr.2
    rw [ra] at h
    have : 2^73 < ((2^r*m : Nat) : Rat)*((2*(k:Rat)+1)*(2*(k:Rat)+1)) := by grind
    exact_mod_cast this

/-- **The core is right** for every reduced argument. -/
theorem core_right {r m : Nat} (hr : r < 2) (lo : 2^23 ≤ m) (hi : m < 2^24) : ∃ n, Right r m n := by
  by_cases one : r = 0 ∧ m = 2^23
  · obtain ⟨rfl, rfl⟩ := one
    exact rightAt_sound point_one
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · by_cases l : m ∈ points near0
    · exact rightAt_sound (List.all_eq_true.mp points0 m l)
    · exact core_far hr lo hi one (clear_sound (K := 1) clear0 rfl lo hi l (by decide))
  · by_cases l : m ∈ points near1
    · exact rightAt_sound (List.all_eq_true.mp points1 m l)
    · exact core_far hr lo hi one (clear_sound (K := 2) clear1 rfl lo hi l (by decide))

end AsIf.Rsqrt
