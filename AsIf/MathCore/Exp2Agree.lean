import AsIf.MathCore.Exp2Cells
import AsIf.MathCore.Exp2BinadesLow
import AsIf.MathCore.Exp2BinadesHigh

/-!
For every reduced argument, the unrounded result and the exact polynomial lie on the same
side of every midpoint.
-/

namespace AsIf.Exp2
open Poly Packed Program MathCore EFT EFT.Lane Fused

theorem signed_natAbs (neg : Bool) (n : Nat) : (signed neg n).natAbs = n := by
  unfold signed; split <;> omega

theorem cells_run {u : Run} (h : u ∈ cells ++ binades) :
    u.clear (moments 118 15) = true ∧ u.skip.all (pointOk u) = true := by
  have clear {l : List Run} (h : allClear l = true) : ∀ u ∈ l, u.clear (moments 118 15) = true := by
    simp only [allClear, Sweep.forceMoments_eq] at h
    exact List.all_eq_true.mp h
  have points {l : List Run} (h : pointsOk l = true) : ∀ u ∈ l, u.skip.all (pointOk u) = true :=
    List.all_eq_true.mp h
  rcases List.mem_append.mp h with h | h
  · exact ⟨of_parts (n := 2) (c := 63) (by decide +kernel) (fun i hi => clear (cells_clear i hi)) h,
      of_parts (n := 7) (c := 18) (by decide +kernel) (fun i hi => points (cells_points i hi)) h⟩
  · have split {f : List Run → Bool} (a : ∀ i < 18, f (part binades 1 i) = true)
        (b : ∀ i < 18, f (part binades 1 (18+i)) = true) (i : Nat) (hi : i < 36) :
        f (part binades 1 i) = true := by
      by_cases l : i < 18
      · exact a i l
      · have := b (i-18) (by omega)
        rwa [show 18+(i-18) = i by omega] at this
    have c := split binades_clear_low binades_clear_high
    have p := split binades_points_low binades_points_high
    exact ⟨of_parts (n := 1) (c := 36) (by decide +kernel) (fun i hi => clear (c i hi)) h,
      of_parts (n := 1) (c := 36) (by decide +kernel) (fun i hi => points (p i hi)) h⟩

/-- The registers of the core for a reduced argument in cell `j`. -/
abbrev regs (r : W) (j : Nat) : List W :=
  run program [r, ASIF_EXP2_HI.getD j 0, ASIF_EXP2_LO.getD j 0]

theorem agree_of_far {P V H d z : Int} {D : Nat} (hd : 0 ≤ d) (near : (V - P).natAbs + d < D)
    (far : D ≤ (P - z*H).natAbs) : (z*H < V ∧ z*H + d < P) ∨ (V < z*H ∧ P + d < z*H) := by
  omega

theorem agree_run {u : Run} (hu : u ∈ cells ++ binades) (hj : u.j < 64) (hg : u.g ≤ 149)
    {n : Nat} (hn : n < u.blocks*2^15) {r : W} (fr : finite r) (small : 2*(val r).natAbs ≤ 2^143)
    (e : val r = signed u.neg ((u.m0+n)*2^(149-u.g))) (soft : hardPairs.contains (u.j, r) = false)
    {z : Int} (hz : z % 2 = 1) :
    Agree (eval (line u.j u.neg u.g) (u.m0+n : Nat)) (total (regs r u.j) u.g)
      ((2^(200+8*u.g - half u) : Nat) : Int) ((2^(120+8*u.g) : Nat) : Int) z := by
  obtain ⟨clear, points⟩ := cells_run hu
  by_cases mem : n ∈ u.skip
  · have ok := List.all_eq_true.mp points n mem
    simp only [pointOk, forceWord_eq, forceInt_eq, Bool.and_eq_true, Nat.blt_eq] at ok
    obtain ⟨pos, ok⟩ := ok
    have word : argument u.neg u.g (u.m0+n) = r := by
      unfold argument
      rw [← e]
      refine word_of_store fr fun h => ?_
      have := signed_natAbs u.neg ((u.m0+n)*2^(149-u.g))
      rw [← e, h] at this
      have := Nat.mul_pos pos (Nat.pow_pos (n := 149-u.g) (show 0 < 2 by decide))
      omega
    have count : (program.map width).sum = 83 := by decide +kernel
    rw [word, soft, Bool.false_or, runFast_eq (n := 3) program
      (r := [ASIF_EXP2_LO.getD u.j 0, ASIF_EXP2_HI.getD u.j 0, r]) _ rfl (by decide +kernel)
      (by simp [run_length, count]) (by simp [run_length, count])] at ok
    exact between_sound (by exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)) ok hz
  · have far := Sweep.sweep_sound (moments_of 118 15) clear hn mem hz
    have hh : half u = 24 ∨ half u = 25 := by unfold half; split <;> simp
    rw [Sweep.eval_move, show 129+8*u.g - half u + 71 = 200+8*u.g - half u by omega,
      show (n:Int) + u.m0 = (u.m0+n : Nat) by push_cast; omega] at far
    obtain ⟨-, -, -, near⟩ := near_line hj fr small hg e
    have := agree_of_far (d := ((2^(120+8*u.g) : Nat) : Int)) (Int.natCast_nonneg _) (by exact_mod_cast near)
      (by exact_mod_cast far)
    unfold Agree
    rcases this with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- For a subnormal result, every multiple of the grid is far away. -/
theorem agree_low {j : Nat} (hj : j < 64) {neg : Bool} {m : Nat} (hm : m ≤ 2^10)
    (pos : j = 0 → m ≠ 0) {r : W} (fr : finite r) (small : 2*(val r).natAbs ≤ 2^143)
    (e : val r = signed neg (m*2^132)) (z : Int) :
    let P := eval (line j neg 17) m
    let V := total (regs r j) 17
    let H := ((2^(337 - half (lowRun j neg)) : Nat) : Int)
    (z*H < V ∧ z*H + (2^256 : Nat) < P) ∨ (V < z*H ∧ P + (2^256 : Nat) < z*H) := by
  have all := low_clear (j/8) (by omega)
  simp only [lowClear, Sweep.forceMoments_eq, Sweep.forceNat_eq] at all
  have one := List.all_eq_true.mp (List.all_eq_true.mp all (j%8) (List.mem_range.mpr (by omega))) neg
    (by cases neg <;> decide)
  rw [show 8*(j/8)+j%8 = j by omega] at one
  have hh : half (lowRun j neg) = 24 ∨ half (lowRun j neg) = 25 := by
    unfold half; split <;> simp
  have mem : m ∉ (lowRun j neg).skip := by
    unfold lowRun
    by_cases z : j = 0
    · simp [z, pos z]
    · simp [z]
  have far := Sweep.sweep_sound (z := 2*z+1) (moments_of 118 7) one (show m < 9*2^7 by omega) mem
    (by omega)
  obtain ⟨-, -, -, near⟩ := near_line (g := 17) hj fr small (by decide) e
  refine agree_of_far (D := margin 17) (Int.natCast_nonneg _) (by exact_mod_cast near) ?_
  rw [show 265 - half (lowRun j neg) + 71 = 336 - half (lowRun j neg) by omega] at far
  unfold lowLine at far
  rw [Poly.eval_add] at far
  simp only [eval, Int.mul_zero, Int.add_zero] at far
  rw [show 337 - half (lowRun j neg) = 336 - half (lowRun j neg) + 1 by omega, Nat.pow_succ]
  generalize eval (line j neg 17) m = P at *
  generalize half (lowRun j neg) = a at *
  generalize ha : 2^(336-a) = A at *
  rw [show ((2:Int)^(336-a)) = (A:Int) by rw [← ha]; push_cast; rfl] at far
  rw [show ((A*2 : Nat) : Int) = 2*(A:Int) by push_cast; omega]
  have : (A:Int) + P - (2*z+1)*A = P - z*(2*(A:Int)) := by grind
  rwa [this] at far

end AsIf.Exp2
