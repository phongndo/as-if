import AsIf.MathCore.Exp10Sweep1
import AsIf.MathCore.Exp10Sweep2
import AsIf.MathCore.Exp10Sweep3
import AsIf.MathCore.Exp10Sweep4
import AsIf.MathCore.Exp10Sweep5
import AsIf.MathCore.Exp10Sweep6
import AsIf.MathCore.Exp10Sweep7
import AsIf.MathCore.Exp10Sweep8
import AsIf.MathCore.Exp10PointsSweep1
import AsIf.MathCore.Exp10PointsSweep2
import AsIf.MathCore.Exp10PointsSweep3
import AsIf.MathCore.Exp10PointsSweep4
import AsIf.MathCore.Exp10PointsSweep5
import AsIf.MathCore.Exp10PointsSweep6
import AsIf.MathCore.Exp10PointsSweep7
import AsIf.MathCore.Exp10PointsSweep8
import AsIf.MathCore.Exp10PointsSweep9
import AsIf.MathCore.Exp10PointsSweep10
import AsIf.MathCore.Exp10PointsSweep11

/-! All runs of `exp10f`, and the run of an input. -/

namespace AsIf.Exp10
open MathCore EFT.Lane AsIf.Exp

/-- The run of the inputs `s/2^g`, as the constant list orders them. -/
def runOf (g : Nat) (neg : Bool) : Run := runs.getD (2*(g-18) + cond neg 1 0) p5

theorem runOf_mem {g : Nat} {neg : Bool} (h : 2*(g-18) + cond neg 1 0 < runs.length) :
    runOf g neg ∈ runs := by
  unfold runOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- The bound `2^(e-1)` of a run, for `e ≥ 0`. -/
def sizeOf (g : Nat) : Nat := 25 - g

theorem runs_fit : ((List.range 33).all fun i => [false, true].all fun neg =>
    let r := runOf (18+i) neg
    decide (2*(18+i-18) + cond neg 1 0 < runs.length) && r.sound && Nat.beq r.g (18+i) &&
    decide (((r.step*2^(20+(18+i)) : Nat) - (base : Int)).natAbs ≤ 2^(19+(18+i))) &&
    Nat.beq r.rel (76 + 21*2^sizeOf (18+i)) &&
    decide (r.lo ≤ cond neg (if i = 0 then -0xb49e35 else -(2^24-1)) (2^23)) &&
    decide (cond neg (-(2^23)+1) (if i = 0 then 0x9a209b else 2^24) ≤ r.hi)) = true := by
  decide +kernel

theorem all_clear : ∀ r ∈ runs, r.part 0 r.count = true := by
  unfold runs
  simp only [List.forall_mem_cons]
  exact ⟨p5_clear, n5_clear, p4_clear, n4_clear, p3_clear, n3_clear, p2_clear, n2_clear, p1_clear,
    n1_clear, p0_clear, n0_clear, pm1_clear, nm1_clear, pm2_clear, nm2_clear, pm3_clear,
    nm3_clear, pm4_clear, nm4_clear, pm5_clear, nm5_clear, pm6_clear, nm6_clear, pm7_clear,
    nm7_clear, pm8_clear, nm8_clear, pm9_clear, nm9_clear, pm10_clear, nm10_clear, pm11_clear,
    nm11_clear, pm12_clear, nm12_clear, pm13_clear, nm13_clear, pm14_clear, nm14_clear,
    pm15_clear, nm15_clear, pm16_clear, nm16_clear, pm17_clear, nm17_clear, pm18_clear,
    nm18_clear, pm19_clear, nm19_clear, pm20_clear, nm20_clear, pm21_clear, nm21_clear,
    pm22_clear, nm22_clear, pm23_clear, nm23_clear, pm24_clear, nm24_clear, pm25_clear,
    nm25_clear, pm26_clear, nm26_clear, pm27_clear, nm27_clear,
    fun _ h => absurd h List.not_mem_nil⟩

theorem all_points : ∀ r ∈ runs, points r 0 r.skip.length = true := by
  unfold runs
  simp only [List.forall_mem_cons]
  exact ⟨p5_points, n5_points, p4_points, n4_points, p3_points, n3_points, p2_points, n2_points,
    p1_points, n1_points, p0_points, n0_points, pm1_points, nm1_points, pm2_points, nm2_points,
    pm3_points, nm3_points, pm4_points, nm4_points, pm5_points, nm5_points, pm6_points,
    nm6_points, pm7_points, nm7_points, pm8_points, nm8_points, pm9_points, nm9_points,
    pm10_points, nm10_points, pm11_points, nm11_points, pm12_points, nm12_points, pm13_points,
    nm13_points, pm14_points, nm14_points, pm15_points, nm15_points, pm16_points, nm16_points,
    pm17_points, nm17_points, pm18_points, nm18_points, pm19_points, nm19_points, pm20_points,
    nm20_points, pm21_points, nm21_points, pm22_points, nm22_points, pm23_points, nm23_points,
    pm24_points, nm24_points, pm25_points, nm25_points, pm26_points, nm26_points, pm27_points,
    nm27_points,
    fun _ h => absurd h List.not_mem_nil⟩

/-- **Every ordinary input lies in a run** whose sweep and points have been checked. -/
theorem locate {g : Nat} {s : Int} (g1 : 18 ≤ g) (g2 : g ≤ 50) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24) (lo : g = 18 → -0xb49e35 ≤ s) (hi : g = 18 → s < 0x9a209b) :
    ∃ r : Run, r.sound = true ∧ r.part 0 r.count = true ∧ points r 0 r.skip.length = true ∧ r.g = g ∧
      ((r.step*2^(20+g) : Nat) - (base : Int)).natAbs ≤ 2^(19+g) ∧ r.rel = 76 + 21*2^sizeOf g ∧
      r.lo ≤ s ∧ s < r.hi := by
  obtain ⟨i, rfl⟩ : ∃ i, g = 18+i := ⟨g-18, by omega⟩
  have h := List.all_eq_true.mp runs_fit i (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp h (decide (s < 0)) (by cases decide (s < 0) <;> decide)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨mem, ok⟩, hg⟩, hs⟩, hr⟩, h1⟩, h2⟩ := h
  refine ⟨_, ok, all_clear _ (runOf_mem mem), all_points _ (runOf_mem mem), hg, hs, hr, Int.le_trans h1 ?_,
    Int.lt_of_lt_of_le ?_ h2⟩
  · by_cases n : s < 0
    · rw [decide_eq_true n, Bool.cond_true]
      split
      · exact lo (by omega)
      · omega
    · rw [decide_eq_false n, Bool.cond_false]; omega
  · by_cases n : s < 0
    · rw [decide_eq_true n, Bool.cond_true]; omega
    · rw [decide_eq_false n, Bool.cond_false]
      split
      · exact hi (by omega)
      · omega

end AsIf.Exp10
