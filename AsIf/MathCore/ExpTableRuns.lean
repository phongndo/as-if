import AsIf.MathCore.ExpGridSweep1
import AsIf.MathCore.ExpGridSweep2
import AsIf.MathCore.ExpGridSweep3
import AsIf.MathCore.ExpGridSweep4
import AsIf.MathCore.ExpGridSweep5
import AsIf.MathCore.ExpGridSweep6
import AsIf.MathCore.ExpGridSweep7
import AsIf.MathCore.ExpPointsSweep1
import AsIf.MathCore.ExpPointsSweep2
import AsIf.MathCore.ExpPointsSweep3
import AsIf.MathCore.ExpPointsSweep4
import AsIf.MathCore.ExpPointsSweep5
import AsIf.MathCore.ExpPointsSweep6
import AsIf.MathCore.ExpPointsSweep7
import AsIf.MathCore.ExpPointsSweep8
import AsIf.MathCore.ExpPointsSweep9
import AsIf.MathCore.ExpPointsSweep10

/-! All runs of `expf`, and the run of an input. -/

namespace AsIf.Exp
open MathCore EFT.Lane

/-- The run of the inputs `s/2^g`, as the constant list orders them. -/
def runOf (g : Nat) (neg : Bool) : Run := expRuns.getD (2*(g-17) + cond neg 1 0) p6

theorem runOf_mem {g : Nat} {neg : Bool} (h : 2*(g-17) + cond neg 1 0 < expRuns.length) :
    runOf g neg ∈ expRuns := by
  unfold runOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- The bound `2^e` of a run, for `e ≥ 0`. -/
def sizeOf (g : Nat) : Nat := 24 - g

theorem runs_fit : ((List.range 32).all fun i => [false, true].all fun neg =>
    let r := runOf (17+i) neg
    decide (2*(17+i-17) + cond neg 1 0 < expRuns.length) && r.sound && Nat.beq r.g (17+i) && Nat.beq r.step (2^(80-(17+i))) &&
    Nat.beq r.rel (76 + 21*2^sizeOf (17+i)) &&
    decide (r.lo ≤ cond neg (if i = 0 then -13631487 else -(2^24-1)) (2^23)) &&
    decide (cond neg (if i = 31 then -(2^23) else -(2^23)+1) (if i = 0 then 0xb17218 else 2^24) ≤
      r.hi)) = true := by
  decide +kernel

theorem all_clear : ∀ r ∈ expRuns, r.part 0 r.count = true := by
  unfold expRuns
  simp only [List.forall_mem_cons]
  exact ⟨p6_clear, n6_clear, p5_clear, n5_clear, p4_clear, n4_clear, p3_clear, n3_clear, p2_clear,
    n2_clear, p1_clear, n1_clear, p0_clear, n0_clear, pm1_clear, nm1_clear, pm2_clear, nm2_clear,
    pm3_clear, nm3_clear, pm4_clear, nm4_clear, pm5_clear, nm5_clear, pm6_clear, nm6_clear,
    pm7_clear, nm7_clear, pm8_clear, nm8_clear, pm9_clear, nm9_clear, pm10_clear, nm10_clear,
    pm11_clear, nm11_clear, pm12_clear, nm12_clear, pm13_clear, nm13_clear, pm14_clear,
    nm14_clear, pm15_clear, nm15_clear, pm16_clear, nm16_clear, pm17_clear, nm17_clear,
    pm18_clear, nm18_clear, pm19_clear, nm19_clear, pm20_clear, nm20_clear, pm21_clear,
    nm21_clear, pm22_clear, nm22_clear, pm23_clear, nm23_clear, pm24_clear, nm24_clear,
    pm25_clear, nm25_clear,
    fun _ h => absurd h List.not_mem_nil⟩

theorem all_points : ∀ r ∈ expRuns, r.points 0 r.skip.length = true := by
  unfold expRuns
  simp only [List.forall_mem_cons]
  exact ⟨p6_points, n6_points, p5_points, n5_points, p4_points, n4_points, p3_points, n3_points,
    p2_points, n2_points, p1_points, n1_points, p0_points, n0_points, pm1_points, nm1_points,
    pm2_points, nm2_points, pm3_points, nm3_points, pm4_points, nm4_points, pm5_points,
    nm5_points, pm6_points, nm6_points, pm7_points, nm7_points, pm8_points, nm8_points,
    pm9_points, nm9_points, pm10_points, nm10_points, pm11_points, nm11_points, pm12_points,
    nm12_points, pm13_points, nm13_points, pm14_points, nm14_points, pm15_points, nm15_points,
    pm16_points, nm16_points, pm17_points, nm17_points, pm18_points, nm18_points, pm19_points,
    nm19_points, pm20_points, nm20_points, pm21_points, nm21_points, pm22_points, nm22_points,
    pm23_points, nm23_points, pm24_points, nm24_points, pm25_points, nm25_points,
    fun _ h => absurd h List.not_mem_nil⟩

/-- **Every ordinary input lies in a run** whose sweep and points have been checked. -/
theorem locate {g : Nat} {s : Int} (g1 : 16 ≤ g) (g2 : g ≤ 48) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24) (lo : -104*2^149 < s*2^(149-g)) (hi : s*2^(149-g) < 0xb17218*2^132)
    (edge : ¬(g = 48 ∧ s = -2^23)) :
    ∃ r : Run, r.sound = true ∧ r.part 0 r.count = true ∧ r.points 0 r.skip.length = true ∧ r.g = g ∧
      r.step = 2^(80-g) ∧ r.rel = 76 + 21*2^sizeOf g ∧ r.lo ≤ s ∧ s < r.hi ∧ 17 ≤ g := by
  have g17 : 17 ≤ g := by
    apply Nat.le_of_not_lt; intro lt
    have : g = 16 := by omega
    subst this
    omega
  obtain ⟨i, rfl⟩ : ∃ i, g = 17+i := ⟨g-17, by omega⟩
  have i32 : i < 32 := by omega
  have h := List.all_eq_true.mp runs_fit i (List.mem_range.mpr i32)
  have h := List.all_eq_true.mp h (decide (s < 0)) (by cases decide (s < 0) <;> decide)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨mem, ok⟩, hg⟩, hs⟩, hr⟩, h1⟩, h2⟩ := h
  refine ⟨_, ok, all_clear _ (runOf_mem mem), all_points _ (runOf_mem mem), hg, hs, hr, Int.le_trans h1 ?_,
    Int.lt_of_lt_of_le ?_ h2, g17⟩
  · by_cases n : s < 0
    · rw [decide_eq_true n, Bool.cond_true]
      split
      · subst i; omega
      · omega
    · rw [decide_eq_false n, Bool.cond_false]; omega
  · by_cases n : s < 0
    · rw [decide_eq_true n, Bool.cond_true]
      split
      · subst i; omega
      · omega
    · rw [decide_eq_false n, Bool.cond_false]
      split
      · subst i; omega
      · omega

end AsIf.Exp
