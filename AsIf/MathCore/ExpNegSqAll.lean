import AsIf.MathCore.ExpNegSqCover
import AsIf.MathCore.ExpNegSqSweep1
import AsIf.MathCore.ExpNegSqSweep2
import AsIf.MathCore.ExpNegSqSweep3
import AsIf.MathCore.ExpNegSqSweep4
import AsIf.MathCore.ExpNegSqSweep5
import AsIf.MathCore.ExpNegSqSweep6
import AsIf.MathCore.ExpNegSqSweep7
import AsIf.MathCore.ExpNegSqSweep8
import AsIf.MathCore.ExpNegSqSweep9
import AsIf.MathCore.ExpNegSqSweep10
import AsIf.MathCore.ExpNegSqSweep11
import AsIf.MathCore.ExpNegSqSweep12
import AsIf.MathCore.ExpNegSqSweep13
import AsIf.MathCore.ExpNegSqSweep14
import AsIf.MathCore.ExpNegSqSweep15
import AsIf.MathCore.ExpNegSqSweep16
import AsIf.MathCore.ExpNegSqSweep17
import AsIf.MathCore.ExpNegSqSweep18
import AsIf.MathCore.ExpNegSqSweep19
import AsIf.MathCore.ExpNegSqSweep20
import AsIf.MathCore.ExpNegSqSweep21
import AsIf.MathCore.ExpNegSqSweep22
import AsIf.MathCore.ExpNegSqSweep23
import AsIf.MathCore.ExpNegSqSweep24
import AsIf.MathCore.ExpNegSqSweep25
import AsIf.MathCore.ExpNegSqSweep26
import AsIf.MathCore.ExpNegSqSweep27
import AsIf.MathCore.ExpNegSqSweep28
import AsIf.MathCore.ExpNegSqSweep29
import AsIf.MathCore.ExpNegSqSweep30
import AsIf.MathCore.ExpNegSqSweep31
import AsIf.MathCore.ExpNegSqSweep32
import AsIf.MathCore.ExpNegSqSweep33
import AsIf.MathCore.ExpNegSqSweep34
import AsIf.MathCore.ExpNegSqSweep35
import AsIf.MathCore.ExpNegSqSweep36
import AsIf.MathCore.ExpNegSqPoints1
import AsIf.MathCore.ExpNegSqPoints2
import AsIf.MathCore.ExpNegSqPoints3
import AsIf.MathCore.ExpNegSqPoints4
import AsIf.MathCore.ExpNegSqPoints5
import AsIf.MathCore.ExpNegSqPoints6
import AsIf.MathCore.ExpNegSqPoints7
import AsIf.MathCore.ExpNegSqPoints8
import AsIf.MathCore.ExpNegSqPoints9
import AsIf.MathCore.ExpNegSqPoints10
import AsIf.MathCore.ExpNegSqPoints11
import AsIf.MathCore.ExpNegSqPoints12
import AsIf.MathCore.ExpNegSqPoints13
import AsIf.MathCore.ExpNegSqPoints14
import AsIf.MathCore.ExpNegSqPoints15
import AsIf.MathCore.ExpNegSqPoints16
import AsIf.MathCore.ExpNegSqPoints17
import AsIf.MathCore.ExpNegSqPoints18
import AsIf.MathCore.ExpNegSqPoints19
import AsIf.MathCore.ExpNegSqPoints20
import AsIf.MathCore.ExpNegSqPoints21
import AsIf.MathCore.ExpNegSqPoints22
import AsIf.MathCore.ExpNegSqPoints23
import AsIf.MathCore.ExpNegSqPoints24

/-! All runs of `exp_neg_sqf`. -/

namespace AsIf.ExpNegSq
set_option maxRecDepth 100000
set_option Elab.async false


def runs : List Run := [r20e7_0, r20e7_1, r20e7_2, r20e7_3, r20e7_4, r20e7_5, r20e7_6, r20e7_7, r21e5_0, r21e5_1, r21e5_2, r21e5_3, r21e5_4, r21e5_5, r21e5_6, r21e6_0, r21e6_1, r21e6_2, r21e6_3, r21e6_4, r21e6_5, r21e6_6, r21e6_7, r21e6_8, r22e3_0, r22e3_1, r22e3_2, r22e3_3, r22e3_4, r22e4_0, r22e4_1, r22e4_2, r22e4_3, r22e4_4, r22e4_5, r22e4_6, r23e1_0, r23e1_1, r23e2_0, r23e2_1, r23e2_2, r23e2_3, r23e2_4, r24e0_0, r24e0_1, r24e0_2, r25e0_0, r25e0_1, r25e0_2, r26e0_0, r26e0_1, r27e0_0, r27e0_1, r28e0_0, r28e0_1, r29e0_0, r29e0_1, r30e0_0, r30e0_1, r31e0_0, r31e0_1, r32e0_0, r32e0_1, r33e0_0, r33e0_1, r34e0_0, r34e0_1, r35e0_0, r35e0_1, r36e0_0, r36e0_1]

theorem runs_ok : ∀ r ∈ runs, r.swept = true ∧ r.points 0 r.skip.length = true := by
  simp only [runs, List.forall_mem_cons]
  exact ⟨⟨r20e7_0_swept, r20e7_0_points⟩,
    ⟨r20e7_1_swept, r20e7_1_points⟩,
    ⟨r20e7_2_swept, r20e7_2_points⟩,
    ⟨r20e7_3_swept, r20e7_3_points⟩,
    ⟨r20e7_4_swept, r20e7_4_points⟩,
    ⟨r20e7_5_swept, r20e7_5_points⟩,
    ⟨r20e7_6_swept, r20e7_6_points⟩,
    ⟨r20e7_7_swept, r20e7_7_points⟩,
    ⟨r21e5_0_swept, r21e5_0_points⟩,
    ⟨r21e5_1_swept, r21e5_1_points⟩,
    ⟨r21e5_2_swept, r21e5_2_points⟩,
    ⟨r21e5_3_swept, r21e5_3_points⟩,
    ⟨r21e5_4_swept, r21e5_4_points⟩,
    ⟨r21e5_5_swept, r21e5_5_points⟩,
    ⟨r21e5_6_swept, r21e5_6_points⟩,
    ⟨r21e6_0_swept, r21e6_0_points⟩,
    ⟨r21e6_1_swept, r21e6_1_points⟩,
    ⟨r21e6_2_swept, r21e6_2_points⟩,
    ⟨r21e6_3_swept, r21e6_3_points⟩,
    ⟨r21e6_4_swept, r21e6_4_points⟩,
    ⟨r21e6_5_swept, r21e6_5_points⟩,
    ⟨r21e6_6_swept, r21e6_6_points⟩,
    ⟨r21e6_7_swept, r21e6_7_points⟩,
    ⟨r21e6_8_swept, r21e6_8_points⟩,
    ⟨r22e3_0_swept, r22e3_0_points⟩,
    ⟨r22e3_1_swept, r22e3_1_points⟩,
    ⟨r22e3_2_swept, r22e3_2_points⟩,
    ⟨r22e3_3_swept, r22e3_3_points⟩,
    ⟨r22e3_4_swept, r22e3_4_points⟩,
    ⟨r22e4_0_swept, r22e4_0_points⟩,
    ⟨r22e4_1_swept, r22e4_1_points⟩,
    ⟨r22e4_2_swept, r22e4_2_points⟩,
    ⟨r22e4_3_swept, r22e4_3_points⟩,
    ⟨r22e4_4_swept, r22e4_4_points⟩,
    ⟨r22e4_5_swept, r22e4_5_points⟩,
    ⟨r22e4_6_swept, r22e4_6_points⟩,
    ⟨r23e1_0_swept, r23e1_0_points⟩,
    ⟨r23e1_1_swept, r23e1_1_points⟩,
    ⟨r23e2_0_swept, r23e2_0_points⟩,
    ⟨r23e2_1_swept, r23e2_1_points⟩,
    ⟨r23e2_2_swept, r23e2_2_points⟩,
    ⟨r23e2_3_swept, r23e2_3_points⟩,
    ⟨r23e2_4_swept, r23e2_4_points⟩,
    ⟨r24e0_0_swept, r24e0_0_points⟩,
    ⟨r24e0_1_swept, r24e0_1_points⟩,
    ⟨r24e0_2_swept, r24e0_2_points⟩,
    ⟨r25e0_0_swept, r25e0_0_points⟩,
    ⟨r25e0_1_swept, r25e0_1_points⟩,
    ⟨r25e0_2_swept, r25e0_2_points⟩,
    ⟨r26e0_0_swept, r26e0_0_points⟩,
    ⟨r26e0_1_swept, r26e0_1_points⟩,
    ⟨r27e0_0_swept, r27e0_0_points⟩,
    ⟨r27e0_1_swept, r27e0_1_points⟩,
    ⟨r28e0_0_swept, r28e0_0_points⟩,
    ⟨r28e0_1_swept, r28e0_1_points⟩,
    ⟨r29e0_0_swept, r29e0_0_points⟩,
    ⟨r29e0_1_swept, r29e0_1_points⟩,
    ⟨r30e0_0_swept, r30e0_0_points⟩,
    ⟨r30e0_1_swept, r30e0_1_points⟩,
    ⟨r31e0_0_swept, r31e0_0_points⟩,
    ⟨r31e0_1_swept, r31e0_1_points⟩,
    ⟨r32e0_0_swept, r32e0_0_points⟩,
    ⟨r32e0_1_swept, r32e0_1_points⟩,
    ⟨r33e0_0_swept, r33e0_0_points⟩,
    ⟨r33e0_1_swept, r33e0_1_points⟩,
    ⟨r34e0_0_swept, r34e0_0_points⟩,
    ⟨r34e0_1_swept, r34e0_1_points⟩,
    ⟨r35e0_0_swept, r35e0_0_points⟩,
    ⟨r35e0_1_swept, r35e0_1_points⟩,
    ⟨r36e0_0_swept, r36e0_0_points⟩,
    ⟨r36e0_1_swept, r36e0_1_points⟩,
    fun _ h => absurd h List.not_mem_nil⟩

theorem runs_cover : coverOk runs = true := by decide +kernel

/-- **Every input of the arithmetic lies in a checked run.** -/
theorem locate {g m : Nat} (g1 : 20 ≤ g) (g2 : g ≤ 36) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (top : g = 20 → m < 0xA33333) : Located g m :=
  located_of runs_ok runs_cover g1 g2 m1 m2 top

end AsIf.ExpNegSq
