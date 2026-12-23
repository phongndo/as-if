import AsIf.MathCore.NormPdfCover
import AsIf.MathCore.NormPdfSweep1
import AsIf.MathCore.NormPdfSweep2
import AsIf.MathCore.NormPdfSweep3
import AsIf.MathCore.NormPdfSweep4
import AsIf.MathCore.NormPdfSweep5
import AsIf.MathCore.NormPdfSweep6
import AsIf.MathCore.NormPdfSweep7
import AsIf.MathCore.NormPdfSweep8
import AsIf.MathCore.NormPdfSweep9
import AsIf.MathCore.NormPdfSweep10
import AsIf.MathCore.NormPdfSweep11
import AsIf.MathCore.NormPdfSweep12
import AsIf.MathCore.NormPdfSweep13
import AsIf.MathCore.NormPdfSweep14
import AsIf.MathCore.NormPdfSweep15
import AsIf.MathCore.NormPdfSweep16
import AsIf.MathCore.NormPdfSweep17
import AsIf.MathCore.NormPdfSweep18
import AsIf.MathCore.NormPdfSweep19
import AsIf.MathCore.NormPdfSweep20
import AsIf.MathCore.NormPdfSweep21
import AsIf.MathCore.NormPdfSweep22
import AsIf.MathCore.NormPdfSweep23
import AsIf.MathCore.NormPdfSweep24
import AsIf.MathCore.NormPdfSweep25
import AsIf.MathCore.NormPdfSweep26
import AsIf.MathCore.NormPdfSweep27
import AsIf.MathCore.NormPdfSweep28
import AsIf.MathCore.NormPdfSweep29
import AsIf.MathCore.NormPdfSweep30
import AsIf.MathCore.NormPdfSweep31
import AsIf.MathCore.NormPdfSweep32
import AsIf.MathCore.NormPdfSweep33
import AsIf.MathCore.NormPdfSweep34
import AsIf.MathCore.NormPdfSweep35
import AsIf.MathCore.NormPdfSweep36
import AsIf.MathCore.NormPdfSweep37
import AsIf.MathCore.NormPdfPoints1
import AsIf.MathCore.NormPdfPoints2
import AsIf.MathCore.NormPdfPoints3
import AsIf.MathCore.NormPdfPoints4
import AsIf.MathCore.NormPdfPoints5
import AsIf.MathCore.NormPdfPoints6
import AsIf.MathCore.NormPdfPoints7
import AsIf.MathCore.NormPdfPoints8
import AsIf.MathCore.NormPdfPoints9
import AsIf.MathCore.NormPdfPoints10
import AsIf.MathCore.NormPdfPoints11
import AsIf.MathCore.NormPdfPoints12
import AsIf.MathCore.NormPdfPoints13
import AsIf.MathCore.NormPdfPoints14
import AsIf.MathCore.NormPdfPoints15
import AsIf.MathCore.NormPdfPoints16
import AsIf.MathCore.NormPdfPoints17
import AsIf.MathCore.NormPdfPoints18
import AsIf.MathCore.NormPdfPoints19
import AsIf.MathCore.NormPdfPoints20
import AsIf.MathCore.NormPdfPoints21
import AsIf.MathCore.NormPdfPoints22
import AsIf.MathCore.NormPdfPoints23
import AsIf.MathCore.NormPdfPoints24
import AsIf.MathCore.NormPdfPoints25
import AsIf.MathCore.NormPdfPoints26
import AsIf.MathCore.NormPdfPoints27
import AsIf.MathCore.NormPdfPoints28

/-! All runs of `norm_pdf_f`. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r36e0_0bbb_points : points r36e0_0bbb 0 r36e0_0bbb.skip.length = true := (points_join r36e0_0bbb_p0 r36e0_0bbb_p1 rfl rfl)

def runs : List Run := [r20e6_0, r20e6_1, r20e6_2, r20e6_3, r20e6_4, r20e6_5, r20e6_6, r20e6_7, r20e6_8, r20e7_0, r20e7_1, r20e7_2, r20e7_3, r20e7_4, r20e7_5, r20e7_6, r20e7_7, r21e4_0, r21e4_1, r21e4_2, r21e4_3, r21e4_4, r21e4_5, r21e5_0, r21e5_1, r21e5_2, r21e5_3, r21e5_4, r21e5_5, r21e5_6, r22e2_0, r22e2_1, r22e2_2, r22e2_3, r22e2_4, r22e3_0, r22e3_1, r22e3_2, r22e3_3, r22e3_4, r22e3_5, r22e3_6, r23e0_0, r23e0_1, r23e1_0, r23e1_1, r23e1_2, r24e0_0, r24e0_1, r24e0_2, r25e0_0, r25e0_1, r25e0_2, r26e0_0, r26e0_1, r27e0_0, r27e0_1, r28e0_0, r28e0_1, r29e0_0, r29e0_1, r30e0_0, r30e0_1, r31e0_0, r31e0_1, r32e0_0, r32e0_1, r33e0_0, r33e0_1, r34e0_0, r34e0_1, r35e0_0, r35e0_1, r36e0_0a, r36e0_0ba, r36e0_0bba, r36e0_0bbb, r36e0_0bbc, r36e0_0bc, r36e0_0c, r36e0_1, r37e0_0, r37e0_1]

theorem runs_ok : ∀ r ∈ runs, swept r = true ∧ points r 0 r.skip.length = true := by
  simp only [runs, List.forall_mem_cons]
  exact ⟨⟨r20e6_0_swept, r20e6_0_points⟩,
    ⟨r20e6_1_swept, r20e6_1_points⟩,
    ⟨r20e6_2_swept, r20e6_2_points⟩,
    ⟨r20e6_3_swept, r20e6_3_points⟩,
    ⟨r20e6_4_swept, r20e6_4_points⟩,
    ⟨r20e6_5_swept, r20e6_5_points⟩,
    ⟨r20e6_6_swept, r20e6_6_points⟩,
    ⟨r20e6_7_swept, r20e6_7_points⟩,
    ⟨r20e6_8_swept, r20e6_8_points⟩,
    ⟨r20e7_0_swept, r20e7_0_points⟩,
    ⟨r20e7_1_swept, r20e7_1_points⟩,
    ⟨r20e7_2_swept, r20e7_2_points⟩,
    ⟨r20e7_3_swept, r20e7_3_points⟩,
    ⟨r20e7_4_swept, r20e7_4_points⟩,
    ⟨r20e7_5_swept, r20e7_5_points⟩,
    ⟨r20e7_6_swept, r20e7_6_points⟩,
    ⟨r20e7_7_swept, r20e7_7_points⟩,
    ⟨r21e4_0_swept, r21e4_0_points⟩,
    ⟨r21e4_1_swept, r21e4_1_points⟩,
    ⟨r21e4_2_swept, r21e4_2_points⟩,
    ⟨r21e4_3_swept, r21e4_3_points⟩,
    ⟨r21e4_4_swept, r21e4_4_points⟩,
    ⟨r21e4_5_swept, r21e4_5_points⟩,
    ⟨r21e5_0_swept, r21e5_0_points⟩,
    ⟨r21e5_1_swept, r21e5_1_points⟩,
    ⟨r21e5_2_swept, r21e5_2_points⟩,
    ⟨r21e5_3_swept, r21e5_3_points⟩,
    ⟨r21e5_4_swept, r21e5_4_points⟩,
    ⟨r21e5_5_swept, r21e5_5_points⟩,
    ⟨r21e5_6_swept, r21e5_6_points⟩,
    ⟨r22e2_0_swept, r22e2_0_points⟩,
    ⟨r22e2_1_swept, r22e2_1_points⟩,
    ⟨r22e2_2_swept, r22e2_2_points⟩,
    ⟨r22e2_3_swept, r22e2_3_points⟩,
    ⟨r22e2_4_swept, r22e2_4_points⟩,
    ⟨r22e3_0_swept, r22e3_0_points⟩,
    ⟨r22e3_1_swept, r22e3_1_points⟩,
    ⟨r22e3_2_swept, r22e3_2_points⟩,
    ⟨r22e3_3_swept, r22e3_3_points⟩,
    ⟨r22e3_4_swept, r22e3_4_points⟩,
    ⟨r22e3_5_swept, r22e3_5_points⟩,
    ⟨r22e3_6_swept, r22e3_6_points⟩,
    ⟨r23e0_0_swept, r23e0_0_points⟩,
    ⟨r23e0_1_swept, r23e0_1_points⟩,
    ⟨r23e1_0_swept, r23e1_0_points⟩,
    ⟨r23e1_1_swept, r23e1_1_points⟩,
    ⟨r23e1_2_swept, r23e1_2_points⟩,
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
    ⟨r36e0_0a_swept, r36e0_0a_points⟩,
    ⟨r36e0_0ba_swept, r36e0_0ba_points⟩,
    ⟨r36e0_0bba_swept, r36e0_0bba_points⟩,
    ⟨r36e0_0bbb_swept, r36e0_0bbb_points⟩,
    ⟨r36e0_0bbc_swept, r36e0_0bbc_points⟩,
    ⟨r36e0_0bc_swept, r36e0_0bc_points⟩,
    ⟨r36e0_0c_swept, r36e0_0c_points⟩,
    ⟨r36e0_1_swept, r36e0_1_points⟩,
    ⟨r37e0_0_swept, r37e0_0_points⟩,
    ⟨r37e0_1_swept, r37e0_1_points⟩,
    fun _ h => absurd h List.not_mem_nil⟩

theorem runs_cover : coverOk runs = true := by decide +kernel

/-- **Every input of the arithmetic lies in a checked run.** -/
theorem locate {g m : Nat} (g1 : 20 ≤ g) (g2 : g ≤ 37) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (top : g = 20 → m < 0xE80000) : Located g m :=
  located_of runs_ok runs_cover g1 g2 m1 m2 top

end AsIf.NormPdf
