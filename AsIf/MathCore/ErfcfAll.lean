import AsIf.MathCore.ErfcfSweep1
import AsIf.MathCore.ErfcfSweep2
import AsIf.MathCore.ErfcfSweep3
import AsIf.MathCore.ErfcfSweep4
import AsIf.MathCore.ErfcfSweep5
import AsIf.MathCore.ErfcfSweep6
import AsIf.MathCore.ErfcfSweep7
import AsIf.MathCore.ErfcfSweep8
import AsIf.MathCore.ErfcfSweep9
import AsIf.MathCore.ErfcfSweep10
import AsIf.MathCore.ErfcfSweep11
import AsIf.MathCore.ErfcfSweep12
import AsIf.MathCore.ErfcfSweep13
import AsIf.MathCore.ErfcfSweep14
import AsIf.MathCore.ErfcfSweep15
import AsIf.MathCore.ErfcfSweep16
import AsIf.MathCore.ErfcfSweep17
import AsIf.MathCore.ErfcfSweep18
import AsIf.MathCore.ErfcfSweep19
import AsIf.MathCore.ErfcfSweep20
import AsIf.MathCore.ErfcfSweep21
import AsIf.MathCore.ErfcfSweep22
import AsIf.MathCore.ErfcfSweep23
import AsIf.MathCore.ErfcfSweep24
import AsIf.MathCore.ErfcfSweep25
import AsIf.MathCore.ErfcfSweep26
import AsIf.MathCore.ErfcfSweep27
import AsIf.MathCore.ErfcfSweep28
import AsIf.MathCore.ErfcfSweep29
import AsIf.MathCore.ErfcfPoints1
import AsIf.MathCore.ErfcfPoints2
import AsIf.MathCore.ErfcfPoints3
import AsIf.MathCore.ErfcfPoints4
import AsIf.MathCore.ErfcfPoints5

/-! The checks of the sweeps and of the listed inputs of `erfcf`. -/

namespace AsIf.Erfc
set_option exponentiation.threshold 20000
set_option maxRecDepth 100000

/-- The polynomials of the segments have values up to 2. -/
theorem seg_big : ∀ s ≤ 6, (Erf.reach (1/4) Erf.wordErr (Erf.segT s)).2.1 ≤ 2 := by decide +kernel

theorem head_clear_m101 : HeadClear true 101 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m101_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m102 : HeadClear true 102 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m102_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m103 : HeadClear true 103 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m103_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m104 : HeadClear true 104 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m104_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m105 : HeadClear true 105 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m105_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m106 : HeadClear true 106 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m106_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m107 : HeadClear true 107 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m107_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m108 : HeadClear true 108 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m108_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m109 : HeadClear true 109 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m109_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m110 : HeadClear true 110 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m110_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m111 : HeadClear true 111 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m111_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m112 : HeadClear true 112 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m112_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m113 : HeadClear true 113 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m113_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m114 : HeadClear true 114 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m114_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m115 : HeadClear true 115 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m115_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m116 : HeadClear true 116 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m116_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m117 : HeadClear true 117 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m117_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m118 : HeadClear true 118 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m118_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m119 : HeadClear true 119 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m119_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m120 : HeadClear true 120 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m120_0
      | j+1, h => absurd h (by omega))

theorem head_clear_m121 : HeadClear true 121 := head_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m121_0
      | 1, _ => head_part_m121_1
      | j+2, h => absurd h (by omega))

theorem head_clear_m122 : HeadClear true 122 := head_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m122_0
      | 1, _ => head_part_m122_1
      | j+2, h => absurd h (by omega))

theorem head_clear_m123 : HeadClear true 123 := head_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m123_0
      | 1, _ => head_part_m123_1
      | j+2, h => absurd h (by omega))

theorem head_clear_m124 : HeadClear true 124 := head_join 3 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m124_0
      | 1, _ => head_part_m124_1
      | 2, _ => head_part_m124_2
      | j+3, h => absurd h (by omega))

theorem head_clear_m125 : HeadClear true 125 := head_join 3 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_m125_0
      | 1, _ => head_part_m125_1
      | 2, _ => head_part_m125_2
      | j+3, h => absurd h (by omega))

theorem head_clear_p101 : HeadClear false 101 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p101_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p102 : HeadClear false 102 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p102_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p103 : HeadClear false 103 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p103_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p104 : HeadClear false 104 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p104_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p105 : HeadClear false 105 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p105_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p106 : HeadClear false 106 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p106_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p107 : HeadClear false 107 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p107_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p108 : HeadClear false 108 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p108_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p109 : HeadClear false 109 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p109_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p110 : HeadClear false 110 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p110_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p111 : HeadClear false 111 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p111_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p112 : HeadClear false 112 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p112_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p113 : HeadClear false 113 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p113_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p114 : HeadClear false 114 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p114_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p115 : HeadClear false 115 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p115_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p116 : HeadClear false 116 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p116_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p117 : HeadClear false 117 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p117_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p118 : HeadClear false 118 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p118_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p119 : HeadClear false 119 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p119_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p120 : HeadClear false 120 := head_join 1 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p120_0
      | j+1, h => absurd h (by omega))

theorem head_clear_p121 : HeadClear false 121 := head_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p121_0
      | 1, _ => head_part_p121_1
      | j+2, h => absurd h (by omega))

theorem head_clear_p122 : HeadClear false 122 := head_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p122_0
      | 1, _ => head_part_p122_1
      | j+2, h => absurd h (by omega))

theorem head_clear_p123 : HeadClear false 123 := head_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p123_0
      | 1, _ => head_part_p123_1
      | j+2, h => absurd h (by omega))

theorem head_clear_p124 : HeadClear false 124 := head_join 3 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p124_0
      | 1, _ => head_part_p124_1
      | 2, _ => head_part_p124_2
      | j+3, h => absurd h (by omega))

theorem head_clear_p125 : HeadClear false 125 := head_join 6 (by decide) (by decide +kernel) (fun
      | 0, _ => head_part_p125_0
      | 1, _ => head_part_p125_1
      | 2, _ => head_part_p125_2
      | 3, _ => head_part_p125_3
      | 4, _ => head_part_p125_4
      | 5, _ => head_part_p125_5
      | j+6, h => absurd h (by omega))

theorem head_clears : ∀ neg : Bool, ∀ k ∈ [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125], HeadClear neg k := by
  intro neg
  cases neg <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  · exact ⟨head_clear_p101, head_clear_p102, head_clear_p103, head_clear_p104, head_clear_p105, head_clear_p106,
    head_clear_p107, head_clear_p108, head_clear_p109, head_clear_p110, head_clear_p111, head_clear_p112,
    head_clear_p113, head_clear_p114, head_clear_p115, head_clear_p116, head_clear_p117, head_clear_p118,
    head_clear_p119, head_clear_p120, head_clear_p121, head_clear_p122, head_clear_p123, head_clear_p124,
    head_clear_p125⟩
  · exact ⟨head_clear_m101, head_clear_m102, head_clear_m103, head_clear_m104, head_clear_m105, head_clear_m106,
    head_clear_m107, head_clear_m108, head_clear_m109, head_clear_m110, head_clear_m111, head_clear_m112,
    head_clear_m113, head_clear_m114, head_clear_m115, head_clear_m116, head_clear_m117, head_clear_m118,
    head_clear_m119, head_clear_m120, head_clear_m121, head_clear_m122, head_clear_m123, head_clear_m124,
    head_clear_m125⟩

theorem head_runs : ∀ neg : Bool, ∀ k ∈ [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125], headRuns neg k = true := by
  intro neg
  cases neg <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  · exact ⟨head_runs_p101, head_runs_p102, head_runs_p103, head_runs_p104, head_runs_p105, head_runs_p106,
    head_runs_p107, head_runs_p108, head_runs_p109, head_runs_p110, head_runs_p111, head_runs_p112,
    head_runs_p113, head_runs_p114, head_runs_p115, head_runs_p116, head_runs_p117, head_runs_p118,
    head_runs_p119, head_runs_p120, head_runs_p121, head_runs_p122, head_runs_p123, head_runs_p124,
    head_runs_p125⟩
  · exact ⟨head_runs_m101, head_runs_m102, head_runs_m103, head_runs_m104, head_runs_m105, head_runs_m106,
    head_runs_m107, head_runs_m108, head_runs_m109, head_runs_m110, head_runs_m111, head_runs_m112,
    head_runs_m113, head_runs_m114, head_runs_m115, head_runs_m116, head_runs_m117, head_runs_m118,
    head_runs_m119, head_runs_m120, head_runs_m121, head_runs_m122, head_runs_m123, head_runs_m124,
    head_runs_m125⟩

theorem seg_clear_m0 : SegClear true 0 := seg_join 8 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_m0_0
      | 1, _ => seg_part_m0_1
      | 2, _ => seg_part_m0_2
      | 3, _ => seg_part_m0_3
      | 4, _ => seg_part_m0_4
      | 5, _ => seg_part_m0_5
      | 6, _ => seg_part_m0_6
      | 7, _ => seg_part_m0_7
      | j+8, h => absurd h (by omega))

theorem seg_clear_m1 : SegClear true 1 := seg_join 4 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_m1_0
      | 1, _ => seg_part_m1_1
      | 2, _ => seg_part_m1_2
      | 3, _ => seg_part_m1_3
      | j+4, h => absurd h (by omega))

theorem seg_clear_m2 : SegClear true 2 := seg_join 4 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_m2_0
      | 1, _ => seg_part_m2_1
      | 2, _ => seg_part_m2_2
      | 3, _ => seg_part_m2_3
      | j+4, h => absurd h (by omega))

theorem seg_clear_m3 : SegClear true 3 := seg_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_m3_0
      | 1, _ => seg_part_m3_1
      | j+2, h => absurd h (by omega))

theorem seg_clear_m4 : SegClear true 4 := seg_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_m4_0
      | 1, _ => seg_part_m4_1
      | j+2, h => absurd h (by omega))

theorem seg_clear_m5 : SegClear true 5 := seg_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_m5_0
      | 1, _ => seg_part_m5_1
      | j+2, h => absurd h (by omega))

theorem seg_clear_m6 : SegClear true 6 := seg_join 2 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_m6_0
      | 1, _ => seg_part_m6_1
      | j+2, h => absurd h (by omega))

theorem seg_clear_p0 : SegClear false 0 := seg_join 9 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_p0_0
      | 1, _ => seg_part_p0_1
      | 2, _ => seg_part_p0_2
      | 3, _ => seg_part_p0_3
      | 4, _ => seg_part_p0_4
      | 5, _ => seg_part_p0_5
      | 6, _ => seg_part_p0_6
      | 7, _ => seg_part_p0_7
      | 8, _ => seg_part_p0_8
      | j+9, h => absurd h (by omega))

theorem seg_clear_p1 : SegClear false 1 := seg_join 5 (by decide) (by decide +kernel) (fun
      | 0, _ => seg_part_p1_0
      | 1, _ => seg_part_p1_1
      | 2, _ => seg_part_p1_2
      | 3, _ => seg_part_p1_3
      | 4, _ => seg_part_p1_4
      | j+5, h => absurd h (by omega))

theorem seg_clears : ∀ neg : Bool, ∀ s ≤ 6, (neg = true ∨ s ≤ 1) → SegClear neg s
  | true, 0, _, _ => seg_clear_m0
  | true, 1, _, _ => seg_clear_m1
  | true, 2, _, _ => seg_clear_m2
  | true, 3, _, _ => seg_clear_m3
  | true, 4, _, _ => seg_clear_m4
  | true, 5, _, _ => seg_clear_m5
  | true, 6, _, _ => seg_clear_m6
  | false, 0, _, _ => seg_clear_p0
  | false, 1, _, _ => seg_clear_p1
  | true, s+7, h, _ => absurd h (by omega)
  | false, s+2, _, h => by rcases h with h | h; exact Bool.noConfusion h; omega

theorem seg_runs : ∀ neg : Bool, ∀ s ≤ 6, (neg = true ∨ s ≤ 1) → segRuns neg s = true
  | true, 0, _, _ => seg_runs_m0
  | true, 1, _, _ => seg_runs_m1
  | true, 2, _, _ => seg_runs_m2
  | true, 3, _, _ => seg_runs_m3
  | true, 4, _, _ => seg_runs_m4
  | true, 5, _, _ => seg_runs_m5
  | true, 6, _, _ => seg_runs_m6
  | false, 0, _, _ => seg_runs_p0
  | false, 1, _, _ => seg_runs_p1
  | true, s+7, h, _ => absurd h (by omega)
  | false, s+2, _, h => by rcases h with h | h; exact Bool.noConfusion h; omega

theorem tail_clears : ∀ k < 49, tailClear k = true
  | 0, _ => tail_clear0
  | 1, _ => tail_clear1
  | 2, _ => tail_clear2
  | 3, _ => tail_clear3
  | 4, _ => tail_clear4
  | 5, _ => tail_clear5
  | 6, _ => tail_clear6
  | 7, _ => tail_clear7
  | 8, _ => tail_clear8
  | 9, _ => tail_clear9
  | 10, _ => tail_clear10
  | 11, _ => tail_clear11
  | 12, _ => tail_clear12
  | 13, _ => tail_clear13
  | 14, _ => tail_clear14
  | 15, _ => tail_clear15
  | 16, _ => tail_clear16
  | 17, _ => tail_clear17
  | 18, _ => tail_clear18
  | 19, _ => tail_clear19
  | 20, _ => tail_clear20
  | 21, _ => tail_clear21
  | 22, _ => tail_clear22
  | 23, _ => tail_clear23
  | 24, _ => tail_clear24
  | 25, _ => tail_clear25
  | 26, _ => tail_clear26
  | 27, _ => tail_clear27
  | 28, _ => tail_clear28
  | 29, _ => tail_clear29
  | 30, _ => tail_clear30
  | 31, _ => tail_clear31
  | 32, _ => tail_clear32
  | 33, _ => tail_clear33
  | 34, _ => tail_clear34
  | 35, _ => tail_clear35
  | 36, _ => tail_clear36
  | 37, _ => tail_clear37
  | 38, _ => tail_clear38
  | 39, _ => tail_clear39
  | 40, _ => tail_clear40
  | 41, _ => tail_clear41
  | 42, _ => tail_clear42
  | 43, _ => tail_clear43
  | 44, _ => tail_clear44
  | 45, _ => tail_clear45
  | 46, _ => tail_clear46
  | 47, _ => tail_clear47
  | 48, _ => tail_clear48
  | k+49, h => absurd h (by omega)

theorem tail_runs : ∀ k < 49, tailRuns k = true
  | 0, _ => tail_runs0
  | 1, _ => tail_runs1
  | 2, _ => tail_runs2
  | 3, _ => tail_runs3
  | 4, _ => tail_runs4
  | 5, _ => tail_runs5
  | 6, _ => tail_runs6
  | 7, _ => tail_runs7
  | 8, _ => tail_runs8
  | 9, _ => tail_runs9
  | 10, _ => tail_runs10
  | 11, _ => tail_runs11
  | 12, _ => tail_runs12
  | 13, _ => tail_runs13
  | 14, _ => tail_runs14
  | 15, _ => tail_runs15
  | 16, _ => tail_runs16
  | 17, _ => tail_runs17
  | 18, _ => tail_runs18
  | 19, _ => tail_runs19
  | 20, _ => tail_runs20
  | 21, _ => tail_runs21
  | 22, _ => tail_runs22
  | 23, _ => tail_runs23
  | 24, _ => tail_runs24
  | 25, _ => tail_runs25
  | 26, _ => tail_runs26
  | 27, _ => tail_runs27
  | 28, _ => tail_runs28
  | 29, _ => tail_runs29
  | 30, _ => tail_runs30
  | 31, _ => tail_runs31
  | 32, _ => tail_runs32
  | 33, _ => tail_runs33
  | 34, _ => tail_runs34
  | 35, _ => tail_runs35
  | 36, _ => tail_runs36
  | 37, _ => tail_runs37
  | 38, _ => tail_runs38
  | 39, _ => tail_runs39
  | 40, _ => tail_runs40
  | 41, _ => tail_runs41
  | 42, _ => tail_runs42
  | 43, _ => tail_runs43
  | 44, _ => tail_runs44
  | 45, _ => tail_runs45
  | 46, _ => tail_runs46
  | 47, _ => tail_runs47
  | 48, _ => tail_runs48
  | k+49, h => absurd h (by omega)

end AsIf.Erfc
