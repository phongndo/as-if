import AsIfReal.LgammaEnd
import AsIf.MathCore.LgammaHigh1
import AsIf.MathCore.LgammaHigh2
import AsIf.MathCore.LgammaHigh3
import AsIf.MathCore.LgammaHigh4
import AsIf.MathCore.LgammaHigh5
import AsIf.MathCore.LgammaHigh6
import AsIf.MathCore.LgammaHigh7
import AsIf.MathCore.LgammaHigh8
import AsIf.MathCore.LgammaHigh9
import AsIf.MathCore.LgammaHigh10
import AsIf.MathCore.LgammaHigh11
import AsIf.MathCore.LgammaHigh12
import AsIf.MathCore.LgammaHigh13
import AsIf.MathCore.LgammaHigh14
import AsIf.MathCore.LgammaHigh15
import AsIf.MathCore.LgammaHigh16
import AsIf.MathCore.LgammaHigh17
import AsIf.MathCore.LgammaHigh18
import AsIf.MathCore.LgammaHigh18b
import AsIf.MathCore.LgammaHigh19
import AsIf.MathCore.LgammaHigh19b
import AsIf.MathCore.LgammaHigh20

/-! The binades from `2^70` on. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem p197 : Top 134 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p197_0_ok p197_0_hard (.inl p197_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p197_1_ok p197_1_hard (.inl p197_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p197_2_ok p197_2_hard (.inl p197_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 537, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p197_3_ok p197_3_hard (.inl p197_3_runs))
theorem p198 : Top 135 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p198_0_ok p198_0_hard (.inl p198_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p198_1_ok p198_1_hard (.inl p198_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p198_2_ok p198_2_hard (.inl p198_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 538, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p198_3_ok p198_3_hard (.inl p198_3_runs))
theorem p199 : Top 136 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p199_0_ok p199_0_hard (.inl p199_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p199_1_ok p199_1_hard (.inl p199_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p199_2_ok p199_2_hard (.inl p199_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 539, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p199_3_ok p199_3_hard (.inl p199_3_runs))
theorem p200 : Top 137 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p200_0_ok p200_0_hard (.inl p200_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p200_1_ok p200_1_hard (.inl p200_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p200_2_ok p200_2_hard (.inl p200_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 540, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p200_3_ok p200_3_hard (.inl p200_3_runs))
theorem p201 : Top 138 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p201_0_ok p201_0_hard (.inl p201_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p201_1_ok p201_1_hard (.inl p201_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p201_2_ok p201_2_hard (.inl p201_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 541, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p201_3_ok p201_3_hard (.inl p201_3_runs))
theorem p202 : Top 139 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p202_0_ok p202_0_hard (.inl p202_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p202_1_ok p202_1_hard (.inl p202_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p202_2_ok p202_2_hard (.inl p202_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 542, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p202_3_ok p202_3_hard (.inl p202_3_runs))
theorem p203 : Top 140 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p203_0_ok p203_0_hard (.inl p203_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p203_1_ok p203_1_hard (.inl p203_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p203_2_ok p203_2_hard (.inl p203_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 543, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p203_3_ok p203_3_hard (.inl p203_3_runs))
theorem p204 : Top 141 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p204_0_ok p204_0_hard (.inl p204_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p204_1_ok p204_1_hard (.inl p204_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p204_2_ok p204_2_hard (.inl p204_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 544, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p204_3_ok p204_3_hard (.inl p204_3_runs))
theorem p205 : Top 142 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p205_0_ok p205_0_hard (.inl p205_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p205_1_ok p205_1_hard (.inl p205_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p205_2_ok p205_2_hard (.inl p205_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 545, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p205_3_ok p205_3_hard (.inl p205_3_runs))
theorem p206 : Top 143 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p206_0_ok p206_0_hard (.inl p206_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p206_1_ok p206_1_hard (.inl p206_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p206_2_ok p206_2_hard (.inl p206_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 546, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p206_3_ok p206_3_hard (.inl p206_3_runs))
theorem p207 : Top 144 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p207_0_ok p207_0_hard (.inl p207_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p207_1_ok p207_1_hard (.inl p207_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p207_2_ok p207_2_hard (.inl p207_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 547, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p207_3_ok p207_3_hard (.inl p207_3_runs))
theorem p208 : Top 145 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p208_0_ok p208_0_hard (.inl p208_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p208_1_ok p208_1_hard (.inl p208_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p208_2_ok p208_2_hard (.inl p208_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 548, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p208_3_ok p208_3_hard (.inl p208_3_runs))
theorem p209 : Top 146 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p209_0_ok p209_0_hard (.inl p209_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p209_1_ok p209_1_hard (.inl p209_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p209_2_ok p209_2_hard (.inl p209_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 549, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p209_3_ok p209_3_hard (.inl p209_3_runs))
theorem p210 : Top 147 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p210_0_ok p210_0_hard (.inl p210_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p210_1_ok p210_1_hard (.inl p210_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p210_2_ok p210_2_hard (.inl p210_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 550, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p210_3_ok p210_3_hard (.inl p210_3_runs))
theorem p211 : Top 148 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p211_0_ok p211_0_hard (.inl p211_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p211_1_ok p211_1_hard (.inl p211_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p211_2_ok p211_2_hard (.inl p211_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 551, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p211_3_ok p211_3_hard (.inl p211_3_runs))
theorem p212 : Top 149 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p212_0_ok p212_0_hard (.inl p212_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p212_1_ok p212_1_hard (.inl p212_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p212_2_ok p212_2_hard (.inl p212_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 552, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p212_3_ok p212_3_hard (.inl p212_3_runs))
theorem p213 : Top 150 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p213_0_ok p213_0_hard (.inl p213_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p213_1_ok p213_1_hard (.inl p213_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p213_2_ok p213_2_hard (.inl p213_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 553, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p213_3_ok p213_3_hard (.inl p213_3_runs))
theorem p214 : Top 151 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p214_0_ok p214_0_hard (.inl p214_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p214_1_ok p214_1_hard (.inl p214_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p214_2_ok p214_2_hard (.inl p214_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 554, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p214_3_ok p214_3_hard (.inl p214_3_runs))
theorem p215 : Top 152 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p215_0_ok p215_0_hard (.inl p215_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p215_1_ok p215_1_hard (.inl p215_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p215_2_ok p215_2_hard (.inl p215_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 555, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p215_3_ok p215_3_hard (.inl p215_3_runs))
theorem p216 : Top 153 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p216_0_ok p216_0_hard (.inl p216_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p216_1_ok p216_1_hard (.inl p216_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p216_2_ok p216_2_hard (.inl p216_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 556, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p216_3_ok p216_3_hard (.inl p216_3_runs))
theorem p217 : Top 154 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p217_0_ok p217_0_hard (.inl p217_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p217_1_ok p217_1_hard (.inl p217_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p217_2_ok p217_2_hard (.inl p217_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 557, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p217_3_ok p217_3_hard (.inl p217_3_runs))
theorem p218 : Top 155 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p218_0_ok p218_0_hard (.inl p218_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p218_1_ok p218_1_hard (.inl p218_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p218_2_ok p218_2_hard (.inl p218_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 558, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p218_3_ok p218_3_hard (.inl p218_3_runs))
theorem p219 : Top 156 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p219_0_ok p219_0_hard (.inl p219_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p219_1_ok p219_1_hard (.inl p219_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p219_2_ok p219_2_hard (.inl p219_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 559, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p219_3_ok p219_3_hard (.inl p219_3_runs))
theorem p220 : Top 157 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p220_0_ok p220_0_hard (.inl p220_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p220_1_ok p220_1_hard (.inl p220_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p220_2_ok p220_2_hard (.inl p220_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 561, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p220_3_ok p220_3_hard (.inl p220_3_runs))
theorem p221 : Top 158 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p221_0_ok p221_0_hard (.inl p221_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p221_1_ok p221_1_hard (.inl p221_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p221_2_ok p221_2_hard (.inl p221_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 562, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p221_3_ok p221_3_hard (.inl p221_3_runs))
theorem p222 : Top 159 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p222_0_ok p222_0_hard (.inl p222_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p222_1_ok p222_1_hard (.inl p222_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p222_2_ok p222_2_hard (.inl p222_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 563, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p222_3_ok p222_3_hard (.inl p222_3_runs))
theorem p223 : Top 160 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p223_0_ok p223_0_hard (.inl p223_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p223_1_ok p223_1_hard (.inl p223_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p223_2_ok p223_2_hard (.inl p223_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 564, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p223_3_ok p223_3_hard (.inl p223_3_runs))
theorem p224 : Top 161 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p224_0_ok p224_0_hard (.inl p224_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p224_1_ok p224_1_hard (.inl p224_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p224_2_ok p224_2_hard (.inl p224_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 565, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p224_3_ok p224_3_hard (.inl p224_3_runs))
theorem p225 : Top 162 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p225_0_ok p225_0_hard (.inl p225_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p225_1_ok p225_1_hard (.inl p225_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p225_2_ok p225_2_hard (.inl p225_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 566, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p225_3_ok p225_3_hard (.inl p225_3_runs))
theorem p226 : Top 163 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p226_0_ok p226_0_hard (.inl p226_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p226_1_ok p226_1_hard (.inl p226_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p226_2_ok p226_2_hard (.inl p226_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 567, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p226_3_ok p226_3_hard (.inl p226_3_runs))
theorem p227 : Top 164 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p227_0_ok p227_0_hard (.inl p227_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p227_1_ok p227_1_hard (.inl p227_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p227_2_ok p227_2_hard (.inl p227_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 568, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p227_3_ok p227_3_hard (.inl p227_3_runs))
theorem p228 : Top 165 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p228_0_ok p228_0_hard (.inl p228_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p228_1_ok p228_1_hard (.inl p228_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p228_2_ok p228_2_hard (.inl p228_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 569, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p228_3_ok p228_3_hard (.inl p228_3_runs))
theorem p229 : Top 166 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p229_0_ok p229_0_hard (.inl p229_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p229_1_ok p229_1_hard (.inl p229_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p229_2_ok p229_2_hard (.inl p229_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 570, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p229_3_ok p229_3_hard (.inl p229_3_runs))
theorem p230 : Top 167 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p230_0_ok p230_0_hard (.inl p230_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p230_1_ok p230_1_hard (.inl p230_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p230_2_ok p230_2_hard (.inl p230_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 571, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p230_3_ok p230_3_hard (.inl p230_3_runs))
theorem p231 : Top 168 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p231_0_ok p231_0_hard (.inl p231_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p231_1_ok p231_1_hard (.inl p231_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p231_2_ok p231_2_hard (.inl p231_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 572, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p231_3_ok p231_3_hard (.inl p231_3_runs))
theorem p232 : Top 169 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p232_0_ok p232_0_hard (.inl p232_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p232_1_ok p232_1_hard (.inl p232_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p232_2_ok p232_2_hard (.inl p232_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 573, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p232_3_ok p232_3_hard (.inl p232_3_runs))
theorem p233 : Top 170 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p233_0_ok p233_0_hard (.inl p233_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p233_1_ok p233_1_hard (.inl p233_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p233_2_ok p233_2_hard (.inl p233_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 574, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p233_3_ok p233_3_hard (.inl p233_3_runs))
theorem p234 : Top 171 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p234_0_ok p234_0_hard (.inl p234_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p234_1_ok p234_1_hard (.inl p234_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p234_2_ok p234_2_hard (.inl p234_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 575, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p234_3_ok p234_3_hard (.inl p234_3_runs))
theorem p235 : Top 172 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p235_0_ok p235_0_hard (.inl p235_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p235_1_ok p235_1_hard (.inl p235_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p235_2_ok p235_2_hard (.inl p235_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 576, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p235_3_ok p235_3_hard (.inl p235_3_runs))
theorem p236 : Top 173 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p236_0_ok p236_0_hard (.inl p236_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p236_1_ok p236_1_hard (.inl p236_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p236_2_ok p236_2_hard (.inl p236_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 577, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p236_3_ok p236_3_hard (.inl p236_3_runs))
theorem p237 : Top 174 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p237_0_ok p237_0_hard (.inl p237_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p237_1_ok p237_1_hard (.inl p237_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p237_2_ok p237_2_hard (.inl p237_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 578, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p237_3_ok p237_3_hard (.inl p237_3_runs))
theorem p238 : Top 175 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p238_0_ok p238_0_hard (.inl p238_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p238_1_ok p238_1_hard (.inl p238_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p238_2_ok p238_2_hard (.inl p238_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 579, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p238_3_ok p238_3_hard (.inl p238_3_runs))
theorem p239 : Top 176 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p239_0_ok p239_0_hard (.inl p239_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p239_1_ok p239_1_hard (.inl p239_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p239_2_ok p239_2_hard (.inl p239_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 580, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p239_3_ok p239_3_hard (.inl p239_3_runs))
theorem p240 : Top 177 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p240_0_ok p240_0_hard (.inl p240_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p240_1_ok p240_1_hard (.inl p240_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p240_2_ok p240_2_hard (.inl p240_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 581, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p240_3_ok p240_3_hard (.inl p240_3_runs))
theorem p241 : Top 178 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p241_0_ok p241_0_hard (.inl p241_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p241_1_ok p241_1_hard (.inl p241_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p241_2_ok p241_2_hard (.inl p241_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 582, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p241_3_ok p241_3_hard (.inl p241_3_runs))
theorem p242 : Top 179 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p242_0_ok p242_0_hard (.inl p242_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p242_1_ok p242_1_hard (.inl p242_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p242_2_ok p242_2_hard (.inl p242_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 583, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p242_3_ok p242_3_hard (.inl p242_3_runs))
theorem p243 : Top 180 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p243_0_ok p243_0_hard (.inl p243_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p243_1_ok p243_1_hard (.inl p243_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p243_2_ok p243_2_hard (.inl p243_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 584, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p243_3_ok p243_3_hard (.inl p243_3_runs))
theorem p244 : Top 181 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p244_0_ok p244_0_hard (.inl p244_0_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p244_1_ok p244_1_hard (.inl p244_1_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p244_2_ok p244_2_hard (.inl p244_2_runs))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 585, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p244_3_ok p244_3_hard (.inl p244_3_runs))
theorem p245 : Top 182 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p245_0_ok p245_0_hard (.inr ⟨p245_0_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p245_1_ok p245_1_hard (.inr ⟨p245_1_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p245_2_ok p245_2_hard (.inr ⟨p245_2_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 586, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p245_3_ok p245_3_hard (.inr ⟨p245_3_runs, by decide +kernel⟩))
theorem p246 : Top 183 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p246_0_ok p246_0_hard (.inr ⟨p246_0_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p246_1_ok p246_1_hard (.inr ⟨p246_1_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p246_2_ok p246_2_hard (.inr ⟨p246_2_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 587, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p246_3_ok p246_3_hard (.inr ⟨p246_3_runs, by decide +kernel⟩))
theorem p247 : Top 184 0 (2^23) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p247_0_ok p247_0_hard (.inr ⟨p247_0_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p247_1_ok p247_1_hard (.inr ⟨p247_1_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) rfl (by decide) p247_2_ok p247_2_hard (.inr ⟨p247_2_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) rfl (by decide) p247_3_ok p247_3_hard (.inr ⟨p247_3_runs, by decide +kernel⟩))
theorem p248 : Top 185 0 (550*2^13) :=
    (top_part (z := ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) rfl (by decide) p248_0_ok p248_0_hard (.inr ⟨p248_0_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 380, 159, 90, 5, 23, 588, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) rfl (by decide) p248_1_ok p248_1_hard (.inr ⟨p248_1_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 304, 143, 82, 5, 23, 508, byPair 0 30 0⟩) (start := 32) (stop := 34) (u := 17) (farG_all (by decide)) rfl (by decide) p248_2_ok p248_2_hard (.inr ⟨p248_2_runs, by decide +kernel⟩))
    |>.trans (top_part (z := ⟨56, 228, 135, 78, 5, 23, 429, byPair 0 30 0⟩) (start := 544) (stop := 550) (u := 13) (farG_all (by decide)) rfl (by decide) p248_3_ok p248_3_hard (.inr ⟨p248_3_runs, by decide +kernel⟩))

end AsIfReal.Lgamma
