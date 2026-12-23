import AsIfReal.LgammaZone
import AsIf.MathCore.LgammaLane180
import AsIf.MathCore.LgammaLane181
import AsIf.MathCore.LgammaLane182
import AsIf.MathCore.LgammaLane183
import AsIf.MathCore.LgammaLane184
import AsIf.MathCore.LgammaLane185
import AsIf.MathCore.LgammaLane186
import AsIf.MathCore.LgammaLane187
import AsIf.MathCore.LgammaLane188
import AsIf.MathCore.LgammaLane189
import AsIf.MathCore.LgammaLane190
import AsIf.MathCore.LgammaLane191
import AsIf.MathCore.LgammaLane192
import AsIf.MathCore.LgammaLane193
import AsIf.MathCore.LgammaLane194
import AsIf.MathCore.LgammaLane195
import AsIf.MathCore.LgammaLane196
import AsIf.MathCore.LgammaLane197
import AsIf.MathCore.LgammaLane198
import AsIf.MathCore.LgammaLane199
import AsIf.MathCore.LgammaLane200
import AsIf.MathCore.LgammaLane201
import AsIf.MathCore.LgammaLane202
import AsIf.MathCore.LgammaLane203
import AsIf.MathCore.LgammaLane204
import AsIf.MathCore.LgammaLane205
import AsIf.MathCore.LgammaLane206
import AsIf.MathCore.LgammaLane207
import AsIf.MathCore.LgammaLane208
import AsIf.MathCore.LgammaLane209
import AsIf.MathCore.LgammaLane210
import AsIf.MathCore.LgammaLane211
import AsIf.MathCore.LgammaLane212
import AsIf.MathCore.LgammaLane234
import AsIf.MathCore.LgammaLane235
import AsIf.MathCore.LgammaLane236
import AsIf.MathCore.LgammaLane237
import AsIf.MathCore.LgammaLane238

/-! The binades below `-1/2`: from `2^15` on, below `2^23`. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem l15_0 : Zone 79 0 8 1 128 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 0) (stop := 13) (a := 9) l15_0_0_ok l15_0_0_hard l15_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 13) (stop := 26) (a := 9) l15_0_1_ok l15_0_1_hard l15_0_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 26) (stop := 39) (a := 9) l15_0_2_ok l15_0_2_hard l15_0_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 39) (stop := 52) (a := 9) l15_0_3_ok l15_0_3_hard l15_0_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 52) (stop := 64) (a := 9) l15_0_4_ok l15_0_4_hard l15_0_4_runs rfl (by decide +kernel))
theorem l15_1 : Zone 79 0 8 128 256 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 0) (stop := 12) (a := 9) l15_1_0_ok l15_1_0_hard l15_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 12) (stop := 24) (a := 9) l15_1_1_ok l15_1_1_hard l15_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 24) (stop := 36) (a := 9) l15_1_2_ok l15_1_2_hard l15_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 36) (stop := 48) (a := 9) l15_1_3_ok l15_1_3_hard l15_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 48) (stop := 60) (a := 9) l15_1_4_ok l15_1_4_hard l15_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 8, 291, byPair 58 37 2⟩) (E := 15) (start := 60) (stop := 64) (a := 9) l15_1_5_ok l15_1_5_hard l15_1_5_runs rfl (by decide +kernel))
theorem left79 : On 79 0 (2^23) := (l15_0.side l15_1).on' (E := 15) (by decide +kernel)

theorem l16_0 : Zone 80 0 7 1 64 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 0) (stop := 14) (a := 10) l16_0_0_ok l16_0_0_hard l16_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 14) (stop := 28) (a := 10) l16_0_1_ok l16_0_1_hard l16_0_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 28) (stop := 42) (a := 10) l16_0_2_ok l16_0_2_hard l16_0_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 42) (stop := 56) (a := 10) l16_0_3_ok l16_0_3_hard l16_0_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 56) (stop := 64) (a := 10) l16_0_4_ok l16_0_4_hard l16_0_4_runs rfl (by decide +kernel))
theorem l16_1 : Zone 80 0 7 64 128 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 0) (stop := 13) (a := 10) l16_1_0_ok l16_1_0_hard l16_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 13) (stop := 26) (a := 10) l16_1_1_ok l16_1_1_hard l16_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 26) (stop := 39) (a := 10) l16_1_2_ok l16_1_2_hard l16_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 39) (stop := 52) (a := 10) l16_1_3_ok l16_1_3_hard l16_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 14, 7, 292, byPair 58 35 2⟩) (E := 16) (start := 52) (stop := 64) (a := 10) l16_1_4_ok l16_1_4_hard l16_1_4_runs rfl (by decide +kernel))
theorem left80 : On 80 0 (2^23) := (l16_0.side l16_1).on' (E := 16) (by decide +kernel)

theorem l17_0 : Zone 81 0 6 1 32 0 (2^23) :=
    (lane_part (z := ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩) (E := 17) (start := 0) (stop := 9) (a := 12) l17_0_0_ok l17_0_0_hard l17_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩) (E := 17) (start := 9) (stop := 18) (a := 12) l17_0_1_ok l17_0_1_hard l17_0_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩) (E := 17) (start := 18) (stop := 27) (a := 12) l17_0_2_ok l17_0_2_hard l17_0_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 187, 283, 152, 8, 6, 320, byPair 58 35 2⟩) (E := 17) (start := 27) (stop := 32) (a := 12) l17_0_3_ok l17_0_3_hard l17_0_3_runs rfl (by decide +kernel))
theorem l17_1 : Zone 81 0 6 32 64 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 7, 6, 293, byPair 58 35 2⟩) (E := 17) (start := 0) (stop := 22) (a := 11) l17_1_0_ok l17_1_0_hard l17_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 6, 293, byPair 58 35 2⟩) (E := 17) (start := 22) (stop := 44) (a := 11) l17_1_1_ok l17_1_1_hard l17_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 6, 293, byPair 58 35 2⟩) (E := 17) (start := 44) (stop := 64) (a := 11) l17_1_2_ok l17_1_2_hard l17_1_2_runs rfl (by decide +kernel))
theorem left81 : On 81 0 (2^23) := (l17_0.side l17_1).on' (E := 17) (by decide +kernel)

theorem l18_0 : Zone 82 0 5 1 16 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩) (E := 18) (start := 0) (stop := 26) (a := 12) l18_0_0_ok l18_0_0_hard l18_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩) (E := 18) (start := 26) (stop := 52) (a := 12) l18_0_1_ok l18_0_1_hard l18_0_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩) (E := 18) (start := 52) (stop := 64) (a := 12) l18_0_2_ok l18_0_2_hard l18_0_2_runs rfl (by decide +kernel))
theorem l18_1 : Zone 82 0 5 16 32 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩) (E := 18) (start := 0) (stop := 25) (a := 12) l18_1_0_ok l18_1_0_hard l18_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩) (E := 18) (start := 25) (stop := 50) (a := 12) l18_1_1_ok l18_1_1_hard l18_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 5, 294, byPair 58 35 2⟩) (E := 18) (start := 50) (stop := 64) (a := 12) l18_1_2_ok l18_1_2_hard l18_1_2_runs rfl (by decide +kernel))
theorem left82 : On 82 0 (2^23) := (l18_0.side l18_1).on' (E := 18) (by decide +kernel)

theorem l19_0 : Zone 83 0 4 1 8 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩) (E := 19) (start := 0) (stop := 30) (a := 13) l19_0_0_ok l19_0_0_hard l19_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩) (E := 19) (start := 30) (stop := 60) (a := 13) l19_0_1_ok l19_0_1_hard l19_0_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩) (E := 19) (start := 60) (stop := 64) (a := 13) l19_0_2_ok l19_0_2_hard l19_0_2_runs rfl (by decide +kernel))
theorem l19_1 : Zone 83 0 4 8 16 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩) (E := 19) (start := 0) (stop := 26) (a := 13) l19_1_0_ok l19_1_0_hard l19_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩) (E := 19) (start := 26) (stop := 52) (a := 13) l19_1_1_ok l19_1_1_hard l19_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 4, 295, byPair 58 35 2⟩) (E := 19) (start := 52) (stop := 64) (a := 13) l19_1_2_ok l19_1_2_hard l19_1_2_runs rfl (by decide +kernel))
theorem left83 : On 83 0 (2^23) := (l19_0.side l19_1).on' (E := 19) (by decide +kernel)

theorem l20_0 : Zone 84 0 3 1 4 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 7, 3, 296, byPair 58 35 2⟩) (E := 20) (start := 0) (stop := 35) (a := 14) l20_0_0_ok l20_0_0_hard l20_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 3, 296, byPair 58 35 2⟩) (E := 20) (start := 35) (stop := 64) (a := 14) l20_0_1_ok l20_0_1_hard l20_0_1_runs rfl (by decide +kernel))
theorem l20_1 : Zone 84 0 3 4 8 0 (2^23) :=
    (lane_part (z := ⟨80, 160, 235, 128, 7, 3, 296, byPair 58 35 2⟩) (E := 20) (start := 0) (stop := 26) (a := 14) l20_1_0_ok l20_1_0_hard l20_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 3, 296, byPair 58 35 2⟩) (E := 20) (start := 26) (stop := 52) (a := 14) l20_1_1_ok l20_1_1_hard l20_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 160, 235, 128, 7, 3, 296, byPair 58 35 2⟩) (E := 20) (start := 52) (stop := 64) (a := 14) l20_1_2_ok l20_1_2_hard l20_1_2_runs rfl (by decide +kernel))
theorem left84 : On 84 0 (2^23) := (l20_0.side l20_1).on' (E := 20) (by decide +kernel)

theorem l21_0 : Zone 85 0 2 1 4 0 (2^23) :=
    (lane_part (z := ⟨80, 135, 191, 106, 6, 2, 272, byPair 58 35 2⟩) (E := 21) (start := 0) (stop := 50) (a := 14) l21_0_0_ok l21_0_0_hard l21_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 135, 191, 106, 6, 2, 272, byPair 58 35 2⟩) (E := 21) (start := 50) (stop := 100) (a := 14) l21_0_1_ok l21_0_1_hard l21_0_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 135, 191, 106, 6, 2, 272, byPair 58 35 2⟩) (E := 21) (start := 100) (stop := 128) (a := 14) l21_0_2_ok l21_0_2_hard l21_0_2_runs rfl (by decide +kernel))
theorem left85 : On 85 0 (2^23) := l21_0.on' (E := 21) (by decide +kernel)

theorem l22_0 : Zone 86 0 1 1 2 0 (2^23) :=
    (lane_part (z := ⟨80, 112, 151, 86, 5, 1, 250, byPair 58 35 2⟩) (E := 22) (start := 0) (stop := 59) (a := 14) l22_0_0a_ok l22_0_0a_hard l22_0_0a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 112, 151, 86, 5, 1, 250, byPair 58 35 2⟩) (E := 22) (start := 59) (stop := 119) (a := 14) l22_0_0b_ok l22_0_0b_hard l22_0_0b_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 112, 151, 86, 5, 1, 250, byPair 58 35 2⟩) (E := 22) (start := 119) (stop := 178) (a := 14) l22_0_0c_ok l22_0_0c_hard l22_0_0c_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 112, 151, 86, 5, 1, 250, byPair 58 35 2⟩) (E := 22) (start := 178) (stop := 221) (a := 14) l22_0_0d_ok l22_0_0d_hard l22_0_0d_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 112, 151, 86, 5, 1, 250, byPair 58 35 2⟩) (E := 22) (start := 221) (stop := 256) (a := 14) l22_0_1_ok l22_0_1_hard l22_0_1_runs rfl (by decide +kernel))
theorem left86 : On 86 0 (2^23) := l22_0.on' (E := 22) (by decide +kernel)

end AsIfReal.Lgamma
