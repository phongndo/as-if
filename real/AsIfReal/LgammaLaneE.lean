import AsIfReal.LgammaZone
import AsIf.MathCore.LgammaLane124
import AsIf.MathCore.LgammaLane125
import AsIf.MathCore.LgammaLane126
import AsIf.MathCore.LgammaLane127
import AsIf.MathCore.LgammaLane128
import AsIf.MathCore.LgammaLane129
import AsIf.MathCore.LgammaLane130
import AsIf.MathCore.LgammaLane131
import AsIf.MathCore.LgammaLane132
import AsIf.MathCore.LgammaLane133
import AsIf.MathCore.LgammaLane134
import AsIf.MathCore.LgammaLane135
import AsIf.MathCore.LgammaLane136
import AsIf.MathCore.LgammaLane137
import AsIf.MathCore.LgammaLane138
import AsIf.MathCore.LgammaLane139
import AsIf.MathCore.LgammaLane140
import AsIf.MathCore.LgammaLane141
import AsIf.MathCore.LgammaLane142
import AsIf.MathCore.LgammaLane143
import AsIf.MathCore.LgammaLane144
import AsIf.MathCore.LgammaLane145
import AsIf.MathCore.LgammaLane146
import AsIf.MathCore.LgammaLane147
import AsIf.MathCore.LgammaLane148
import AsIf.MathCore.LgammaLane149
import AsIf.MathCore.LgammaLane150
import AsIf.MathCore.LgammaLane151
import AsIf.MathCore.LgammaLane152
import AsIf.MathCore.LgammaLane153
import AsIf.MathCore.LgammaLane154
import AsIf.MathCore.LgammaLane155
import AsIf.MathCore.LgammaLane156
import AsIf.MathCore.LgammaLane157
import AsIf.MathCore.LgammaLane158
import AsIf.MathCore.LgammaLane159
import AsIf.MathCore.LgammaLane160
import AsIf.MathCore.LgammaLane161
import AsIf.MathCore.LgammaLane162
import AsIf.MathCore.LgammaLane163
import AsIf.MathCore.LgammaLane164
import AsIf.MathCore.LgammaLane165
import AsIf.MathCore.LgammaLane166
import AsIf.MathCore.LgammaLane167
import AsIf.MathCore.LgammaLane168
import AsIf.MathCore.LgammaLane169
import AsIf.MathCore.LgammaLane170
import AsIf.MathCore.LgammaLane171
import AsIf.MathCore.LgammaLane172
import AsIf.MathCore.LgammaLane173
import AsIf.MathCore.LgammaLane174
import AsIf.MathCore.LgammaLane175
import AsIf.MathCore.LgammaLane176
import AsIf.MathCore.LgammaLane177
import AsIf.MathCore.LgammaLane178
import AsIf.MathCore.LgammaLane179

/-! The binades below `-1/2`: from `2^10` on, below `2^15`. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem l10_0 : Zone 74 0 13 1 64 0 (2^23) :=
    (lane_part (z := ⟨80, 285, 431, 226, 14, 13, 410, byPair 58 38 2⟩) (E := 10) (start := 0) (stop := 8) (a := 7) l10_0_0_ok l10_0_0_hard l10_0_0_runs rfl (by decide +kernel))
theorem l10_1 : Zone 74 0 13 64 4096 0 (2^23) :=
    (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 0) (stop := 13) (a := 4) l10_1_0_ok l10_1_0_hard l10_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 13) (stop := 26) (a := 4) l10_1_1_ok l10_1_1_hard l10_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 26) (stop := 39) (a := 4) l10_1_2_ok l10_1_2_hard l10_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 39) (stop := 52) (a := 4) l10_1_3_ok l10_1_3_hard l10_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 52) (stop := 64) (a := 4) l10_1_4_ok l10_1_4_hard l10_1_4_runs rfl (by decide +kernel))
theorem l10_2 : Zone 74 0 13 4096 8128 0 (2^23) :=
    (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 0) (stop := 13) (a := 4) l10_2_0_ok l10_2_0_hard l10_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 13) (stop := 26) (a := 4) l10_2_1_ok l10_2_1_hard l10_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 26) (stop := 39) (a := 4) l10_2_2_ok l10_2_2_hard l10_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 39) (stop := 52) (a := 4) l10_2_3_ok l10_2_3_hard l10_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 275, 235, 128, 12, 13, 400, byPair 58 38 2⟩) (E := 10) (start := 52) (stop := 64) (a := 4) l10_2_4_ok l10_2_4_hard l10_2_4_runs rfl (by decide +kernel))
theorem l10_3 : Zone 74 0 13 8128 8192 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 661, 341, 16, 13, 505, byPair 58 38 2⟩) (E := 10) (start := 0) (stop := 4) (a := 8) l10_3_0_ok l10_3_0_hard l10_3_0_runs rfl (by decide +kernel))
theorem left74 : On 74 0 (2^23) := (((l10_0.side l10_1).side l10_2).side l10_3).on' (E := 10) (by decide +kernel)

theorem l11_0 : Zone 75 0 12 1 32 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 661, 341, 16, 12, 506, byPair 58 38 2⟩) (E := 11) (start := 0) (stop := 4) (a := 9) l11_0_0_ok l11_0_0_hard l11_0_0_runs rfl (by decide +kernel))
theorem l11_1 : Zone 75 0 12 32 2048 0 (2^23) :=
    (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 0) (stop := 12) (a := 5) l11_1_0_ok l11_1_0_hard l11_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 12) (stop := 24) (a := 5) l11_1_1_ok l11_1_1_hard l11_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 24) (stop := 36) (a := 5) l11_1_2_ok l11_1_2_hard l11_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 36) (stop := 48) (a := 5) l11_1_3_ok l11_1_3_hard l11_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 48) (stop := 60) (a := 5) l11_1_4_ok l11_1_4_hard l11_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 60) (stop := 64) (a := 5) l11_1_5_ok l11_1_5_hard l11_1_5_runs rfl (by decide +kernel))
theorem l11_2 : Zone 75 0 12 2048 4032 0 (2^23) :=
    (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 0) (stop := 13) (a := 5) l11_2_0_ok l11_2_0_hard l11_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 13) (stop := 26) (a := 5) l11_2_1_ok l11_2_1_hard l11_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 26) (stop := 39) (a := 5) l11_2_2_ok l11_2_2_hard l11_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 39) (stop := 52) (a := 5) l11_2_3_ok l11_2_3_hard l11_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 250, 239, 130, 14, 12, 376, byPair 58 38 2⟩) (E := 11) (start := 52) (stop := 64) (a := 5) l11_2_4_ok l11_2_4_hard l11_2_4_runs rfl (by decide +kernel))
theorem l11_3 : Zone 75 0 12 4032 4096 0 (2^23) :=
    (lane_part (z := ⟨80, 285, 431, 226, 14, 12, 411, byPair 58 38 2⟩) (E := 11) (start := 0) (stop := 8) (a := 8) l11_3_0_ok l11_3_0_hard l11_3_0_runs rfl (by decide +kernel))
theorem left75 : On 75 0 (2^23) := (((l11_0.side l11_1).side l11_2).side l11_3).on' (E := 11) (by decide +kernel)

theorem l12_0 : Zone 76 0 11 1 32 0 (2^23) :=
    (lane_part (z := ⟨80, 285, 431, 226, 11, 11, 412, byPair 58 37 2⟩) (E := 12) (start := 0) (stop := 8) (a := 9) l12_0_0_ok l12_0_0_hard l12_0_0_runs rfl (by decide +kernel))
theorem l12_1 : Zone 76 0 11 32 1024 0 (2^23) :=
    (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 0) (stop := 14) (a := 6) l12_1_0_ok l12_1_0_hard l12_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 14) (stop := 28) (a := 6) l12_1_1_ok l12_1_1_hard l12_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 28) (stop := 42) (a := 6) l12_1_2_ok l12_1_2_hard l12_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 42) (stop := 56) (a := 6) l12_1_3_ok l12_1_3_hard l12_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 56) (stop := 64) (a := 6) l12_1_4_ok l12_1_4_hard l12_1_4_runs rfl (by decide +kernel))
theorem l12_2 : Zone 76 0 11 1024 2016 0 (2^23) :=
    (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 0) (stop := 14) (a := 6) l12_2_0_ok l12_2_0_hard l12_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 14) (stop := 28) (a := 6) l12_2_1_ok l12_2_1_hard l12_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 28) (stop := 42) (a := 6) l12_2_2_ok l12_2_2_hard l12_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 42) (stop := 56) (a := 6) l12_2_3_ok l12_2_3_hard l12_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 225, 235, 128, 14, 11, 352, byPair 58 37 2⟩) (E := 12) (start := 56) (stop := 64) (a := 6) l12_2_4_ok l12_2_4_hard l12_2_4_runs rfl (by decide +kernel))
theorem l12_3 : Zone 76 0 11 2016 2048 0 (2^23) :=
    (lane_part (z := ⟨80, 285, 431, 226, 11, 11, 412, byPair 58 37 2⟩) (E := 12) (start := 0) (stop := 8) (a := 9) l12_3_0_ok l12_3_0_hard l12_3_0_runs rfl (by decide +kernel))
theorem left76 : On 76 0 (2^23) := (((l12_0.side l12_1).side l12_2).side l12_3).on' (E := 12) (by decide +kernel)

theorem l13_0 : Zone 77 0 10 1 16 0 (2^23) :=
    (lane_part (z := ⟨80, 285, 431, 226, 11, 10, 413, byPair 58 37 2⟩) (E := 13) (start := 0) (stop := 8) (a := 10) l13_0_0_ok l13_0_0_hard l13_0_0_runs rfl (by decide +kernel))
theorem l13_1 : Zone 77 0 10 16 512 0 (2^23) :=
    (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 0) (stop := 14) (a := 7) l13_1_0_ok l13_1_0_hard l13_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 14) (stop := 28) (a := 7) l13_1_1_ok l13_1_1_hard l13_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 28) (stop := 42) (a := 7) l13_1_2_ok l13_1_2_hard l13_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 42) (stop := 56) (a := 7) l13_1_3_ok l13_1_3_hard l13_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 56) (stop := 64) (a := 7) l13_1_4_ok l13_1_4_hard l13_1_4_runs rfl (by decide +kernel))
theorem l13_2 : Zone 77 0 10 512 992 0 (2^23) :=
    (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 0) (stop := 15) (a := 7) l13_2_0_ok l13_2_0_hard l13_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 15) (stop := 30) (a := 7) l13_2_1_ok l13_2_1_hard l13_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 30) (stop := 45) (a := 7) l13_2_2_ok l13_2_2_hard l13_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 45) (stop := 60) (a := 7) l13_2_3_ok l13_2_3_hard l13_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 200, 235, 128, 14, 10, 328, byPair 58 37 2⟩) (E := 13) (start := 60) (stop := 64) (a := 7) l13_2_4_ok l13_2_4_hard l13_2_4_runs rfl (by decide +kernel))
theorem l13_3 : Zone 77 0 10 992 1024 0 (2^23) :=
    (lane_part (z := ⟨80, 285, 431, 226, 11, 10, 413, byPair 58 37 2⟩) (E := 13) (start := 0) (stop := 8) (a := 10) l13_3_0_ok l13_3_0_hard l13_3_0_runs rfl (by decide +kernel))
theorem left77 : On 77 0 (2^23) := (((l13_0.side l13_1).side l13_2).side l13_3).on' (E := 13) (by decide +kernel)

theorem l14_0 : Zone 78 0 9 1 256 0 (2^23) :=
    (lane_part (z := ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 0) (stop := 12) (a := 8) l14_0_0_ok l14_0_0_hard l14_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 12) (stop := 24) (a := 8) l14_0_1_ok l14_0_1_hard l14_0_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 24) (stop := 36) (a := 8) l14_0_2_ok l14_0_2_hard l14_0_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 36) (stop := 48) (a := 8) l14_0_3_ok l14_0_3_hard l14_0_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 48) (stop := 60) (a := 8) l14_0_4_ok l14_0_4_hard l14_0_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 14, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 60) (stop := 64) (a := 8) l14_0_5_ok l14_0_5_hard l14_0_5_runs rfl (by decide +kernel))
theorem l14_1 : Zone 78 0 9 256 512 0 (2^23) :=
    (lane_part (z := ⟨80, 175, 235, 128, 12, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 0) (stop := 12) (a := 8) l14_1_0_ok l14_1_0_hard l14_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 12, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 12) (stop := 24) (a := 8) l14_1_1_ok l14_1_1_hard l14_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 12, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 24) (stop := 36) (a := 8) l14_1_2_ok l14_1_2_hard l14_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 12, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 36) (stop := 48) (a := 8) l14_1_3_ok l14_1_3_hard l14_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 12, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 48) (stop := 60) (a := 8) l14_1_4_ok l14_1_4_hard l14_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 175, 235, 128, 12, 9, 305, byPair 58 37 2⟩) (E := 14) (start := 60) (stop := 64) (a := 8) l14_1_5_ok l14_1_5_hard l14_1_5_runs rfl (by decide +kernel))
theorem left78 : On 78 0 (2^23) := (l14_0.side l14_1).on' (E := 14) (by decide +kernel)

end AsIfReal.Lgamma
