import AsIfReal.LgammaZone
import AsIf.MathCore.LgammaLane84
import AsIf.MathCore.LgammaLane85
import AsIf.MathCore.LgammaLane86
import AsIf.MathCore.LgammaLane87
import AsIf.MathCore.LgammaLane88
import AsIf.MathCore.LgammaLane89
import AsIf.MathCore.LgammaLane90
import AsIf.MathCore.LgammaLane91
import AsIf.MathCore.LgammaLane92
import AsIf.MathCore.LgammaLane93
import AsIf.MathCore.LgammaLane94
import AsIf.MathCore.LgammaLane95
import AsIf.MathCore.LgammaLane96
import AsIf.MathCore.LgammaLane97
import AsIf.MathCore.LgammaLane98
import AsIf.MathCore.LgammaLane99
import AsIf.MathCore.LgammaLane100
import AsIf.MathCore.LgammaLane101
import AsIf.MathCore.LgammaLane102
import AsIf.MathCore.LgammaLane103
import AsIf.MathCore.LgammaLane104
import AsIf.MathCore.LgammaLane105
import AsIf.MathCore.LgammaLane106
import AsIf.MathCore.LgammaLane107
import AsIf.MathCore.LgammaLane108
import AsIf.MathCore.LgammaLane109
import AsIf.MathCore.LgammaLane110
import AsIf.MathCore.LgammaLane111
import AsIf.MathCore.LgammaLane112
import AsIf.MathCore.LgammaLane113
import AsIf.MathCore.LgammaLane114
import AsIf.MathCore.LgammaLane115
import AsIf.MathCore.LgammaLane116
import AsIf.MathCore.LgammaLane117
import AsIf.MathCore.LgammaLane118
import AsIf.MathCore.LgammaLane119
import AsIf.MathCore.LgammaLane120
import AsIf.MathCore.LgammaLane121
import AsIf.MathCore.LgammaLane122
import AsIf.MathCore.LgammaLane123
import AsIf.MathCore.LgammaLane124

/-! The binades below `-1/2`: from `2^7` on, below `2^10`. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem l7_0 : Zone 71 0 16 1 128 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 619, 320, 15, 16, 502, byPair 58 40 2⟩) (E := 7) (start := 0) (stop := 4) (a := 5) l7_0_0_ok l7_0_0_hard l7_0_0_runs rfl (by decide +kernel))
theorem l7_1 : Zone 71 0 16 128 32768 0 (2^23) :=
    (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 0) (stop := 5) (a := 2) l7_1_0_ok l7_1_0_hard l7_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 5) (stop := 10) (a := 2) l7_1_1_ok l7_1_1_hard l7_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 10) (stop := 15) (a := 2) l7_1_2_ok l7_1_2_hard l7_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 15) (stop := 20) (a := 2) l7_1_3_ok l7_1_3_hard l7_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 20) (stop := 25) (a := 2) l7_1_4_ok l7_1_4_hard l7_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 25) (stop := 30) (a := 2) l7_1_5_ok l7_1_5_hard l7_1_5_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 30) (stop := 32) (a := 2) l7_1_6_ok l7_1_6_hard l7_1_6_runs rfl (by decide +kernel))
theorem l7_2 : Zone 71 0 16 32768 65280 0 (2^23) :=
    (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 0) (stop := 5) (a := 2) l7_2_0_ok l7_2_0_hard l7_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 5) (stop := 10) (a := 2) l7_2_1_ok l7_2_1_hard l7_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 10) (stop := 15) (a := 2) l7_2_2_ok l7_2_2_hard l7_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 15) (stop := 20) (a := 2) l7_2_3_ok l7_2_3_hard l7_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 20) (stop := 25) (a := 2) l7_2_4_ok l7_2_4_hard l7_2_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 25) (stop := 30) (a := 2) l7_2_5_ok l7_2_5_hard l7_2_5_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 350, 295, 158, 12, 16, 472, byPair 58 40 2⟩) (E := 7) (start := 30) (stop := 32) (a := 2) l7_2_6_ok l7_2_6_hard l7_2_6_runs rfl (by decide +kernel))
theorem l7_3 : Zone 71 0 16 65280 65536 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 661, 341, 16, 16, 502, byPair 58 40 2⟩) (E := 7) (start := 0) (stop := 4) (a := 5) l7_3_0_ok l7_3_0_hard l7_3_0_runs rfl (by decide +kernel))
theorem left71 : On 71 0 (2^23) := (((l7_0.side l7_1).side l7_2).side l7_3).on' (E := 7) (by decide +kernel)

theorem l8_0 : Zone 72 0 15 1 128 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 661, 341, 16, 15, 503, byPair 58 39 2⟩) (E := 8) (start := 0) (stop := 4) (a := 6) l8_0_0_ok l8_0_0_hard l8_0_0_runs rfl (by decide +kernel))
theorem l8_1 : Zone 72 0 15 128 16384 0 (2^23) :=
    (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 0) (stop := 5) (a := 3) l8_1_0_ok l8_1_0_hard l8_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 5) (stop := 10) (a := 3) l8_1_1_ok l8_1_1_hard l8_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 10) (stop := 15) (a := 3) l8_1_2_ok l8_1_2_hard l8_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 15) (stop := 20) (a := 3) l8_1_3_ok l8_1_3_hard l8_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 20) (stop := 25) (a := 3) l8_1_4_ok l8_1_4_hard l8_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 25) (stop := 30) (a := 3) l8_1_5_ok l8_1_5_hard l8_1_5_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 30) (stop := 32) (a := 3) l8_1_6_ok l8_1_6_hard l8_1_6_runs rfl (by decide +kernel))
theorem l8_2 : Zone 72 0 15 16384 32640 0 (2^23) :=
    (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 0) (stop := 5) (a := 3) l8_2_0_ok l8_2_0_hard l8_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 5) (stop := 10) (a := 3) l8_2_1_ok l8_2_1_hard l8_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 10) (stop := 15) (a := 3) l8_2_2_ok l8_2_2_hard l8_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 15) (stop := 20) (a := 3) l8_2_3_ok l8_2_3_hard l8_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 20) (stop := 25) (a := 3) l8_2_4_ok l8_2_4_hard l8_2_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 25) (stop := 30) (a := 3) l8_2_5_ok l8_2_5_hard l8_2_5_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 325, 283, 152, 12, 15, 448, byPair 58 39 2⟩) (E := 8) (start := 30) (stop := 32) (a := 3) l8_2_6_ok l8_2_6_hard l8_2_6_runs rfl (by decide +kernel))
theorem l8_3 : Zone 72 0 15 32640 32768 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 661, 341, 16, 15, 503, byPair 58 39 2⟩) (E := 8) (start := 0) (stop := 4) (a := 6) l8_3_0_ok l8_3_0_hard l8_3_0_runs rfl (by decide +kernel))
theorem left72 : On 72 0 (2^23) := (((l8_0.side l8_1).side l8_2).side l8_3).on' (E := 8) (by decide +kernel)

theorem l9_0 : Zone 73 0 14 1 64 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 661, 341, 16, 14, 504, byPair 58 39 2⟩) (E := 9) (start := 0) (stop := 4) (a := 7) l9_0_0_ok l9_0_0_hard l9_0_0_runs rfl (by decide +kernel))
theorem l9_1 : Zone 73 0 14 64 8192 0 (2^23) :=
    (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 0) (stop := 11) (a := 3) l9_1_0_ok l9_1_0_hard l9_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 11) (stop := 22) (a := 3) l9_1_1_ok l9_1_1_hard l9_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 22) (stop := 33) (a := 3) l9_1_2_ok l9_1_2_hard l9_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 33) (stop := 44) (a := 3) l9_1_3_ok l9_1_3_hard l9_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 44) (stop := 55) (a := 3) l9_1_4_ok l9_1_4_hard l9_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 55) (stop := 64) (a := 3) l9_1_5_ok l9_1_5_hard l9_1_5_runs rfl (by decide +kernel))
theorem l9_2 : Zone 73 0 14 8192 16256 0 (2^23) :=
    (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 0) (stop := 12) (a := 3) l9_2_0_ok l9_2_0_hard l9_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 12) (stop := 24) (a := 3) l9_2_1_ok l9_2_1_hard l9_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 24) (stop := 36) (a := 3) l9_2_2_ok l9_2_2_hard l9_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 36) (stop := 48) (a := 3) l9_2_3_ok l9_2_3_hard l9_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 48) (stop := 60) (a := 3) l9_2_4_ok l9_2_4_hard l9_2_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 300, 251, 136, 12, 14, 424, byPair 58 39 2⟩) (E := 9) (start := 60) (stop := 64) (a := 3) l9_2_5_ok l9_2_5_hard l9_2_5_runs rfl (by decide +kernel))
theorem l9_3 : Zone 73 0 14 16256 16384 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 661, 341, 16, 14, 504, byPair 58 39 2⟩) (E := 9) (start := 0) (stop := 4) (a := 7) l9_3_0_ok l9_3_0_hard l9_3_0_runs rfl (by decide +kernel))
theorem left73 : On 73 0 (2^23) := (((l9_0.side l9_1).side l9_2).side l9_3).on' (E := 9) (by decide +kernel)

end AsIfReal.Lgamma
