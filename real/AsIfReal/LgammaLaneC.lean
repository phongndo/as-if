import AsIfReal.LgammaZone
import AsIf.MathCore.LgammaLane52
import AsIf.MathCore.LgammaLane53
import AsIf.MathCore.LgammaLane54
import AsIf.MathCore.LgammaLane55
import AsIf.MathCore.LgammaLane56
import AsIf.MathCore.LgammaLane57
import AsIf.MathCore.LgammaLane58
import AsIf.MathCore.LgammaLane59
import AsIf.MathCore.LgammaLane62
import AsIf.MathCore.LgammaLane63
import AsIf.MathCore.LgammaLane66
import AsIf.MathCore.LgammaLane67
import AsIf.MathCore.LgammaLane68
import AsIf.MathCore.LgammaLane69
import AsIf.MathCore.LgammaLane70
import AsIf.MathCore.LgammaLane71
import AsIf.MathCore.LgammaLane72
import AsIf.MathCore.LgammaLane73
import AsIf.MathCore.LgammaLane74
import AsIf.MathCore.LgammaLane75
import AsIf.MathCore.LgammaLane76
import AsIf.MathCore.LgammaLane77
import AsIf.MathCore.LgammaLane78
import AsIf.MathCore.LgammaLane79
import AsIf.MathCore.LgammaLane80
import AsIf.MathCore.LgammaLane81
import AsIf.MathCore.LgammaLane82
import AsIf.MathCore.LgammaLane83
import AsIf.MathCore.LgammaLane84
import AsIf.MathCore.LgammaLane213
import AsIf.MathCore.LgammaLane214
import AsIf.MathCore.LgammaLane215
import AsIf.MathCore.LgammaLane216
import AsIf.MathCore.LgammaLane217
import AsIf.MathCore.LgammaLane218
import AsIf.MathCore.LgammaLane219
import AsIf.MathCore.LgammaLane220
import AsIf.MathCore.LgammaLane221
import AsIf.MathCore.LgammaLane222
import AsIf.MathCore.LgammaLane223
import AsIf.MathCore.LgammaLane224
import AsIf.MathCore.LgammaLane225
import AsIf.MathCore.LgammaLane226
import AsIf.MathCore.LgammaLane227
import AsIf.MathCore.LgammaLane228
import AsIf.MathCore.LgammaLane229
import AsIf.MathCore.LgammaLane230
import AsIf.MathCore.LgammaLane231
import AsIf.MathCore.LgammaLane232
import AsIf.MathCore.LgammaLane233

/-! The binades below `-1/2`: from `2^5` on, below `2^7`. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem l5_0 : Zone 69 0 18 1 256 0 (2^23) :=
    (lane_part (z := ⟨80, 187, 135, 78, 14, 18, 306, byPair 58 45 2⟩) (E := 5) (start := 0) (stop := 25) (a := 0) l5_0_0_ok l5_0_0_hard l5_0_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 187, 135, 78, 14, 18, 306, byPair 58 45 2⟩) (E := 5) (start := 25) (stop := 32) (a := 0) l5_0_1_ok l5_0_1_hard l5_0_1_runs rfl (by decide +kernel))
theorem l5_1 : Zone 69 0 18 256 131072 0 (2^23) :=
    (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 0) (stop := 4) (a := 0) l5_1_0_ok l5_1_0_hard l5_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 4) (stop := 8) (a := 0) l5_1_1_ok l5_1_1_hard l5_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 8) (stop := 12) (a := 0) l5_1_2_ok l5_1_2_hard l5_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 12) (stop := 16) (a := 0) l5_1_3_ok l5_1_3_hard l5_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 16) (stop := 20) (a := 0) l5_1_4_ok l5_1_4_hard l5_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 20) (stop := 24) (a := 0) l5_1_5_ok l5_1_5_hard l5_1_5_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 24) (stop := 28) (a := 0) l5_1_6_ok l5_1_6_hard l5_1_6_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 28) (stop := 32) (a := 0) l5_1_7_ok l5_1_7_hard l5_1_7_runs rfl (by decide +kernel))
theorem l5_2 : Zone 69 0 18 131072 261632 0 (2^23) :=
    (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 0) (stop := 1) (a := 0) l5_2_0a_ok l5_2_0a_hard l5_2_0a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 1) (stop := 2) (a := 0) l5_2_0b_ok l5_2_0b_hard l5_2_0b_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 2) (stop := 3) (a := 0) l5_2_0c_ok l5_2_0c_hard l5_2_0c_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 3) (stop := 4) (a := 0) l5_2_0d_ok l5_2_0d_hard l5_2_0d_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 4) (stop := 5) (a := 0) l5_2_0e_ok l5_2_0e_hard l5_2_0e_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 5) (stop := 6) (a := 0) l5_2_1a_ok l5_2_1a_hard l5_2_1a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 6) (stop := 7) (a := 0) l5_2_1b_ok l5_2_1b_hard l5_2_1b_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 7) (stop := 8) (a := 0) l5_2_1c_ok l5_2_1c_hard l5_2_1c_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 8) (stop := 9) (a := 0) l5_2_1d_ok l5_2_1d_hard l5_2_1d_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 9) (stop := 10) (a := 0) l5_2_1e_ok l5_2_1e_hard l5_2_1e_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 10) (stop := 15) (a := 0) l5_2_2_ok l5_2_2_hard l5_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 15) (stop := 20) (a := 0) l5_2_3_ok l5_2_3_hard l5_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 20) (stop := 22) (a := 0) l5_2_4a_ok l5_2_4a_hard l5_2_4a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 22) (stop := 23) (a := 0) l5_2_4b_ok l5_2_4b_hard l5_2_4b_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 23) (stop := 24) (a := 0) l5_2_4c_ok l5_2_4c_hard l5_2_4c_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 24) (stop := 25) (a := 0) l5_2_4d_ok l5_2_4d_hard l5_2_4d_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 25) (stop := 27) (a := 0) l5_2_5a_ok l5_2_5a_hard l5_2_5a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 27) (stop := 28) (a := 0) l5_2_5b_ok l5_2_5b_hard l5_2_5b_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 28) (stop := 29) (a := 0) l5_2_5c_ok l5_2_5c_hard l5_2_5c_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 29) (stop := 30) (a := 0) l5_2_5d_ok l5_2_5d_hard l5_2_5d_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 400, 339, 180, 12, 18, 519, byPair 58 45 2⟩) (E := 5) (start := 30) (stop := 32) (a := 0) l5_2_6_ok l5_2_6_hard l5_2_6_runs rfl (by decide +kernel))
theorem l5_3 : Zone 69 0 18 261632 262144 0 (2^23) :=
    (lane_part (z := ⟨80, 187, 161, 91, 14, 18, 306, byPair 58 45 2⟩) (E := 5) (start := 0) (stop := 18) (a := 0) l5_3_0_ok l5_3_0_hard l5_3_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 187, 161, 91, 14, 18, 306, byPair 58 45 2⟩) (E := 5) (start := 18) (stop := 32) (a := 0) l5_3_1_ok l5_3_1_hard l5_3_1_runs rfl (by decide +kernel))
theorem left69 : On 69 0 (2^23) := (((l5_0.side l5_1).side l5_2).side l5_3).on' (E := 5) (by decide +kernel)

theorem l6_0 : Zone 70 0 17 1 256 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 619, 320, 15, 17, 501, byPair 58 42 2⟩) (E := 6) (start := 0) (stop := 4) (a := 4) l6_0_0_ok l6_0_0_hard l6_0_0_runs rfl (by decide +kernel))
theorem l6_1 : Zone 70 0 17 256 65536 0 (2^23) :=
    (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 0) (stop := 9) (a := 0) l6_1_0_ok l6_1_0_hard l6_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 9) (stop := 18) (a := 0) l6_1_1_ok l6_1_1_hard l6_1_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 18) (stop := 27) (a := 0) l6_1_2_ok l6_1_2_hard l6_1_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 27) (stop := 36) (a := 0) l6_1_3_ok l6_1_3_hard l6_1_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 36) (stop := 45) (a := 0) l6_1_4_ok l6_1_4_hard l6_1_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 45) (stop := 54) (a := 0) l6_1_5_ok l6_1_5_hard l6_1_5_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 54) (stop := 63) (a := 0) l6_1_6_ok l6_1_6_hard l6_1_6_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 63) (stop := 64) (a := 0) l6_1_7_ok l6_1_7_hard l6_1_7_runs rfl (by decide +kernel))
theorem l6_2 : Zone 70 0 17 65536 130816 0 (2^23) :=
    (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 0) (stop := 9) (a := 0) l6_2_0_ok l6_2_0_hard l6_2_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 9) (stop := 18) (a := 0) l6_2_1_ok l6_2_1_hard l6_2_1_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 18) (stop := 27) (a := 0) l6_2_2_ok l6_2_2_hard l6_2_2_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 27) (stop := 36) (a := 0) l6_2_3_ok l6_2_3_hard l6_2_3_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 36) (stop := 45) (a := 0) l6_2_4_ok l6_2_4_hard l6_2_4_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 45) (stop := 54) (a := 0) l6_2_5_ok l6_2_5_hard l6_2_5_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 54) (stop := 63) (a := 0) l6_2_6_ok l6_2_6_hard l6_2_6_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 375, 317, 169, 12, 17, 496, byPair 58 42 2⟩) (E := 6) (start := 63) (stop := 64) (a := 0) l6_2_7_ok l6_2_7_hard l6_2_7_runs rfl (by decide +kernel))
theorem l6_3 : Zone 70 0 17 130816 131072 0 (2^23) :=
    (lane_part (z := ⟨80, 380, 619, 320, 15, 17, 501, byPair 58 42 2⟩) (E := 6) (start := 0) (stop := 4) (a := 4) l6_3_0_ok l6_3_0_hard l6_3_0_runs rfl (by decide +kernel))
theorem left70 : On 70 0 (2^23) := (((l6_0.side l6_1).side l6_2).side l6_3).on' (E := 6) (by decide +kernel)

end AsIfReal.Lgamma
