import AsIfReal.LgammaZone
import AsIf.MathCore.LgammaLane26
import AsIf.MathCore.LgammaLane28
import AsIf.MathCore.LgammaLane29
import AsIf.MathCore.LgammaLane30
import AsIf.MathCore.LgammaLane31
import AsIf.MathCore.LgammaLane32
import AsIf.MathCore.LgammaLane33
import AsIf.MathCore.LgammaLane34
import AsIf.MathCore.LgammaLane35
import AsIf.MathCore.LgammaLane36
import AsIf.MathCore.LgammaLane37
import AsIf.MathCore.LgammaLane38
import AsIf.MathCore.LgammaLane39
import AsIf.MathCore.LgammaLane40
import AsIf.MathCore.LgammaLane41
import AsIf.MathCore.LgammaLane42
import AsIf.MathCore.LgammaLane43
import AsIf.MathCore.LgammaLane44
import AsIf.MathCore.LgammaLane45
import AsIf.MathCore.LgammaLane46
import AsIf.MathCore.LgammaLane47
import AsIf.MathCore.LgammaLane48
import AsIf.MathCore.LgammaLane49
import AsIf.MathCore.LgammaLane50
import AsIf.MathCore.LgammaLane51
import AsIf.MathCore.LgammaLane60
import AsIf.MathCore.LgammaLane61
import AsIf.MathCore.LgammaLane64
import AsIf.MathCore.LgammaLane65

/-! The binades below `-1/2`: from `2^2` on, below `2^5`. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem l2_0 : Zone 66 0 21 1 256 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 135, 78, 14, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_0_0_ok l2_0_0_hard l2_0_0_runs rfl (by decide +kernel))
theorem l2_1 : Zone 66 0 21 256 65536 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 2) (a := 0) l2_1_0a_ok l2_1_0a_hard l2_1_0a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 2) (stop := 4) (a := 0) l2_1_0b_ok l2_1_0b_hard l2_1_0b_runs rfl (by decide +kernel))
theorem l2_2 : Zone 66 0 21 65536 262144 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 283, 152, 10, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 1) (a := 0) l2_2_0a_ok l2_2_0a_hard l2_2_0a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 360, 283, 152, 10, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 1) (stop := 4) (a := 0) l2_2_0b_ok l2_2_0b_hard l2_2_0b_runs rfl (by decide +kernel))
theorem l2_3 : Zone 66 0 21 262144 524288 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 255, 138, 9, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 1) (a := 0) l2_3_0a_ok l2_3_0a_hard l2_3_0a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 360, 255, 138, 9, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 1) (stop := 4) (a := 0) l2_3_0b_ok l2_3_0b_hard l2_3_0b_runs rfl (by decide +kernel))
theorem l2_4 : Zone 66 0 21 524288 786432 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 227, 124, 8, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_4_0_ok l2_4_0_hard l2_4_0_runs rfl (by decide +kernel))
theorem l2_5 : Zone 66 0 21 786432 1048576 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 271, 146, 9, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_5_0_ok l2_5_0_hard l2_5_0_runs rfl (by decide +kernel))
theorem l2_6 : Zone 66 0 21 1048576 1310720 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 271, 146, 9, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_6_0_ok l2_6_0_hard l2_6_0_runs rfl (by decide +kernel))
theorem l2_7 : Zone 66 0 21 1310720 1572864 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 227, 124, 8, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_7_0_ok l2_7_0_hard l2_7_0_runs rfl (by decide +kernel))
theorem l2_8 : Zone 66 0 21 1572864 1835008 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 255, 138, 9, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_8_0_ok l2_8_0_hard l2_8_0_runs rfl (by decide +kernel))
theorem l2_9 : Zone 66 0 21 1835008 2031616 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 283, 152, 10, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_9_0_ok l2_9_0_hard l2_9_0_runs rfl (by decide +kernel))
theorem l2_10 : Zone 66 0 21 2031616 2096896 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 2) (a := 0) l2_10_0a_ok l2_10_0a_hard l2_10_0a_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 360, 343, 182, 14, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 2) (stop := 4) (a := 0) l2_10_0b_ok l2_10_0b_hard l2_10_0b_runs rfl (by decide +kernel))
theorem l2_11 : Zone 66 0 21 2096896 2097152 0 (2^23) :=
    (lane_part (z := ⟨88, 360, 135, 78, 14, 21, 484, byPair 58 18 66⟩) (E := 2) (start := 0) (stop := 4) (a := 0) l2_11_0_ok l2_11_0_hard l2_11_0_runs rfl (by decide +kernel))
theorem left66 : On 66 0 (2^23) := (((((((((((l2_0.side l2_1).side l2_2).side l2_3).side l2_4).side l2_5).side l2_6).side l2_7).side l2_8).side l2_9).side l2_10).side l2_11).on' (E := 2) (by decide +kernel)

theorem l3_0 : Zone 67 0 20 1 128 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 109, 65, 14, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_0_0_ok l3_0_0_hard l3_0_0_runs rfl (by decide +kernel))
theorem l3_1 : Zone 67 0 20 128 32768 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 317, 169, 14, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_1_0_ok l3_1_0_hard l3_1_0_runs rfl (by decide +kernel))
theorem l3_2 : Zone 67 0 20 32768 131072 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_2_0_ok l3_2_0_hard l3_2_0_runs rfl (by decide +kernel))
theorem l3_3 : Zone 67 0 20 131072 262144 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_3_0_ok l3_3_0_hard l3_3_0_runs rfl (by decide +kernel))
theorem l3_4 : Zone 67 0 20 262144 393216 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 213, 117, 8, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_4_0_ok l3_4_0_hard l3_4_0_runs rfl (by decide +kernel))
theorem l3_5 : Zone 67 0 20 393216 524288 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 255, 138, 9, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_5_0_ok l3_5_0_hard l3_5_0_runs rfl (by decide +kernel))
theorem l3_6 : Zone 67 0 20 524288 655360 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 255, 138, 9, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_6_0_ok l3_6_0_hard l3_6_0_runs rfl (by decide +kernel))
theorem l3_7 : Zone 67 0 20 655360 786432 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 213, 117, 8, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_7_0_ok l3_7_0_hard l3_7_0_runs rfl (by decide +kernel))
theorem l3_8 : Zone 67 0 20 786432 917504 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_8_0_ok l3_8_0_hard l3_8_0_runs rfl (by decide +kernel))
theorem l3_9 : Zone 67 0 20 917504 1015808 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 265, 143, 10, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_9_0_ok l3_9_0_hard l3_9_0_runs rfl (by decide +kernel))
theorem l3_10 : Zone 67 0 20 1015808 1048320 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 317, 169, 14, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_10_0_ok l3_10_0_hard l3_10_0_runs rfl (by decide +kernel))
theorem l3_11 : Zone 67 0 20 1048320 1048576 0 (2^23) :=
    (lane_part (z := ⟨88, 285, 135, 78, 14, 20, 410, byPair 58 56 72⟩) (E := 3) (start := 0) (stop := 8) (a := 0) l3_11_0_ok l3_11_0_hard l3_11_0_runs rfl (by decide +kernel))
theorem left67 : On 67 0 (2^23) := (((((((((((l3_0.side l3_1).side l3_2).side l3_3).side l3_4).side l3_5).side l3_6).side l3_7).side l3_8).side l3_9).side l3_10).side l3_11).on' (E := 3) (by decide +kernel)

theorem l4_0 : Zone 68 0 19 1 128 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 109, 65, 14, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_0_0_ok l4_0_0_hard l4_0_0_runs rfl (by decide +kernel))
theorem l4_1 : Zone 68 0 19 128 16384 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 291, 156, 14, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 14) (a := 0) l4_1_0_ok l4_1_0_hard l4_1_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 234, 291, 156, 14, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 14) (stop := 16) (a := 0) l4_1_1_ok l4_1_1_hard l4_1_1_runs rfl (by decide +kernel))
theorem l4_2 : Zone 68 0 19 16384 65536 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 295, 158, 12, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_2_0_ok l4_2_0_hard l4_2_0_runs rfl (by decide +kernel))
theorem l4_3 : Zone 68 0 19 65536 131072 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_3_0_ok l4_3_0_hard l4_3_0_runs rfl (by decide +kernel))
theorem l4_4 : Zone 68 0 19 131072 196608 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_4_0_ok l4_4_0_hard l4_4_0_runs rfl (by decide +kernel))
theorem l4_5 : Zone 68 0 19 196608 262144 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 239, 130, 9, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_5_0_ok l4_5_0_hard l4_5_0_runs rfl (by decide +kernel))
theorem l4_6 : Zone 68 0 19 262144 327680 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 239, 130, 9, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_6_0_ok l4_6_0_hard l4_6_0_runs rfl (by decide +kernel))
theorem l4_7 : Zone 68 0 19 327680 393216 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_7_0_ok l4_7_0_hard l4_7_0_runs rfl (by decide +kernel))
theorem l4_8 : Zone 68 0 19 393216 458752 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 265, 143, 10, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_8_0_ok l4_8_0_hard l4_8_0_runs rfl (by decide +kernel))
theorem l4_9 : Zone 68 0 19 458752 507904 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 295, 158, 12, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_9_0_ok l4_9_0_hard l4_9_0_runs rfl (by decide +kernel))
theorem l4_10 : Zone 68 0 19 507904 524160 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 291, 156, 14, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 14) (a := 0) l4_10_0_ok l4_10_0_hard l4_10_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨80, 234, 291, 156, 14, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 14) (stop := 16) (a := 0) l4_10_1_ok l4_10_1_hard l4_10_1_runs rfl (by decide +kernel))
theorem l4_11 : Zone 68 0 19 524160 524288 0 (2^23) :=
    (lane_part (z := ⟨80, 234, 109, 65, 14, 19, 352, byPair 58 50 2⟩) (E := 4) (start := 0) (stop := 16) (a := 0) l4_11_0_ok l4_11_0_hard l4_11_0_runs rfl (by decide +kernel))
theorem left68 : On 68 0 (2^23) := (((((((((((l4_0.side l4_1).side l4_2).side l4_3).side l4_4).side l4_5).side l4_6).side l4_7).side l4_8).side l4_9).side l4_10).side l4_11).on' (E := 4) (by decide +kernel)

end AsIfReal.Lgamma
