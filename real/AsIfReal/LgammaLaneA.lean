import AsIfReal.LgammaZone
import AsIf.MathCore.LgammaLane1
import AsIf.MathCore.LgammaLane2
import AsIf.MathCore.LgammaLane3
import AsIf.MathCore.LgammaLane4
import AsIf.MathCore.LgammaLane5
import AsIf.MathCore.LgammaLane6
import AsIf.MathCore.LgammaLane7
import AsIf.MathCore.LgammaLane8
import AsIf.MathCore.LgammaLane9
import AsIf.MathCore.LgammaLane10
import AsIf.MathCore.LgammaLane11
import AsIf.MathCore.LgammaLane12
import AsIf.MathCore.LgammaLane13
import AsIf.MathCore.LgammaLane14
import AsIf.MathCore.LgammaLane15
import AsIf.MathCore.LgammaLane16
import AsIf.MathCore.LgammaLane17
import AsIf.MathCore.LgammaLane18
import AsIf.MathCore.LgammaLane19
import AsIf.MathCore.LgammaLane20
import AsIf.MathCore.LgammaLane21
import AsIf.MathCore.LgammaLane22
import AsIf.MathCore.LgammaLane23
import AsIf.MathCore.LgammaLane24
import AsIf.MathCore.LgammaLane25
import AsIf.MathCore.LgammaLane26
import AsIf.MathCore.LgammaLane27
import AsIf.MathCore.LgammaLane239

/-! The binades below `-1/2`: from `2^-1` on, below `2^2`. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem lh_0 : Zone 63 (2^23) 24 8388610 9437184 0 (2^23) :=
    (half_part (z := ⟨88, 805, 223, 122, 7, 24, 926, byPair 58 30 1⟩) lh_0_0_ok lh_0_0_hard lh_0_0_runs rfl (by decide +kernel))
theorem lh_1 : Zone 63 (2^23) 24 9437184 10485760 0 (2^23) :=
    (half_part (z := ⟨88, 805, 223, 122, 7, 24, 926, byPair 58 30 1⟩) lh_1_0_ok lh_1_0_hard lh_1_0_runs rfl (by decide +kernel))
theorem lh_2 : Zone 63 (2^23) 24 10485760 11534336 0 (2^23) :=
    (half_part (z := ⟨88, 805, 223, 122, 7, 24, 926, byPair 58 30 1⟩) lh_2_0_ok lh_2_0_hard lh_2_0_runs rfl (by decide +kernel))
theorem lh_3 : Zone 63 (2^23) 24 11534336 12582912 0 (2^23) :=
    (half_part (z := ⟨88, 805, 223, 122, 7, 24, 926, byPair 58 30 1⟩) lh_3_0_ok lh_3_0_hard lh_3_0_runs rfl (by decide +kernel))
theorem lh_4 : Zone 63 (2^23) 24 12582912 13631488 0 (2^23) :=
    (half_part (z := ⟨88, 805, 211, 116, 7, 24, 926, byPair 58 30 1⟩) lh_4_0_ok lh_4_0_hard lh_4_0_runs rfl (by decide +kernel))
theorem lh_5 : Zone 63 (2^23) 24 13631488 14680064 0 (2^23) :=
    (half_part (z := ⟨88, 805, 211, 116, 7, 24, 926, byPair 58 30 1⟩) lh_5_0_ok lh_5_0_hard lh_5_0_runs rfl (by decide +kernel))
theorem lh_6 : Zone 63 (2^23) 24 14680064 15728640 0 (2^23) :=
    (half_part (z := ⟨88, 805, 241, 131, 8, 24, 926, byPair 58 30 1⟩) lh_6_0_ok lh_6_0_hard lh_6_0_runs rfl (by decide +kernel))
theorem lh_7 : Zone 63 (2^23) 24 15728640 16515072 0 (2^23) :=
    (half_part (z := ⟨88, 805, 301, 161, 10, 24, 926, byPair 58 30 1⟩) lh_7_0_ok lh_7_0_hard lh_7_0_runs rfl (by decide +kernel))
theorem lh_8 : Zone 63 (2^23) 24 16515072 16776704 0 (2^23) :=
    (half_part (z := ⟨88, 805, 395, 208, 14, 24, 926, byPair 58 30 1⟩) lh_8_0_ok lh_8_0_hard lh_8_0_runs rfl (by decide +kernel))
theorem lh_9 : Zone 63 (2^23) 24 16776704 16777216 0 (2^23) :=
    (half_part (z := ⟨88, 805, 161, 91, 14, 24, 926, byPair 58 30 1⟩) lh_9_0_ok lh_9_0_hard lh_9_0_runs rfl (by decide +kernel))
theorem left63 : On 63 0 (2^23) := (((((((((((half_first (n := 12) (by decide +kernel)).side lh_0).side lh_1).side lh_2).side lh_3).side lh_4).side lh_5).side lh_6).side lh_7).side lh_8).side lh_9).half' (by decide +kernel)

theorem l0_0 : Zone 64 0 23 1 256 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 135, 78, 14, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_0_0_ok l0_0_0_hard l0_0_0_runs rfl (by decide +kernel))
theorem l0_1 : Zone 64 0 23 256 131072 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 369, 195, 14, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_1_0_ok l0_1_0_hard l0_1_0_runs rfl (by decide +kernel))
theorem l0_2 : Zone 64 0 23 131072 524288 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 361, 191, 12, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_2_0_ok l0_2_0_hard l0_2_0_runs rfl (by decide +kernel))
theorem l0_3 : Zone 64 0 23 524288 1048576 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 301, 161, 10, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_3_0_ok l0_3_0_hard l0_3_0_runs rfl (by decide +kernel))
theorem l0_4 : Zone 64 0 23 1048576 2097152 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 241, 131, 8, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_4_0_ok l0_4_0_hard l0_4_0_runs rfl (by decide +kernel))
theorem l0_5 : Zone 64 0 23 2097152 3145728 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 211, 116, 7, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_5_0_ok l0_5_0_hard l0_5_0_runs rfl (by decide +kernel))
theorem l0_6 : Zone 64 0 23 3145728 4194304 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 223, 122, 7, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_6_0_ok l0_6_0_hard l0_6_0_runs rfl (by decide +kernel))
theorem l0_7 : Zone 64 0 23 4194304 5242880 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 223, 122, 7, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_7_0_ok l0_7_0_hard l0_7_0_runs rfl (by decide +kernel))
theorem l0_8 : Zone 64 0 23 5242880 6291456 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 211, 116, 7, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_8_0_ok l0_8_0_hard l0_8_0_runs rfl (by decide +kernel))
theorem l0_9 : Zone 64 0 23 6291456 7340032 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 241, 131, 8, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_9_0_ok l0_9_0_hard l0_9_0_runs rfl (by decide +kernel))
theorem l0_10 : Zone 64 0 23 7340032 7864320 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 301, 161, 10, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_10_0_ok l0_10_0_hard l0_10_0_runs rfl (by decide +kernel))
theorem l0_11 : Zone 64 0 23 7864320 8257536 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 361, 191, 12, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_11_0_ok l0_11_0_hard l0_11_0_runs rfl (by decide +kernel))
theorem l0_12 : Zone 64 0 23 8257536 8388096 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 369, 195, 14, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_12_0_ok l0_12_0_hard l0_12_0_runs rfl (by decide +kernel))
theorem l0_13 : Zone 64 0 23 8388096 8388608 0 (2^23) :=
    (lane_part (z := ⟨88, 550, 161, 91, 14, 23, 672, byPair 58 30 30⟩) (E := 0) (start := 0) (stop := 1) (a := 0) l0_13_0_ok l0_13_0_hard l0_13_0_runs rfl (by decide +kernel))
theorem left64 : On 64 0 (2^23) := (((((((((((((l0_0.side l0_1).side l0_2).side l0_3).side l0_4).side l0_5).side l0_6).side l0_7).side l0_8).side l0_9).side l0_10).side l0_11).side l0_12).side l0_13).on' (E := 0) (by decide +kernel)

theorem l1_0 : Zone 65 0 22 1 256 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 135, 78, 14, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_0_0_ok l1_0_0_hard l1_0_0_runs rfl (by decide +kernel))
theorem l1_1 : Zone 65 0 22 256 65536 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 343, 182, 14, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_1_0_ok l1_1_0_hard l1_1_0_runs rfl (by decide +kernel))
theorem l1_2 : Zone 65 0 22 65536 262144 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 339, 180, 12, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_2_0_ok l1_2_0_hard l1_2_0_runs rfl (by decide +kernel))
theorem l1_3 : Zone 65 0 22 262144 524288 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 283, 152, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_3_0_ok l1_3_0_hard l1_3_0_runs rfl (by decide +kernel))
theorem l1_4 : Zone 65 0 22 524288 557056 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_4_0_ok l1_4_0_hard l1_4_0_runs rfl (by decide +kernel))
theorem l1_5 : Zone 65 0 22 557056 589824 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_5_0_ok l1_5_0_hard l1_5_0_runs rfl (by decide +kernel))
theorem l1_6 : Zone 65 0 22 589824 622592 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 1) (a := 0) l1_6_0_ok l1_6_0_hard l1_6_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 1) (stop := 2) (a := 0) l1_6_1_ok l1_6_1_hard l1_6_1_runs rfl (by decide +kernel))
theorem l1_7 : Zone 65 0 22 622592 655360 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_7_0_ok l1_7_0_hard l1_7_0_runs rfl (by decide +kernel))
theorem l1_8 : Zone 65 0 22 655360 786432 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_8_0_ok l1_8_0_hard l1_8_0_runs rfl (by decide +kernel))
theorem l1_9 : Zone 65 0 22 786432 917504 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_9_0_ok l1_9_0_hard l1_9_0_runs rfl (by decide +kernel))
theorem l1_10 : Zone 65 0 22 917504 1048576 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_10_0_ok l1_10_0_hard l1_10_0_runs rfl (by decide +kernel))
theorem l1_11 : Zone 65 0 22 1048576 1572864 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 199, 110, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_11_0_ok l1_11_0_hard l1_11_0_runs rfl (by decide +kernel))
theorem l1_12 : Zone 65 0 22 1572864 1638400 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_12_0_ok l1_12_0_hard l1_12_0_runs rfl (by decide +kernel))
theorem l1_13 : Zone 65 0 22 1638400 1703936 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_13_0_ok l1_13_0_hard l1_13_0_runs rfl (by decide +kernel))
theorem l1_14 : Zone 65 0 22 1703936 1769472 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_14_0_ok l1_14_0_hard l1_14_0_runs rfl (by decide +kernel))
theorem l1_15 : Zone 65 0 22 1769472 1835008 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_15_0_ok l1_15_0_hard l1_15_0_runs rfl (by decide +kernel))
theorem l1_16 : Zone 65 0 22 1835008 1900544 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_16_0_ok l1_16_0_hard l1_16_0_runs rfl (by decide +kernel))
theorem l1_17 : Zone 65 0 22 1900544 1908736 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 187, 104, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_17_0_ok l1_17_0_hard l1_17_0_runs rfl (by decide +kernel))
theorem l1_18 : Zone 65 0 22 1908736 1912832 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 175, 98, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_18_0_ok l1_18_0_hard l1_18_0_runs rfl (by decide +kernel))
theorem l1_19 : Zone 65 0 22 1912832 1916928 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 175, 98, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 1) (a := 0) l1_19_0_ok l1_19_0_hard l1_19_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 441, 175, 98, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 1) (stop := 2) (a := 0) l1_19_1_ok l1_19_1_hard l1_19_1_runs rfl (by decide +kernel))
theorem l1_20 : Zone 65 0 22 1916928 1921024 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 175, 98, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 1) (a := 0) l1_20_0_ok l1_20_0_hard l1_20_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 441, 175, 98, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 1) (stop := 2) (a := 0) l1_20_1_ok l1_20_1_hard l1_20_1_runs rfl (by decide +kernel))
theorem l1_21 : Zone 65 0 22 1921024 1925120 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 175, 98, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_21_0_ok l1_21_0_hard l1_21_0_runs rfl (by decide +kernel))
theorem l1_22 : Zone 65 0 22 1925120 1933312 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 187, 104, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_22_0_ok l1_22_0_hard l1_22_0_runs rfl (by decide +kernel))
theorem l1_23 : Zone 65 0 22 1933312 1966080 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_23_0_ok l1_23_0_hard l1_23_0_runs rfl (by decide +kernel))
theorem l1_24 : Zone 65 0 22 1966080 2031616 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_24_0_ok l1_24_0_hard l1_24_0_runs rfl (by decide +kernel))
theorem l1_25 : Zone 65 0 22 2031616 2097152 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 211, 116, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_25_0_ok l1_25_0_hard l1_25_0_runs rfl (by decide +kernel))
theorem l1_26 : Zone 65 0 22 2097152 2621440 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 1) (a := 0) l1_26_0_ok l1_26_0_hard l1_26_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 1) (stop := 2) (a := 0) l1_26_1_ok l1_26_1_hard l1_26_1_runs rfl (by decide +kernel))
theorem l1_27 : Zone 65 0 22 2621440 2686976 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_27_0_ok l1_27_0_hard l1_27_0_runs rfl (by decide +kernel))
theorem l1_28 : Zone 65 0 22 2686976 2752512 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_28_0_ok l1_28_0_hard l1_28_0_runs rfl (by decide +kernel))
theorem l1_29 : Zone 65 0 22 2752512 2818048 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_29_0_ok l1_29_0_hard l1_29_0_runs rfl (by decide +kernel))
theorem l1_30 : Zone 65 0 22 2818048 2883584 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 241, 131, 8, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_30_0_ok l1_30_0_hard l1_30_0_runs rfl (by decide +kernel))
theorem l1_31 : Zone 65 0 22 2883584 2949120 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_31_0_ok l1_31_0_hard l1_31_0_runs rfl (by decide +kernel))
theorem l1_32 : Zone 65 0 22 2949120 3014656 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_32_0_ok l1_32_0_hard l1_32_0_runs rfl (by decide +kernel))
theorem l1_33 : Zone 65 0 22 3014656 3080192 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_33_0_ok l1_33_0_hard l1_33_0_runs rfl (by decide +kernel))
theorem l1_34 : Zone 65 0 22 3080192 3112960 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_34_0_ok l1_34_0_hard l1_34_0_runs rfl (by decide +kernel))
theorem l1_35 : Zone 65 0 22 3112960 3129344 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 199, 110, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_35_0_ok l1_35_0_hard l1_35_0_runs rfl (by decide +kernel))
theorem l1_36 : Zone 65 0 22 3129344 3133440 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 175, 98, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_36_0_ok l1_36_0_hard l1_36_0_runs rfl (by decide +kernel))
theorem l1_37 : Zone 65 0 22 3133440 3135488 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 163, 92, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_37_0_ok l1_37_0_hard l1_37_0_runs rfl (by decide +kernel))
theorem l1_38 : Zone 65 0 22 3135488 3136512 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 151, 86, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 1) (a := 0) l1_38_0_ok l1_38_0_hard l1_38_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 441, 151, 86, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 1) (stop := 2) (a := 0) l1_38_1_ok l1_38_1_hard l1_38_1_runs rfl (by decide +kernel))
theorem l1_39 : Zone 65 0 22 3136512 3137536 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 151, 86, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_39_0_ok l1_39_0_hard l1_39_0_runs rfl (by decide +kernel))
theorem l1_40 : Zone 65 0 22 3137536 3145728 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 187, 104, 7, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_40_0_ok l1_40_0_hard l1_40_0_runs rfl (by decide +kernel))
theorem l1_41 : Zone 65 0 22 3145728 3276800 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 1) (a := 0) l1_41_0_ok l1_41_0_hard l1_41_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 441, 271, 146, 9, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 1) (stop := 2) (a := 0) l1_41_1_ok l1_41_1_hard l1_41_1_runs rfl (by decide +kernel))
theorem l1_42 : Zone 65 0 22 3276800 3407872 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_42_0_ok l1_42_0_hard l1_42_0_runs rfl (by decide +kernel))
theorem l1_43 : Zone 65 0 22 3407872 3538944 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_43_0_ok l1_43_0_hard l1_43_0_runs rfl (by decide +kernel))
theorem l1_44 : Zone 65 0 22 3538944 3670016 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_44_0_ok l1_44_0_hard l1_44_0_runs rfl (by decide +kernel))
theorem l1_45 : Zone 65 0 22 3670016 3932160 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 301, 161, 10, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_45_0_ok l1_45_0_hard l1_45_0_runs rfl (by decide +kernel))
theorem l1_46 : Zone 65 0 22 3932160 3997696 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 339, 180, 12, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_46_0_ok l1_46_0_hard l1_46_0_runs rfl (by decide +kernel))
theorem l1_47 : Zone 65 0 22 3997696 4063232 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 395, 208, 14, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 1) (a := 0) l1_47_0_ok l1_47_0_hard l1_47_0_runs rfl (by decide +kernel))
    |>.trans (lane_part (z := ⟨88, 441, 395, 208, 14, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 1) (stop := 2) (a := 0) l1_47_1_ok l1_47_1_hard l1_47_1_runs rfl (by decide +kernel))
theorem l1_48 : Zone 65 0 22 4063232 4128768 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 317, 169, 12, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_48_0_ok l1_48_0_hard l1_48_0_runs rfl (by decide +kernel))
theorem l1_49 : Zone 65 0 22 4128768 4194048 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 343, 182, 14, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_49_0_ok l1_49_0_hard l1_49_0_runs rfl (by decide +kernel))
theorem l1_50 : Zone 65 0 22 4194048 4194304 0 (2^23) :=
    (lane_part (z := ⟨88, 441, 135, 78, 14, 22, 563, byPair 58 18 42⟩) (E := 1) (start := 0) (stop := 2) (a := 0) l1_50_0_ok l1_50_0_hard l1_50_0_runs rfl (by decide +kernel))
theorem left65 : On 65 0 (2^23) := ((((((((((((((((((((((((((((((((((((((((((((((((((l1_0.side l1_1).side l1_2).side l1_3).side l1_4).side l1_5).side l1_6).side l1_7).side l1_8).side l1_9).side l1_10).side l1_11).side l1_12).side l1_13).side l1_14).side l1_15).side l1_16).side l1_17).side l1_18).side l1_19).side l1_20).side l1_21).side l1_22).side l1_23).side l1_24).side l1_25).side l1_26).side l1_27).side l1_28).side l1_29).side l1_30).side l1_31).side l1_32).side l1_33).side l1_34).side l1_35).side l1_36).side l1_37).side l1_38).side l1_39).side l1_40).side l1_41).side l1_42).side l1_43).side l1_44).side l1_45).side l1_46).side l1_47).side l1_48).side l1_49).side l1_50).on' (E := 1) (by decide +kernel)

end AsIfReal.Lgamma
