import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! The inputs that the sweeps of `logndtrf` skip, part 5: each is computed on its own. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span199_points_0 : span199.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span199_points_1 : span199.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span199_points_2 : span199.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span199_points_3 : span199.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 7 = true := by decide +kernel
theorem span199_points_upto_1 : span199.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span199_points_0 span199_points_1 rfl rfl
theorem span199_points_upto_2 : span199.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span199_points_upto_1 span199_points_2 rfl rfl
theorem span199_points : span199.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span199.skip.length = true :=
  pointRange_join span199_points_upto_2 span199_points_3 rfl rfl
theorem span200_points_0 : span200.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span200_points_1 : span200.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span200_points : span200.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span200.skip.length = true :=
  pointRange_join span200_points_0 span200_points_1 rfl rfl
theorem span201_points_0 : span201.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span201_points_1 : span201.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span201_points_2 : span201.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 6 = true := by decide +kernel
theorem span201_points_upto_1 : span201.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span201_points_0 span201_points_1 rfl rfl
theorem span201_points : span201.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span201.skip.length = true :=
  pointRange_join span201_points_upto_1 span201_points_2 rfl rfl
theorem span202_points_0 : span202.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span202_points_1 : span202.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span202_points_2 : span202.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 2 = true := by decide +kernel
theorem span202_points_upto_1 : span202.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span202_points_0 span202_points_1 rfl rfl
theorem span202_points : span202.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span202.skip.length = true :=
  pointRange_join span202_points_upto_1 span202_points_2 rfl rfl
theorem span203_points_0 : span203.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span203_points_1 : span203.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span203_points_2 : span203.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span203_points_3 : span203.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 1 = true := by decide +kernel
theorem span203_points_upto_1 : span203.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span203_points_0 span203_points_1 rfl rfl
theorem span203_points_upto_2 : span203.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span203_points_upto_1 span203_points_2 rfl rfl
theorem span203_points : span203.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span203.skip.length = true :=
  pointRange_join span203_points_upto_2 span203_points_3 rfl rfl
theorem span204_points_0 : span204.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span204_points_1 : span204.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span204_points_2 : span204.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 2 = true := by decide +kernel
theorem span204_points_upto_1 : span204.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span204_points_0 span204_points_1 rfl rfl
theorem span204_points : span204.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span204.skip.length = true :=
  pointRange_join span204_points_upto_1 span204_points_2 rfl rfl
theorem span205_points_0 : span205.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span205_points_1 : span205.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span205_points : span205.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span205.skip.length = true :=
  pointRange_join span205_points_0 span205_points_1 rfl rfl
theorem span206_points_0 : span206.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span206_points_1 : span206.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span206_points_2 : span206.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 2 = true := by decide +kernel
theorem span206_points_upto_1 : span206.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span206_points_0 span206_points_1 rfl rfl
theorem span206_points : span206.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span206.skip.length = true :=
  pointRange_join span206_points_upto_1 span206_points_2 rfl rfl
theorem span207_points_0 : span207.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span207_points_1 : span207.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span207_points : span207.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span207.skip.length = true :=
  pointRange_join span207_points_0 span207_points_1 rfl rfl
theorem span208_points : span208.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span208.skip.length = true := by decide +kernel
theorem span209_points : span209.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span209.skip.length = true := by decide +kernel
theorem span210_points : span210.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span210.skip.length = true := by decide +kernel
theorem span211_points : span211.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span211.skip.length = true := by decide +kernel
theorem span212_points : span212.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span212.skip.length = true := by decide +kernel
theorem span213_points : span213.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span213.skip.length = true := by decide +kernel
theorem span214_points : span214.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span214.skip.length = true := by decide +kernel
theorem span215_points_0 : span215.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span215_points_1 : span215.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 2 = true := by decide +kernel
theorem span215_points : span215.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span215.skip.length = true :=
  pointRange_join span215_points_0 span215_points_1 rfl rfl
theorem span216_points : span216.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span216.skip.length = true := by decide +kernel
theorem span217_points : span217.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span217.skip.length = true := by decide +kernel
theorem span218_points : span218.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span218.skip.length = true := by decide +kernel
theorem span219_points : span219.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span219.skip.length = true := by decide +kernel
theorem span220_points : span220.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span220.skip.length = true := by decide +kernel
theorem span221_points : span221.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span221.skip.length = true := by decide +kernel
theorem span222_points : span222.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span222.skip.length = true := by decide +kernel
theorem span223_points : span223.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span223.skip.length = true := by decide +kernel
theorem span224_points : span224.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span224.skip.length = true := by decide +kernel
theorem span225_points : span225.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span225.skip.length = true := by decide +kernel
theorem span226_points : span226.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span226.skip.length = true := by decide +kernel
theorem span227_points : span227.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span227.skip.length = true := by decide +kernel
theorem span228_points : span228.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span228.skip.length = true := by decide +kernel
theorem span229_points : span229.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span229.skip.length = true := by decide +kernel
theorem span230_points : span230.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span230.skip.length = true := by decide +kernel
theorem span231_points : span231.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span231.skip.length = true := by decide +kernel
theorem span232_points : span232.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span232.skip.length = true := by decide +kernel
theorem span233_points : span233.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span233.skip.length = true := by decide +kernel
theorem span234_points_0 : span234.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span234_points_1 : span234.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 3 = true := by decide +kernel
theorem span234_points : span234.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span234.skip.length = true :=
  pointRange_join span234_points_0 span234_points_1 rfl rfl
theorem span235_points : span235.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span235.skip.length = true := by decide +kernel
theorem span236_points : span236.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span236.skip.length = true := by decide +kernel
theorem span237_points_0 : span237.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span237_points_1 : span237.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 6 = true := by decide +kernel
theorem span237_points : span237.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span237.skip.length = true :=
  pointRange_join span237_points_0 span237_points_1 rfl rfl
theorem span238_points : span238.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span238.skip.length = true := by decide +kernel
theorem span239_points : span239.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span239.skip.length = true := by decide +kernel
theorem span240_points_0 : span240.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span240_points_1 : span240.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 3 = true := by decide +kernel
theorem span240_points : span240.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span240.skip.length = true :=
  pointRange_join span240_points_0 span240_points_1 rfl rfl
theorem span241_points : span241.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span241.skip.length = true := by decide +kernel
theorem span242_points : span242.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span242.skip.length = true := by decide +kernel
theorem span243_points : span243.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span243.skip.length = true := by decide +kernel
theorem span244_points_0 : span244.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span244_points_1 : span244.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 2 = true := by decide +kernel
theorem span244_points : span244.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span244.skip.length = true :=
  pointRange_join span244_points_0 span244_points_1 rfl rfl
theorem span245_points : span245.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span245.skip.length = true := by decide +kernel
theorem span246_points : span246.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span246.skip.length = true := by decide +kernel
theorem span247_points : span247.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span247.skip.length = true := by decide +kernel
theorem span248_points : span248.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span248.skip.length = true := by decide +kernel
theorem span249_points : span249.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span249.skip.length = true := by decide +kernel
theorem span250_points : span250.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span250.skip.length = true := by decide +kernel
theorem span251_points : span251.points (farAt 1 invRoot (2^48) 3 1 14) [] (codeF 3 true 3) 0 span251.skip.length = true := by decide +kernel
theorem span252_points_0 : span252.points (farAt 1 invRoot (2^48) 4 1 14) [] (codeF 3 true 4) 0 10 = true := by decide +kernel
theorem span252_points_1 : span252.points (farAt 1 invRoot (2^48) 4 1 14) [] (codeF 3 true 4) 10 3 = true := by decide +kernel
theorem span252_points : span252.points (farAt 1 invRoot (2^48) 4 1 14) [] (codeF 3 true 4) 0 span252.skip.length = true :=
  pointRange_join span252_points_0 span252_points_1 rfl rfl
theorem span253_points_0 : span253.points (farAt 1 invRoot (2^48) 5 1 14) [] (codeF 3 true 5) 0 10 = true := by decide +kernel
theorem span253_points_1 : span253.points (farAt 1 invRoot (2^48) 5 1 14) [] (codeF 3 true 5) 10 2 = true := by decide +kernel
theorem span253_points : span253.points (farAt 1 invRoot (2^48) 5 1 14) [] (codeF 3 true 5) 0 span253.skip.length = true :=
  pointRange_join span253_points_0 span253_points_1 rfl rfl
theorem span254_points : span254.points (farAt 1 invRoot (2^48) 6 1 14) [] (codeF 3 true 6) 0 span254.skip.length = true := by decide +kernel
theorem span255_points : span255.points (farAt 1 invRoot (2^48) 6 1 14) [] (codeF 3 true 6) 0 span255.skip.length = true := by decide +kernel
theorem span256_points : span256.points (farAt 1 invRoot (2^48) 6 1 14) [] (codeF 3 true 6) 0 span256.skip.length = true := by decide +kernel
theorem span257_points_0 : span257.points (farAt 1 invRoot (2^48) 7 1 14) [] (codeF 3 true 7) 0 10 = true := by decide +kernel
theorem span257_points_1 : span257.points (farAt 1 invRoot (2^48) 7 1 14) [] (codeF 3 true 7) 10 1 = true := by decide +kernel
theorem span257_points : span257.points (farAt 1 invRoot (2^48) 7 1 14) [] (codeF 3 true 7) 0 span257.skip.length = true :=
  pointRange_join span257_points_0 span257_points_1 rfl rfl
theorem span258_points_0 : span258.points (farAt 1 invRoot (2^48) 8 1 14) [] (codeF 3 true 8) 0 10 = true := by decide +kernel
theorem span258_points_1 : span258.points (farAt 1 invRoot (2^48) 8 1 14) [] (codeF 3 true 8) 10 2 = true := by decide +kernel
theorem span258_points : span258.points (farAt 1 invRoot (2^48) 8 1 14) [] (codeF 3 true 8) 0 span258.skip.length = true :=
  pointRange_join span258_points_0 span258_points_1 rfl rfl
theorem span259_points : span259.points (farAt 1 invRoot (2^48) 9 1 14) [] (codeF 3 true 9) 0 span259.skip.length = true := by decide +kernel
theorem span260_points : span260.points (farAt 1 invRoot (2^48) 9 1 14) [] (codeF 3 true 9) 0 span260.skip.length = true := by decide +kernel
theorem span261_points : span261.points (farAt 1 invRoot (2^48) 10 1 14) [] (codeF 3 true 10) 0 span261.skip.length = true := by decide +kernel
theorem span262_points : span262.points (farAt 1 invRoot (2^48) 10 1 14) [] (codeF 3 true 10) 0 span262.skip.length = true := by decide +kernel
theorem span263_points : span263.points (farAt 1 invRoot (2^48) 10 1 14) [] (codeF 3 true 10) 0 span263.skip.length = true := by decide +kernel
theorem span264_points : span264.points (farAt 1 invRoot (2^48) 10 1 14) [] (codeF 3 true 10) 0 span264.skip.length = true := by decide +kernel
theorem span265_points : span265.points (farAt 1 invRoot (2^48) 10 1 14) [] (codeF 3 true 10) 0 span265.skip.length = true := by decide +kernel
theorem span266_points : span266.points (farAt 1 invRoot (2^48) 11 1 14) [] (codeF 3 true 11) 0 span266.skip.length = true := by decide +kernel
theorem span267_points : span267.points (farAt 1 invRoot (2^48) 11 1 14) [] (codeF 3 true 11) 0 span267.skip.length = true := by decide +kernel
theorem span268_points : span268.points (farAt 1 invRoot (2^48) 11 1 14) [] (codeF 3 true 11) 0 span268.skip.length = true := by decide +kernel
theorem span269_points : span269.points (farAt 1 invRoot (2^48) 11 1 14) [] (codeF 3 true 11) 0 span269.skip.length = true := by decide +kernel
theorem span270_points : span270.points (farAt 1 invRoot (2^48) 12 1 14) [] (codeF 3 true 12) 0 span270.skip.length = true := by decide +kernel
theorem span271_points : span271.points (farAt 1 invRoot (2^48) 13 1 14) [] (codeF 3 true 13) 0 span271.skip.length = true := by decide +kernel
theorem span272_points_0 : span272.points (farAt 1 invRoot (2^48) 14 1 14) [] (codeF 3 true 14) 0 10 = true := by decide +kernel
theorem span272_points_1 : span272.points (farAt 1 invRoot (2^48) 14 1 14) [] (codeF 3 true 14) 10 8 = true := by decide +kernel
theorem span272_points : span272.points (farAt 1 invRoot (2^48) 14 1 14) [] (codeF 3 true 14) 0 span272.skip.length = true :=
  pointRange_join span272_points_0 span272_points_1 rfl rfl
theorem span273_points_0 : span273.points (farAt 1 invRoot (2^48) 15 1 14) [] (codeF 3 true 15) 0 10 = true := by decide +kernel
theorem span273_points_1 : span273.points (farAt 1 invRoot (2^48) 15 1 14) [] (codeF 3 true 15) 10 9 = true := by decide +kernel
theorem span273_points : span273.points (farAt 1 invRoot (2^48) 15 1 14) [] (codeF 3 true 15) 0 span273.skip.length = true :=
  pointRange_join span273_points_0 span273_points_1 rfl rfl
theorem span274_points_0 : span274.points (farAt 1 invRoot (2^48) 16 1 14) [] (codeF 3 true 16) 0 10 = true := by decide +kernel
theorem span274_points_1 : span274.points (farAt 1 invRoot (2^48) 16 1 14) [] (codeF 3 true 16) 10 3 = true := by decide +kernel
theorem span274_points : span274.points (farAt 1 invRoot (2^48) 16 1 14) [] (codeF 3 true 16) 0 span274.skip.length = true :=
  pointRange_join span274_points_0 span274_points_1 rfl rfl
theorem span275_points : span275.points (farAt 1 invRoot (2^48) 17 1 14) [] (codeF 3 true 17) 0 span275.skip.length = true := by decide +kernel
theorem span276_points_0 : span276.points (farAt 1 invRoot (2^48) 18 1 14) [] (codeF 3 true 18) 0 10 = true := by decide +kernel
theorem span276_points_1 : span276.points (farAt 1 invRoot (2^48) 18 1 14) [] (codeF 3 true 18) 10 1 = true := by decide +kernel
theorem span276_points : span276.points (farAt 1 invRoot (2^48) 18 1 14) [] (codeF 3 true 18) 0 span276.skip.length = true :=
  pointRange_join span276_points_0 span276_points_1 rfl rfl
theorem span277_points_0 : span277.points (farAt 1 invRoot (2^48) 19 1 14) [] (codeF 3 true 19) 0 10 = true := by decide +kernel
theorem span277_points_1 : span277.points (farAt 1 invRoot (2^48) 19 1 14) [] (codeF 3 true 19) 10 4 = true := by decide +kernel
theorem span277_points : span277.points (farAt 1 invRoot (2^48) 19 1 14) [] (codeF 3 true 19) 0 span277.skip.length = true :=
  pointRange_join span277_points_0 span277_points_1 rfl rfl
theorem span278_points : span278.points (farAt 1 invRoot (2^48) 20 1 14) [] (codeF 3 true 20) 0 span278.skip.length = true := by decide +kernel
theorem span279_points : span279.points (farAt 1 invRoot (2^48) 20 1 14) [] (codeF 3 true 20) 0 span279.skip.length = true := by decide +kernel
theorem span280_points : span280.points (farAt 1 invRoot (2^48) 20 1 14) [] (codeF 3 true 20) 0 span280.skip.length = true := by decide +kernel
theorem span281_points_0 : span281.points (farAt 1 invRoot (2^48) 20 1 14) [] (codeF 3 true 20) 0 10 = true := by decide +kernel
theorem span281_points_1 : span281.points (farAt 1 invRoot (2^48) 20 1 14) [] (codeF 3 true 20) 10 4 = true := by decide +kernel
theorem span281_points : span281.points (farAt 1 invRoot (2^48) 20 1 14) [] (codeF 3 true 20) 0 span281.skip.length = true :=
  pointRange_join span281_points_0 span281_points_1 rfl rfl
theorem span282_points_0 : span282.points (farAt 1 invRoot (2^48) 21 1 14) [] (codeF 3 true 21) 0 10 = true := by decide +kernel
theorem span282_points_1 : span282.points (farAt 1 invRoot (2^48) 21 1 14) [] (codeF 3 true 21) 10 4 = true := by decide +kernel
theorem span282_points : span282.points (farAt 1 invRoot (2^48) 21 1 14) [] (codeF 3 true 21) 0 span282.skip.length = true :=
  pointRange_join span282_points_0 span282_points_1 rfl rfl
theorem span283_points : span283.points (farAt 1 invRoot (2^48) 22 1 14) [] (codeF 3 true 22) 0 span283.skip.length = true := by decide +kernel

end AsIf.Logndtr
