import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! The inputs that the sweeps of `logerfcf` skip, part 3: each is computed on its own. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span189_points : span189.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span189.skip.length = true := by decide +kernel
theorem span190_points : span190.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span190.skip.length = true := by decide +kernel
theorem span191_points : span191.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span191.skip.length = true := by decide +kernel
theorem span192_points : span192.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span192.skip.length = true := by decide +kernel
theorem span193_points : span193.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span193.skip.length = true := by decide +kernel
theorem span194_points : span194.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span194.skip.length = true := by decide +kernel
theorem span195_points : span195.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span195.skip.length = true := by decide +kernel
theorem span196_points : span196.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span196.skip.length = true := by decide +kernel
theorem span197_points : span197.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span197.skip.length = true := by decide +kernel
theorem span198_points : span198.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span198.skip.length = true := by decide +kernel
theorem span199_points : span199.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span199.skip.length = true := by decide +kernel
theorem span200_points : span200.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span200.skip.length = true := by decide +kernel
theorem span201_points : span201.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span201.skip.length = true := by decide +kernel
theorem span202_points : span202.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span202.skip.length = true := by decide +kernel
theorem span203_points_0 : span203.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 21 = true := by decide +kernel
theorem span203_points_1 : span203.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 21 21 = true := by decide +kernel
theorem span203_points : span203.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span203.skip.length = true :=
  pointRange_join span203_points_0 span203_points_1 rfl rfl
theorem span204_points : span204.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span204.skip.length = true := by decide +kernel
theorem span205_points : span205.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span205.skip.length = true := by decide +kernel
theorem span206_points : span206.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span206.skip.length = true := by decide +kernel
theorem span207_points : span207.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span207.skip.length = true := by decide +kernel
theorem span208_points : span208.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span208.skip.length = true := by decide +kernel
theorem span209_points : span209.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span209.skip.length = true := by decide +kernel
theorem span210_points_0 : span210.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 22 = true := by decide +kernel
theorem span210_points_1 : span210.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 22 22 = true := by decide +kernel
theorem span210_points : span210.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span210.skip.length = true :=
  pointRange_join span210_points_0 span210_points_1 rfl rfl
theorem span211_points : span211.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span211.skip.length = true := by decide +kernel
theorem span212_points : span212.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span212.skip.length = true := by decide +kernel
theorem span213_points : span213.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span213.skip.length = true := by decide +kernel
theorem span214_points : span214.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span214.skip.length = true := by decide +kernel
theorem span215_points : span215.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span215.skip.length = true := by decide +kernel
theorem span216_points : span216.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span216.skip.length = true := by decide +kernel
theorem span217_points : span217.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span217.skip.length = true := by decide +kernel
theorem span218_points : span218.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span218.skip.length = true := by decide +kernel
theorem span219_points : span219.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span219.skip.length = true := by decide +kernel
theorem span220_points : span220.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span220.skip.length = true := by decide +kernel
theorem span221_points : span221.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span221.skip.length = true := by decide +kernel
theorem span222_points : span222.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span222.skip.length = true := by decide +kernel
theorem span223_points : span223.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span223.skip.length = true := by decide +kernel
theorem span224_points : span224.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span224.skip.length = true := by decide +kernel
theorem span225_points : span225.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span225.skip.length = true := by decide +kernel
theorem span226_points : span226.points (farAt 2 invKappa (2^48) 3 1 14) [] (codeF 3 false 3) 0 span226.skip.length = true := by decide +kernel
theorem span227_points : span227.points (farAt 2 invKappa (2^48) 4 1 14) [] (codeF 3 false 4) 0 span227.skip.length = true := by decide +kernel
theorem span228_points : span228.points (farAt 2 invKappa (2^48) 5 1 14) [] (codeF 3 false 5) 0 span228.skip.length = true := by decide +kernel
theorem span229_points : span229.points (farAt 2 invKappa (2^48) 6 1 14) [] (codeF 3 false 6) 0 span229.skip.length = true := by decide +kernel
theorem span230_points : span230.points (farAt 2 invKappa (2^48) 7 1 14) [] (codeF 3 false 7) 0 span230.skip.length = true := by decide +kernel
theorem span231_points : span231.points (farAt 2 invKappa (2^48) 8 1 14) [] (codeF 3 false 8) 0 span231.skip.length = true := by decide +kernel
theorem span232_points : span232.points (farAt 2 invKappa (2^48) 9 1 14) [] (codeF 3 false 9) 0 span232.skip.length = true := by decide +kernel
theorem span233_points : span233.points (farAt 2 invKappa (2^48) 10 1 14) [] (codeF 3 false 10) 0 span233.skip.length = true := by decide +kernel
theorem span234_points : span234.points (farAt 2 invKappa (2^48) 11 1 14) [] (codeF 3 false 11) 0 span234.skip.length = true := by decide +kernel
theorem span235_points : span235.points (farAt 2 invKappa (2^48) 12 1 14) [] (codeF 3 false 12) 0 span235.skip.length = true := by decide +kernel
theorem span236_points : span236.points (farAt 2 invKappa (2^48) 13 1 14) [] (codeF 3 false 13) 0 span236.skip.length = true := by decide +kernel
theorem span237_points : span237.points (farAt 2 invKappa (2^48) 14 1 14) [] (codeF 3 false 14) 0 span237.skip.length = true := by decide +kernel
theorem span238_points : span238.points (farAt 2 invKappa (2^48) 15 1 14) [] (codeF 3 false 15) 0 span238.skip.length = true := by decide +kernel
theorem span239_points : span239.points (farAt 2 invKappa (2^48) 16 1 14) [] (codeF 3 false 16) 0 span239.skip.length = true := by decide +kernel
theorem span240_points : span240.points (farAt 2 invKappa (2^48) 17 1 14) [] (codeF 3 false 17) 0 span240.skip.length = true := by decide +kernel
theorem span241_points : span241.points (farAt 2 invKappa (2^48) 18 1 14) [] (codeF 3 false 18) 0 span241.skip.length = true := by decide +kernel
theorem span242_points : span242.points (farAt 2 invKappa (2^48) 19 1 14) [] (codeF 3 false 19) 0 span242.skip.length = true := by decide +kernel
theorem span243_points : span243.points (farAt 2 invKappa (2^48) 20 1 14) [] (codeF 3 false 20) 0 span243.skip.length = true := by decide +kernel
theorem span244_points : span244.points (farAt 2 invKappa (2^48) 21 1 14) [] (codeF 3 false 21) 0 span244.skip.length = true := by decide +kernel
theorem span245_points : span245.points (farAt 2 invKappa (2^48) 22 1 14) [] (codeF 3 false 22) 0 span245.skip.length = true := by decide +kernel
theorem span246_points : span246.points (tinyAt true kappa 63 1) [] (codeF 0 true 63) 0 span246.skip.length = true := by decide +kernel
theorem span247_points : span247.points (tinyAt true kappa 62 1) [] (codeF 0 true 62) 0 span247.skip.length = true := by decide +kernel
theorem span248_points : span248.points (tinyAt true kappa 61 1) [] (codeF 0 true 61) 0 span248.skip.length = true := by decide +kernel
theorem span249_points : span249.points (tinyAt true kappa 60 1) [] (codeF 0 true 60) 0 span249.skip.length = true := by decide +kernel
theorem span250_points : span250.points (tinyAt true kappa 59 1) [] (codeF 0 true 59) 0 span250.skip.length = true := by decide +kernel
theorem span251_points : span251.points (tinyAt true kappa 58 1) [] (codeF 0 true 58) 0 span251.skip.length = true := by decide +kernel
theorem span252_points : span252.points (tinyAt true kappa 57 1) [] (codeF 0 true 57) 0 span252.skip.length = true := by decide +kernel
theorem span253_points : span253.points (tinyAt true kappa 56 1) [] (codeF 0 true 56) 0 span253.skip.length = true := by decide +kernel
theorem span254_points : span254.points (tinyAt true kappa 55 1) [] (codeF 0 true 55) 0 span254.skip.length = true := by decide +kernel
theorem span255_points : span255.points (tinyAt true kappa 54 1) [] (codeF 0 true 54) 0 span255.skip.length = true := by decide +kernel
theorem span256_points : span256.points (tinyAt true kappa 53 1) [] (codeF 0 true 53) 0 span256.skip.length = true := by decide +kernel
theorem span257_points : span257.points (tinyAt true kappa 52 1) [] (codeF 0 true 52) 0 span257.skip.length = true := by decide +kernel
theorem span258_points : span258.points (tinyAt true kappa 51 1) [] (codeF 0 true 51) 0 span258.skip.length = true := by decide +kernel
theorem span259_points : span259.points (tinyAt true kappa 50 1) [] (codeF 0 true 50) 0 span259.skip.length = true := by decide +kernel
theorem span260_points : span260.points (tinyAt true kappa 49 1) [] (codeF 0 true 49) 0 span260.skip.length = true := by decide +kernel
theorem span261_points : span261.points (tinyAt true kappa 48 1) [] (codeF 0 true 48) 0 span261.skip.length = true := by decide +kernel
theorem span262_points : span262.points (tinyAt true kappa 47 1) [] (codeF 0 true 47) 0 span262.skip.length = true := by decide +kernel
theorem span263_points : span263.points (tinyAt true kappa 46 1) [] (codeF 0 true 46) 0 span263.skip.length = true := by decide +kernel
theorem span264_points : span264.points (tinyAt true kappa 45 1) [] (codeF 0 true 45) 0 span264.skip.length = true := by decide +kernel
theorem span265_points : span265.points (tinyAt true kappa 44 1) [] (codeF 0 true 44) 0 span265.skip.length = true := by decide +kernel
theorem span266_points : span266.points (tinyAt true kappa 43 1) [] (codeF 0 true 43) 0 span266.skip.length = true := by decide +kernel
theorem span267_points : span267.points (tinyAt true kappa 43 1) [] (codeF 0 true 43) 0 span267.skip.length = true := by decide +kernel
theorem span268_points : span268.points (tinyAt true kappa 43 1) [] (codeF 0 true 43) 0 span268.skip.length = true := by decide +kernel
theorem span269_points : span269.points (tinyAt true kappa 42 1) [] (codeF 0 true 42) 0 span269.skip.length = true := by decide +kernel
theorem span270_points : span270.points (tinyAt true kappa 42 1) [] (codeF 0 true 42) 0 span270.skip.length = true := by decide +kernel
theorem span271_points : span271.points (tinyAt true kappa 41 1) [] (codeF 0 true 41) 0 span271.skip.length = true := by decide +kernel
theorem span272_points : span272.points (tinyAt true kappa 41 1) [] (codeF 0 true 41) 0 span272.skip.length = true := by decide +kernel
theorem span273_points : span273.points (tinyAt true kappa 40 1) [] (codeF 0 true 40) 0 span273.skip.length = true := by decide +kernel
theorem span274_points : span274.points (tinyAt true kappa 40 1) [] (codeF 0 true 40) 0 span274.skip.length = true := by decide +kernel
theorem span275_points : span275.points (tinyAt true kappa 40 1) [] (codeF 0 true 40) 0 span275.skip.length = true := by decide +kernel
theorem span276_points : span276.points (tinyAt true kappa 40 1) [] (codeF 0 true 40) 0 span276.skip.length = true := by decide +kernel
theorem span277_points : span277.points (tinyAt true kappa 39 1) [] (codeF 0 true 39) 0 span277.skip.length = true := by decide +kernel
theorem span278_points : span278.points (tinyAt true kappa 38 1) [] (codeF 0 true 38) 0 span278.skip.length = true := by decide +kernel
theorem span279_points : span279.points (tinyAt true kappa 38 1) [] (codeF 0 true 38) 0 span279.skip.length = true := by decide +kernel
theorem span280_points : span280.points (tinyAt true kappa 38 1) [] (codeF 0 true 38) 0 span280.skip.length = true := by decide +kernel
theorem span281_points : span281.points (tinyAt true kappa 37 1) [] (codeF 0 true 37) 0 span281.skip.length = true := by decide +kernel
theorem span282_points : span282.points (tinyAt true kappa 37 1) [] (codeF 0 true 37) 0 span282.skip.length = true := by decide +kernel
theorem span283_points : span283.points (tinyAt true kappa 36 1) [] (codeF 0 true 36) 0 span283.skip.length = true := by decide +kernel
theorem span284_points : span284.points (tinyAt true kappa 36 1) [] (codeF 0 true 36) 0 span284.skip.length = true := by decide +kernel
theorem span285_points : span285.points (tinyAt true kappa 35 1) [] (codeF 0 true 35) 0 span285.skip.length = true := by decide +kernel
theorem span286_points : span286.points (tinyAt true kappa 34 1) [] (codeF 0 true 34) 0 span286.skip.length = true := by decide +kernel
theorem span287_points : span287.points (tinyAt true kappa 34 1) [] (codeF 0 true 34) 0 span287.skip.length = true := by decide +kernel
theorem span288_points : span288.points (tinyAt true kappa 34 1) [] (codeF 0 true 34) 0 span288.skip.length = true := by decide +kernel
theorem span289_points : span289.points (tinyAt true kappa 34 1) [] (codeF 0 true 34) 0 span289.skip.length = true := by decide +kernel
theorem span290_points : span290.points (tinyAt true kappa 33 1) [] (codeF 0 true 33) 0 span290.skip.length = true := by decide +kernel
theorem span291_points : span291.points (tinyAt true kappa 32 1) [] (codeF 0 true 32) 0 span291.skip.length = true := by decide +kernel
theorem span292_points : span292.points (tinyAt true kappa 32 1) [] (codeF 0 true 32) 0 span292.skip.length = true := by decide +kernel
theorem span293_points : span293.points (tinyAt true kappa 31 1) [] (codeF 0 true 31) 0 span293.skip.length = true := by decide +kernel
theorem span294_points : span294.points (tinyAt true kappa 31 1) [] (codeF 0 true 31) 0 span294.skip.length = true := by decide +kernel
theorem span295_points : span295.points (tinyAt true kappa 30 1) [] (codeF 0 true 30) 0 span295.skip.length = true := by decide +kernel
theorem span296_points : span296.points (tinyAt true kappa 30 1) [] (codeF 0 true 30) 0 span296.skip.length = true := by decide +kernel
theorem span297_points : span297.points (tinyAt true kappa 29 1) [] (codeF 0 true 29) 0 span297.skip.length = true := by decide +kernel
theorem span298_points : span298.points (tinyAt true kappa 29 1) [] (codeF 0 true 29) 0 span298.skip.length = true := by decide +kernel
theorem span299_points : span299.points (tinyAt true kappa 28 1) [] (codeF 0 true 28) 0 span299.skip.length = true := by decide +kernel
theorem span300_points : span300.points (tinyAt true kappa 28 1) [] (codeF 0 true 28) 0 span300.skip.length = true := by decide +kernel
theorem span301_points : span301.points (tinyAt true kappa 28 1) [] (codeF 0 true 28) 0 span301.skip.length = true := by decide +kernel
theorem span302_points : span302.points (tinyAt true kappa 28 1) [] (codeF 0 true 28) 0 span302.skip.length = true := by decide +kernel
theorem span303_points : span303.points (tinyAt true kappa 27 1) [] (codeF 0 true 27) 0 span303.skip.length = true := by decide +kernel
theorem span304_points : span304.points (tinyAt true kappa 27 1) [] (codeF 0 true 27) 0 span304.skip.length = true := by decide +kernel
theorem span305_points : span305.points (tinyAt true kappa 27 1) [] (codeF 0 true 27) 0 span305.skip.length = true := by decide +kernel
theorem span306_points : span306.points (tinyAt true kappa 27 1) [] (codeF 0 true 27) 0 span306.skip.length = true := by decide +kernel

end AsIf.Logerfc
