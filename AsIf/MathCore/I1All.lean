import AsIf.MathCore.I1Sweep1
import AsIf.MathCore.I1Sweep2
import AsIf.MathCore.I1Sweep3
import AsIf.MathCore.I1Sweep4
import AsIf.MathCore.I1Sweep5
import AsIf.MathCore.I1Points1
import AsIf.MathCore.I1Points2
import AsIf.MathCore.I1Points3
import AsIf.MathCore.I1Points4
import AsIf.MathCore.I1Points5
import AsIf.MathCore.I1Points6
import AsIf.MathCore.I1Points7
import AsIf.MathCore.I1Points8

/-! The checks of the sweeps and of the listed inputs, for all binades and cells. -/

namespace AsIf.I1

set_option maxRecDepth 100000
attribute [local irreducible] nearPieces cellPieces

theorem near_clear115 : nearClear 115 = true := nearClear_of (a := 4) (nearSlice_add (a := 3) (b := 1) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice115_0) near_slice115_1) near_slice115_2) near_slice115_3) (by decide +kernel)
theorem near_runs115 : nearRuns 115 = true := nearRuns_of (a := 4) (near_run115_0) (by decide +kernel)
theorem near_clear116 : nearClear 116 = true := nearClear_of (a := 13) (nearSlice_add (a := 11) (b := 2) (nearSlice_add (a := 10) (b := 1) (nearSlice_add (a := 9) (b := 1) (near_slice116_0) near_slice116_1) near_slice116_2) near_slice116_3) (by decide +kernel)
theorem near_runs116 : nearRuns 116 = true := nearRuns_of (a := 13) (nearRun_add (a := 5) (b := 8) (nearRun_add (a := 4) (b := 1) (near_run116_0) near_run116_1) near_run116_2) (by decide +kernel)
theorem near_clear117 : nearClear 117 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice117_0) near_slice117_1) near_slice117_2) near_slice117_3) (by decide +kernel)
theorem near_runs117 : nearRuns 117 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run117_0) near_run117_1) (by decide +kernel)
theorem near_clear118 : nearClear 118 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice118_0) near_slice118_1) near_slice118_2) near_slice118_3) (by decide +kernel)
theorem near_runs118 : nearRuns 118 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run118_0) near_run118_1) (by decide +kernel)
theorem near_clear119 : nearClear 119 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice119_0) near_slice119_1) near_slice119_2) near_slice119_3) (by decide +kernel)
theorem near_runs119 : nearRuns 119 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run119_0) near_run119_1) (by decide +kernel)
theorem near_clear120 : nearClear 120 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice120_0) near_slice120_1) near_slice120_2) near_slice120_3) (by decide +kernel)
theorem near_runs120 : nearRuns 120 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run120_0) near_run120_1) (by decide +kernel)
theorem near_clear121 : nearClear 121 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice121_0) near_slice121_1) near_slice121_2) near_slice121_3) (by decide +kernel)
theorem near_runs121 : nearRuns 121 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run121_0) near_run121_1) (by decide +kernel)
theorem near_clear122 : nearClear 122 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice122_0) near_slice122_1) near_slice122_2) near_slice122_3) (by decide +kernel)
theorem near_runs122 : nearRuns 122 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run122_0) near_run122_1) (by decide +kernel)
theorem near_clear123 : nearClear 123 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice123_0) near_slice123_1) near_slice123_2) near_slice123_3) (by decide +kernel)
theorem near_runs123 : nearRuns 123 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run123_0) near_run123_1) (by decide +kernel)
theorem near_clear124 : nearClear 124 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice124_0) near_slice124_1) near_slice124_2) near_slice124_3) (by decide +kernel)
theorem near_runs124 : nearRuns 124 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run124_0) near_run124_1) (by decide +kernel)
theorem near_clear125 : nearClear 125 = true := nearClear_of (a := 5) (nearSlice_add (a := 3) (b := 2) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice125_0) near_slice125_1) near_slice125_2) near_slice125_3) (by decide +kernel)
theorem near_runs125 : nearRuns 125 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run125_0) near_run125_1) (by decide +kernel)
theorem near_clear126 : nearClear 126 = true := nearClear_of (a := 5) (nearSlice_add (a := 4) (b := 1) (nearSlice_add (a := 3) (b := 1) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice126_0) near_slice126_1) near_slice126_2) near_slice126_3) near_slice126_4) (by decide +kernel)
theorem near_runs126 : nearRuns 126 = true := nearRuns_of (a := 5) (nearRun_add (a := 3) (b := 2) (near_run126_0) near_run126_1) (by decide +kernel)
theorem near_clear127 : nearClear 127 = true := nearClear_of (a := 6) (nearSlice_add (a := 5) (b := 1) (nearSlice_add (a := 4) (b := 1) (nearSlice_add (a := 3) (b := 1) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice127_0) near_slice127_1) near_slice127_2) near_slice127_3) near_slice127_4) near_slice127_5) (by decide +kernel)
theorem near_runs127 : nearRuns 127 = true := nearRuns_of (a := 6) (nearRun_add (a := 5) (b := 1) (near_run127_0) near_run127_1) (by decide +kernel)
theorem near_clear128 : nearClear 128 = true := nearClear_of (a := 12) (nearSlice_add (a := 11) (b := 1) (nearSlice_add (a := 10) (b := 1) (nearSlice_add (a := 9) (b := 1) (nearSlice_add (a := 8) (b := 1) (nearSlice_add (a := 7) (b := 1) (nearSlice_add (a := 6) (b := 1) (nearSlice_add (a := 5) (b := 1) (nearSlice_add (a := 4) (b := 1) (nearSlice_add (a := 3) (b := 1) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice128_0) near_slice128_1) near_slice128_2) near_slice128_3) near_slice128_4) near_slice128_5) near_slice128_6) near_slice128_7) near_slice128_8) near_slice128_9) near_slice128_10) near_slice128_11) (by decide +kernel)
theorem near_runs128 : nearRuns 128 = true := nearRuns_of (a := 12) (near_run128_0) (by decide +kernel)
theorem near_clear129 : nearClear 129 = true := nearClear_of (a := 12) (nearSlice_add (a := 11) (b := 1) (nearSlice_add (a := 10) (b := 1) (nearSlice_add (a := 9) (b := 1) (nearSlice_add (a := 8) (b := 1) (nearSlice_add (a := 7) (b := 1) (nearSlice_add (a := 6) (b := 1) (nearSlice_add (a := 5) (b := 1) (nearSlice_add (a := 4) (b := 1) (nearSlice_add (a := 3) (b := 1) (nearSlice_add (a := 2) (b := 1) (nearSlice_add (a := 1) (b := 1) (near_slice129_0) near_slice129_1) near_slice129_2) near_slice129_3) near_slice129_4) near_slice129_5) near_slice129_6) near_slice129_7) near_slice129_8) near_slice129_9) near_slice129_10) near_slice129_11) (by decide +kernel)
theorem near_runs129 : nearRuns 129 = true := nearRuns_of (a := 12) (near_run129_0) (by decide +kernel)
theorem near_clear130 : nearClear 130 = true := nearClear_of (a := 13) (nearSlice_add (a := 9) (b := 4) (nearSlice_add (a := 7) (b := 2) (nearSlice_add (a := 5) (b := 2) (nearSlice_add (a := 3) (b := 2) (near_slice130_0) near_slice130_1) near_slice130_2) near_slice130_3) near_slice130_4) (by decide +kernel)
theorem near_runs130 : nearRuns 130 = true := nearRuns_of (a := 13) (near_run130_0) (by decide +kernel)
theorem cell_clear8 : cellClear 8 = true := cellClear_of (a := 21) (cellSlice_add (a := 18) (b := 3) (cellSlice_add (a := 8) (b := 10) (cell_slice8_0) cell_slice8_1) cell_slice8_2) (by decide +kernel)
theorem cell_runs8 : cellRuns 8 = true := cellRuns_of (a := 21) (cell_run8_0) (by decide +kernel)
theorem cell_clear9 : cellClear 9 = true := cellClear_of (a := 20) (cellSlice_add (a := 19) (b := 1) (cellSlice_add (a := 10) (b := 9) (cell_slice9_0) cell_slice9_1) cell_slice9_2) (by decide +kernel)
theorem cell_runs9 : cellRuns 9 = true := cellRuns_of (a := 20) (cell_run9_0) (by decide +kernel)
theorem cell_clear10 : cellClear 10 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cellSlice_add (a := 8) (b := 7) (cell_slice10_0) cell_slice10_1) cell_slice10_2) (by decide +kernel)
theorem cell_runs10 : cellRuns 10 = true := cellRuns_of (a := 16) (cell_run10_0) (by decide +kernel)
theorem cell_clear11 : cellClear 11 = true := cellClear_of (a := 22) (cellSlice_add (a := 20) (b := 2) (cellSlice_add (a := 10) (b := 10) (cell_slice11_0) cell_slice11_1) cell_slice11_2) (by decide +kernel)
theorem cell_runs11 : cellRuns 11 = true := cellRuns_of (a := 22) (cell_run11_0) (by decide +kernel)
theorem cell_clear12 : cellClear 12 = true := cellClear_of (a := 24) (cellSlice_add (a := 22) (b := 2) (cellSlice_add (a := 12) (b := 10) (cell_slice12_0) cell_slice12_1) cell_slice12_2) (by decide +kernel)
theorem cell_runs12 : cellRuns 12 = true := cellRuns_of (a := 24) (cell_run12_0) (by decide +kernel)
theorem cell_clear13 : cellClear 13 = true := cellClear_of (a := 24) (cellSlice_add (a := 22) (b := 2) (cellSlice_add (a := 11) (b := 11) (cell_slice13_0) cell_slice13_1) cell_slice13_2) (by decide +kernel)
theorem cell_runs13 : cellRuns 13 = true := cellRuns_of (a := 24) (cell_run13_0) (by decide +kernel)
theorem cell_clear14 : cellClear 14 = true := cellClear_of (a := 21) (cellSlice_add (a := 19) (b := 2) (cellSlice_add (a := 10) (b := 9) (cell_slice14_0) cell_slice14_1) cell_slice14_2) (by decide +kernel)
theorem cell_runs14 : cellRuns 14 = true := cellRuns_of (a := 21) (cell_run14_0) (by decide +kernel)
theorem cell_clear15 : cellClear 15 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cellSlice_add (a := 8) (b := 7) (cell_slice15_0) cell_slice15_1) cell_slice15_2) (by decide +kernel)
theorem cell_runs15 : cellRuns 15 = true := cellRuns_of (a := 16) (cell_run15_0) (by decide +kernel)
theorem cell_clear16 : cellClear 16 = true := cellClear_of (a := 21) (cellSlice_add (a := 20) (b := 1) (cellSlice_add (a := 10) (b := 10) (cell_slice16_0) cell_slice16_1) cell_slice16_2) (by decide +kernel)
theorem cell_runs16 : cellRuns 16 = true := cellRuns_of (a := 21) (cell_run16_0) (by decide +kernel)
theorem cell_clear17 : cellClear 17 = true := cellClear_of (a := 24) (cellSlice_add (a := 23) (b := 1) (cellSlice_add (a := 12) (b := 11) (cell_slice17_0) cell_slice17_1) cell_slice17_2) (by decide +kernel)
theorem cell_runs17 : cellRuns 17 = true := cellRuns_of (a := 24) (cell_run17_0) (by decide +kernel)
theorem cell_clear18 : cellClear 18 = true := cellClear_of (a := 24) (cellSlice_add (a := 22) (b := 2) (cellSlice_add (a := 11) (b := 11) (cell_slice18_0) cell_slice18_1) cell_slice18_2) (by decide +kernel)
theorem cell_runs18 : cellRuns 18 = true := cellRuns_of (a := 24) (cell_run18_0) (by decide +kernel)
theorem cell_clear19 : cellClear 19 = true := cellClear_of (a := 21) (cellSlice_add (a := 20) (b := 1) (cellSlice_add (a := 10) (b := 10) (cell_slice19_0) cell_slice19_1) cell_slice19_2) (by decide +kernel)
theorem cell_runs19 : cellRuns 19 = true := cellRuns_of (a := 21) (cell_run19_0) (by decide +kernel)
theorem cell_clear20 : cellClear 20 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cellSlice_add (a := 8) (b := 7) (cell_slice20_0) cell_slice20_1) cell_slice20_2) (by decide +kernel)
theorem cell_runs20 : cellRuns 20 = true := cellRuns_of (a := 16) (cell_run20_0) (by decide +kernel)
theorem cell_clear21 : cellClear 21 = true := cellClear_of (a := 22) (cellSlice_add (a := 21) (b := 1) (cellSlice_add (a := 10) (b := 11) (cell_slice21_0) cell_slice21_1) cell_slice21_2) (by decide +kernel)
theorem cell_runs21 : cellRuns 21 = true := cellRuns_of (a := 22) (cell_run21_0) (by decide +kernel)
theorem cell_clear22 : cellClear 22 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cellSlice_add (a := 6) (b := 9) (cell_slice22_0) cell_slice22_1) cell_slice22_2) (by decide +kernel)
theorem cell_runs22 : cellRuns 22 = true := cellRuns_of (a := 16) (cell_run22_0) (by decide +kernel)
theorem cell_clear23 : cellClear 23 = true := cellClear_of (a := 24) (cellSlice_add (a := 23) (b := 1) (cellSlice_add (a := 12) (b := 11) (cell_slice23_0) cell_slice23_1) cell_slice23_2) (by decide +kernel)
theorem cell_runs23 : cellRuns 23 = true := cellRuns_of (a := 24) (cell_run23_0) (by decide +kernel)
theorem cell_clear24 : cellClear 24 = true := cellClear_of (a := 21) (cellSlice_add (a := 20) (b := 1) (cellSlice_add (a := 11) (b := 9) (cell_slice24_0) cell_slice24_1) cell_slice24_2) (by decide +kernel)
theorem cell_runs24 : cellRuns 24 = true := cellRuns_of (a := 21) (cell_run24_0) (by decide +kernel)
theorem cell_clear25 : cellClear 25 = true := cellClear_of (a := 16) (cellSlice_add (a := 14) (b := 2) (cellSlice_add (a := 8) (b := 6) (cell_slice25_0) cell_slice25_1) cell_slice25_2) (by decide +kernel)
theorem cell_runs25 : cellRuns 25 = true := cellRuns_of (a := 16) (cell_run25_0) (by decide +kernel)
theorem cell_clear26 : cellClear 26 = true := cellClear_of (a := 20) (cellSlice_add (a := 19) (b := 1) (cellSlice_add (a := 9) (b := 10) (cell_slice26_0) cell_slice26_1) cell_slice26_2) (by decide +kernel)
theorem cell_runs26 : cellRuns 26 = true := cellRuns_of (a := 20) (cell_run26_0) (by decide +kernel)
theorem cell_clear27 : cellClear 27 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cellSlice_add (a := 7) (b := 8) (cell_slice27_0) cell_slice27_1) cell_slice27_2) (by decide +kernel)
theorem cell_runs27 : cellRuns 27 = true := cellRuns_of (a := 16) (cell_run27_0) (by decide +kernel)
theorem cell_clear28 : cellClear 28 = true := cellClear_of (a := 21) (cellSlice_add (a := 19) (b := 2) (cellSlice_add (a := 9) (b := 10) (cell_slice28_0) cell_slice28_1) cell_slice28_2) (by decide +kernel)
theorem cell_runs28 : cellRuns 28 = true := cellRuns_of (a := 21) (cell_run28_0) (by decide +kernel)
theorem cell_clear29 : cellClear 29 = true := cellClear_of (a := 24) (cellSlice_add (a := 22) (b := 2) (cellSlice_add (a := 11) (b := 11) (cell_slice29_0) cell_slice29_1) cell_slice29_2) (by decide +kernel)
theorem cell_runs29 : cellRuns 29 = true := cellRuns_of (a := 24) (cell_run29_0) (by decide +kernel)
theorem cell_clear30 : cellClear 30 = true := cellClear_of (a := 24) (cellSlice_add (a := 23) (b := 1) (cellSlice_add (a := 11) (b := 12) (cell_slice30_0) cell_slice30_1) cell_slice30_2) (by decide +kernel)
theorem cell_runs30 : cellRuns 30 = true := cellRuns_of (a := 24) (cell_run30_0) (by decide +kernel)
theorem cell_clear31 : cellClear 31 = true := cellClear_of (a := 21) (cellSlice_add (a := 20) (b := 1) (cellSlice_add (a := 10) (b := 10) (cell_slice31_0) cell_slice31_1) cell_slice31_2) (by decide +kernel)
theorem cell_runs31 : cellRuns 31 = true := cellRuns_of (a := 21) (cell_run31_0) (by decide +kernel)
theorem cell_clear32 : cellClear 32 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice32_0) cell_slice32_1) (by decide +kernel)
theorem cell_runs32 : cellRuns 32 = true := cellRuns_of (a := 16) (cell_run32_0) (by decide +kernel)
theorem cell_clear33 : cellClear 33 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice33_0) cell_slice33_1) (by decide +kernel)
theorem cell_runs33 : cellRuns 33 = true := cellRuns_of (a := 12) (cell_run33_0) (by decide +kernel)
theorem cell_clear34 : cellClear 34 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice34_0) cell_slice34_1) (by decide +kernel)
theorem cell_runs34 : cellRuns 34 = true := cellRuns_of (a := 12) (cell_run34_0) (by decide +kernel)
theorem cell_clear35 : cellClear 35 = true := cellClear_of (a := 13) (cellSlice_add (a := 11) (b := 2) (cell_slice35_0) cell_slice35_1) (by decide +kernel)
theorem cell_runs35 : cellRuns 35 = true := cellRuns_of (a := 13) (cell_run35_0) (by decide +kernel)
theorem cell_clear36 : cellClear 36 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice36_0) cell_slice36_1) (by decide +kernel)
theorem cell_runs36 : cellRuns 36 = true := cellRuns_of (a := 12) (cell_run36_0) (by decide +kernel)
theorem cell_clear37 : cellClear 37 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice37_0) cell_slice37_1) (by decide +kernel)
theorem cell_runs37 : cellRuns 37 = true := cellRuns_of (a := 12) (cell_run37_0) (by decide +kernel)
theorem cell_clear38 : cellClear 38 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice38_0) cell_slice38_1) (by decide +kernel)
theorem cell_runs38 : cellRuns 38 = true := cellRuns_of (a := 12) (cell_run38_0) (by decide +kernel)
theorem cell_clear39 : cellClear 39 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice39_0) cell_slice39_1) (by decide +kernel)
theorem cell_runs39 : cellRuns 39 = true := cellRuns_of (a := 16) (cell_run39_0) (by decide +kernel)
theorem cell_clear40 : cellClear 40 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice40_0) cell_slice40_1) (by decide +kernel)
theorem cell_runs40 : cellRuns 40 = true := cellRuns_of (a := 13) (cell_run40_0) (by decide +kernel)
theorem cell_clear41 : cellClear 41 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice41_0) cell_slice41_1) (by decide +kernel)
theorem cell_runs41 : cellRuns 41 = true := cellRuns_of (a := 12) (cell_run41_0) (by decide +kernel)
theorem cell_clear42 : cellClear 42 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice42_0) cell_slice42_1) (by decide +kernel)
theorem cell_runs42 : cellRuns 42 = true := cellRuns_of (a := 12) (cell_run42_0) (by decide +kernel)
theorem cell_clear43 : cellClear 43 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice43_0) cell_slice43_1) (by decide +kernel)
theorem cell_runs43 : cellRuns 43 = true := cellRuns_of (a := 13) (cell_run43_0) (by decide +kernel)
theorem cell_clear44 : cellClear 44 = true := cellClear_of (a := 16) (cellSlice_add (a := 14) (b := 2) (cell_slice44_0) cell_slice44_1) (by decide +kernel)
theorem cell_runs44 : cellRuns 44 = true := cellRuns_of (a := 16) (cell_run44_0) (by decide +kernel)
theorem cell_clear45 : cellClear 45 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice45_0) cell_slice45_1) (by decide +kernel)
theorem cell_runs45 : cellRuns 45 = true := cellRuns_of (a := 12) (cell_run45_0) (by decide +kernel)
theorem cell_clear46 : cellClear 46 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice46_0) cell_slice46_1) (by decide +kernel)
theorem cell_runs46 : cellRuns 46 = true := cellRuns_of (a := 16) (cell_run46_0) (by decide +kernel)
theorem cell_clear47 : cellClear 47 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice47_0) cell_slice47_1) (by decide +kernel)
theorem cell_runs47 : cellRuns 47 = true := cellRuns_of (a := 13) (cell_run47_0) (by decide +kernel)
theorem cell_clear48 : cellClear 48 = true := cellClear_of (a := 12) (cellSlice_add (a := 10) (b := 2) (cell_slice48_0) cell_slice48_1) (by decide +kernel)
theorem cell_runs48 : cellRuns 48 = true := cellRuns_of (a := 12) (cell_run48_0) (by decide +kernel)
theorem cell_clear49 : cellClear 49 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice49_0) cell_slice49_1) (by decide +kernel)
theorem cell_runs49 : cellRuns 49 = true := cellRuns_of (a := 12) (cell_run49_0) (by decide +kernel)
theorem cell_clear50 : cellClear 50 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice50_0) cell_slice50_1) (by decide +kernel)
theorem cell_runs50 : cellRuns 50 = true := cellRuns_of (a := 13) (cell_run50_0) (by decide +kernel)
theorem cell_clear51 : cellClear 51 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice51_0) cell_slice51_1) (by decide +kernel)
theorem cell_runs51 : cellRuns 51 = true := cellRuns_of (a := 16) (cell_run51_0) (by decide +kernel)
theorem cell_clear52 : cellClear 52 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice52_0) cell_slice52_1) (by decide +kernel)
theorem cell_runs52 : cellRuns 52 = true := cellRuns_of (a := 12) (cell_run52_0) (by decide +kernel)
theorem cell_clear53 : cellClear 53 = true := cellClear_of (a := 16) (cellSlice_add (a := 14) (b := 2) (cell_slice53_0) cell_slice53_1) (by decide +kernel)
theorem cell_runs53 : cellRuns 53 = true := cellRuns_of (a := 16) (cell_run53_0) (by decide +kernel)
theorem cell_clear54 : cellClear 54 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice54_0) cell_slice54_1) (by decide +kernel)
theorem cell_runs54 : cellRuns 54 = true := cellRuns_of (a := 13) (cell_run54_0) (by decide +kernel)
theorem cell_clear55 : cellClear 55 = true := cellClear_of (a := 12) (cellSlice_add (a := 10) (b := 2) (cell_slice55_0) cell_slice55_1) (by decide +kernel)
theorem cell_runs55 : cellRuns 55 = true := cellRuns_of (a := 12) (cell_run55_0) (by decide +kernel)
theorem cell_clear56 : cellClear 56 = true := cellClear_of (a := 12) (cellSlice_add (a := 10) (b := 2) (cell_slice56_0) cell_slice56_1) (by decide +kernel)
theorem cell_runs56 : cellRuns 56 = true := cellRuns_of (a := 12) (cell_run56_0) (by decide +kernel)
theorem cell_clear57 : cellClear 57 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice57_0) cell_slice57_1) (by decide +kernel)
theorem cell_runs57 : cellRuns 57 = true := cellRuns_of (a := 13) (cell_run57_0) (by decide +kernel)
theorem cell_clear58 : cellClear 58 = true := cellClear_of (a := 16) (cellSlice_add (a := 14) (b := 2) (cell_slice58_0) cell_slice58_1) (by decide +kernel)
theorem cell_runs58 : cellRuns 58 = true := cellRuns_of (a := 16) (cell_run58_0) (by decide +kernel)
theorem cell_clear59 : cellClear 59 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice59_0) cell_slice59_1) (by decide +kernel)
theorem cell_runs59 : cellRuns 59 = true := cellRuns_of (a := 12) (cell_run59_0) (by decide +kernel)
theorem cell_clear60 : cellClear 60 = true := cellClear_of (a := 16) (cellSlice_add (a := 14) (b := 2) (cell_slice60_0) cell_slice60_1) (by decide +kernel)
theorem cell_runs60 : cellRuns 60 = true := cellRuns_of (a := 16) (cell_run60_0) (by decide +kernel)
theorem cell_clear61 : cellClear 61 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice61_0) cell_slice61_1) (by decide +kernel)
theorem cell_runs61 : cellRuns 61 = true := cellRuns_of (a := 13) (cell_run61_0) (by decide +kernel)
theorem cell_clear62 : cellClear 62 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice62_0) cell_slice62_1) (by decide +kernel)
theorem cell_runs62 : cellRuns 62 = true := cellRuns_of (a := 12) (cell_run62_0) (by decide +kernel)
theorem cell_clear63 : cellClear 63 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice63_0) cell_slice63_1) (by decide +kernel)
theorem cell_runs63 : cellRuns 63 = true := cellRuns_of (a := 12) (cell_run63_0) (by decide +kernel)
theorem cell_clear64 : cellClear 64 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice64_0) cell_slice64_1) (by decide +kernel)
theorem cell_runs64 : cellRuns 64 = true := cellRuns_of (a := 13) (cell_run64_0) (by decide +kernel)
theorem cell_clear65 : cellClear 65 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice65_0) cell_slice65_1) (by decide +kernel)
theorem cell_runs65 : cellRuns 65 = true := cellRuns_of (a := 12) (cell_run65_0) (by decide +kernel)
theorem cell_clear66 : cellClear 66 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice66_0) cell_slice66_1) (by decide +kernel)
theorem cell_runs66 : cellRuns 66 = true := cellRuns_of (a := 12) (cell_run66_0) (by decide +kernel)
theorem cell_clear67 : cellClear 67 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice67_0) cell_slice67_1) (by decide +kernel)
theorem cell_runs67 : cellRuns 67 = true := cellRuns_of (a := 16) (cell_run67_0) (by decide +kernel)
theorem cell_clear68 : cellClear 68 = true := cellClear_of (a := 11) (cellSlice_add (a := 10) (b := 1) (cell_slice68_0) cell_slice68_1) (by decide +kernel)
theorem cell_runs68 : cellRuns 68 = true := cellRuns_of (a := 11) (cell_run68_0) (by decide +kernel)
theorem cell_clear69 : cellClear 69 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice69_0) cell_slice69_1) (by decide +kernel)
theorem cell_runs69 : cellRuns 69 = true := cellRuns_of (a := 12) (cell_run69_0) (by decide +kernel)
theorem cell_clear70 : cellClear 70 = true := cellClear_of (a := 13) (cellSlice_add (a := 11) (b := 2) (cell_slice70_0) cell_slice70_1) (by decide +kernel)
theorem cell_runs70 : cellRuns 70 = true := cellRuns_of (a := 13) (cell_run70_0) (by decide +kernel)
theorem cell_clear71 : cellClear 71 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice71_0) cell_slice71_1) (by decide +kernel)
theorem cell_runs71 : cellRuns 71 = true := cellRuns_of (a := 12) (cell_run71_0) (by decide +kernel)
theorem cell_clear72 : cellClear 72 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice72_0) cell_slice72_1) (by decide +kernel)
theorem cell_runs72 : cellRuns 72 = true := cellRuns_of (a := 12) (cell_run72_0) (by decide +kernel)
theorem cell_clear73 : cellClear 73 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice73_0) cell_slice73_1) (by decide +kernel)
theorem cell_runs73 : cellRuns 73 = true := cellRuns_of (a := 13) (cell_run73_0) (by decide +kernel)
theorem cell_clear74 : cellClear 74 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice74_0) cell_slice74_1) (by decide +kernel)
theorem cell_runs74 : cellRuns 74 = true := cellRuns_of (a := 16) (cell_run74_0) (by decide +kernel)
theorem cell_clear75 : cellClear 75 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice75_0) cell_slice75_1) (by decide +kernel)
theorem cell_runs75 : cellRuns 75 = true := cellRuns_of (a := 12) (cell_run75_0) (by decide +kernel)
theorem cell_clear76 : cellClear 76 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice76_0) cell_slice76_1) (by decide +kernel)
theorem cell_runs76 : cellRuns 76 = true := cellRuns_of (a := 16) (cell_run76_0) (by decide +kernel)
theorem cell_clear77 : cellClear 77 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice77_0) cell_slice77_1) (by decide +kernel)
theorem cell_runs77 : cellRuns 77 = true := cellRuns_of (a := 13) (cell_run77_0) (by decide +kernel)
theorem cell_clear78 : cellClear 78 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice78_0) cell_slice78_1) (by decide +kernel)
theorem cell_runs78 : cellRuns 78 = true := cellRuns_of (a := 12) (cell_run78_0) (by decide +kernel)
theorem cell_clear79 : cellClear 79 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice79_0) cell_slice79_1) (by decide +kernel)
theorem cell_runs79 : cellRuns 79 = true := cellRuns_of (a := 12) (cell_run79_0) (by decide +kernel)
theorem cell_clear80 : cellClear 80 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice80_0) cell_slice80_1) (by decide +kernel)
theorem cell_runs80 : cellRuns 80 = true := cellRuns_of (a := 13) (cell_run80_0) (by decide +kernel)
theorem cell_clear81 : cellClear 81 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice81_0) cell_slice81_1) (by decide +kernel)
theorem cell_runs81 : cellRuns 81 = true := cellRuns_of (a := 16) (cell_run81_0) (by decide +kernel)
theorem cell_clear82 : cellClear 82 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice82_0) cell_slice82_1) (by decide +kernel)
theorem cell_runs82 : cellRuns 82 = true := cellRuns_of (a := 12) (cell_run82_0) (by decide +kernel)
theorem cell_clear83 : cellClear 83 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice83_0) cell_slice83_1) (by decide +kernel)
theorem cell_runs83 : cellRuns 83 = true := cellRuns_of (a := 12) (cell_run83_0) (by decide +kernel)
theorem cell_clear84 : cellClear 84 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice84_0) cell_slice84_1) (by decide +kernel)
theorem cell_runs84 : cellRuns 84 = true := cellRuns_of (a := 13) (cell_run84_0) (by decide +kernel)
theorem cell_clear85 : cellClear 85 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice85_0) cell_slice85_1) (by decide +kernel)
theorem cell_runs85 : cellRuns 85 = true := cellRuns_of (a := 12) (cell_run85_0) (by decide +kernel)
theorem cell_clear86 : cellClear 86 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice86_0) cell_slice86_1) (by decide +kernel)
theorem cell_runs86 : cellRuns 86 = true := cellRuns_of (a := 12) (cell_run86_0) (by decide +kernel)
theorem cell_clear87 : cellClear 87 = true := cellClear_of (a := 13) (cellSlice_add (a := 12) (b := 1) (cell_slice87_0) cell_slice87_1) (by decide +kernel)
theorem cell_runs87 : cellRuns 87 = true := cellRuns_of (a := 13) (cell_run87_0) (by decide +kernel)
theorem cell_clear88 : cellClear 88 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice88_0) cell_slice88_1) (by decide +kernel)
theorem cell_runs88 : cellRuns 88 = true := cellRuns_of (a := 16) (cell_run88_0) (by decide +kernel)
theorem cell_clear89 : cellClear 89 = true := cellClear_of (a := 12) (cellSlice_add (a := 11) (b := 1) (cell_slice89_0) cell_slice89_1) (by decide +kernel)
theorem cell_runs89 : cellRuns 89 = true := cellRuns_of (a := 12) (cell_run89_0) (by decide +kernel)
theorem cell_clear90 : cellClear 90 = true := cellClear_of (a := 16) (cellSlice_add (a := 15) (b := 1) (cell_slice90_0) cell_slice90_1) (by decide +kernel)
theorem cell_runs90 : cellRuns 90 = true := cellRuns_of (a := 16) (cell_run90_0) (by decide +kernel)
theorem cell_clear91 : cellClear 91 = true := cellClear_of (a := 12) (cell_slice91_0) (by decide +kernel)
theorem cell_runs91 : cellRuns 91 = true := cellRuns_of (a := 12) (cell_run91_0) (by decide +kernel)

theorem near_clears : ∀ k ∈ (List.range' 115 16), nearClear k = true := by
  have h : ∀ k ∈ ([115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] : List Nat), nearClear k = true := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨near_clear115, near_clear116, near_clear117, near_clear118, near_clear119, near_clear120,
      near_clear121, near_clear122, near_clear123, near_clear124, near_clear125, near_clear126,
      near_clear127, near_clear128, near_clear129, near_clear130⟩
  exact h

theorem near_runs : ∀ k ∈ (List.range' 115 16), nearRuns k = true := by
  have h : ∀ k ∈ ([115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] : List Nat), nearRuns k = true := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨near_runs115, near_runs116, near_runs117, near_runs118, near_runs119, near_runs120, near_runs121,
      near_runs122, near_runs123, near_runs124, near_runs125, near_runs126, near_runs127,
      near_runs128, near_runs129, near_runs130⟩
  exact h

theorem cell_clears : ∀ k ∈ (List.range' 8 84), cellClear k = true := by
  have h : ∀ k ∈ ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
      33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
      56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78,
      79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] : List Nat), cellClear k = true := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨cell_clear8, cell_clear9, cell_clear10, cell_clear11, cell_clear12, cell_clear13, cell_clear14,
      cell_clear15, cell_clear16, cell_clear17, cell_clear18, cell_clear19, cell_clear20,
      cell_clear21, cell_clear22, cell_clear23, cell_clear24, cell_clear25, cell_clear26,
      cell_clear27, cell_clear28, cell_clear29, cell_clear30, cell_clear31, cell_clear32,
      cell_clear33, cell_clear34, cell_clear35, cell_clear36, cell_clear37, cell_clear38,
      cell_clear39, cell_clear40, cell_clear41, cell_clear42, cell_clear43, cell_clear44,
      cell_clear45, cell_clear46, cell_clear47, cell_clear48, cell_clear49, cell_clear50,
      cell_clear51, cell_clear52, cell_clear53, cell_clear54, cell_clear55, cell_clear56,
      cell_clear57, cell_clear58, cell_clear59, cell_clear60, cell_clear61, cell_clear62,
      cell_clear63, cell_clear64, cell_clear65, cell_clear66, cell_clear67, cell_clear68,
      cell_clear69, cell_clear70, cell_clear71, cell_clear72, cell_clear73, cell_clear74,
      cell_clear75, cell_clear76, cell_clear77, cell_clear78, cell_clear79, cell_clear80,
      cell_clear81, cell_clear82, cell_clear83, cell_clear84, cell_clear85, cell_clear86,
      cell_clear87, cell_clear88, cell_clear89, cell_clear90, cell_clear91⟩
  exact h

theorem cell_runs : ∀ k ∈ (List.range' 8 84), cellRuns k = true := by
  have h : ∀ k ∈ ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
      33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
      56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78,
      79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] : List Nat), cellRuns k = true := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨cell_runs8, cell_runs9, cell_runs10, cell_runs11, cell_runs12, cell_runs13, cell_runs14,
      cell_runs15, cell_runs16, cell_runs17, cell_runs18, cell_runs19, cell_runs20, cell_runs21,
      cell_runs22, cell_runs23, cell_runs24, cell_runs25, cell_runs26, cell_runs27, cell_runs28,
      cell_runs29, cell_runs30, cell_runs31, cell_runs32, cell_runs33, cell_runs34, cell_runs35,
      cell_runs36, cell_runs37, cell_runs38, cell_runs39, cell_runs40, cell_runs41, cell_runs42,
      cell_runs43, cell_runs44, cell_runs45, cell_runs46, cell_runs47, cell_runs48, cell_runs49,
      cell_runs50, cell_runs51, cell_runs52, cell_runs53, cell_runs54, cell_runs55, cell_runs56,
      cell_runs57, cell_runs58, cell_runs59, cell_runs60, cell_runs61, cell_runs62, cell_runs63,
      cell_runs64, cell_runs65, cell_runs66, cell_runs67, cell_runs68, cell_runs69, cell_runs70,
      cell_runs71, cell_runs72, cell_runs73, cell_runs74, cell_runs75, cell_runs76, cell_runs77,
      cell_runs78, cell_runs79, cell_runs80, cell_runs81, cell_runs82, cell_runs83, cell_runs84,
      cell_runs85, cell_runs86, cell_runs87, cell_runs88, cell_runs89, cell_runs90, cell_runs91⟩
  exact h

end AsIf.I1
