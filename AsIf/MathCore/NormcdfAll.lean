import AsIf.MathCore.NormcdfSweep1
import AsIf.MathCore.NormcdfSweep2
import AsIf.MathCore.NormcdfSweep3
import AsIf.MathCore.NormcdfSweep4
import AsIf.MathCore.NormcdfSweep5
import AsIf.MathCore.NormcdfSweep6
import AsIf.MathCore.NormcdfSweep7
import AsIf.MathCore.NormcdfSweep8
import AsIf.MathCore.NormcdfSweep9
import AsIf.MathCore.NormcdfSweep10
import AsIf.MathCore.NormcdfSweep11
import AsIf.MathCore.NormcdfSweep12
import AsIf.MathCore.NormcdfSweep13
import AsIf.MathCore.NormcdfSweep14
import AsIf.MathCore.NormcdfSweep15
import AsIf.MathCore.NormcdfSweep16
import AsIf.MathCore.NormcdfSweep17
import AsIf.MathCore.NormcdfPoints1
import AsIf.MathCore.NormcdfPoints2
import AsIf.MathCore.NormcdfPoints3

/-! The checks of the sweeps and of the listed inputs of `normcdff`. -/

namespace AsIf.Ncdf
set_option exponentiation.threshold 20000

theorem side_clears : ∀ k < 98, sideClear k = true
  | 0, _ => side_clear0
  | 1, _ => side_clear1
  | 2, _ => side_clear2
  | 3, _ => side_clear3
  | 4, _ => side_clear4
  | 5, _ => side_clear5
  | 6, _ => side_clear6
  | 7, _ => side_clear7
  | 8, _ => side_clear8
  | 9, _ => side_clear9
  | 10, _ => side_clear10
  | 11, _ => side_clear11
  | 12, _ => side_clear12
  | 13, _ => side_clear13
  | 14, _ => side_clear14
  | 15, _ => side_clear15
  | 16, _ => side_clear16
  | 17, _ => side_clear17
  | 18, _ => side_clear18
  | 19, _ => side_clear19
  | 20, _ => side_clear20
  | 21, _ => side_clear21
  | 22, _ => side_clear22
  | 23, _ => side_clear23
  | 24, _ => side_clear24
  | 25, _ => side_clear25
  | 26, _ => side_clear26
  | 27, _ => side_clear27
  | 28, _ => side_clear28
  | 29, _ => side_clear29
  | 30, _ => side_clear30
  | 31, _ => side_clear31
  | 32, _ => side_clear32
  | 33, _ => side_clear33
  | 34, _ => side_clear34
  | 35, _ => side_clear35
  | 36, _ => side_clear36
  | 37, _ => side_clear37
  | 38, _ => side_clear38
  | 39, _ => side_clear39
  | 40, _ => side_clear40
  | 41, _ => side_clear41
  | 42, _ => side_clear42
  | 43, _ => side_clear43
  | 44, _ => side_clear44
  | 45, _ => side_clear45
  | 46, _ => side_clear46
  | 47, _ => side_clear47
  | 48, _ => side_clear48
  | 49, _ => side_clear49
  | 50, _ => side_clear50
  | 51, _ => side_clear51
  | 52, _ => side_clear52
  | 53, _ => side_clear53
  | 54, _ => side_clear54
  | 55, _ => side_clear55
  | 56, _ => side_clear56
  | 57, _ => side_clear57
  | 58, _ => side_clear58
  | 59, _ => side_clear59
  | 60, _ => side_clear60
  | 61, _ => side_clear61
  | 62, _ => side_clear62
  | 63, _ => side_clear63
  | 64, _ => side_clear64
  | 65, _ => side_clear65
  | 66, _ => side_clear66
  | 67, _ => side_clear67
  | 68, _ => side_clear68
  | 69, _ => side_clear69
  | 70, _ => side_clear70
  | 71, _ => side_clear71
  | 72, _ => side_clear72
  | 73, _ => side_clear73
  | 74, _ => side_clear74
  | 75, _ => side_clear75
  | 76, _ => side_clear76
  | 77, _ => side_clear77
  | 78, _ => side_clear78
  | 79, _ => side_clear79
  | 80, _ => side_clear80
  | 81, _ => side_clear81
  | 82, _ => side_clear82
  | 83, _ => side_clear83
  | 84, _ => side_clear84
  | 85, _ => side_clear85
  | 86, _ => side_clear86
  | 87, _ => side_clear87
  | 88, _ => side_clear88
  | 89, _ => side_clear89
  | 90, _ => side_clear90
  | 91, _ => side_clear91
  | 92, _ => side_clear92
  | 93, _ => side_clear93
  | 94, _ => side_clear94
  | 95, _ => side_clear95
  | 96, _ => side_clear96
  | 97, _ => side_clear97
  | k+98, h => absurd h (by omega)

theorem side_runs : ∀ k < 98, sideRuns k = true
  | 0, _ => side_runs0
  | 1, _ => side_runs1
  | 2, _ => side_runs2
  | 3, _ => side_runs3
  | 4, _ => side_runs4
  | 5, _ => side_runs5
  | 6, _ => side_runs6
  | 7, _ => side_runs7
  | 8, _ => side_runs8
  | 9, _ => side_runs9
  | 10, _ => side_runs10
  | 11, _ => side_runs11
  | 12, _ => side_runs12
  | 13, _ => side_runs13
  | 14, _ => side_runs14
  | 15, _ => side_runs15
  | 16, _ => side_runs16
  | 17, _ => side_runs17
  | 18, _ => side_runs18
  | 19, _ => side_runs19
  | 20, _ => side_runs20
  | 21, _ => side_runs21
  | 22, _ => side_runs22
  | 23, _ => side_runs23
  | 24, _ => side_runs24
  | 25, _ => side_runs25
  | 26, _ => side_runs26
  | 27, _ => side_runs27
  | 28, _ => side_runs28
  | 29, _ => side_runs29
  | 30, _ => side_runs30
  | 31, _ => side_runs31
  | 32, _ => side_runs32
  | 33, _ => side_runs33
  | 34, _ => side_runs34
  | 35, _ => side_runs35
  | 36, _ => side_runs36
  | 37, _ => side_runs37
  | 38, _ => side_runs38
  | 39, _ => side_runs39
  | 40, _ => side_runs40
  | 41, _ => side_runs41
  | 42, _ => side_runs42
  | 43, _ => side_runs43
  | 44, _ => side_runs44
  | 45, _ => side_runs45
  | 46, _ => side_runs46
  | 47, _ => side_runs47
  | 48, _ => side_runs48
  | 49, _ => side_runs49
  | 50, _ => side_runs50
  | 51, _ => side_runs51
  | 52, _ => side_runs52
  | 53, _ => side_runs53
  | 54, _ => side_runs54
  | 55, _ => side_runs55
  | 56, _ => side_runs56
  | 57, _ => side_runs57
  | 58, _ => side_runs58
  | 59, _ => side_runs59
  | 60, _ => side_runs60
  | 61, _ => side_runs61
  | 62, _ => side_runs62
  | 63, _ => side_runs63
  | 64, _ => side_runs64
  | 65, _ => side_runs65
  | 66, _ => side_runs66
  | 67, _ => side_runs67
  | 68, _ => side_runs68
  | 69, _ => side_runs69
  | 70, _ => side_runs70
  | 71, _ => side_runs71
  | 72, _ => side_runs72
  | 73, _ => side_runs73
  | 74, _ => side_runs74
  | 75, _ => side_runs75
  | 76, _ => side_runs76
  | 77, _ => side_runs77
  | 78, _ => side_runs78
  | 79, _ => side_runs79
  | 80, _ => side_runs80
  | 81, _ => side_runs81
  | 82, _ => side_runs82
  | 83, _ => side_runs83
  | 84, _ => side_runs84
  | 85, _ => side_runs85
  | 86, _ => side_runs86
  | 87, _ => side_runs87
  | 88, _ => side_runs88
  | 89, _ => side_runs89
  | 90, _ => side_runs90
  | 91, _ => side_runs91
  | 92, _ => side_runs92
  | 93, _ => side_runs93
  | 94, _ => side_runs94
  | 95, _ => side_runs95
  | 96, _ => side_runs96
  | 97, _ => side_runs97
  | k+98, h => absurd h (by omega)

theorem tail_clears : ∀ k < 27, tailClear k = true
  | 0, _ => tail_clear0
  | 1, _ => tail_clear1
  | 2, _ => tail_clear2
  | 3, _ => tail_clear3
  | 4, _ => tail_clear4
  | 5, _ => tail_clear5
  | 6, _ => tail_clear6
  | 7, _ => tail_clear7
  | 8, _ => tail_clear8
  | 9, _ => tail_clear9
  | 10, _ => tail_clear10
  | 11, _ => tail_clear11
  | 12, _ => tail_clear12
  | 13, _ => tail_clear13
  | 14, _ => tail_clear14
  | 15, _ => tail_clear15
  | 16, _ => tail_clear16
  | 17, _ => tail_clear17
  | 18, _ => tail_clear18
  | 19, _ => tail_clear19
  | 20, _ => tail_clear20
  | 21, _ => tail_clear21
  | 22, _ => tail_clear22
  | 23, _ => tail_clear23
  | 24, _ => tail_clear24
  | 25, _ => tail_clear25
  | 26, _ => tail_clear26
  | k+27, h => absurd h (by omega)

theorem tail_runs : ∀ k < 27, tailRuns k = true
  | 0, _ => tail_runs0
  | 1, _ => tail_runs1
  | 2, _ => tail_runs2
  | 3, _ => tail_runs3
  | 4, _ => tail_runs4
  | 5, _ => tail_runs5
  | 6, _ => tail_runs6
  | 7, _ => tail_runs7
  | 8, _ => tail_runs8
  | 9, _ => tail_runs9
  | 10, _ => tail_runs10
  | 11, _ => tail_runs11
  | 12, _ => tail_runs12
  | 13, _ => tail_runs13
  | 14, _ => tail_runs14
  | 15, _ => tail_runs15
  | 16, _ => tail_runs16
  | 17, _ => tail_runs17
  | 18, _ => tail_runs18
  | 19, _ => tail_runs19
  | 20, _ => tail_runs20
  | 21, _ => tail_runs21
  | 22, _ => tail_runs22
  | 23, _ => tail_runs23
  | 24, _ => tail_runs24
  | 25, _ => tail_runs25
  | 26, _ => tail_runs26
  | k+27, h => absurd h (by omega)

end AsIf.Ncdf
