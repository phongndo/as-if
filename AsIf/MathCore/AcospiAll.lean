import AsIf.MathCore.AcospiSweep1
import AsIf.MathCore.AcospiSweep2
import AsIf.MathCore.AcospiSweep3
import AsIf.MathCore.AcospiPoints1
import AsIf.MathCore.AcospiPoints2

/-! All cells together. -/

namespace AsIf.Acospi
open Arc

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear_ok : cells.all (·.clear taylorPi) = true := by
  refine all_pieces 1 92 (by decide +kernel) fun i hi => ?_
  match i, hi with
  | 0, _ => exact clear0
  | 1, _ => exact clear1
  | 2, _ => exact clear2
  | 3, _ => exact clear3
  | 4, _ => exact clear4
  | 5, _ => exact clear5
  | 6, _ => exact clear6
  | 7, _ => exact clear7
  | 8, _ => exact clear8
  | 9, _ => exact clear9
  | 10, _ => exact clear10
  | 11, _ => exact clear11
  | 12, _ => exact clear12
  | 13, _ => exact clear13
  | 14, _ => exact clear14
  | 15, _ => exact clear15
  | 16, _ => exact clear16
  | 17, _ => exact clear17
  | 18, _ => exact clear18
  | 19, _ => exact clear19
  | 20, _ => exact clear20
  | 21, _ => exact clear21
  | 22, _ => exact clear22
  | 23, _ => exact clear23
  | 24, _ => exact clear24
  | 25, _ => exact clear25
  | 26, _ => exact clear26
  | 27, _ => exact clear27
  | 28, _ => exact clear28
  | 29, _ => exact clear29
  | 30, _ => exact clear30
  | 31, _ => exact clear31
  | 32, _ => exact clear32
  | 33, _ => exact clear33
  | 34, _ => exact clear34
  | 35, _ => exact clear35
  | 36, _ => exact clear36
  | 37, _ => exact clear37
  | 38, _ => exact clear38
  | 39, _ => exact clear39
  | 40, _ => exact clear40
  | 41, _ => exact clear41
  | 42, _ => exact clear42
  | 43, _ => exact clear43
  | 44, _ => exact clear44
  | 45, _ => exact clear45
  | 46, _ => exact clear46
  | 47, _ => exact clear47
  | 48, _ => exact clear48
  | 49, _ => exact clear49
  | 50, _ => exact clear50
  | 51, _ => exact clear51
  | 52, _ => exact clear52
  | 53, _ => exact clear53
  | 54, _ => exact clear54
  | 55, _ => exact clear55
  | 56, _ => exact clear56
  | 57, _ => exact clear57
  | 58, _ => exact clear58
  | 59, _ => exact clear59
  | 60, _ => exact clear60
  | 61, _ => exact clear61
  | 62, _ => exact clear62
  | 63, _ => exact clear63
  | 64, _ => exact clear64
  | 65, _ => exact clear65
  | 66, _ => exact clear66
  | 67, _ => exact clear67
  | 68, _ => exact clear68
  | 69, _ => exact clear69
  | 70, _ => exact clear70
  | 71, _ => exact clear71
  | 72, _ => exact clear72
  | 73, _ => exact clear73
  | 74, _ => exact clear74
  | 75, _ => exact clear75
  | 76, _ => exact clear76
  | 77, _ => exact clear77
  | 78, _ => exact clear78
  | 79, _ => exact clear79
  | 80, _ => exact clear80
  | 81, _ => exact clear81
  | 82, _ => exact clear82
  | 83, _ => exact clear83
  | 84, _ => exact clear84
  | 85, _ => exact clear85
  | 86, _ => exact clear86
  | 87, _ => exact clear87
  | 88, _ => exact clear88
  | 89, _ => exact clear89
  | 90, _ => exact clear90
  | 91, _ => exact clear91
  | n+92, h => omega

theorem hits_ok : cells.all (·.hitsOk taylorPi good) = true := by
  refine all_pieces 1 92 (by decide +kernel) fun i hi => ?_
  match i, hi with
  | 0, _ => exact hits0
  | 1, _ => exact hits1
  | 2, _ => exact hits2
  | 3, _ => exact hits3
  | 4, _ => exact hits4
  | 5, _ => exact hits5
  | 6, _ => exact hits6
  | 7, _ => exact hits7
  | 8, _ => exact hits8
  | 9, _ => exact hits9
  | 10, _ => exact hits10
  | 11, _ => exact hits11
  | 12, _ => exact hits12
  | 13, _ => exact hits13
  | 14, _ => exact hits14
  | 15, _ => exact hits15
  | 16, _ => exact hits16
  | 17, _ => exact hits17
  | 18, _ => exact hits18
  | 19, _ => exact hits19
  | 20, _ => exact hits20
  | 21, _ => exact hits21
  | 22, _ => exact hits22
  | 23, _ => exact hits23
  | 24, _ => exact hits24
  | 25, _ => exact hits25
  | 26, _ => exact hits26
  | 27, _ => exact hits27
  | 28, _ => exact hits28
  | 29, _ => exact hits29
  | 30, _ => exact hits30
  | 31, _ => exact hits31
  | 32, _ => exact hits32
  | 33, _ => exact hits33
  | 34, _ => exact hits34
  | 35, _ => exact hits35
  | 36, _ => exact hits36
  | 37, _ => exact hits37
  | 38, _ => exact hits38
  | 39, _ => exact hits39
  | 40, _ => exact hits40
  | 41, _ => exact hits41
  | 42, _ => exact hits42
  | 43, _ => exact hits43
  | 44, _ => exact hits44
  | 45, _ => exact hits45
  | 46, _ => exact hits46
  | 47, _ => exact hits47
  | 48, _ => exact hits48
  | 49, _ => exact hits49
  | 50, _ => exact hits50
  | 51, _ => exact hits51
  | 52, _ => exact hits52
  | 53, _ => exact hits53
  | 54, _ => exact hits54
  | 55, _ => exact hits55
  | 56, _ => exact hits56
  | 57, _ => exact hits57
  | 58, _ => exact hits58
  | 59, _ => exact hits59
  | 60, _ => exact hits60
  | 61, _ => exact hits61
  | 62, _ => exact hits62
  | 63, _ => exact hits63
  | 64, _ => exact hits64
  | 65, _ => exact hits65
  | 66, _ => exact hits66
  | 67, _ => exact hits67
  | 68, _ => exact hits68
  | 69, _ => exact hits69
  | 70, _ => exact hits70
  | 71, _ => exact hits71
  | 72, _ => exact hits72
  | 73, _ => exact hits73
  | 74, _ => exact hits74
  | 75, _ => exact hits75
  | 76, _ => exact hits76
  | 77, _ => exact hits77
  | 78, _ => exact hits78
  | 79, _ => exact hits79
  | 80, _ => exact hits80
  | 81, _ => exact hits81
  | 82, _ => exact hits82
  | 83, _ => exact hits83
  | 84, _ => exact hits84
  | 85, _ => exact hits85
  | 86, _ => exact hits86
  | 87, _ => exact hits87
  | 88, _ => exact hits88
  | 89, _ => exact hits89
  | 90, _ => exact hits90
  | 91, _ => exact hits91
  | n+92, h => omega

end AsIf.Acospi
