import AsIf.MathCore.AsinSweep1
import AsIf.MathCore.AsinSweep2

/-! The function is right at the inputs near the listed midpoints. -/

namespace AsIf.Asin
open Arc

set_option maxRecDepth 100000
set_option Elab.async false

theorem hits0 : ((cells.drop (0*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits1 : ((cells.drop (1*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits2 : ((cells.drop (2*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits3 : ((cells.drop (3*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits4 : ((cells.drop (4*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits5 : ((cells.drop (5*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits6 : ((cells.drop (6*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits7 : ((cells.drop (7*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel
theorem hits8 : ((cells.drop (8*5)).take 5).all (·.hitsOk taylor good) = true := by decide +kernel

theorem clear_ok : cells.all (·.clear taylor) = true := by
  refine all_pieces 1 43 (by decide +kernel) fun i hi => ?_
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
  | n+43, h => omega

theorem hits_ok : cells.all (·.hitsOk taylor good) = true := by
  refine all_pieces 5 9 (by decide +kernel) fun i hi => ?_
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
  | n+9, h => omega

end AsIf.Asin
