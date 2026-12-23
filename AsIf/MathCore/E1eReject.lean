import AsIf.MathCore.E1eAll

/-!
Each check of `e1ef` accepts a correct cell and refuses it after one planted error. Written by a script.
-/

namespace AsIf.E1e
open MathCore
open E1 (Run Back linked linkedB spans gOk)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def goodUp : Run where
  P := ⟨5, 0, 16, 10, 160, 7, 120, 130⟩
  kind := .lin false
  n := 1
  a := ⟨239, 4, 0, 174611273764301280972350070129898674165883882112, 9157919476373740073263923⟩
  b := ⟨238, 4, 0, 175272255186116011869566710607883804480611227512, 9157919476373740073263923⟩
  cuts := []
  list := [
    (15632131, 1039474320)]

def goodFar : Run where
  P := ⟨1, 19, 16, 10, 160, 8, 136, 5⟩
  kind := .lin true
  n := 1
  a := ⟨129, 26, 0, 43218497168737811524524291676560680674739, 5959643442715173771⟩
  b := ⟨128, 26, 0, 43556141667805986060850315854411165998665, 6200786388745284664⟩
  cuts := []
  list := [
    (8388608, 855638016), (8390656, 855633920)]

def goodLow : Back where
  P := ⟨5, 0, 15, 10, 240, 7, 114, 712⟩
  own := false
  n := 1
  a := ⟨257, 323077684275248588968471180591695509254623157646363414603118850898220, 1764252347126548739353144471328425978675294588095308373017925564681358463, 2150854007463856115045569042368009265566983810073978, 3122210885404641206516021867209381094145495647808159533, 204⟩
  b := ⟨258, 313123433181765250888536651416190494663548215652023089001698755424019, 1764322507098356347248008678542996525042596107970367595037750700768893475, 2150879314517900320595566970431817533883903793971266, 3122555473932769545412982880096735531560007022638359661, 204⟩
  list := [
    ⟨8445376, 960193682, 1090575808⟩, ⟨8448173, 960160920, 1090578606⟩]

theorem good_up : (goodUp.sweep && (goodUp.ok && goodUp.fast fastOk)) = true := by decide +kernel

theorem good_far : (goodFar.sweep && (goodFar.ok && goodFar.fast fastOk)) = true := by decide +kernel
theorem good_low : (goodLow.sweep && (goodLow.ok && goodLow.fast fastOk)) = true := by decide +kernel

/-! An input near a midpoint that is not listed, a wrong result, a larger tolerance and wrong states. -/

theorem up_missing : E1.Run.sweep { goodUp with list := goodUp.list.drop 1 } = false := by decide +kernel
theorem up_result : E1.Run.sweep { goodUp with list := (15632131, 1039474321)::goodUp.list.drop 1 } = false := by decide +kernel
theorem up_tolerance : E1.Run.sweep { goodUp with P := { goodUp.P with T := 2^14*goodUp.P.T } } = false := by decide +kernel
theorem up_binade : E1.Run.sweep { goodUp with a := { goodUp.a with e := goodUp.a.e + 1 } } = false := by decide +kernel
theorem up_points : E1.Run.fast fastOk { goodUp with list := (15632131, 1039474321)::goodUp.list.drop 1 } = false := by decide +kernel
theorem up_value : E1.Run.sweep { goodUp with a := { goodUp.a with y := goodUp.a.y + 2^100 } } = false := by decide +kernel
theorem up_zone : lightRun { goodUp with P := { goodUp.P with T := goodUp.P.T - 1 } } = false := by decide +kernel
theorem far_missing : E1.Run.sweep { goodFar with list := goodFar.list.drop 1 } = false := by decide +kernel
theorem far_result : E1.Run.sweep { goodFar with list := (8388608, 855638017)::goodFar.list.drop 1 } = false := by decide +kernel
theorem far_tolerance : E1.Run.sweep { goodFar with P := { goodFar.P with T := 2^14*goodFar.P.T } } = false := by decide +kernel
theorem far_binade : E1.Run.sweep { goodFar with a := { goodFar.a with e := goodFar.a.e + 1 } } = false := by decide +kernel
theorem far_points : E1.Run.fast fastOk { goodFar with list := (8388608, 855638017)::goodFar.list.drop 1 } = false := by decide +kernel
theorem far_value : E1.Run.sweep { goodFar with a := { goodFar.a with y := goodFar.a.y + 2^100 } } = false := by decide +kernel
theorem far_zone : lightRun { goodFar with P := { goodFar.P with T := goodFar.P.T - 1 } } = false := by decide +kernel
theorem low_missing : E1.Back.sweep { goodLow with list := goodLow.list.drop 1 } = false := by decide +kernel
theorem low_result : E1.Back.sweep { goodLow with list := ⟨8445376, 960193682, 1090575809⟩::goodLow.list.drop 1 } = false := by decide +kernel
theorem low_input : E1.Back.sweep { goodLow with list := ⟨8445376, 960193683, 1090575808⟩::goodLow.list.drop 1 } = false := by decide +kernel
theorem low_dead : E1.Back.sweep { goodLow with list := ⟨8445376, 0, 1090575808⟩::goodLow.list.drop 1 } = false := by decide +kernel
theorem low_tolerance : E1.Back.sweep { goodLow with P := { goodLow.P with T := 40*goodLow.P.T } } = false := by decide +kernel
theorem low_value : E1.Back.sweep { goodLow with a := { goodLow.a with x := goodLow.a.x + 2^200 } } = false := by decide +kernel
theorem low_error : E1.Back.sweep { goodLow with a := { goodLow.a with η := 2^205 } } = false := by decide +kernel
theorem low_function : E1.Back.sweep { goodLow with own := true } = false := by decide +kernel
theorem low_degree : E1.Back.sweep { goodLow with P := { goodLow.P with K := 8 } } = false := by decide +kernel
theorem low_points : E1.Back.fast fastOk { goodLow with list := ⟨8445376, 960193682, 1090575809⟩::goodLow.list.drop 1 } = false := by decide +kernel
theorem low_zone : lightBack { goodLow with P := { goodLow.P with T := goodLow.P.T - 1 } } = false := by decide +kernel

/-! Chains with a gap, and a table input that no run lists. -/

theorem chain_gap : linked (up0::ups.drop 2) = false := by decide +kernel
theorem chain_value : E1.Run.link up0 { up1 with a := { up1.a with y := up1.a.y + 1 } } = false := by decide +kernel
theorem back_gap : linkedB (low0::backs.drop 2) = false := by decide +kernel
theorem back_error : E1.Back.link low0 { low1 with a := { low1.a with η := low1.a.η - 1 } } = false := by decide +kernel
theorem range_gap : spans 0x3fa00000 0x52000000 ((ups.drop 1).map fun u => (u.lo, u.hi)) = false := by decide +kernel
theorem table_missing : tableOk ups [] = false := by decide +kernel

/-! Starting values that are slightly wrong. -/

theorem start_value : gOk (2^37) 0 4 (yTop+1) 160 160 = false := by decide +kernel
theorem start_terms : gOk (2^37) 0 0 yTop 160 160 = false := by decide +kernel
theorem place_value : gOk xHalf 60 160 (gHalf+1) 90 74 = false := by decide +kernel

/-- The table has the right words, and the integer test is needed. -/
theorem table_value : (as_if_e1ef_cr 0x0072c03f#32 == 0x42adbcb8#32) = false := by decide +kernel
theorem test_needed : (as_if_e1ef_cr 1275069865#32 == fdiv 0x3f800000#32 1275069865#32) = false := by decide +kernel

end AsIf.E1e
