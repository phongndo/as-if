import AsIf.MathCore.E1All

/-!
Each check of `e1f` accepts a correct cell and refuses it after one planted error. Written by a script.
-/

namespace AsIf.E1
open MathCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def goodUp : Run where
  P := ⟨5, 0, 15, 11, 330, 7, 114, 1794⟩
  kind := .up
  n := 1
  a := ⟨478, 26, 47681161635745053161492040235681267659259612181264108503203414574765421764495943516446244717, 44848093884963861801972896860794915408554786673008196708871132210040672106826883384621288675, 1796⟩
  b := ⟨477, 26, 49297857773246969948364881332018183185360735946681604749310586930734571515881245402654262930, 46363250127937441146908263637151029767982015640103947760688662433329356081382500344185735932, 1798⟩
  cuts := []
  list := [
    (15637389, 850708637), (15659350, 850447726)]

def goodLow : Back where
  P := ⟨8, 0, 15, 9, 240, 6, 99, 1512⟩
  own := true
  n := 1
  a := ⟨270, 435859353855056003765464232764570489911510012846072496810063195377860347, 1380587297885874129621980397074630515341305671975753992980352644830005664, 383327488571846638401244486445652020750231288983023473, 4116279695650835916884951743157228178871277313844181826, 214⟩
  b := ⟨271, 433687203654304163564945751159437548789711575827227593377819335833121920, 1382285626604115037244251388684904673996928782973147432723760782027881685, 383329749364700276990392741606869652426997515022143363, 4120779861444633892875657760363775463531982193874819804, 214⟩
  list := [
    ⟨8853872, 1048337274, 1065818480⟩, ⟨8860747, 1048319943, 1065825355⟩]

theorem good_up : (goodUp.sweep && (goodUp.ok && goodUp.fast fastOk)) = true := by decide +kernel
theorem good_low : (goodLow.sweep && (goodLow.ok && goodLow.fast fastOk)) = true := by decide +kernel

/-! An input near a midpoint that is not listed, a wrong result, a larger tolerance and wrong states. -/

theorem up_missing : Run.sweep { goodUp with list := goodUp.list.drop 1 } = false := by decide +kernel
theorem up_result : Run.sweep { goodUp with list := (15637389, 850708638)::goodUp.list.drop 1 } = false := by decide +kernel
theorem up_tolerance : Run.sweep { goodUp with P := { goodUp.P with T := 40*goodUp.P.T } } = false := by decide +kernel
theorem up_value : Run.sweep { goodUp with a := { goodUp.a with y := goodUp.a.y + 2^250 } } = false := by decide +kernel
theorem up_derivative : Run.sweep { goodUp with a := { goodUp.a with f := goodUp.a.f + 1 } } = false := by decide +kernel
theorem up_binade : Run.sweep { goodUp with a := { goodUp.a with e := goodUp.a.e + 1 } } = false := by decide +kernel
theorem up_degree : Run.sweep { goodUp with P := { goodUp.P with K := 8 } } = false := by decide +kernel
theorem up_points : Run.fast fastOk { goodUp with list := (15637389, 850708638)::goodUp.list.drop 1 } = false := by decide +kernel
theorem low_missing : Back.sweep { goodLow with list := goodLow.list.drop 1 } = false := by decide +kernel
theorem low_result : Back.sweep { goodLow with list := ⟨8853872, 1048337274, 1065818481⟩::goodLow.list.drop 1 } = false := by decide +kernel
theorem low_input : Back.sweep { goodLow with list := ⟨8853872, 1048337275, 1065818480⟩::goodLow.list.drop 1 } = false := by decide +kernel
theorem low_dead : Back.sweep { goodLow with list := ⟨8853872, 0, 1065818480⟩::goodLow.list.drop 1 } = false := by decide +kernel
theorem low_tolerance : Back.sweep { goodLow with P := { goodLow.P with T := 40*goodLow.P.T } } = false := by decide +kernel
theorem low_value : Back.sweep { goodLow with a := { goodLow.a with x := goodLow.a.x + 2^200 } } = false := by decide +kernel
theorem low_exponential : Back.sweep { goodLow with a := { goodLow.a with e := goodLow.a.e + 2^200 } } = false := by decide +kernel
theorem low_error : Back.sweep { goodLow with a := { goodLow.a with η := 2^205 } } = false := by decide +kernel
theorem low_degree : Back.sweep { goodLow with P := { goodLow.P with K := 8 } } = false := by decide +kernel
theorem low_points : Back.fast fastOk { goodLow with list := ⟨8853872, 1048337274, 1065818481⟩::goodLow.list.drop 1 } = false := by decide +kernel

/-! Chains with a gap, and a table input that no run lists. -/

theorem chain_gap : linked (up0::ups.drop 2) = false := by decide +kernel
theorem chain_value : Run.link up0 { up1 with a := { up1.a with y := up1.a.y + 1 } } = false := by decide +kernel
theorem back_gap : linkedB (low0::backs.drop 2) = false := by decide +kernel
theorem back_error : Back.link low0 { low1 with a := { low1.a with η := low1.a.η - 1 } } = false := by decide +kernel
theorem range_gap : spans 0x3fa00000 0x42c80000 ((ups.drop 1).map fun u => (u.lo, u.hi)) = false := by decide +kernel
theorem range_end : spans 0x3f9fffff 0x42c80000 (ups.map fun u => (u.lo, u.hi)) = false := by decide +kernel
theorem table_missing : tableOk ups [] = false := by decide +kernel
theorem zone_low : Run.light { goodUp with P := { goodUp.P with T := goodUp.P.T - 1 } } = false := by decide +kernel
theorem zone_back : Back.light { goodLow with P := { goodLow.P with T := goodLow.P.T - 1 } } = false := by decide +kernel

/-! Starting values and tolerances that are slightly wrong. -/

theorem start_value : gOk 100 0 40 (g100+1) 100 100 = false := by decide +kernel
theorem start_terms : gOk 100 0 10 g100 100 100 = false := by decide +kernel
theorem place_value : gOk xe 60 160 (gxe+1) 90 73 = false := by decide +kernel
theorem fraction_terms : rowsOk 51 6 rows52 = false := by decide +kernel
theorem fraction_tolerance : rowsOk 10 6 (rows10.map fun p => (p.1, p.2.1, 100)) = false := by decide +kernel
theorem fraction_rest : rowsOk 32 6 (rows32.map fun p => (p.1, p.2.1/2, p.2.2)) = false := by decide +kernel
theorem fraction_span : spanOk 160 176 336 rows32 = false := by decide +kernel
theorem constant_value : conv 127 0 0 1 1 2 (fun b d => decide ((g0+1)*d ≤ b*((2^60 : Nat) : Int))) = false := by decide +kernel

/-- The table has the right words. -/
theorem table_value : (as_if_e1f_cr 0x3dd487cd#32 == 0x3fe50d10#32) = false := by decide +kernel

end AsIf.E1
