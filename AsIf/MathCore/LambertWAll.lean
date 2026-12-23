import AsIf.MathCore.LambertWSweep1
import AsIf.MathCore.LambertWSweep2
import AsIf.MathCore.LambertWSweep3
import AsIf.MathCore.LambertWSweep4
import AsIf.MathCore.LambertWSweep5
import AsIf.MathCore.LambertWSweep6
import AsIf.MathCore.LambertWSweep7
import AsIf.MathCore.LambertWSweep8
import AsIf.MathCore.LambertWSweep9
import AsIf.MathCore.LambertWSweep10
import AsIf.MathCore.LambertWSweep11
import AsIf.MathCore.LambertWPoints1
import AsIf.MathCore.LambertWPoints2
import AsIf.MathCore.LambertWPoints3

/-! All runs of `lambert_w0f` together. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p17_proved : p17.Proved := by
  refine ⟨by decide +kernel, ?_, p17Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join p17s0 p17s158 rfl (show 316 = 158+158 from rfl)) p17s316 rfl (show 474 = 316+158 from rfl)) p17s474 rfl (show 632 = 474+158 from rfl)) p17s632 rfl (show 790 = 632+158 from rfl)) p17s790 rfl (show 948 = 790+158 from rfl))
  · exact (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join p17i0 p17i43 rfl (show 87 = 43+44 from rfl)) p17i87 rfl (show 130 = 87+43 from rfl)) p17i130 rfl (show 174 = 130+44 from rfl)) p17i174 rfl (show 218 = 174+44 from rfl))

theorem p18_proved : p18.Proved := by
  refine ⟨by decide +kernel, ?_, p18Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join p18s0 p18s123 rfl (show 246 = 123+123 from rfl)) p18s246 rfl (show 369 = 246+123 from rfl)) p18s369 rfl (show 492 = 369+123 from rfl)) p18s492 rfl (show 615 = 492+123 from rfl)) p18s615 rfl (show 739 = 615+124 from rfl)) p18s739 rfl (show 862 = 739+123 from rfl)) p18s862 rfl (show 985 = 862+123 from rfl)) p18s985 rfl (show 1108 = 985+123 from rfl)) p18s1108 rfl (show 1231 = 1108+123 from rfl)) p18s1231 rfl (show 1354 = 1231+123 from rfl)) p18s1354 rfl (show 1478 = 1354+124 from rfl))
  · exact (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join p18i0 p18i47 rfl (show 94 = 47+47 from rfl)) p18i94 rfl (show 141 = 94+47 from rfl)) p18i141 rfl (show 188 = 141+47 from rfl)) p18i188 rfl (show 236 = 188+48 from rfl)) p18i236 rfl (show 283 = 236+47 from rfl)) p18i283 rfl (show 330 = 283+47 from rfl)) p18i330 rfl (show 377 = 330+47 from rfl)) p18i377 rfl (show 424 = 377+47 from rfl)) p18i424 rfl (show 472 = 424+48 from rfl))

theorem p18t_proved : p18t.Proved := by
  refine ⟨by decide +kernel, ?_, p18tItems, by decide +kernel, ?_⟩
  · exact p18ts0
  · exact p18ti0

theorem p19_proved : p19.Proved := by
  refine ⟨by decide +kernel, ?_, p19Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join p19s0 p19s92 rfl (show 185 = 92+93 from rfl)) p19s185 rfl (show 277 = 185+92 from rfl)) p19s277 rfl (show 370 = 277+93 from rfl)) p19s370 rfl (show 462 = 370+92 from rfl)) p19s462 rfl (show 555 = 462+93 from rfl)) p19s555 rfl (show 647 = 555+92 from rfl)) p19s647 rfl (show 740 = 647+93 from rfl))
  · exact (Walk.items_join (Walk.items_join (Walk.items_join (Walk.items_join p19i0 p19i45 rfl (show 90 = 45+45 from rfl)) p19i90 rfl (show 135 = 90+45 from rfl)) p19i135 rfl (show 180 = 135+45 from rfl)) p19i180 rfl (show 225 = 180+45 from rfl))

theorem p19t_proved : p19t.Proved := by
  refine ⟨by decide +kernel, ?_, p19tItems, by decide +kernel, ?_⟩
  · exact p19ts0
  · exact p19ti0

theorem p20_proved : p20.Proved := by
  refine ⟨by decide +kernel, ?_, p20Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join p20s0 p20s74 rfl (show 148 = 74+74 from rfl)) p20s148 rfl (show 222 = 148+74 from rfl)) p20s222 rfl (show 296 = 222+74 from rfl)) p20s296 rfl (show 370 = 296+74 from rfl))
  · exact (Walk.items_join (Walk.items_join p20i0 p20i39 rfl (show 78 = 39+39 from rfl)) p20i78 rfl (show 117 = 78+39 from rfl))

theorem p20t_proved : p20t.Proved := by
  refine ⟨by decide +kernel, ?_, p20tItems, by decide +kernel, ?_⟩
  · exact p20ts0
  · exact p20ti0

theorem p21_proved : p21.Proved := by
  refine ⟨by decide +kernel, ?_, p21Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join p21s0 p21s23 rfl (show 46 = 23+23 from rfl)) p21s46 rfl (show 69 = 46+23 from rfl)) p21s69 rfl (show 93 = 69+24 from rfl)) p21s93 rfl (show 116 = 93+23 from rfl)) p21s116 rfl (show 139 = 116+23 from rfl)) p21s139 rfl (show 162 = 139+23 from rfl)) p21s162 rfl (show 186 = 162+24 from rfl))
  · exact (Walk.items_join p21i0 p21i35 rfl (show 71 = 35+36 from rfl))

theorem p21t_proved : p21t.Proved := by
  refine ⟨by decide +kernel, ?_, p21tItems, by decide +kernel, ?_⟩
  · exact p21ts0
  · exact p21ti0

theorem p22_proved : p22.Proved := by
  refine ⟨by decide +kernel, ?_, p22Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join p22s0 p22s11 rfl (show 23 = 11+12 from rfl)) p22s23 rfl (show 34 = 23+11 from rfl)) p22s34 rfl (show 46 = 34+12 from rfl)) p22s46 rfl (show 58 = 46+12 from rfl)) p22s58 rfl (show 69 = 58+11 from rfl)) p22s69 rfl (show 81 = 69+12 from rfl)) p22s81 rfl (show 93 = 81+12 from rfl))
  · exact p22i0

theorem p22t_proved : p22t.Proved := by
  refine ⟨by decide +kernel, ?_, p22tItems, by decide +kernel, ?_⟩
  · exact p22ts0
  · exact p22ti0

theorem p23_proved : p23.Proved := by
  refine ⟨by decide +kernel, ?_, p23Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join p23s0 p23s5 rfl (show 11 = 5+6 from rfl)) p23s11 rfl (show 17 = 11+6 from rfl)) p23s17 rfl (show 23 = 17+6 from rfl)) p23s23 rfl (show 29 = 23+6 from rfl)) p23s29 rfl (show 35 = 29+6 from rfl)) p23s35 rfl (show 41 = 35+6 from rfl)) p23s41 rfl (show 47 = 41+6 from rfl))
  · exact (Walk.items_join p23i0 p23i25 rfl (show 51 = 25+26 from rfl))

theorem p23t_proved : p23t.Proved := by
  refine ⟨by decide +kernel, ?_, p23tItems, by decide +kernel, ?_⟩
  · exact p23ts0
  · exact p23ti0

theorem p24_proved : p24.Proved := by
  refine ⟨by decide +kernel, ?_, p24Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join p24s0 p24s4 rfl (show 8 = 4+4 from rfl)) p24s8 rfl (show 12 = 8+4 from rfl)) p24s12 rfl (show 16 = 12+4 from rfl)) p24s16 rfl (show 20 = 16+4 from rfl)) p24s20 rfl (show 24 = 20+4 from rfl))
  · exact p24i0

theorem p24t_proved : p24t.Proved := by
  refine ⟨by decide +kernel, ?_, p24tItems, by decide +kernel, ?_⟩
  · exact p24ts0
  · exact p24ti0

theorem p25_proved : p25.Proved := by
  refine ⟨by decide +kernel, ?_, p25Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join p25s0 p25s2 rfl (show 5 = 2+3 from rfl)) p25s5 rfl (show 7 = 5+2 from rfl)) p25s7 rfl (show 10 = 7+3 from rfl)) p25s10 rfl (show 13 = 10+3 from rfl))
  · exact p25i0

theorem p26_proved : p26.Proved := by
  refine ⟨by decide +kernel, ?_, p26Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join p26s0 p26s1 rfl (show 3 = 1+2 from rfl)) p26s3 rfl (show 5 = 3+2 from rfl)) p26s5 rfl (show 7 = 5+2 from rfl))
  · exact p26i0

theorem p27_proved : p27.Proved := by
  refine ⟨by decide +kernel, ?_, p27Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join p27s0 p27s1 rfl (show 2 = 1+1 from rfl)) p27s2 rfl (show 3 = 2+1 from rfl)) p27s3 rfl (show 4 = 3+1 from rfl))
  · exact p27i0

theorem p28_proved : p28.Proved := by
  refine ⟨by decide +kernel, ?_, p28Items, by decide +kernel, ?_⟩
  · exact (Walk.join p28s0 p28s1 rfl (show 2 = 1+1 from rfl))
  · exact p28i0

theorem p29_proved : p29.Proved := by
  refine ⟨by decide +kernel, ?_, p29Items, by decide +kernel, ?_⟩
  · exact (Walk.join p29s0 p29s1 rfl (show 2 = 1+1 from rfl))
  · exact p29i0

theorem p30a_proved : p30a.Proved := by
  refine ⟨by decide +kernel, ?_, p30aItems, by decide +kernel, ?_⟩
  · exact p30as0
  · exact p30ai0

theorem p30b_proved : p30b.Proved := by
  refine ⟨by decide +kernel, ?_, p30bItems, by decide +kernel, ?_⟩
  · exact p30bs0
  · exact p30bi0

theorem p31a_proved : p31a.Proved := by
  refine ⟨by decide +kernel, ?_, p31aItems, by decide +kernel, ?_⟩
  · exact p31as0
  · exact p31ai0

theorem p31b_proved : p31b.Proved := by
  refine ⟨by decide +kernel, ?_, p31bItems, by decide +kernel, ?_⟩
  · exact p31bs0
  · exact p31bi0

theorem p32a_proved : p32a.Proved := by
  refine ⟨by decide +kernel, ?_, p32aItems, by decide +kernel, ?_⟩
  · exact p32as0
  · exact p32ai0

theorem p32b_proved : p32b.Proved := by
  refine ⟨by decide +kernel, ?_, p32bItems, by decide +kernel, ?_⟩
  · exact p32bs0
  · exact p32bi0

theorem p33a_proved : p33a.Proved := by
  refine ⟨by decide +kernel, ?_, p33aItems, by decide +kernel, ?_⟩
  · exact p33as0
  · exact p33ai0

theorem p33b_proved : p33b.Proved := by
  refine ⟨by decide +kernel, ?_, p33bItems, by decide +kernel, ?_⟩
  · exact p33bs0
  · exact p33bi0

theorem p34a_proved : p34a.Proved := by
  refine ⟨by decide +kernel, ?_, p34aItems, by decide +kernel, ?_⟩
  · exact p34as0
  · exact p34ai0

theorem p34b_proved : p34b.Proved := by
  refine ⟨by decide +kernel, ?_, p34bItems, by decide +kernel, ?_⟩
  · exact p34bs0
  · exact p34bi0

theorem p35a_proved : p35a.Proved := by
  refine ⟨by decide +kernel, ?_, p35aItems, by decide +kernel, ?_⟩
  · exact p35as0
  · exact p35ai0

theorem p35b_proved : p35b.Proved := by
  refine ⟨by decide +kernel, ?_, p35bItems, by decide +kernel, ?_⟩
  · exact p35bs0
  · exact p35bi0

theorem p36a_proved : p36a.Proved := by
  refine ⟨by decide +kernel, ?_, p36aItems, by decide +kernel, ?_⟩
  · exact p36as0
  · exact p36ai0

theorem p36b_proved : p36b.Proved := by
  refine ⟨by decide +kernel, ?_, p36bItems, by decide +kernel, ?_⟩
  · exact p36bs0
  · exact p36bi0

theorem p37a_proved : p37a.Proved := by
  refine ⟨by decide +kernel, ?_, p37aItems, by decide +kernel, ?_⟩
  · exact p37as0
  · exact p37ai0

theorem p37b_proved : p37b.Proved := by
  refine ⟨by decide +kernel, ?_, p37bItems, by decide +kernel, ?_⟩
  · exact p37bs0
  · exact p37bi0

theorem p38a_proved : p38a.Proved := by
  refine ⟨by decide +kernel, ?_, p38aItems, by decide +kernel, ?_⟩
  · exact p38as0
  · exact p38ai0

theorem p38b_proved : p38b.Proved := by
  refine ⟨by decide +kernel, ?_, p38bItems, by decide +kernel, ?_⟩
  · exact p38bs0
  · exact p38bi0

theorem p39a_proved : p39a.Proved := by
  refine ⟨by decide +kernel, ?_, p39aItems, by decide +kernel, ?_⟩
  · exact p39as0
  · exact p39ai0

theorem p39b_proved : p39b.Proved := by
  refine ⟨by decide +kernel, ?_, p39bItems, by decide +kernel, ?_⟩
  · exact p39bs0
  · exact p39bi0

theorem p40a_proved : p40a.Proved := by
  refine ⟨by decide +kernel, ?_, p40aItems, by decide +kernel, ?_⟩
  · exact p40as0
  · exact p40ai0

theorem p40b_proved : p40b.Proved := by
  refine ⟨by decide +kernel, ?_, p40bItems, by decide +kernel, ?_⟩
  · exact p40bs0
  · exact p40bi0

theorem p41a_proved : p41a.Proved := by
  refine ⟨by decide +kernel, ?_, p41aItems, by decide +kernel, ?_⟩
  · exact p41as0
  · exact p41ai0

theorem p41b_proved : p41b.Proved := by
  refine ⟨by decide +kernel, ?_, p41bItems, by decide +kernel, ?_⟩
  · exact p41bs0
  · exact p41bi0

theorem p42a_proved : p42a.Proved := by
  refine ⟨by decide +kernel, ?_, p42aItems, by decide +kernel, ?_⟩
  · exact p42as0
  · exact p42ai0

theorem p42b_proved : p42b.Proved := by
  refine ⟨by decide +kernel, ?_, p42bItems, by decide +kernel, ?_⟩
  · exact p42bs0
  · exact p42bi0

theorem p43a_proved : p43a.Proved := by
  refine ⟨by decide +kernel, ?_, p43aItems, by decide +kernel, ?_⟩
  · exact p43as0
  · exact p43ai0

theorem p43b_proved : p43b.Proved := by
  refine ⟨by decide +kernel, ?_, p43bItems, by decide +kernel, ?_⟩
  · exact p43bs0
  · exact p43bi0

theorem p44a_proved : p44a.Proved := by
  refine ⟨by decide +kernel, ?_, p44aItems, by decide +kernel, ?_⟩
  · exact p44as0
  · exact p44ai0

theorem p44b_proved : p44b.Proved := by
  refine ⟨by decide +kernel, ?_, p44bItems, by decide +kernel, ?_⟩
  · exact p44bs0
  · exact p44bi0

theorem p45a_proved : p45a.Proved := by
  refine ⟨by decide +kernel, ?_, p45aItems, by decide +kernel, ?_⟩
  · exact p45as0
  · exact p45ai0

theorem p45b_proved : p45b.Proved := by
  refine ⟨by decide +kernel, ?_, p45bItems, by decide +kernel, ?_⟩
  · exact p45bs0
  · exact p45bi0

theorem p46a_proved : p46a.Proved := by
  refine ⟨by decide +kernel, ?_, p46aItems, by decide +kernel, ?_⟩
  · exact p46as0
  · exact p46ai0

theorem p46b_proved : p46b.Proved := by
  refine ⟨by decide +kernel, ?_, p46bItems, by decide +kernel, ?_⟩
  · exact p46bs0
  · exact p46bi0

theorem p47a_proved : p47a.Proved := by
  refine ⟨by decide +kernel, ?_, p47aItems, by decide +kernel, ?_⟩
  · exact p47as0
  · exact p47ai0

theorem p47b_proved : p47b.Proved := by
  refine ⟨by decide +kernel, ?_, p47bItems, by decide +kernel, ?_⟩
  · exact p47bs0
  · exact p47bi0

theorem p48a_proved : p48a.Proved := by
  refine ⟨by decide +kernel, ?_, p48aItems, by decide +kernel, ?_⟩
  · exact p48as0
  · exact p48ai0

theorem p48b_proved : p48b.Proved := by
  refine ⟨by decide +kernel, ?_, p48bItems, by decide +kernel, ?_⟩
  · exact p48bs0
  · exact p48bi0

theorem p49a_proved : p49a.Proved := by
  refine ⟨by decide +kernel, ?_, p49aItems, by decide +kernel, ?_⟩
  · exact p49as0
  · exact p49ai0

theorem p49b_proved : p49b.Proved := by
  refine ⟨by decide +kernel, ?_, p49bItems, by decide +kernel, ?_⟩
  · exact p49bs0
  · exact p49bi0

theorem n24_proved : n24.Proved := by
  refine ⟨by decide +kernel, ?_, n24Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join (Walk.join n24s0 n24s4 rfl (show 8 = 4+4 from rfl)) n24s8 rfl (show 12 = 8+4 from rfl)) n24s12 rfl (show 16 = 12+4 from rfl)) n24s16 rfl (show 20 = 16+4 from rfl)) n24s20 rfl (show 24 = 20+4 from rfl))
  · exact n24i0

theorem n25_proved : n25.Proved := by
  refine ⟨by decide +kernel, ?_, n25Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join (Walk.join n25s0 n25s2 rfl (show 5 = 2+3 from rfl)) n25s5 rfl (show 7 = 5+2 from rfl)) n25s7 rfl (show 10 = 7+3 from rfl)) n25s10 rfl (show 13 = 10+3 from rfl))
  · exact n25i0

theorem n26_proved : n26.Proved := by
  refine ⟨by decide +kernel, ?_, n26Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join n26s0 n26s1 rfl (show 3 = 1+2 from rfl)) n26s3 rfl (show 5 = 3+2 from rfl)) n26s5 rfl (show 7 = 5+2 from rfl))
  · exact n26i0

theorem n27_proved : n27.Proved := by
  refine ⟨by decide +kernel, ?_, n27Items, by decide +kernel, ?_⟩
  · exact (Walk.join (Walk.join (Walk.join n27s0 n27s1 rfl (show 2 = 1+1 from rfl)) n27s2 rfl (show 3 = 2+1 from rfl)) n27s3 rfl (show 4 = 3+1 from rfl))
  · exact n27i0

theorem n28_proved : n28.Proved := by
  refine ⟨by decide +kernel, ?_, n28Items, by decide +kernel, ?_⟩
  · exact (Walk.join n28s0 n28s1 rfl (show 2 = 1+1 from rfl))
  · exact n28i0

theorem n29_proved : n29.Proved := by
  refine ⟨by decide +kernel, ?_, n29Items, by decide +kernel, ?_⟩
  · exact (Walk.join n29s0 n29s1 rfl (show 2 = 1+1 from rfl))
  · exact n29i0

theorem n30a_proved : n30a.Proved := by
  refine ⟨by decide +kernel, ?_, n30aItems, by decide +kernel, ?_⟩
  · exact n30as0
  · exact n30ai0

theorem n30b_proved : n30b.Proved := by
  refine ⟨by decide +kernel, ?_, n30bItems, by decide +kernel, ?_⟩
  · exact n30bs0
  · exact n30bi0

theorem n31a_proved : n31a.Proved := by
  refine ⟨by decide +kernel, ?_, n31aItems, by decide +kernel, ?_⟩
  · exact n31as0
  · exact n31ai0

theorem n31b_proved : n31b.Proved := by
  refine ⟨by decide +kernel, ?_, n31bItems, by decide +kernel, ?_⟩
  · exact n31bs0
  · exact n31bi0

theorem n32a_proved : n32a.Proved := by
  refine ⟨by decide +kernel, ?_, n32aItems, by decide +kernel, ?_⟩
  · exact n32as0
  · exact n32ai0

theorem n32b_proved : n32b.Proved := by
  refine ⟨by decide +kernel, ?_, n32bItems, by decide +kernel, ?_⟩
  · exact n32bs0
  · exact n32bi0

theorem n33a_proved : n33a.Proved := by
  refine ⟨by decide +kernel, ?_, n33aItems, by decide +kernel, ?_⟩
  · exact n33as0
  · exact n33ai0

theorem n33b_proved : n33b.Proved := by
  refine ⟨by decide +kernel, ?_, n33bItems, by decide +kernel, ?_⟩
  · exact n33bs0
  · exact n33bi0

theorem n34a_proved : n34a.Proved := by
  refine ⟨by decide +kernel, ?_, n34aItems, by decide +kernel, ?_⟩
  · exact n34as0
  · exact n34ai0

theorem n34b_proved : n34b.Proved := by
  refine ⟨by decide +kernel, ?_, n34bItems, by decide +kernel, ?_⟩
  · exact n34bs0
  · exact n34bi0

theorem n35a_proved : n35a.Proved := by
  refine ⟨by decide +kernel, ?_, n35aItems, by decide +kernel, ?_⟩
  · exact n35as0
  · exact n35ai0

theorem n35b_proved : n35b.Proved := by
  refine ⟨by decide +kernel, ?_, n35bItems, by decide +kernel, ?_⟩
  · exact n35bs0
  · exact n35bi0

theorem n36a_proved : n36a.Proved := by
  refine ⟨by decide +kernel, ?_, n36aItems, by decide +kernel, ?_⟩
  · exact n36as0
  · exact n36ai0

theorem n36b_proved : n36b.Proved := by
  refine ⟨by decide +kernel, ?_, n36bItems, by decide +kernel, ?_⟩
  · exact n36bs0
  · exact n36bi0

theorem n37a_proved : n37a.Proved := by
  refine ⟨by decide +kernel, ?_, n37aItems, by decide +kernel, ?_⟩
  · exact n37as0
  · exact n37ai0

theorem n37b_proved : n37b.Proved := by
  refine ⟨by decide +kernel, ?_, n37bItems, by decide +kernel, ?_⟩
  · exact n37bs0
  · exact n37bi0

theorem n38a_proved : n38a.Proved := by
  refine ⟨by decide +kernel, ?_, n38aItems, by decide +kernel, ?_⟩
  · exact n38as0
  · exact n38ai0

theorem n38b_proved : n38b.Proved := by
  refine ⟨by decide +kernel, ?_, n38bItems, by decide +kernel, ?_⟩
  · exact n38bs0
  · exact n38bi0

theorem n39a_proved : n39a.Proved := by
  refine ⟨by decide +kernel, ?_, n39aItems, by decide +kernel, ?_⟩
  · exact n39as0
  · exact n39ai0

theorem n39b_proved : n39b.Proved := by
  refine ⟨by decide +kernel, ?_, n39bItems, by decide +kernel, ?_⟩
  · exact n39bs0
  · exact n39bi0

theorem n40a_proved : n40a.Proved := by
  refine ⟨by decide +kernel, ?_, n40aItems, by decide +kernel, ?_⟩
  · exact n40as0
  · exact n40ai0

theorem n40b_proved : n40b.Proved := by
  refine ⟨by decide +kernel, ?_, n40bItems, by decide +kernel, ?_⟩
  · exact n40bs0
  · exact n40bi0

theorem n41a_proved : n41a.Proved := by
  refine ⟨by decide +kernel, ?_, n41aItems, by decide +kernel, ?_⟩
  · exact n41as0
  · exact n41ai0

theorem n41b_proved : n41b.Proved := by
  refine ⟨by decide +kernel, ?_, n41bItems, by decide +kernel, ?_⟩
  · exact n41bs0
  · exact n41bi0

theorem n42a_proved : n42a.Proved := by
  refine ⟨by decide +kernel, ?_, n42aItems, by decide +kernel, ?_⟩
  · exact n42as0
  · exact n42ai0

theorem n42b_proved : n42b.Proved := by
  refine ⟨by decide +kernel, ?_, n42bItems, by decide +kernel, ?_⟩
  · exact n42bs0
  · exact n42bi0

theorem n43a_proved : n43a.Proved := by
  refine ⟨by decide +kernel, ?_, n43aItems, by decide +kernel, ?_⟩
  · exact n43as0
  · exact n43ai0

theorem n43b_proved : n43b.Proved := by
  refine ⟨by decide +kernel, ?_, n43bItems, by decide +kernel, ?_⟩
  · exact n43bs0
  · exact n43bi0

theorem n44a_proved : n44a.Proved := by
  refine ⟨by decide +kernel, ?_, n44aItems, by decide +kernel, ?_⟩
  · exact n44as0
  · exact n44ai0

theorem n44b_proved : n44b.Proved := by
  refine ⟨by decide +kernel, ?_, n44bItems, by decide +kernel, ?_⟩
  · exact n44bs0
  · exact n44bi0

theorem n45a_proved : n45a.Proved := by
  refine ⟨by decide +kernel, ?_, n45aItems, by decide +kernel, ?_⟩
  · exact n45as0
  · exact n45ai0

theorem n45b_proved : n45b.Proved := by
  refine ⟨by decide +kernel, ?_, n45bItems, by decide +kernel, ?_⟩
  · exact n45bs0
  · exact n45bi0

theorem n46a_proved : n46a.Proved := by
  refine ⟨by decide +kernel, ?_, n46aItems, by decide +kernel, ?_⟩
  · exact n46as0
  · exact n46ai0

theorem n46b_proved : n46b.Proved := by
  refine ⟨by decide +kernel, ?_, n46bItems, by decide +kernel, ?_⟩
  · exact n46bs0
  · exact n46bi0

theorem n47a_proved : n47a.Proved := by
  refine ⟨by decide +kernel, ?_, n47aItems, by decide +kernel, ?_⟩
  · exact n47as0
  · exact n47ai0

theorem n47b_proved : n47b.Proved := by
  refine ⟨by decide +kernel, ?_, n47bItems, by decide +kernel, ?_⟩
  · exact n47bs0
  · exact n47bi0

theorem n48a_proved : n48a.Proved := by
  refine ⟨by decide +kernel, ?_, n48aItems, by decide +kernel, ?_⟩
  · exact n48as0
  · exact n48ai0

theorem n48b_proved : n48b.Proved := by
  refine ⟨by decide +kernel, ?_, n48bItems, by decide +kernel, ?_⟩
  · exact n48bs0
  · exact n48bi0

theorem n49a_proved : n49a.Proved := by
  refine ⟨by decide +kernel, ?_, n49aItems, by decide +kernel, ?_⟩
  · exact n49as0
  · exact n49ai0

theorem n49b_proved : n49b.Proved := by
  refine ⟨by decide +kernel, ?_, n49bItems, by decide +kernel, ?_⟩
  · exact n49bs0
  · exact n49bi0

def runs : List Run := [
  p17, p18, p18t, p19, p19t, p20, p20t, p21, p21t, p22, p22t, p23, p23t, p24, p24t, p25, p26, p27, p28, p29, p30a, p30b, p31a,
  p31b, p32a, p32b, p33a, p33b, p34a, p34b, p35a, p35b, p36a, p36b, p37a, p37b, p38a, p38b, p39a, p39b, p40a, p40b, p41a, p41b,
  p42a, p42b, p43a, p43b, p44a, p44b, p45a, p45b, p46a, p46b, p47a, p47b, p48a, p48b, p49a, p49b, n24, n25, n26, n27, n28, n29,
  n30b, n30a, n31b, n31a, n32b, n32a, n33b, n33a, n34b, n34a, n35b, n35a, n36b, n36a, n37b, n37a, n38b, n38a, n39b, n39a, n40b,
  n40a, n41b, n41a, n42b, n42a, n43b, n43a, n44b, n44a, n45b, n45a, n46b, n46a, n47b, n47a, n48b, n48a, n49b, n49a]

theorem runs_cover : coverAll runs = true := by decide +kernel

theorem runs_proved : ∀ u ∈ runs, u.Proved := by
  unfold runs
  refine List.forall_mem_cons.mpr ⟨p17_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p18_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p18t_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p19_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p19t_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p20_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p20t_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p21_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p21t_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p22_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p22t_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p23_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p23t_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p24_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p24t_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p25_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p26_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p27_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p28_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p29_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p30a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p30b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p31a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p31b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p32a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p32b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p33a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p33b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p34a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p34b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p35a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p35b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p36a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p36b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p37a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p37b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p38a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p38b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p39a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p39b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p40a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p40b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p41a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p41b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p42a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p42b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p43a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p43b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p44a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p44b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p45a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p45b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p46a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p46b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p47a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p47b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p48a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p48b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p49a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨p49b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n24_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n25_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n26_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n27_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n28_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n29_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n30b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n30a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n31b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n31a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n32b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n32a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n33b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n33a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n34b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n34a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n35b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n35a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n36b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n36a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n37b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n37a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n38b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n38a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n39b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n39a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n40b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n40a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n41b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n41a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n42b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n42a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n43b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n43a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n44b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n44a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n45b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n45a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n46b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n46a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n47b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n47a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n48b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n48a_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n49b_proved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨n49a_proved, ?_⟩
  exact List.forall_mem_nil _

end AsIf.Lam
