import AsIf.MathCore.LambertWRuns

/-! Midpoints of `lambert_w0f` that the sweeps skip, part 2. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p22i0 : p22.w.items exempt p22Items 0 42 = true := by decide +kernel
theorem p22ti0 : p22t.w.items exempt p22tItems 0 0 = true := by decide +kernel
theorem p23i0 : p23.w.items exempt p23Items 0 25 = true := by decide +kernel
theorem p23i25 : p23.w.items exempt p23Items 25 26 = true := by decide +kernel
theorem p23ti0 : p23t.w.items exempt p23tItems 0 0 = true := by decide +kernel
theorem p24i0 : p24.w.items exempt p24Items 0 22 = true := by decide +kernel
theorem p24ti0 : p24t.w.items exempt p24tItems 0 0 = true := by decide +kernel
theorem p25i0 : p25.w.items exempt p25Items 0 25 = true := by decide +kernel
theorem p26i0 : p26.w.items exempt p26Items 0 26 = true := by decide +kernel
theorem p27i0 : p27.w.items exempt p27Items 0 34 = true := by decide +kernel
theorem p28i0 : p28.w.items exempt p28Items 0 31 = true := by decide +kernel
theorem p29i0 : p29.w.items exempt p29Items 0 35 = true := by decide +kernel
theorem p30ai0 : p30a.w.items exempt p30aItems 0 21 = true := by decide +kernel
theorem p30bi0 : p30b.w.items exempt p30bItems 0 16 = true := by decide +kernel
theorem p31ai0 : p31a.w.items exempt p31aItems 0 29 = true := by decide +kernel
theorem p31bi0 : p31b.w.items exempt p31bItems 0 16 = true := by decide +kernel
theorem p32ai0 : p32a.w.items exempt p32aItems 0 29 = true := by decide +kernel
theorem p32bi0 : p32b.w.items exempt p32bItems 0 18 = true := by decide +kernel
theorem p33ai0 : p33a.w.items exempt p33aItems 0 32 = true := by decide +kernel
theorem p33bi0 : p33b.w.items exempt p33bItems 0 19 = true := by decide +kernel
theorem p34ai0 : p34a.w.items exempt p34aItems 0 22 = true := by decide +kernel
theorem p34bi0 : p34b.w.items exempt p34bItems 0 15 = true := by decide +kernel
theorem p35ai0 : p35a.w.items exempt p35aItems 0 16 = true := by decide +kernel
theorem p35bi0 : p35b.w.items exempt p35bItems 0 16 = true := by decide +kernel
theorem p36ai0 : p36a.w.items exempt p36aItems 0 28 = true := by decide +kernel
theorem p36bi0 : p36b.w.items exempt p36bItems 0 11 = true := by decide +kernel
theorem p37ai0 : p37a.w.items exempt p37aItems 0 33 = true := by decide +kernel
theorem p37bi0 : p37b.w.items exempt p37bItems 0 23 = true := by decide +kernel
theorem p38ai0 : p38a.w.items exempt p38aItems 0 26 = true := by decide +kernel
theorem p38bi0 : p38b.w.items exempt p38bItems 0 14 = true := by decide +kernel
theorem p39ai0 : p39a.w.items exempt p39aItems 0 34 = true := by decide +kernel
theorem p39bi0 : p39b.w.items exempt p39bItems 0 21 = true := by decide +kernel
theorem p40ai0 : p40a.w.items exempt p40aItems 0 24 = true := by decide +kernel
theorem p40bi0 : p40b.w.items exempt p40bItems 0 16 = true := by decide +kernel
theorem p41ai0 : p41a.w.items exempt p41aItems 0 27 = true := by decide +kernel
theorem p41bi0 : p41b.w.items exempt p41bItems 0 17 = true := by decide +kernel
theorem p42ai0 : p42a.w.items exempt p42aItems 0 28 = true := by decide +kernel
theorem p42bi0 : p42b.w.items exempt p42bItems 0 22 = true := by decide +kernel
theorem p43ai0 : p43a.w.items exempt p43aItems 0 29 = true := by decide +kernel
theorem p43bi0 : p43b.w.items exempt p43bItems 0 19 = true := by decide +kernel
theorem p44ai0 : p44a.w.items exempt p44aItems 0 28 = true := by decide +kernel
theorem p44bi0 : p44b.w.items exempt p44bItems 0 18 = true := by decide +kernel
theorem p45ai0 : p45a.w.items exempt p45aItems 0 28 = true := by decide +kernel
theorem p45bi0 : p45b.w.items exempt p45bItems 0 18 = true := by decide +kernel
theorem p46ai0 : p46a.w.items exempt p46aItems 0 28 = true := by decide +kernel
theorem p46bi0 : p46b.w.items exempt p46bItems 0 22 = true := by decide +kernel
theorem p47ai0 : p47a.w.items exempt p47aItems 0 34 = true := by decide +kernel
theorem p47bi0 : p47b.w.items exempt p47bItems 0 22 = true := by decide +kernel

end AsIf.Lam
