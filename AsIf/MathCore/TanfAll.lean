import AsIf.MathCore.TanfSweep1
import AsIf.MathCore.TanfSweep2
import AsIf.MathCore.TanfSweep3
import AsIf.MathCore.TanfSweep4
import AsIf.MathCore.TanfSweep5
import AsIf.MathCore.TanfSweep6
import AsIf.MathCore.TanfSweep7
import AsIf.MathCore.TanfSweep8
import AsIf.MathCore.TanfSweep9
import AsIf.MathCore.TanfSweep10
import AsIf.MathCore.TanfSweep11
import AsIf.MathCore.TanfSweep12
import AsIf.MathCore.TanfSweep13
import AsIf.MathCore.TanfSweep14
import AsIf.MathCore.TanfSweep15
import AsIf.MathCore.TanfSweep16
import AsIf.MathCore.TanfSweep17
import AsIf.MathCore.TanfSweep18
import AsIf.MathCore.TanfSweep19
import AsIf.MathCore.TanfSweep20
import AsIf.MathCore.TanfSweep21
import AsIf.MathCore.TanfSweep22
import AsIf.MathCore.TanfSweep23
import AsIf.MathCore.TanfSweep24
import AsIf.MathCore.TanfSweep25
import AsIf.MathCore.TanfSweep26
import AsIf.MathCore.TanfSweep27
import AsIf.MathCore.TanfSweep28
import AsIf.MathCore.TanfSweep29
import AsIf.MathCore.TanfSweep30
import AsIf.MathCore.TanfSweep31
import AsIf.MathCore.TanfSweep32
import AsIf.MathCore.TanfSweep33
import AsIf.MathCore.TanfSweep34
import AsIf.MathCore.TanfSweep35
import AsIf.MathCore.TanfSweep36
import AsIf.MathCore.TanfSweep37
import AsIf.MathCore.TanfSweep38
import AsIf.MathCore.TanfSweep39
import AsIf.MathCore.TanfSweep40
import AsIf.MathCore.TanfSweep41
import AsIf.MathCore.TanfSweep42
import AsIf.MathCore.TanfSweep43
import AsIf.MathCore.TanfSweep44
import AsIf.MathCore.TanfSweep45
import AsIf.MathCore.TanfSweep46
import AsIf.MathCore.TanfRuns1
import AsIf.MathCore.TanfRuns2
import AsIf.MathCore.TanfRuns3
import AsIf.MathCore.TanfRuns4
import AsIf.MathCore.TanfRuns5
import AsIf.MathCore.TanfRuns6
import AsIf.MathCore.TanfRuns7

/-!
All binades of `tanf`. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

/-- **The whole sweep.** -/
theorem binades : ∀ t < 140, ∃ skip, Swept t skip ∧ skipOk keys t skip = true := by
  intro t h
  refine ⟨skipAt t, ?_, ?_⟩
  · by_cases h1 : t < 4; · exact sweeps1 t (Nat.zero_le t) h1
    by_cases h2 : t < 8; · exact sweeps2 t (by omega) h2
    by_cases h3 : t < 12; · exact sweeps3 t (by omega) h3
    by_cases h4 : t < 14; · exact sweeps4 t (by omega) h4
    by_cases h36 : t < 16; · exact sweeps36 t (by omega) h36
    by_cases h5 : t < 20; · exact sweeps5 t (by omega) h5
    by_cases h6 : t < 22; · exact sweeps6 t (by omega) h6
    by_cases h37 : t < 24; · exact sweeps37 t (by omega) h37
    by_cases h7 : t < 26; · exact sweeps7 t (by omega) h7
    by_cases h38 : t < 28; · exact sweeps38 t (by omega) h38
    by_cases h8 : t < 30; · exact sweeps8 t (by omega) h8
    by_cases h39 : t < 32; · exact sweeps39 t (by omega) h39
    by_cases h9 : t < 36; · exact sweeps9 t (by omega) h9
    by_cases h10 : t < 40; · exact sweeps10 t (by omega) h10
    by_cases h11 : t < 42; · exact sweeps11 t (by omega) h11
    by_cases h40 : t < 44; · exact sweeps40 t (by omega) h40
    by_cases h12 : t < 48; · exact sweeps12 t (by omega) h12
    by_cases h13 : t < 52; · exact sweeps13 t (by omega) h13
    by_cases h14 : t < 56; · exact sweeps14 t (by omega) h14
    by_cases h15 : t < 60; · exact sweeps15 t (by omega) h15
    by_cases h16 : t < 62; · exact sweeps16 t (by omega) h16
    by_cases h41 : t < 64; · exact sweeps41 t (by omega) h41
    by_cases h17 : t < 68; · exact sweeps17 t (by omega) h17
    by_cases h18 : t < 72; · exact sweeps18 t (by omega) h18
    by_cases h19 : t < 76; · exact sweeps19 t (by omega) h19
    by_cases h20 : t < 80; · exact sweeps20 t (by omega) h20
    by_cases h21 : t < 84; · exact sweeps21 t (by omega) h21
    by_cases h22 : t < 88; · exact sweeps22 t (by omega) h22
    by_cases h23 : t < 92; · exact sweeps23 t (by omega) h23
    by_cases h24 : t < 96; · exact sweeps24 t (by omega) h24
    by_cases h25 : t < 100; · exact sweeps25 t (by omega) h25
    by_cases h26 : t < 104; · exact sweeps26 t (by omega) h26
    by_cases h27 : t < 106; · exact sweeps27 t (by omega) h27
    by_cases h42 : t < 108; · exact sweeps42 t (by omega) h42
    by_cases h28 : t < 112; · exact sweeps28 t (by omega) h28
    by_cases h29 : t < 114; · exact sweeps29 t (by omega) h29
    by_cases h43 : t < 116; · exact sweeps43 t (by omega) h43
    by_cases h30 : t < 120; · exact sweeps30 t (by omega) h30
    by_cases h31 : t < 121; · exact sweeps31 t (by omega) h31
    by_cases h46 : t < 122; · exact sweeps46 t (by omega) h46
    by_cases h44 : t < 124; · exact sweeps44 t (by omega) h44
    by_cases h32 : t < 128; · exact sweeps32 t (by omega) h32
    by_cases h33 : t < 132; · exact sweeps33 t (by omega) h33
    by_cases h34 : t < 134; · exact sweeps34 t (by omega) h34
    by_cases h45 : t < 136; · exact sweeps45 t (by omega) h45
    exact sweeps35 t (by omega) h
  · by_cases h1 : t < 20; · exact allRuns1 t (Nat.zero_le t) h1
    by_cases h2 : t < 40; · exact allRuns2 t (by omega) h2
    by_cases h3 : t < 60; · exact allRuns3 t (by omega) h3
    by_cases h4 : t < 80; · exact allRuns4 t (by omega) h4
    by_cases h5 : t < 100; · exact allRuns5 t (by omega) h5
    by_cases h6 : t < 120; · exact allRuns6 t (by omega) h6
    exact allRuns7 t (by omega) h

end AsIf.Tanf
