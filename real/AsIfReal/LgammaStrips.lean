import AsIfReal.LgammaSweep
import AsIf.MathCore.LgammaUp1
import AsIf.MathCore.LgammaUp2
import AsIf.MathCore.LgammaUp3
import AsIf.MathCore.LgammaUp4
import AsIf.MathCore.LgammaUp5
import AsIf.MathCore.LgammaUp6
import AsIf.MathCore.LgammaUp7
import AsIf.MathCore.LgammaUp8
import AsIf.MathCore.LgammaUp9
import AsIf.MathCore.LgammaUp10
import AsIf.MathCore.LgammaUp11
import AsIf.MathCore.LgammaUp12
import AsIf.MathCore.LgammaUp13
import AsIf.MathCore.LgammaUp14
import AsIf.MathCore.LgammaUp15
import AsIf.MathCore.LgammaUp16
import AsIf.MathCore.LgammaUp17
import AsIf.MathCore.LgammaUp18
import AsIf.MathCore.LgammaUp19
import AsIf.MathCore.LgammaUp20
import AsIf.MathCore.LgammaUp21
import AsIf.MathCore.LgammaUp22
import AsIf.MathCore.LgammaUp23
import AsIf.MathCore.LgammaUp24
import AsIf.MathCore.LgammaUp25
import AsIf.MathCore.LgammaUp25b
import AsIf.MathCore.LgammaUp26
import AsIf.MathCore.LgammaUp27
import AsIf.MathCore.LgammaUp28
import AsIf.MathCore.LgammaUp29
import AsIf.MathCore.LgammaUp30
import AsIf.MathCore.LgammaUp31
import AsIf.MathCore.LgammaUp32
import AsIf.MathCore.LgammaUp33
import AsIf.MathCore.LgammaUp34
import AsIf.MathCore.LgammaUp35
import AsIf.MathCore.LgammaUp36
import AsIf.MathCore.LgammaUp37
import AsIf.MathCore.LgammaUp38
import AsIf.MathCore.LgammaUp39
import AsIf.MathCore.LgammaUp40
import AsIf.MathCore.LgammaUp41
import AsIf.MathCore.LgammaUp42
import AsIf.MathCore.LgammaUp43
import AsIf.MathCore.LgammaUp44
import AsIf.MathCore.LgammaUp45
import AsIf.MathCore.LgammaUp46
import AsIf.MathCore.LgammaUp47
import AsIf.MathCore.LgammaUp48
import AsIf.MathCore.LgammaUp49
import AsIf.MathCore.LgammaUp50
import AsIf.MathCore.LgammaUp51
import AsIf.MathCore.LgammaUp52
import AsIf.MathCore.LgammaUp53
import AsIf.MathCore.LgammaDown1
import AsIf.MathCore.LgammaDown2
import AsIf.MathCore.LgammaDown3
import AsIf.MathCore.LgammaDown4
import AsIf.MathCore.LgammaDown5
import AsIf.MathCore.LgammaDown6
import AsIf.MathCore.LgammaDown7
import AsIf.MathCore.LgammaDown8
import AsIf.MathCore.LgammaDown9
import AsIf.MathCore.LgammaDown10
import AsIf.MathCore.LgammaDown11
import AsIf.MathCore.LgammaDown12
import AsIf.MathCore.LgammaDown13
import AsIf.MathCore.LgammaDown14
import AsIf.MathCore.LgammaDown15
import AsIf.MathCore.LgammaDown16
import AsIf.MathCore.LgammaDown17
import AsIf.MathCore.LgammaDown18
import AsIf.MathCore.LgammaDown19
import AsIf.MathCore.LgammaDown20
import AsIf.MathCore.LgammaDown21
import AsIf.MathCore.LgammaDown22
import AsIf.MathCore.LgammaDown23
import AsIf.MathCore.LgammaDown24
import AsIf.MathCore.LgammaDown24b
import AsIf.MathCore.LgammaDown25
import AsIf.MathCore.LgammaDown26
import AsIf.MathCore.LgammaDown27

/-! The binades from `2^-38` to `2^70`, and from `-1/2` to `-2^-38`. -/

namespace AsIfReal.Lgamma
open AsIf.Lgamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

theorem p89 : Up 26 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p89_0_ok p89_0_hard p89_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p89_1_ok p89_1_hard p89_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p89_2_ok p89_2_hard p89_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p89_3_ok p89_3_hard p89_3_runs)
theorem p90 : Up 27 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p90_0_ok p90_0_hard p90_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p90_1_ok p90_1_hard p90_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p90_2_ok p90_2_hard p90_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p90_3_ok p90_3_hard p90_3_runs)
theorem p91 : Up 28 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p91_0_ok p91_0_hard p91_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p91_1_ok p91_1_hard p91_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p91_2_ok p91_2_hard p91_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p91_3_ok p91_3_hard p91_3_runs)
theorem p92 : Up 29 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p92_0_ok p92_0_hard p92_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p92_1_ok p92_1_hard p92_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p92_2_ok p92_2_hard p92_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p92_3_ok p92_3_hard p92_3_runs)
theorem p93 : Up 30 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p93_0_ok p93_0_hard p93_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p93_1_ok p93_1_hard p93_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p93_2_ok p93_2_hard p93_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p93_3_ok p93_3_hard p93_3_runs)
theorem p94 : Up 31 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p94_0_ok p94_0_hard p94_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p94_1_ok p94_1_hard p94_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p94_2_ok p94_2_hard p94_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p94_3_ok p94_3_hard p94_3_runs)
theorem p95 : Up 32 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p95_0_ok p95_0_hard p95_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p95_1_ok p95_1_hard p95_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p95_2_ok p95_2_hard p95_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p95_3_ok p95_3_hard p95_3_runs)
theorem p96 : Up 33 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p96_0_ok p96_0_hard p96_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p96_1_ok p96_1_hard p96_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p96_2_ok p96_2_hard p96_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p96_3_ok p96_3_hard p96_3_runs)
theorem p97 : Up 34 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p97_0_ok p97_0_hard p97_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p97_1_ok p97_1_hard p97_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p97_2_ok p97_2_hard p97_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p97_3_ok p97_3_hard p97_3_runs)
theorem p98 : Up 35 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p98_0_ok p98_0_hard p98_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p98_1_ok p98_1_hard p98_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p98_2_ok p98_2_hard p98_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p98_3_ok p98_3_hard p98_3_runs)
theorem p99 : Up 36 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p99_0_ok p99_0_hard p99_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p99_1_ok p99_1_hard p99_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p99_2_ok p99_2_hard p99_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p99_3_ok p99_3_hard p99_3_runs)
theorem p100 : Up 37 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p100_0_ok p100_0_hard p100_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p100_1_ok p100_1_hard p100_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p100_2_ok p100_2_hard p100_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p100_3_ok p100_3_hard p100_3_runs)
theorem p101 : Up 38 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p101_0_ok p101_0_hard p101_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p101_1_ok p101_1_hard p101_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p101_2_ok p101_2_hard p101_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p101_3_ok p101_3_hard p101_3_runs)
theorem p102 : Up 39 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p102_0_ok p102_0_hard p102_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p102_1_ok p102_1_hard p102_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p102_2_ok p102_2_hard p102_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p102_3_ok p102_3_hard p102_3_runs)
theorem p103 : Up 40 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p103_0_ok p103_0_hard p103_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p103_1_ok p103_1_hard p103_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p103_2_ok p103_2_hard p103_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p103_3_ok p103_3_hard p103_3_runs)
theorem p104 : Up 41 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p104_0_ok p104_0_hard p104_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p104_1_ok p104_1_hard p104_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p104_2_ok p104_2_hard p104_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p104_3_ok p104_3_hard p104_3_runs)
theorem p105 : Up 42 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p105_0_ok p105_0_hard p105_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p105_1_ok p105_1_hard p105_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p105_2_ok p105_2_hard p105_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p105_3_ok p105_3_hard p105_3_runs)
theorem p106 : Up 43 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p106_0_ok p106_0_hard p106_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p106_1_ok p106_1_hard p106_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p106_2_ok p106_2_hard p106_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p106_3_ok p106_3_hard p106_3_runs)
theorem p107 : Up 44 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p107_0_ok p107_0_hard p107_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p107_1_ok p107_1_hard p107_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p107_2_ok p107_2_hard p107_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p107_3_ok p107_3_hard p107_3_runs)
theorem p108 : Up 45 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p108_0_ok p108_0_hard p108_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p108_1_ok p108_1_hard p108_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p108_2_ok p108_2_hard p108_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p108_3_ok p108_3_hard p108_3_runs)
theorem p109 : Up 46 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p109_0_ok p109_0_hard p109_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p109_1_ok p109_1_hard p109_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p109_2_ok p109_2_hard p109_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p109_3_ok p109_3_hard p109_3_runs)
theorem p110 : Up 47 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p110_0_ok p110_0_hard p110_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p110_1_ok p110_1_hard p110_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p110_2_ok p110_2_hard p110_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p110_3_ok p110_3_hard p110_3_runs)
theorem p111 : Up 48 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p111_0_ok p111_0_hard p111_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p111_1_ok p111_1_hard p111_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p111_2_ok p111_2_hard p111_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p111_3_ok p111_3_hard p111_3_runs)
theorem p112 : Up 49 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p112_0_ok p112_0_hard p112_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p112_1_ok p112_1_hard p112_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p112_2_ok p112_2_hard p112_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p112_3_ok p112_3_hard p112_3_runs)
theorem p113 : Up 50 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p113_0_ok p113_0_hard p113_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p113_1_ok p113_1_hard p113_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p113_2_ok p113_2_hard p113_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p113_3_ok p113_3_hard p113_3_runs)
theorem p114 : Up 51 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p114_0_ok p114_0_hard p114_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p114_1_ok p114_1_hard p114_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p114_2_ok p114_2_hard p114_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p114_3_ok p114_3_hard p114_3_runs)
theorem p115 : Up 52 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p115_0_ok p115_0_hard p115_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p115_1_ok p115_1_hard p115_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p115_2_ok p115_2_hard p115_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p115_3_ok p115_3_hard p115_3_runs)
theorem p116 : Up 53 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p116_0_ok p116_0_hard p116_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p116_1_ok p116_1_hard p116_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p116_2_ok p116_2_hard p116_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p116_3_ok p116_3_hard p116_3_runs)
theorem p117 : Up 54 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p117_0_ok p117_0_hard p117_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p117_1_ok p117_1_hard p117_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p117_2_ok p117_2_hard p117_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p117_3_ok p117_3_hard p117_3_runs)
theorem p118 : Up 55 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p118_0_ok p118_0_hard p118_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p118_1_ok p118_1_hard p118_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p118_2_ok p118_2_hard p118_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p118_3_ok p118_3_hard p118_3_runs)
theorem p119 : Up 56 0 (2^23) :=
    (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all up_near rfl (by decide) (by decide) p119_0_ok p119_0_hard p119_0_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all up_near rfl (by decide) (by decide) p119_1_ok p119_1_hard p119_1_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all up_near rfl (by decide) (by decide) p119_2_ok p119_2_hard p119_2_runs)
    |>.trans (up_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all up_near rfl (by decide) (by decide) p119_3_ok p119_3_hard p119_3_runs)
theorem p120 : Up 57 0 (2^23) :=
    (up_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 9⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p120_0_ok p120_0_hard p120_0_runs)
    |>.trans (up_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 9⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p120_1_ok p120_1_hard p120_1_runs)
theorem p121 : Up 58 0 (2^23) :=
    (up_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 35⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p121_0_ok p121_0_hard p121_0_runs)
    |>.trans (up_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 35⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p121_1_ok p121_1_hard p121_1_runs)
theorem p122 : Up 59 0 (2^23) :=
    (up_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 35⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p122_0_ok p122_0_hard p122_0_runs)
    |>.trans (up_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 35⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p122_1_ok p122_1_hard p122_1_runs)
theorem p123 : Up 60 0 (2^23) :=
    (up_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 35⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p123_0_ok p123_0_hard p123_0_runs)
    |>.trans (up_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 35⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p123_1_ok p123_1_hard p123_1_runs)
theorem p124 : Up 61 0 (2^23) :=
    (up_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 35⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p124_0_ok p124_0_hard p124_0_runs)
    |>.trans (up_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 35⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p124_1_ok p124_1_hard p124_1_runs)
theorem p125 : Up 62 0 (2^23) :=
    (up_part (z := ⟨88, 460, 151, 86, 5, 23, 573, byPair 0 14 35⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p125_0_ok p125_0_hard p125_0_runs)
    |>.trans (up_part (z := ⟨88, 460, 151, 86, 5, 23, 573, byPair 0 14 35⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p125_1_ok p125_1_hard p125_1_runs)
theorem p126 : Up 63 0 (2^23) :=
    (up_part (z := ⟨88, 272, 143, 82, 5, 23, 380, byPair 0 0 39⟩) (start := 0) (stop := 1) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_0_ok p126_0_hard p126_0_runs)
    |>.trans (up_part (z := ⟨88, 272, 143, 82, 5, 23, 380, byPair 0 0 32⟩) (start := 1) (stop := 4) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_1_ok p126_1_hard p126_1_runs)
    |>.trans (up_part (z := ⟨88, 272, 143, 82, 5, 23, 380, byPair 0 0 32⟩) (start := 4) (stop := 7) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_2_ok p126_2_hard p126_2_runs)
    |>.trans (up_part (z := ⟨88, 272, 143, 82, 5, 23, 380, byPair 0 0 32⟩) (start := 7) (stop := 8) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_3_ok p126_3_hard p126_3_runs)
    |>.trans (up_part (z := ⟨88, 399, 151, 86, 5, 23, 509, byPair 0 0 32⟩) (start := 1) (stop := 4) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_4_ok p126_4_hard p126_4_runs)
    |>.trans (up_part (z := ⟨88, 399, 151, 86, 5, 23, 509, byPair 0 0 32⟩) (start := 4) (stop := 5) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_5_ok p126_5_hard p126_5_runs)
    |>.trans (up_part (z := ⟨88, 399, 151, 86, 5, 23, 509, byPair 0 0 32⟩) (start := 5) (stop := 6) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_6_ok p126_6_hard p126_6_runs)
    |>.trans (up_part (z := ⟨88, 399, 151, 86, 5, 23, 509, byPair 0 0 32⟩) (start := 6) (stop := 7) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_7_ok p126_7_hard p126_7_runs)
    |>.trans (up_part (z := ⟨96, 272, 143, 82, 5, 23, 384, byPair 0 0 32⟩) (start := 56) (stop := 58) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_8_ok p126_8_hard p126_8_runs)
    |>.trans (up_part (z := ⟨96, 272, 143, 82, 5, 23, 384, byPair 0 0 32⟩) (start := 58) (stop := 60) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_9_ok p126_9_hard p126_9_runs)
    |>.trans (up_part (z := ⟨96, 272, 143, 82, 5, 23, 384, byPair 0 0 32⟩) (start := 60) (stop := 62) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_10_ok p126_10_hard p126_10_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 430, byPair 0 53 0⟩) (start := 62) (stop := 64) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p126_11_ok p126_11_hard p126_11_runs)
theorem p127 : Up 64 0 (2^23) :=
    (up_part (z := ⟨112, 304, 143, 82, 5, 23, 430, byPair 0 53 0⟩) (start := 0) (stop := 1) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_0_ok p127_0_hard p127_0_runs)
    |>.trans (up_part (z := ⟨96, 272, 143, 82, 5, 23, 384, byPair 0 0 18⟩) (start := 1) (stop := 3) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_1_ok p127_1_hard p127_1_runs)
    |>.trans (up_part (z := ⟨96, 272, 143, 82, 5, 23, 384, byPair 0 0 18⟩) (start := 3) (stop := 5) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_2_ok p127_2_hard p127_2_runs)
    |>.trans (up_part (z := ⟨96, 272, 143, 82, 5, 23, 384, byPair 0 0 18⟩) (start := 5) (stop := 7) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_3_ok p127_3_hard p127_3_runs)
    |>.trans (up_part (z := ⟨96, 272, 143, 82, 5, 23, 384, byPair 0 0 18⟩) (start := 7) (stop := 8) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_4_ok p127_4_hard p127_4_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 469, byPair 0 0 23⟩) (start := 1) (stop := 2) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_5_ok p127_5_hard p127_5_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 469, byPair 0 0 23⟩) (start := 2) (stop := 3) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_6_ok p127_6_hard p127_6_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 469, byPair 0 0 23⟩) (start := 3) (stop := 4) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_7_ok p127_7_hard p127_7_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 469, byPair 0 26 0⟩) (start := 4) (stop := 7) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_8_ok p127_8_hard p127_8_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 432, byPair 0 26 0⟩) (start := 56) (stop := 58) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_9_ok p127_9_hard p127_9_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 432, byPair 0 26 0⟩) (start := 58) (stop := 60) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_10_ok p127_10_hard p127_10_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 432, byPair 0 26 0⟩) (start := 60) (stop := 62) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_11_ok p127_11_hard p127_11_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 432, byPair 0 26 0⟩) (start := 62) (stop := 64) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p127_12_ok p127_12_hard p127_12_runs)
theorem p128 : Up 65 0 (2^23) :=
    (up_part (z := ⟨112, 304, 143, 82, 5, 23, 433, byPair 0 26 0⟩) (start := 0) (stop := 2) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_0_ok p128_0_hard p128_0_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 433, byPair 0 26 0⟩) (start := 2) (stop := 4) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_1_ok p128_1_hard p128_1_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 433, byPair 0 26 0⟩) (start := 4) (stop := 6) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_2_ok p128_2_hard p128_2_runs)
    |>.trans (up_part (z := ⟨112, 304, 143, 82, 5, 23, 433, byPair 0 26 0⟩) (start := 6) (stop := 8) (u := 17) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_3_ok p128_3_hard p128_3_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 471, byPair 0 26 0⟩) (start := 1) (stop := 2) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_4_ok p128_4_hard p128_4_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 473, byPair 0 14 29⟩) (start := 2) (stop := 5) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_5_ok p128_5_hard p128_5_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 473, byPair 0 14 29⟩) (start := 5) (stop := 6) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_6_ok p128_6_hard p128_6_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 473, byPair 0 14 35⟩) (start := 6) (stop := 8) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p128_7_ok p128_7_hard p128_7_runs)
theorem p129 : Up 66 0 (2^23) :=
    (up_part (z := ⟨88, 361, 151, 86, 5, 23, 474, byPair 0 14 35⟩) (start := 0) (stop := 1) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p129_0_ok p129_0_hard p129_0_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 474, byPair 0 14 41⟩) (start := 1) (stop := 3) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p129_1_ok p129_1_hard p129_1_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 475, byPair 0 14 47⟩) (start := 3) (stop := 5) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p129_2_ok p129_2_hard p129_2_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 475, byPair 0 14 53⟩) (start := 5) (stop := 7) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p129_3_ok p129_3_hard p129_3_runs)
    |>.trans (up_part (z := ⟨88, 361, 151, 86, 5, 23, 476, byPair 0 14 59⟩) (start := 7) (stop := 8) (u := 20) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p129_4_ok p129_4_hard p129_4_runs)
theorem p130 : Up 67 0 (2^23) :=
    (up_part (z := ⟨88, 420, 151, 86, 5, 23, 536, byPair 0 14 71⟩) (start := 0) (stop := 1) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p130_0_ok p130_0_hard p130_0_runs)
    |>.trans (up_part (z := ⟨88, 420, 151, 86, 5, 23, 537, byPair 0 52 0⟩) (start := 1) (stop := 3) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p130_1_ok p130_1_hard p130_1_runs)
    |>.trans (up_part (z := ⟨88, 420, 151, 86, 5, 23, 537, byPair 0 52 0⟩) (start := 3) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p130_2_ok p130_2_hard p130_2_runs)
theorem p131 : Up 68 0 (2^23) :=
    (up_part (z := ⟨64, 380, 151, 86, 5, 23, 475, byPair 0 46 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p131_0_ok p131_0_hard p131_0_runs)
    |>.trans (up_part (z := ⟨64, 380, 151, 86, 5, 23, 475, byPair 0 46 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p131_1_ok p131_1_hard p131_1_runs)
theorem p132 : Up 69 0 (2^23) :=
    (up_part (z := ⟨65, 380, 151, 86, 5, 23, 477, byPair 0 41 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p132_0_ok p132_0_hard p132_0_runs)
    |>.trans (up_part (z := ⟨65, 380, 151, 86, 5, 23, 477, byPair 0 41 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p132_1_ok p132_1_hard p132_1_runs)
theorem p133 : Up 70 0 (2^23) :=
    (up_part (z := ⟨66, 380, 151, 86, 5, 23, 479, byPair 0 38 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p133_0_ok p133_0_hard p133_0_runs)
    |>.trans (up_part (z := ⟨66, 380, 151, 86, 5, 23, 479, byPair 0 38 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p133_1_ok p133_1_hard p133_1_runs)
theorem p134 : Up 71 0 (2^23) :=
    (up_part (z := ⟨67, 380, 151, 86, 5, 23, 482, byPair 0 36 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p134_0_ok p134_0_hard p134_0_runs)
    |>.trans (up_part (z := ⟨67, 380, 151, 86, 5, 23, 482, byPair 0 36 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p134_1_ok p134_1_hard p134_1_runs)
theorem p135 : Up 72 0 (2^23) :=
    (up_part (z := ⟨68, 380, 151, 86, 5, 23, 484, byPair 0 35 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p135_0_ok p135_0_hard p135_0_runs)
    |>.trans (up_part (z := ⟨68, 380, 151, 86, 5, 23, 484, byPair 0 35 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p135_1_ok p135_1_hard p135_1_runs)
theorem p136 : Up 73 0 (2^23) :=
    (up_part (z := ⟨69, 380, 151, 86, 5, 23, 486, byPair 0 35 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p136_0_ok p136_0_hard p136_0_runs)
    |>.trans (up_part (z := ⟨69, 380, 151, 86, 5, 23, 486, byPair 0 35 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p136_1_ok p136_1_hard p136_1_runs)
theorem p137 : Up 74 0 (2^23) :=
    (up_part (z := ⟨70, 380, 151, 86, 5, 23, 488, byPair 0 34 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p137_0_ok p137_0_hard p137_0_runs)
    |>.trans (up_part (z := ⟨70, 380, 151, 86, 5, 23, 488, byPair 0 34 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p137_1_ok p137_1_hard p137_1_runs)
theorem p138 : Up 75 0 (2^23) :=
    (up_part (z := ⟨71, 380, 151, 86, 5, 23, 490, byPair 0 34 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p138_0_ok p138_0_hard p138_0_runs)
    |>.trans (up_part (z := ⟨71, 380, 151, 86, 5, 23, 490, byPair 0 34 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p138_1_ok p138_1_hard p138_1_runs)
theorem p139 : Up 76 0 (2^23) :=
    (up_part (z := ⟨72, 380, 151, 86, 5, 23, 493, byPair 0 33 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p139_0_ok p139_0_hard p139_0_runs)
    |>.trans (up_part (z := ⟨72, 380, 151, 86, 5, 23, 493, byPair 0 33 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p139_1_ok p139_1_hard p139_1_runs)
theorem p140 : Up 77 0 (2^23) :=
    (up_part (z := ⟨73, 380, 151, 86, 5, 23, 495, byPair 0 33 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p140_0_ok p140_0_hard p140_0_runs)
    |>.trans (up_part (z := ⟨73, 380, 151, 86, 5, 23, 495, byPair 0 33 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p140_1_ok p140_1_hard p140_1_runs)
theorem p141 : Up 78 0 (2^23) :=
    (up_part (z := ⟨74, 380, 151, 86, 5, 23, 497, byPair 0 33 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p141_0_ok p141_0_hard p141_0_runs)
    |>.trans (up_part (z := ⟨74, 380, 151, 86, 5, 23, 497, byPair 0 33 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p141_1_ok p141_1_hard p141_1_runs)
theorem p142 : Up 79 0 (2^23) :=
    (up_part (z := ⟨75, 380, 151, 86, 5, 23, 499, byPair 0 33 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p142_0_ok p142_0_hard p142_0_runs)
    |>.trans (up_part (z := ⟨75, 380, 151, 86, 5, 23, 499, byPair 0 33 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p142_1_ok p142_1_hard p142_1_runs)
theorem p143 : Up 80 0 (2^23) :=
    (up_part (z := ⟨76, 380, 151, 86, 5, 23, 501, byPair 0 31 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p143_0_ok p143_0_hard p143_0_runs)
    |>.trans (up_part (z := ⟨76, 380, 151, 86, 5, 23, 501, byPair 0 31 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p143_1_ok p143_1_hard p143_1_runs)
theorem p144 : Up 81 0 (2^23) :=
    (up_part (z := ⟨77, 380, 151, 86, 5, 23, 503, byPair 0 31 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p144_0_ok p144_0_hard p144_0_runs)
    |>.trans (up_part (z := ⟨77, 380, 151, 86, 5, 23, 503, byPair 0 31 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p144_1_ok p144_1_hard p144_1_runs)
theorem p145 : Up 82 0 (2^23) :=
    (up_part (z := ⟨78, 380, 151, 86, 5, 23, 505, byPair 0 31 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p145_0_ok p145_0_hard p145_0_runs)
    |>.trans (up_part (z := ⟨78, 380, 151, 86, 5, 23, 505, byPair 0 31 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p145_1_ok p145_1_hard p145_1_runs)
theorem p146 : Up 83 0 (2^23) :=
    (up_part (z := ⟨79, 380, 151, 86, 5, 23, 507, byPair 0 31 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p146_0_ok p146_0_hard p146_0_runs)
    |>.trans (up_part (z := ⟨79, 380, 151, 86, 5, 23, 507, byPair 0 31 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p146_1_ok p146_1_hard p146_1_runs)
theorem p147 : Up 84 0 (2^23) :=
    (up_part (z := ⟨80, 380, 151, 86, 5, 23, 509, byPair 0 31 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p147_0_ok p147_0_hard p147_0_runs)
    |>.trans (up_part (z := ⟨80, 380, 151, 86, 5, 23, 509, byPair 0 31 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p147_1_ok p147_1_hard p147_1_runs)
theorem p148 : Up 85 0 (2^23) :=
    (up_part (z := ⟨81, 380, 151, 86, 5, 23, 511, byPair 0 31 0⟩) (start := 0) (stop := 2) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p148_0_ok p148_0_hard p148_0_runs)
    |>.trans (up_part (z := ⟨81, 380, 151, 86, 5, 23, 511, byPair 0 31 0⟩) (start := 2) (stop := 4) (u := 21) (posG_all (by decide)) up_lgam rfl (by decide) (by decide) p148_1_ok p148_1_hard p148_1_runs)
theorem p149 : Up 86 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 487, byPair 0 31 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p149_0_ok p149_0_hard p149_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 487, byPair 0 31 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p149_1_ok p149_1_hard p149_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 487, byPair 0 31 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p149_2_ok p149_2_hard p149_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 487, byPair 0 31 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p149_3_ok p149_3_hard p149_3_runs)
theorem p150 : Up 87 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 488, byPair 0 31 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p150_0_ok p150_0_hard p150_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 488, byPair 0 31 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p150_1_ok p150_1_hard p150_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 488, byPair 0 31 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p150_2_ok p150_2_hard p150_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 488, byPair 0 31 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p150_3_ok p150_3_hard p150_3_runs)
theorem p151 : Up 88 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p151_0_ok p151_0_hard p151_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p151_1_ok p151_1_hard p151_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p151_2_ok p151_2_hard p151_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 490, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p151_3_ok p151_3_hard p151_3_runs)
theorem p152 : Up 89 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p152_0_ok p152_0_hard p152_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p152_1_ok p152_1_hard p152_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p152_2_ok p152_2_hard p152_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 491, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p152_3_ok p152_3_hard p152_3_runs)
theorem p153 : Up 90 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p153_0_ok p153_0_hard p153_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p153_1_ok p153_1_hard p153_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p153_2_ok p153_2_hard p153_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 492, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p153_3_ok p153_3_hard p153_3_runs)
theorem p154 : Up 91 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p154_0_ok p154_0_hard p154_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p154_1_ok p154_1_hard p154_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p154_2_ok p154_2_hard p154_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 493, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p154_3_ok p154_3_hard p154_3_runs)
theorem p155 : Up 92 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p155_0_ok p155_0_hard p155_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p155_1_ok p155_1_hard p155_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p155_2_ok p155_2_hard p155_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 494, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p155_3_ok p155_3_hard p155_3_runs)
theorem p156 : Up 93 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p156_0_ok p156_0_hard p156_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p156_1_ok p156_1_hard p156_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p156_2_ok p156_2_hard p156_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 495, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p156_3_ok p156_3_hard p156_3_runs)
theorem p157 : Up 94 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p157_0_ok p157_0_hard p157_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p157_1_ok p157_1_hard p157_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p157_2_ok p157_2_hard p157_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 496, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p157_3_ok p157_3_hard p157_3_runs)
theorem p158 : Up 95 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p158_0_ok p158_0_hard p158_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p158_1_ok p158_1_hard p158_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p158_2_ok p158_2_hard p158_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 497, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p158_3_ok p158_3_hard p158_3_runs)
theorem p159 : Up 96 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p159_0_ok p159_0_hard p159_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p159_1_ok p159_1_hard p159_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p159_2_ok p159_2_hard p159_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 498, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p159_3_ok p159_3_hard p159_3_runs)
theorem p160 : Up 97 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p160_0_ok p160_0_hard p160_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p160_1_ok p160_1_hard p160_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p160_2_ok p160_2_hard p160_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 499, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p160_3_ok p160_3_hard p160_3_runs)
theorem p161 : Up 98 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p161_0_ok p161_0_hard p161_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p161_1_ok p161_1_hard p161_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p161_2_ok p161_2_hard p161_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 500, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p161_3_ok p161_3_hard p161_3_runs)
theorem p162 : Up 99 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p162_0_ok p162_0_hard p162_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p162_1_ok p162_1_hard p162_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p162_2_ok p162_2_hard p162_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 501, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p162_3_ok p162_3_hard p162_3_runs)
theorem p163 : Up 100 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p163_0_ok p163_0_hard p163_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p163_1_ok p163_1_hard p163_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p163_2_ok p163_2_hard p163_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 502, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p163_3_ok p163_3_hard p163_3_runs)
theorem p164 : Up 101 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p164_0_ok p164_0_hard p164_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p164_1_ok p164_1_hard p164_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p164_2_ok p164_2_hard p164_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 503, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p164_3_ok p164_3_hard p164_3_runs)
theorem p165 : Up 102 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p165_0_ok p165_0_hard p165_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p165_1_ok p165_1_hard p165_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p165_2_ok p165_2_hard p165_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 504, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p165_3_ok p165_3_hard p165_3_runs)
theorem p166 : Up 103 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p166_0_ok p166_0_hard p166_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p166_1_ok p166_1_hard p166_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p166_2_ok p166_2_hard p166_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 505, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p166_3_ok p166_3_hard p166_3_runs)
theorem p167 : Up 104 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p167_0_ok p167_0_hard p167_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p167_1_ok p167_1_hard p167_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p167_2_ok p167_2_hard p167_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 506, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p167_3_ok p167_3_hard p167_3_runs)
theorem p168 : Up 105 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p168_0_ok p168_0_hard p168_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p168_1_ok p168_1_hard p168_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p168_2_ok p168_2_hard p168_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 507, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p168_3_ok p168_3_hard p168_3_runs)
theorem p169 : Up 106 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p169_0_ok p169_0_hard p169_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p169_1_ok p169_1_hard p169_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p169_2_ok p169_2_hard p169_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 508, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p169_3_ok p169_3_hard p169_3_runs)
theorem p170 : Up 107 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p170_0_ok p170_0_hard p170_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p170_1_ok p170_1_hard p170_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p170_2_ok p170_2_hard p170_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 509, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p170_3_ok p170_3_hard p170_3_runs)
theorem p171 : Up 108 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p171_0_ok p171_0_hard p171_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p171_1_ok p171_1_hard p171_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p171_2_ok p171_2_hard p171_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 510, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p171_3_ok p171_3_hard p171_3_runs)
theorem p172 : Up 109 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p172_0_ok p172_0_hard p172_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p172_1_ok p172_1_hard p172_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p172_2_ok p172_2_hard p172_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 511, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p172_3_ok p172_3_hard p172_3_runs)
theorem p173 : Up 110 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p173_0_ok p173_0_hard p173_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p173_1_ok p173_1_hard p173_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p173_2_ok p173_2_hard p173_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 512, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p173_3_ok p173_3_hard p173_3_runs)
theorem p174 : Up 111 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p174_0_ok p174_0_hard p174_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p174_1_ok p174_1_hard p174_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p174_2_ok p174_2_hard p174_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 514, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p174_3_ok p174_3_hard p174_3_runs)
theorem p175 : Up 112 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p175_0_ok p175_0_hard p175_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p175_1_ok p175_1_hard p175_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p175_2_ok p175_2_hard p175_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 515, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p175_3_ok p175_3_hard p175_3_runs)
theorem p176 : Up 113 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p176_0_ok p176_0_hard p176_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p176_1_ok p176_1_hard p176_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p176_2_ok p176_2_hard p176_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 516, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p176_3_ok p176_3_hard p176_3_runs)
theorem p177 : Up 114 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p177_0_ok p177_0_hard p177_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p177_1_ok p177_1_hard p177_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p177_2_ok p177_2_hard p177_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 517, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p177_3_ok p177_3_hard p177_3_runs)
theorem p178 : Up 115 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p178_0_ok p178_0_hard p178_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p178_1_ok p178_1_hard p178_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p178_2_ok p178_2_hard p178_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 518, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p178_3_ok p178_3_hard p178_3_runs)
theorem p179 : Up 116 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p179_0_ok p179_0_hard p179_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p179_1_ok p179_1_hard p179_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p179_2_ok p179_2_hard p179_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 519, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p179_3_ok p179_3_hard p179_3_runs)
theorem p180 : Up 117 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p180_0_ok p180_0_hard p180_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p180_1_ok p180_1_hard p180_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p180_2_ok p180_2_hard p180_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 520, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p180_3_ok p180_3_hard p180_3_runs)
theorem p181 : Up 118 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p181_0_ok p181_0_hard p181_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p181_1_ok p181_1_hard p181_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p181_2_ok p181_2_hard p181_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 521, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p181_3_ok p181_3_hard p181_3_runs)
theorem p182 : Up 119 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p182_0_ok p182_0_hard p182_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p182_1_ok p182_1_hard p182_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p182_2_ok p182_2_hard p182_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 522, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p182_3_ok p182_3_hard p182_3_runs)
theorem p183 : Up 120 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p183_0_ok p183_0_hard p183_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p183_1_ok p183_1_hard p183_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p183_2_ok p183_2_hard p183_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 523, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p183_3_ok p183_3_hard p183_3_runs)
theorem p184 : Up 121 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p184_0_ok p184_0_hard p184_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p184_1_ok p184_1_hard p184_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p184_2_ok p184_2_hard p184_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 524, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p184_3_ok p184_3_hard p184_3_runs)
theorem p185 : Up 122 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p185_0_ok p185_0_hard p185_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p185_1_ok p185_1_hard p185_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p185_2_ok p185_2_hard p185_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 525, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p185_3_ok p185_3_hard p185_3_runs)
theorem p186 : Up 123 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p186_0_ok p186_0_hard p186_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p186_1_ok p186_1_hard p186_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p186_2_ok p186_2_hard p186_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 526, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p186_3_ok p186_3_hard p186_3_runs)
theorem p187 : Up 124 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p187_0_ok p187_0_hard p187_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p187_1_ok p187_1_hard p187_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p187_2_ok p187_2_hard p187_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 527, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p187_3_ok p187_3_hard p187_3_runs)
theorem p188 : Up 125 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p188_0_ok p188_0_hard p188_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p188_1_ok p188_1_hard p188_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p188_2_ok p188_2_hard p188_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 528, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p188_3_ok p188_3_hard p188_3_runs)
theorem p189 : Up 126 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p189_0_ok p189_0_hard p189_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p189_1_ok p189_1_hard p189_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p189_2_ok p189_2_hard p189_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 529, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p189_3_ok p189_3_hard p189_3_runs)
theorem p190 : Up 127 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p190_0_ok p190_0_hard p190_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p190_1_ok p190_1_hard p190_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p190_2_ok p190_2_hard p190_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 530, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p190_3_ok p190_3_hard p190_3_runs)
theorem p191 : Up 128 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p191_0_ok p191_0_hard p191_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p191_1_ok p191_1_hard p191_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p191_2_ok p191_2_hard p191_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 531, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p191_3_ok p191_3_hard p191_3_runs)
theorem p192 : Up 129 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p192_0_ok p192_0_hard p192_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p192_1_ok p192_1_hard p192_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p192_2_ok p192_2_hard p192_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 532, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p192_3_ok p192_3_hard p192_3_runs)
theorem p193 : Up 130 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p193_0_ok p193_0_hard p193_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p193_1_ok p193_1_hard p193_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p193_2_ok p193_2_hard p193_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 533, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p193_3_ok p193_3_hard p193_3_runs)
theorem p194 : Up 131 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p194_0_ok p194_0_hard p194_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p194_1_ok p194_1_hard p194_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p194_2_ok p194_2_hard p194_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 534, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p194_3_ok p194_3_hard p194_3_runs)
theorem p195 : Up 132 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p195_0_ok p195_0_hard p195_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p195_1_ok p195_1_hard p195_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p195_2_ok p195_2_hard p195_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 535, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p195_3_ok p195_3_hard p195_3_runs)
theorem p196 : Up 133 0 (2^23) :=
    (up_part (z := ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩) (start := 0) (stop := 1) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p196_0_ok p196_0_hard p196_0_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩) (start := 1) (stop := 2) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p196_1_ok p196_1_hard p196_1_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩) (start := 2) (stop := 3) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p196_2_ok p196_2_hard p196_2_runs)
    |>.trans (up_part (z := ⟨56, 380, 159, 90, 5, 23, 536, byPair 0 30 0⟩) (start := 3) (stop := 4) (u := 21) (farG_all (by decide)) up_lgam rfl (by decide) (by decide) p196_3_ok p196_3_hard p196_3_runs)
theorem n89 : Down 26 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n89_0_ok n89_0_hard n89_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n89_1_ok n89_1_hard n89_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n89_2_ok n89_2_hard n89_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n89_3_ok n89_3_hard n89_3_runs)
theorem n90 : Down 27 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n90_0_ok n90_0_hard n90_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n90_1_ok n90_1_hard n90_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n90_2_ok n90_2_hard n90_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n90_3_ok n90_3_hard n90_3_runs)
theorem n91 : Down 28 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n91_0_ok n91_0_hard n91_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n91_1_ok n91_1_hard n91_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n91_2_ok n91_2_hard n91_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n91_3_ok n91_3_hard n91_3_runs)
theorem n92 : Down 29 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n92_0_ok n92_0_hard n92_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n92_1_ok n92_1_hard n92_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n92_2_ok n92_2_hard n92_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n92_3_ok n92_3_hard n92_3_runs)
theorem n93 : Down 30 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n93_0_ok n93_0_hard n93_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n93_1_ok n93_1_hard n93_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n93_2_ok n93_2_hard n93_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n93_3_ok n93_3_hard n93_3_runs)
theorem n94 : Down 31 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n94_0_ok n94_0_hard n94_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n94_1_ok n94_1_hard n94_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n94_2_ok n94_2_hard n94_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n94_3_ok n94_3_hard n94_3_runs)
theorem n95 : Down 32 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n95_0_ok n95_0_hard n95_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n95_1_ok n95_1_hard n95_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n95_2_ok n95_2_hard n95_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n95_3_ok n95_3_hard n95_3_runs)
theorem n96 : Down 33 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n96_0_ok n96_0_hard n96_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n96_1_ok n96_1_hard n96_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n96_2_ok n96_2_hard n96_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n96_3_ok n96_3_hard n96_3_runs)
theorem n97 : Down 34 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n97_0_ok n97_0_hard n97_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n97_1_ok n97_1_hard n97_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n97_2_ok n97_2_hard n97_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n97_3_ok n97_3_hard n97_3_runs)
theorem n98 : Down 35 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n98_0_ok n98_0_hard n98_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n98_1_ok n98_1_hard n98_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n98_2_ok n98_2_hard n98_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n98_3_ok n98_3_hard n98_3_runs)
theorem n99 : Down 36 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n99_0_ok n99_0_hard n99_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n99_1_ok n99_1_hard n99_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n99_2_ok n99_2_hard n99_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n99_3_ok n99_3_hard n99_3_runs)
theorem n100 : Down 37 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n100_0_ok n100_0_hard n100_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n100_1_ok n100_1_hard n100_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n100_2_ok n100_2_hard n100_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n100_3_ok n100_3_hard n100_3_runs)
theorem n101 : Down 38 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n101_0_ok n101_0_hard n101_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n101_1_ok n101_1_hard n101_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n101_2_ok n101_2_hard n101_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n101_3_ok n101_3_hard n101_3_runs)
theorem n102 : Down 39 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n102_0_ok n102_0_hard n102_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n102_1_ok n102_1_hard n102_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n102_2_ok n102_2_hard n102_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n102_3_ok n102_3_hard n102_3_runs)
theorem n103 : Down 40 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n103_0_ok n103_0_hard n103_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n103_1_ok n103_1_hard n103_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n103_2_ok n103_2_hard n103_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 469, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n103_3_ok n103_3_hard n103_3_runs)
theorem n104 : Down 41 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n104_0_ok n104_0_hard n104_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n104_1_ok n104_1_hard n104_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n104_2_ok n104_2_hard n104_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n104_3_ok n104_3_hard n104_3_runs)
theorem n105 : Down 42 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n105_0_ok n105_0_hard n105_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n105_1_ok n105_1_hard n105_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n105_2_ok n105_2_hard n105_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n105_3_ok n105_3_hard n105_3_runs)
theorem n106 : Down 43 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n106_0_ok n106_0_hard n106_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n106_1_ok n106_1_hard n106_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n106_2_ok n106_2_hard n106_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n106_3_ok n106_3_hard n106_3_runs)
theorem n107 : Down 44 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n107_0_ok n107_0_hard n107_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n107_1_ok n107_1_hard n107_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n107_2_ok n107_2_hard n107_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n107_3_ok n107_3_hard n107_3_runs)
theorem n108 : Down 45 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n108_0_ok n108_0_hard n108_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n108_1_ok n108_1_hard n108_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n108_2_ok n108_2_hard n108_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n108_3_ok n108_3_hard n108_3_runs)
theorem n109 : Down 46 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n109_0_ok n109_0_hard n109_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n109_1_ok n109_1_hard n109_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n109_2_ok n109_2_hard n109_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n109_3_ok n109_3_hard n109_3_runs)
theorem n110 : Down 47 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n110_0_ok n110_0_hard n110_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n110_1_ok n110_1_hard n110_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n110_2_ok n110_2_hard n110_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n110_3_ok n110_3_hard n110_3_runs)
theorem n111 : Down 48 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n111_0_ok n111_0_hard n111_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n111_1_ok n111_1_hard n111_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n111_2_ok n111_2_hard n111_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n111_3_ok n111_3_hard n111_3_runs)
theorem n112 : Down 49 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n112_0_ok n112_0_hard n112_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n112_1_ok n112_1_hard n112_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n112_2_ok n112_2_hard n112_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n112_3_ok n112_3_hard n112_3_runs)
theorem n113 : Down 50 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n113_0_ok n113_0_hard n113_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n113_1_ok n113_1_hard n113_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n113_2_ok n113_2_hard n113_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n113_3_ok n113_3_hard n113_3_runs)
theorem n114 : Down 51 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n114_0_ok n114_0_hard n114_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n114_1_ok n114_1_hard n114_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n114_2_ok n114_2_hard n114_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n114_3_ok n114_3_hard n114_3_runs)
theorem n115 : Down 52 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n115_0_ok n115_0_hard n115_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n115_1_ok n115_1_hard n115_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n115_2_ok n115_2_hard n115_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 468, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n115_3_ok n115_3_hard n115_3_runs)
theorem n116 : Down 53 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n116_0_ok n116_0_hard n116_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n116_1_ok n116_1_hard n116_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n116_2_ok n116_2_hard n116_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n116_3_ok n116_3_hard n116_3_runs)
theorem n117 : Down 54 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n117_0_ok n117_0_hard n117_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n117_1_ok n117_1_hard n117_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n117_2_ok n117_2_hard n117_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n117_3_ok n117_3_hard n117_3_runs)
theorem n118 : Down 55 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n118_0_ok n118_0_hard n118_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n118_1_ok n118_1_hard n118_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n118_2_ok n118_2_hard n118_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n118_3_ok n118_3_hard n118_3_runs)
theorem n119 : Down 56 0 (2^23) :=
    (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 0) (stop := 1) (u := 21) smallG_all down_near rfl (by decide) n119_0_ok n119_0_hard n119_0_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 1) (stop := 2) (u := 21) smallG_all down_near rfl (by decide) n119_1_ok n119_1_hard n119_1_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 2) (stop := 3) (u := 21) smallG_all down_near rfl (by decide) n119_2_ok n119_2_hard n119_2_runs)
    |>.trans (down_part (z := ⟨80, 360, 159, 90, 5, 23, 467, byPair 0 14 9⟩) (start := 3) (stop := 4) (u := 21) smallG_all down_near rfl (by decide) n119_3_ok n119_3_hard n119_3_runs)
theorem n120 : Down 57 0 (2^23) :=
    (down_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 9⟩) (start := 0) (stop := 2) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n120_0_ok n120_0_hard n120_0_runs)
    |>.trans (down_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 9⟩) (start := 2) (stop := 4) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n120_1_ok n120_1_hard n120_1_runs)
theorem n121 : Down 58 0 (2^23) :=
    (down_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 37⟩) (start := 0) (stop := 2) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n121_0_ok n121_0_hard n121_0_runs)
    |>.trans (down_part (z := ⟨88, 460, 151, 86, 5, 23, 575, byPair 0 14 37⟩) (start := 2) (stop := 4) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n121_1_ok n121_1_hard n121_1_runs)
theorem n122 : Down 59 0 (2^23) :=
    (down_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 37⟩) (start := 0) (stop := 2) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n122_0_ok n122_0_hard n122_0_runs)
    |>.trans (down_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 37⟩) (start := 2) (stop := 4) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n122_1_ok n122_1_hard n122_1_runs)
theorem n123 : Down 60 0 (2^23) :=
    (down_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 37⟩) (start := 0) (stop := 2) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n123_0_ok n123_0_hard n123_0_runs)
    |>.trans (down_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 37⟩) (start := 2) (stop := 4) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n123_1_ok n123_1_hard n123_1_runs)
theorem n124 : Down 61 0 (2^23) :=
    (down_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 37⟩) (start := 0) (stop := 2) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n124_0_ok n124_0_hard n124_0_runs)
    |>.trans (down_part (z := ⟨88, 460, 151, 86, 5, 23, 574, byPair 0 14 37⟩) (start := 2) (stop := 4) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n124_1_ok n124_1_hard n124_1_runs)
theorem n125 : Down 62 0 (2^23) :=
    (down_part (z := ⟨88, 500, 151, 86, 5, 23, 613, byPair 0 14 41⟩) (start := 0) (stop := 2) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n125_0_ok n125_0_hard n125_0_runs)
    |>.trans (down_part (z := ⟨88, 500, 151, 86, 5, 23, 613, byPair 0 14 41⟩) (start := 2) (stop := 3) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n125_1_ok n125_1_hard n125_1_runs)
    |>.trans (down_part (z := ⟨88, 580, 151, 86, 5, 23, 693, byPair 0 14 50⟩) (start := 3) (stop := 4) (u := 21) (negG_all (by decide)) down_left rfl (by decide) n125_2_ok n125_2_hard n125_2_runs)

end AsIfReal.Lgamma
