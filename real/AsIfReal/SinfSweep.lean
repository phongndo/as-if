import AsIfReal.SinfBinade
import AsIf.MathCore.SinfB11
import AsIf.MathCore.SinfB14
import AsIf.MathCore.SinfB17
import AsIf.MathCore.SinfB20
import AsIf.MathCore.SinfB23
import AsIf.MathCore.SinfB26
import AsIf.MathCore.SinfB29
import AsIf.MathCore.SinfB32
import AsIf.MathCore.SinfB35
import AsIf.MathCore.SinfB38
import AsIf.MathCore.SinfB41
import AsIf.MathCore.SinfB44
import AsIf.MathCore.SinfB47
import AsIf.MathCore.SinfB50
import AsIf.MathCore.SinfB53
import AsIf.MathCore.SinfB56
import AsIf.MathCore.SinfB59
import AsIf.MathCore.SinfB62
import AsIf.MathCore.SinfB65
import AsIf.MathCore.SinfB68
import AsIf.MathCore.SinfB71
import AsIf.MathCore.SinfB74
import AsIf.MathCore.SinfB77
import AsIf.MathCore.SinfB80
import AsIf.MathCore.SinfB83
import AsIf.MathCore.SinfB86
import AsIf.MathCore.SinfB89
import AsIf.MathCore.SinfB92
import AsIf.MathCore.SinfB95
import AsIf.MathCore.SinfB98
import AsIf.MathCore.SinfB101
import AsIf.MathCore.SinfB104
import AsIf.MathCore.SinfB107
import AsIf.MathCore.SinfB110
import AsIf.MathCore.SinfB113
import AsIf.MathCore.SinfB116
import AsIf.MathCore.SinfB119
import AsIf.MathCore.SinfB122
import AsIf.MathCore.SinfB125
import AsIf.MathCore.SinfB128
import AsIf.MathCore.SinfB131
import AsIf.MathCore.SinfB134
import AsIf.MathCore.SinfB137

/-! The checked binades from `π/4` on. -/

namespace AsIfReal.Sinf
open AsIf.Sinf

theorem done11 : Done 11 := binade (sS := S11.sS) (sC := S11.sC)
  ((tailF_spec S11.lo) |>.join (arcF_spec S11.a0) |>.join (arcF_spec S11.a1) |>.join (arcF_spec S11.a2)
    |>.join (arcF_spec S11.a3) |>.join (arcF_spec S11.a4) |>.join (arcF_spec S11.a5) |>.join (arcF_spec S11.a6)
    |>.join (arcF_spec S11.a7) |>.join (arcF_spec S11.a8) |>.join (arcF_spec S11.a9) |>.join (arcF_spec S11.a10)
    |>.join (arcF_spec S11.a11) |>.join (arcF_spec S11.a12) |>.join (arcF_spec S11.a13) |>.join (tailF_spec S11.hi)) S11.ps S11.pc

theorem done12 : Done 12 := binade (sS := S12.sS) (sC := S12.sC)
  ((tailF_spec S12.lo) |>.join (arcF_spec S12.a0) |>.join (arcF_spec S12.a1) |>.join (arcF_spec S12.a2)
    |>.join (arcF_spec S12.a3) |>.join (arcF_spec S12.a4) |>.join (arcF_spec S12.a5) |>.join (arcF_spec S12.a6)
    |>.join (arcF_spec S12.a7) |>.join (arcF_spec S12.a8) |>.join (arcF_spec S12.a9) |>.join (arcF_spec S12.a10)
    |>.join (arcF_spec S12.a11) |>.join (arcF_spec S12.a12) |>.join (arcF_spec S12.a13) |>.join (arcF_spec S12.a14)
    |>.join (arcF_spec S12.a15) |>.join (tailF_spec S12.hi)) S12.ps S12.pc

theorem done13 : Done 13 := binade (sS := S13.sS) (sC := S13.sC)
  ((tailF_spec S13.lo) |>.join (arcF_spec S13.a0) |>.join (arcF_spec S13.a1) |>.join (arcF_spec S13.a2)
    |>.join (arcF_spec S13.a3) |>.join (arcF_spec S13.a4) |>.join (arcF_spec S13.a5) |>.join (arcF_spec S13.a6)
    |>.join (arcF_spec S13.a7) |>.join (arcF_spec S13.a8) |>.join (arcF_spec S13.a9) |>.join (arcF_spec S13.a10)
    |>.join (arcF_spec S13.a11) |>.join (arcF_spec S13.a12) |>.join (tailF_spec S13.hi)) S13.ps S13.pc

theorem done14 : Done 14 := binade (sS := S14.sS) (sC := S14.sC)
  ((tailF_spec S14.lo) |>.join (arcF_spec S14.a0) |>.join (arcF_spec S14.a1) |>.join (arcF_spec S14.a2)
    |>.join (arcF_spec S14.a3) |>.join (arcF_spec S14.a4) |>.join (arcF_spec S14.a5) |>.join (arcF_spec S14.a6)
    |>.join (arcF_spec S14.a7) |>.join (arcF_spec S14.a8) |>.join (arcF_spec S14.a9) |>.join (arcF_spec S14.a10)
    |>.join (arcF_spec S14.a11) |>.join (arcF_spec S14.a12) |>.join (tailF_spec S14.hi)) S14.ps S14.pc

theorem done15 : Done 15 := binade (sS := S15.sS) (sC := S15.sC)
  ((tailF_spec S15.lo) |>.join (arcF_spec S15.a0) |>.join (arcF_spec S15.a1) |>.join (arcF_spec S15.a2)
    |>.join (arcF_spec S15.a3) |>.join (arcF_spec S15.a4) |>.join (arcF_spec S15.a5) |>.join (arcF_spec S15.a6)
    |>.join (arcF_spec S15.a7) |>.join (arcF_spec S15.a8) |>.join (arcF_spec S15.a9) |>.join (arcF_spec S15.a10)
    |>.join (arcF_spec S15.a11) |>.join (arcF_spec S15.a12) |>.join (arcF_spec S15.a13) |>.join (tailF_spec S15.hi)) S15.ps S15.pc

theorem done16 : Done 16 := binade (sS := S16.sS) (sC := S16.sC)
  ((tailF_spec S16.lo) |>.join (arcF_spec S16.a0) |>.join (arcF_spec S16.a1) |>.join (arcF_spec S16.a2)
    |>.join (arcF_spec S16.a3) |>.join (arcF_spec S16.a4) |>.join (arcF_spec S16.a5) |>.join (arcF_spec S16.a6)
    |>.join (arcF_spec S16.a7) |>.join (arcF_spec S16.a8) |>.join (arcF_spec S16.a9) |>.join (arcF_spec S16.a10)
    |>.join (arcF_spec S16.a11) |>.join (arcF_spec S16.a12) |>.join (arcF_spec S16.a13) |>.join (tailF_spec S16.hi)) S16.ps S16.pc

theorem done17 : Done 17 := binade (sS := S17.sS) (sC := S17.sC)
  ((tailF_spec S17.lo) |>.join (arcF_spec S17.a0) |>.join (arcF_spec S17.a1) |>.join (arcF_spec S17.a2)
    |>.join (arcF_spec S17.a3) |>.join (arcF_spec S17.a4) |>.join (arcF_spec S17.a5) |>.join (arcF_spec S17.a6)
    |>.join (arcF_spec S17.a7) |>.join (arcF_spec S17.a8) |>.join (arcF_spec S17.a9) |>.join (arcF_spec S17.a10)
    |>.join (arcF_spec S17.a11) |>.join (arcF_spec S17.a12) |>.join (arcF_spec S17.a13) |>.join (tailF_spec S17.hi)) S17.ps S17.pc

theorem done18 : Done 18 := binade (sS := S18.sS) (sC := S18.sC)
  ((tailF_spec S18.lo) |>.join (arcF_spec S18.a0) |>.join (arcF_spec S18.a1) |>.join (arcF_spec S18.a2)
    |>.join (arcF_spec S18.a3) |>.join (arcF_spec S18.a4) |>.join (arcF_spec S18.a5) |>.join (arcF_spec S18.a6)
    |>.join (arcF_spec S18.a7) |>.join (arcF_spec S18.a8) |>.join (arcF_spec S18.a9) |>.join (arcF_spec S18.a10)
    |>.join (arcF_spec S18.a11) |>.join (arcF_spec S18.a12) |>.join (arcF_spec S18.a13) |>.join (tailF_spec S18.hi)) S18.ps S18.pc

theorem done19 : Done 19 := binade (sS := S19.sS) (sC := S19.sC)
  ((tailF_spec S19.lo) |>.join (arcF_spec S19.a0) |>.join (arcF_spec S19.a1) |>.join (arcF_spec S19.a2)
    |>.join (arcF_spec S19.a3) |>.join (arcF_spec S19.a4) |>.join (arcF_spec S19.a5) |>.join (arcF_spec S19.a6)
    |>.join (arcF_spec S19.a7) |>.join (arcF_spec S19.a8) |>.join (arcF_spec S19.a9) |>.join (arcF_spec S19.a10)
    |>.join (arcF_spec S19.a11) |>.join (arcF_spec S19.a12) |>.join (arcF_spec S19.a13) |>.join (tailF_spec S19.hi)) S19.ps S19.pc

theorem done20 : Done 20 := binade (sS := S20.sS) (sC := S20.sC)
  ((tailF_spec S20.lo) |>.join (arcF_spec S20.a0) |>.join (arcF_spec S20.a1) |>.join (arcF_spec S20.a2)
    |>.join (arcF_spec S20.a3) |>.join (arcF_spec S20.a4) |>.join (arcF_spec S20.a5) |>.join (arcF_spec S20.a6)
    |>.join (arcF_spec S20.a7) |>.join (arcF_spec S20.a8) |>.join (arcF_spec S20.a9) |>.join (arcF_spec S20.a10)
    |>.join (arcF_spec S20.a11) |>.join (arcF_spec S20.a12) |>.join (arcF_spec S20.a13) |>.join (tailF_spec S20.hi)) S20.ps S20.pc

theorem done21 : Done 21 := binade (sS := S21.sS) (sC := S21.sC)
  ((tailF_spec S21.lo) |>.join (arcF_spec S21.a0) |>.join (arcF_spec S21.a1) |>.join (arcF_spec S21.a2)
    |>.join (arcF_spec S21.a3) |>.join (arcF_spec S21.a4) |>.join (arcF_spec S21.a5) |>.join (arcF_spec S21.a6)
    |>.join (arcF_spec S21.a7) |>.join (arcF_spec S21.a8) |>.join (arcF_spec S21.a9) |>.join (arcF_spec S21.a10)
    |>.join (arcF_spec S21.a11) |>.join (arcF_spec S21.a12) |>.join (arcF_spec S21.a13) |>.join (tailF_spec S21.hi)) S21.ps S21.pc

theorem done22 : Done 22 := binade (sS := S22.sS) (sC := S22.sC)
  ((tailF_spec S22.lo) |>.join (arcF_spec S22.a0) |>.join (arcF_spec S22.a1) |>.join (arcF_spec S22.a2)
    |>.join (arcF_spec S22.a3) |>.join (arcF_spec S22.a4) |>.join (arcF_spec S22.a5) |>.join (arcF_spec S22.a6)
    |>.join (arcF_spec S22.a7) |>.join (arcF_spec S22.a8) |>.join (arcF_spec S22.a9) |>.join (arcF_spec S22.a10)
    |>.join (arcF_spec S22.a11) |>.join (arcF_spec S22.a12) |>.join (arcF_spec S22.a13) |>.join (arcF_spec S22.a14)
    |>.join (tailF_spec S22.hi)) S22.ps S22.pc

theorem done23 : Done 23 := binade (sS := S23.sS) (sC := S23.sC)
  ((tailF_spec S23.lo) |>.join (arcF_spec S23.a0) |>.join (arcF_spec S23.a1) |>.join (arcF_spec S23.a2)
    |>.join (arcF_spec S23.a3) |>.join (arcF_spec S23.a4) |>.join (arcF_spec S23.a5) |>.join (arcF_spec S23.a6)
    |>.join (arcF_spec S23.a7) |>.join (arcF_spec S23.a8) |>.join (arcF_spec S23.a9) |>.join (arcF_spec S23.a10)
    |>.join (arcF_spec S23.a11) |>.join (arcF_spec S23.a12) |>.join (arcF_spec S23.a13) |>.join (tailF_spec S23.hi)) S23.ps S23.pc

theorem done24 : Done 24 := binade (sS := S24.sS) (sC := S24.sC)
  ((tailF_spec S24.lo) |>.join (arcF_spec S24.a0) |>.join (arcF_spec S24.a1) |>.join (arcF_spec S24.a2)
    |>.join (arcF_spec S24.a3) |>.join (arcF_spec S24.a4) |>.join (arcF_spec S24.a5) |>.join (arcF_spec S24.a6)
    |>.join (arcF_spec S24.a7) |>.join (arcF_spec S24.a8) |>.join (arcF_spec S24.a9) |>.join (arcF_spec S24.a10)
    |>.join (arcF_spec S24.a11) |>.join (arcF_spec S24.a12) |>.join (arcF_spec S24.a13) |>.join (tailF_spec S24.hi)) S24.ps S24.pc

theorem done25 : Done 25 := binade (sS := S25.sS) (sC := S25.sC)
  ((tailF_spec S25.lo) |>.join (arcF_spec S25.a0) |>.join (arcF_spec S25.a1) |>.join (arcF_spec S25.a2)
    |>.join (arcF_spec S25.a3) |>.join (arcF_spec S25.a4) |>.join (arcF_spec S25.a5) |>.join (arcF_spec S25.a6)
    |>.join (arcF_spec S25.a7) |>.join (arcF_spec S25.a8) |>.join (arcF_spec S25.a9) |>.join (arcF_spec S25.a10)
    |>.join (arcF_spec S25.a11) |>.join (arcF_spec S25.a12) |>.join (arcF_spec S25.a13) |>.join (tailF_spec S25.hi)) S25.ps S25.pc

theorem done26 : Done 26 := binade (sS := S26.sS) (sC := S26.sC)
  ((tailF_spec S26.lo) |>.join (arcF_spec S26.a0) |>.join (arcF_spec S26.a1) |>.join (arcF_spec S26.a2)
    |>.join (arcF_spec S26.a3) |>.join (arcF_spec S26.a4) |>.join (arcF_spec S26.a5) |>.join (arcF_spec S26.a6)
    |>.join (arcF_spec S26.a7) |>.join (arcF_spec S26.a8) |>.join (arcF_spec S26.a9) |>.join (arcF_spec S26.a10)
    |>.join (arcF_spec S26.a11) |>.join (arcF_spec S26.a12) |>.join (tailF_spec S26.hi)) S26.ps S26.pc

theorem done27 : Done 27 := binade (sS := S27.sS) (sC := S27.sC)
  ((tailF_spec S27.lo) |>.join (arcF_spec S27.a0) |>.join (arcF_spec S27.a1) |>.join (arcF_spec S27.a2)
    |>.join (arcF_spec S27.a3) |>.join (arcF_spec S27.a4) |>.join (arcF_spec S27.a5) |>.join (arcF_spec S27.a6)
    |>.join (arcF_spec S27.a7) |>.join (arcF_spec S27.a8) |>.join (arcF_spec S27.a9) |>.join (arcF_spec S27.a10)
    |>.join (arcF_spec S27.a11) |>.join (arcF_spec S27.a12) |>.join (arcF_spec S27.a13) |>.join (arcF_spec S27.a14)
    |>.join (arcF_spec S27.a15) |>.join (tailF_spec S27.hi)) S27.ps S27.pc

theorem done28 : Done 28 := binade (sS := S28.sS) (sC := S28.sC)
  ((tailF_spec S28.lo) |>.join (arcF_spec S28.a0) |>.join (arcF_spec S28.a1) |>.join (arcF_spec S28.a2)
    |>.join (arcF_spec S28.a3) |>.join (arcF_spec S28.a4) |>.join (arcF_spec S28.a5) |>.join (arcF_spec S28.a6)
    |>.join (arcF_spec S28.a7) |>.join (arcF_spec S28.a8) |>.join (arcF_spec S28.a9) |>.join (arcF_spec S28.a10)
    |>.join (arcF_spec S28.a11) |>.join (arcF_spec S28.a12) |>.join (arcF_spec S28.a13) |>.join (tailF_spec S28.hi)) S28.ps S28.pc

theorem done29 : Done 29 := binade (sS := S29.sS) (sC := S29.sC)
  ((tailF_spec S29.lo) |>.join (arcF_spec S29.a0) |>.join (arcF_spec S29.a1) |>.join (arcF_spec S29.a2)
    |>.join (arcF_spec S29.a3) |>.join (arcF_spec S29.a4) |>.join (arcF_spec S29.a5) |>.join (arcF_spec S29.a6)
    |>.join (arcF_spec S29.a7) |>.join (arcF_spec S29.a8) |>.join (arcF_spec S29.a9) |>.join (arcF_spec S29.a10)
    |>.join (arcF_spec S29.a11) |>.join (arcF_spec S29.a12) |>.join (tailF_spec S29.hi)) S29.ps S29.pc

theorem done30 : Done 30 := binade (sS := S30.sS) (sC := S30.sC)
  ((tailF_spec S30.lo) |>.join (arcF_spec S30.a0) |>.join (arcF_spec S30.a1) |>.join (arcF_spec S30.a2)
    |>.join (arcF_spec S30.a3) |>.join (arcF_spec S30.a4) |>.join (arcF_spec S30.a5) |>.join (arcF_spec S30.a6)
    |>.join (arcF_spec S30.a7) |>.join (arcF_spec S30.a8) |>.join (arcF_spec S30.a9) |>.join (arcF_spec S30.a10)
    |>.join (arcF_spec S30.a11) |>.join (arcF_spec S30.a12) |>.join (arcF_spec S30.a13) |>.join (arcF_spec S30.a14)
    |>.join (tailF_spec S30.hi)) S30.ps S30.pc

theorem done31 : Done 31 := binade (sS := S31.sS) (sC := S31.sC)
  ((tailF_spec S31.lo) |>.join (arcF_spec S31.a0) |>.join (arcF_spec S31.a1) |>.join (arcF_spec S31.a2)
    |>.join (arcF_spec S31.a3) |>.join (arcF_spec S31.a4) |>.join (arcF_spec S31.a5) |>.join (arcF_spec S31.a6)
    |>.join (arcF_spec S31.a7) |>.join (arcF_spec S31.a8) |>.join (arcF_spec S31.a9) |>.join (arcF_spec S31.a10)
    |>.join (arcF_spec S31.a11) |>.join (arcF_spec S31.a12) |>.join (tailF_spec S31.hi)) S31.ps S31.pc

theorem done32 : Done 32 := binade (sS := S32.sS) (sC := S32.sC)
  ((tailF_spec S32.lo) |>.join (arcF_spec S32.a0) |>.join (arcF_spec S32.a1) |>.join (arcF_spec S32.a2)
    |>.join (arcF_spec S32.a3) |>.join (arcF_spec S32.a4) |>.join (arcF_spec S32.a5) |>.join (arcF_spec S32.a6)
    |>.join (arcF_spec S32.a7) |>.join (arcF_spec S32.a8) |>.join (arcF_spec S32.a9) |>.join (arcF_spec S32.a10)
    |>.join (arcF_spec S32.a11) |>.join (arcF_spec S32.a12) |>.join (tailF_spec S32.hi)) S32.ps S32.pc

theorem done33 : Done 33 := binade (sS := S33.sS) (sC := S33.sC)
  ((tailF_spec S33.lo) |>.join (arcF_spec S33.a0) |>.join (arcF_spec S33.a1) |>.join (arcF_spec S33.a2)
    |>.join (arcF_spec S33.a3) |>.join (arcF_spec S33.a4) |>.join (arcF_spec S33.a5) |>.join (arcF_spec S33.a6)
    |>.join (arcF_spec S33.a7) |>.join (arcF_spec S33.a8) |>.join (arcF_spec S33.a9) |>.join (arcF_spec S33.a10)
    |>.join (arcF_spec S33.a11) |>.join (arcF_spec S33.a12) |>.join (arcF_spec S33.a13) |>.join (tailF_spec S33.hi)) S33.ps S33.pc

theorem done34 : Done 34 := binade (sS := S34.sS) (sC := S34.sC)
  ((tailF_spec S34.lo) |>.join (arcF_spec S34.a0) |>.join (arcF_spec S34.a1) |>.join (arcF_spec S34.a2)
    |>.join (arcF_spec S34.a3) |>.join (arcF_spec S34.a4) |>.join (arcF_spec S34.a5) |>.join (arcF_spec S34.a6)
    |>.join (arcF_spec S34.a7) |>.join (arcF_spec S34.a8) |>.join (arcF_spec S34.a9) |>.join (arcF_spec S34.a10)
    |>.join (arcF_spec S34.a11) |>.join (arcF_spec S34.a12) |>.join (arcF_spec S34.a13) |>.join (arcF_spec S34.a14)
    |>.join (tailF_spec S34.hi)) S34.ps S34.pc

theorem done35 : Done 35 := binade (sS := S35.sS) (sC := S35.sC)
  ((tailF_spec S35.lo) |>.join (arcF_spec S35.a0) |>.join (arcF_spec S35.a1) |>.join (arcF_spec S35.a2)
    |>.join (arcF_spec S35.a3) |>.join (arcF_spec S35.a4) |>.join (arcF_spec S35.a5) |>.join (arcF_spec S35.a6)
    |>.join (arcF_spec S35.a7) |>.join (arcF_spec S35.a8) |>.join (arcF_spec S35.a9) |>.join (arcF_spec S35.a10)
    |>.join (arcF_spec S35.a11) |>.join (arcF_spec S35.a12) |>.join (arcF_spec S35.a13) |>.join (arcF_spec S35.a14)
    |>.join (tailF_spec S35.hi)) S35.ps S35.pc

theorem done36 : Done 36 := binade (sS := S36.sS) (sC := S36.sC)
  ((tailF_spec S36.lo) |>.join (arcF_spec S36.a0) |>.join (arcF_spec S36.a1) |>.join (arcF_spec S36.a2)
    |>.join (arcF_spec S36.a3) |>.join (arcF_spec S36.a4) |>.join (arcF_spec S36.a5) |>.join (arcF_spec S36.a6)
    |>.join (arcF_spec S36.a7) |>.join (arcF_spec S36.a8) |>.join (arcF_spec S36.a9) |>.join (arcF_spec S36.a10)
    |>.join (arcF_spec S36.a11) |>.join (arcF_spec S36.a12) |>.join (arcF_spec S36.a13) |>.join (tailF_spec S36.hi)) S36.ps S36.pc

theorem done37 : Done 37 := binade (sS := S37.sS) (sC := S37.sC)
  ((tailF_spec S37.lo) |>.join (arcF_spec S37.a0) |>.join (arcF_spec S37.a1) |>.join (arcF_spec S37.a2)
    |>.join (arcF_spec S37.a3) |>.join (arcF_spec S37.a4) |>.join (arcF_spec S37.a5) |>.join (arcF_spec S37.a6)
    |>.join (arcF_spec S37.a7) |>.join (arcF_spec S37.a8) |>.join (arcF_spec S37.a9) |>.join (arcF_spec S37.a10)
    |>.join (arcF_spec S37.a11) |>.join (arcF_spec S37.a12) |>.join (tailF_spec S37.hi)) S37.ps S37.pc

theorem done38 : Done 38 := binade (sS := S38.sS) (sC := S38.sC)
  ((tailF_spec S38.lo) |>.join (arcF_spec S38.a0) |>.join (arcF_spec S38.a1) |>.join (arcF_spec S38.a2)
    |>.join (arcF_spec S38.a3) |>.join (arcF_spec S38.a4) |>.join (arcF_spec S38.a5) |>.join (arcF_spec S38.a6)
    |>.join (arcF_spec S38.a7) |>.join (arcF_spec S38.a8) |>.join (arcF_spec S38.a9) |>.join (arcF_spec S38.a10)
    |>.join (arcF_spec S38.a11) |>.join (arcF_spec S38.a12) |>.join (tailF_spec S38.hi)) S38.ps S38.pc

theorem done39 : Done 39 := binade (sS := S39.sS) (sC := S39.sC)
  ((tailF_spec S39.lo) |>.join (arcF_spec S39.a0) |>.join (arcF_spec S39.a1) |>.join (arcF_spec S39.a2)
    |>.join (arcF_spec S39.a3) |>.join (arcF_spec S39.a4) |>.join (arcF_spec S39.a5) |>.join (arcF_spec S39.a6)
    |>.join (arcF_spec S39.a7) |>.join (arcF_spec S39.a8) |>.join (arcF_spec S39.a9) |>.join (arcF_spec S39.a10)
    |>.join (arcF_spec S39.a11) |>.join (tailF_spec S39.hi)) S39.ps S39.pc

theorem done40 : Done 40 := binade (sS := S40.sS) (sC := S40.sC)
  ((tailF_spec S40.lo) |>.join (arcF_spec S40.a0) |>.join (arcF_spec S40.a1) |>.join (arcF_spec S40.a2)
    |>.join (arcF_spec S40.a3) |>.join (arcF_spec S40.a4) |>.join (arcF_spec S40.a5) |>.join (arcF_spec S40.a6)
    |>.join (arcF_spec S40.a7) |>.join (arcF_spec S40.a8) |>.join (arcF_spec S40.a9) |>.join (arcF_spec S40.a10)
    |>.join (arcF_spec S40.a11) |>.join (arcF_spec S40.a12) |>.join (tailF_spec S40.hi)) S40.ps S40.pc

theorem done41 : Done 41 := binade (sS := S41.sS) (sC := S41.sC)
  ((tailF_spec S41.lo) |>.join (arcF_spec S41.a0) |>.join (arcF_spec S41.a1) |>.join (arcF_spec S41.a2)
    |>.join (arcF_spec S41.a3) |>.join (arcF_spec S41.a4) |>.join (arcF_spec S41.a5) |>.join (arcF_spec S41.a6)
    |>.join (arcF_spec S41.a7) |>.join (arcF_spec S41.a8) |>.join (arcF_spec S41.a9) |>.join (arcF_spec S41.a10)
    |>.join (arcF_spec S41.a11) |>.join (arcF_spec S41.a12) |>.join (tailF_spec S41.hi)) S41.ps S41.pc

theorem done42 : Done 42 := binade (sS := S42.sS) (sC := S42.sC)
  ((tailF_spec S42.lo) |>.join (arcF_spec S42.a0) |>.join (arcF_spec S42.a1) |>.join (arcF_spec S42.a2)
    |>.join (arcF_spec S42.a3) |>.join (arcF_spec S42.a4) |>.join (arcF_spec S42.a5) |>.join (arcF_spec S42.a6)
    |>.join (arcF_spec S42.a7) |>.join (arcF_spec S42.a8) |>.join (arcF_spec S42.a9) |>.join (arcF_spec S42.a10)
    |>.join (arcF_spec S42.a11) |>.join (arcF_spec S42.a12) |>.join (arcF_spec S42.a13) |>.join (tailF_spec S42.hi)) S42.ps S42.pc

theorem done43 : Done 43 := binade (sS := S43.sS) (sC := S43.sC)
  ((tailF_spec S43.lo) |>.join (arcF_spec S43.a0) |>.join (arcF_spec S43.a1) |>.join (arcF_spec S43.a2)
    |>.join (arcF_spec S43.a3) |>.join (arcF_spec S43.a4) |>.join (arcF_spec S43.a5) |>.join (arcF_spec S43.a6)
    |>.join (arcF_spec S43.a7) |>.join (arcF_spec S43.a8) |>.join (arcF_spec S43.a9) |>.join (arcF_spec S43.a10)
    |>.join (arcF_spec S43.a11) |>.join (arcF_spec S43.a12) |>.join (arcF_spec S43.a13) |>.join (arcF_spec S43.a14)
    |>.join (tailF_spec S43.hi)) S43.ps S43.pc

theorem done44 : Done 44 := binade (sS := S44.sS) (sC := S44.sC)
  ((tailF_spec S44.lo) |>.join (arcF_spec S44.a0) |>.join (arcF_spec S44.a1) |>.join (arcF_spec S44.a2)
    |>.join (arcF_spec S44.a3) |>.join (arcF_spec S44.a4) |>.join (arcF_spec S44.a5) |>.join (arcF_spec S44.a6)
    |>.join (arcF_spec S44.a7) |>.join (arcF_spec S44.a8) |>.join (arcF_spec S44.a9) |>.join (arcF_spec S44.a10)
    |>.join (arcF_spec S44.a11) |>.join (arcF_spec S44.a12) |>.join (arcF_spec S44.a13) |>.join (tailF_spec S44.hi)) S44.ps S44.pc

theorem done45 : Done 45 := binade (sS := S45.sS) (sC := S45.sC)
  ((tailF_spec S45.lo) |>.join (arcF_spec S45.a0) |>.join (arcF_spec S45.a1) |>.join (arcF_spec S45.a2)
    |>.join (arcF_spec S45.a3) |>.join (arcF_spec S45.a4) |>.join (arcF_spec S45.a5) |>.join (arcF_spec S45.a6)
    |>.join (arcF_spec S45.a7) |>.join (arcF_spec S45.a8) |>.join (arcF_spec S45.a9) |>.join (arcF_spec S45.a10)
    |>.join (arcF_spec S45.a11) |>.join (arcF_spec S45.a12) |>.join (arcF_spec S45.a13) |>.join (tailF_spec S45.hi)) S45.ps S45.pc

theorem done46 : Done 46 := binade (sS := S46.sS) (sC := S46.sC)
  ((tailF_spec S46.lo) |>.join (arcF_spec S46.a0) |>.join (arcF_spec S46.a1) |>.join (arcF_spec S46.a2)
    |>.join (arcF_spec S46.a3) |>.join (arcF_spec S46.a4) |>.join (arcF_spec S46.a5) |>.join (arcF_spec S46.a6)
    |>.join (arcF_spec S46.a7) |>.join (arcF_spec S46.a8) |>.join (arcF_spec S46.a9) |>.join (arcF_spec S46.a10)
    |>.join (arcF_spec S46.a11) |>.join (arcF_spec S46.a12) |>.join (arcF_spec S46.a13) |>.join (tailF_spec S46.hi)) S46.ps S46.pc

theorem done47 : Done 47 := binade (sS := S47.sS) (sC := S47.sC)
  ((tailF_spec S47.lo) |>.join (arcF_spec S47.a0) |>.join (arcF_spec S47.a1) |>.join (arcF_spec S47.a2)
    |>.join (arcF_spec S47.a3) |>.join (arcF_spec S47.a4) |>.join (arcF_spec S47.a5) |>.join (arcF_spec S47.a6)
    |>.join (arcF_spec S47.a7) |>.join (arcF_spec S47.a8) |>.join (arcF_spec S47.a9) |>.join (arcF_spec S47.a10)
    |>.join (arcF_spec S47.a11) |>.join (tailF_spec S47.hi)) S47.ps S47.pc

theorem done48 : Done 48 := binade (sS := S48.sS) (sC := S48.sC)
  ((tailF_spec S48.lo) |>.join (arcF_spec S48.a0) |>.join (arcF_spec S48.a1) |>.join (arcF_spec S48.a2)
    |>.join (arcF_spec S48.a3) |>.join (arcF_spec S48.a4) |>.join (arcF_spec S48.a5) |>.join (arcF_spec S48.a6)
    |>.join (arcF_spec S48.a7) |>.join (arcF_spec S48.a8) |>.join (arcF_spec S48.a9) |>.join (arcF_spec S48.a10)
    |>.join (arcF_spec S48.a11) |>.join (arcF_spec S48.a12) |>.join (tailF_spec S48.hi)) S48.ps S48.pc

theorem done49 : Done 49 := binade (sS := S49.sS) (sC := S49.sC)
  ((tailF_spec S49.lo) |>.join (arcF_spec S49.a0) |>.join (arcF_spec S49.a1) |>.join (arcF_spec S49.a2)
    |>.join (arcF_spec S49.a3) |>.join (arcF_spec S49.a4) |>.join (arcF_spec S49.a5) |>.join (arcF_spec S49.a6)
    |>.join (arcF_spec S49.a7) |>.join (arcF_spec S49.a8) |>.join (arcF_spec S49.a9) |>.join (arcF_spec S49.a10)
    |>.join (arcF_spec S49.a11) |>.join (arcF_spec S49.a12) |>.join (arcF_spec S49.a13) |>.join (arcF_spec S49.a14)
    |>.join (tailF_spec S49.hi)) S49.ps S49.pc

theorem done50 : Done 50 := binade (sS := S50.sS) (sC := S50.sC)
  ((tailF_spec S50.lo) |>.join (arcF_spec S50.a0) |>.join (arcF_spec S50.a1) |>.join (arcF_spec S50.a2)
    |>.join (arcF_spec S50.a3) |>.join (arcF_spec S50.a4) |>.join (arcF_spec S50.a5) |>.join (arcF_spec S50.a6)
    |>.join (arcF_spec S50.a7) |>.join (arcF_spec S50.a8) |>.join (arcF_spec S50.a9) |>.join (arcF_spec S50.a10)
    |>.join (arcF_spec S50.a11) |>.join (arcF_spec S50.a12) |>.join (tailF_spec S50.hi)) S50.ps S50.pc

theorem done51 : Done 51 := binade (sS := S51.sS) (sC := S51.sC)
  ((tailF_spec S51.lo) |>.join (arcF_spec S51.a0) |>.join (arcF_spec S51.a1) |>.join (arcF_spec S51.a2)
    |>.join (arcF_spec S51.a3) |>.join (arcF_spec S51.a4) |>.join (arcF_spec S51.a5) |>.join (arcF_spec S51.a6)
    |>.join (arcF_spec S51.a7) |>.join (arcF_spec S51.a8) |>.join (arcF_spec S51.a9) |>.join (arcF_spec S51.a10)
    |>.join (arcF_spec S51.a11) |>.join (arcF_spec S51.a12) |>.join (tailF_spec S51.hi)) S51.ps S51.pc

theorem done52 : Done 52 := binade (sS := S52.sS) (sC := S52.sC)
  ((tailF_spec S52.lo) |>.join (arcF_spec S52.a0) |>.join (arcF_spec S52.a1) |>.join (arcF_spec S52.a2)
    |>.join (arcF_spec S52.a3) |>.join (arcF_spec S52.a4) |>.join (arcF_spec S52.a5) |>.join (arcF_spec S52.a6)
    |>.join (arcF_spec S52.a7) |>.join (arcF_spec S52.a8) |>.join (arcF_spec S52.a9) |>.join (arcF_spec S52.a10)
    |>.join (arcF_spec S52.a11) |>.join (arcF_spec S52.a12) |>.join (arcF_spec S52.a13) |>.join (tailF_spec S52.hi)) S52.ps S52.pc

theorem done53 : Done 53 := binade (sS := S53.sS) (sC := S53.sC)
  ((tailF_spec S53.lo) |>.join (arcF_spec S53.a0) |>.join (arcF_spec S53.a1) |>.join (arcF_spec S53.a2)
    |>.join (arcF_spec S53.a3) |>.join (arcF_spec S53.a4) |>.join (arcF_spec S53.a5) |>.join (arcF_spec S53.a6)
    |>.join (arcF_spec S53.a7) |>.join (arcF_spec S53.a8) |>.join (arcF_spec S53.a9) |>.join (arcF_spec S53.a10)
    |>.join (arcF_spec S53.a11) |>.join (arcF_spec S53.a12) |>.join (tailF_spec S53.hi)) S53.ps S53.pc

theorem done54 : Done 54 := binade (sS := S54.sS) (sC := S54.sC)
  ((tailF_spec S54.lo) |>.join (arcF_spec S54.a0) |>.join (arcF_spec S54.a1) |>.join (arcF_spec S54.a2)
    |>.join (arcF_spec S54.a3) |>.join (arcF_spec S54.a4) |>.join (arcF_spec S54.a5) |>.join (arcF_spec S54.a6)
    |>.join (arcF_spec S54.a7) |>.join (arcF_spec S54.a8) |>.join (arcF_spec S54.a9) |>.join (arcF_spec S54.a10)
    |>.join (arcF_spec S54.a11) |>.join (arcF_spec S54.a12) |>.join (arcF_spec S54.a13) |>.join (tailF_spec S54.hi)) S54.ps S54.pc

theorem done55 : Done 55 := binade (sS := S55.sS) (sC := S55.sC)
  ((tailF_spec S55.lo) |>.join (arcF_spec S55.a0) |>.join (arcF_spec S55.a1) |>.join (arcF_spec S55.a2)
    |>.join (arcF_spec S55.a3) |>.join (arcF_spec S55.a4) |>.join (arcF_spec S55.a5) |>.join (arcF_spec S55.a6)
    |>.join (arcF_spec S55.a7) |>.join (arcF_spec S55.a8) |>.join (arcF_spec S55.a9) |>.join (arcF_spec S55.a10)
    |>.join (arcF_spec S55.a11) |>.join (arcF_spec S55.a12) |>.join (arcF_spec S55.a13) |>.join (tailF_spec S55.hi)) S55.ps S55.pc

theorem done56 : Done 56 := binade (sS := S56.sS) (sC := S56.sC)
  ((tailF_spec S56.lo) |>.join (arcF_spec S56.a0) |>.join (arcF_spec S56.a1) |>.join (arcF_spec S56.a2)
    |>.join (arcF_spec S56.a3) |>.join (arcF_spec S56.a4) |>.join (arcF_spec S56.a5) |>.join (arcF_spec S56.a6)
    |>.join (arcF_spec S56.a7) |>.join (arcF_spec S56.a8) |>.join (arcF_spec S56.a9) |>.join (arcF_spec S56.a10)
    |>.join (arcF_spec S56.a11) |>.join (arcF_spec S56.a12) |>.join (tailF_spec S56.hi)) S56.ps S56.pc

theorem done57 : Done 57 := binade (sS := S57.sS) (sC := S57.sC)
  ((tailF_spec S57.lo) |>.join (arcF_spec S57.a0) |>.join (arcF_spec S57.a1) |>.join (arcF_spec S57.a2)
    |>.join (arcF_spec S57.a3) |>.join (arcF_spec S57.a4) |>.join (arcF_spec S57.a5) |>.join (arcF_spec S57.a6)
    |>.join (arcF_spec S57.a7) |>.join (arcF_spec S57.a8) |>.join (arcF_spec S57.a9) |>.join (arcF_spec S57.a10)
    |>.join (arcF_spec S57.a11) |>.join (arcF_spec S57.a12) |>.join (arcF_spec S57.a13) |>.join (arcF_spec S57.a14)
    |>.join (tailF_spec S57.hi)) S57.ps S57.pc

theorem done58 : Done 58 := binade (sS := S58.sS) (sC := S58.sC)
  ((tailF_spec S58.lo) |>.join (arcF_spec S58.a0) |>.join (arcF_spec S58.a1) |>.join (arcF_spec S58.a2)
    |>.join (arcF_spec S58.a3) |>.join (arcF_spec S58.a4) |>.join (arcF_spec S58.a5) |>.join (arcF_spec S58.a6)
    |>.join (arcF_spec S58.a7) |>.join (arcF_spec S58.a8) |>.join (arcF_spec S58.a9) |>.join (arcF_spec S58.a10)
    |>.join (arcF_spec S58.a11) |>.join (arcF_spec S58.a12) |>.join (tailF_spec S58.hi)) S58.ps S58.pc

theorem done59 : Done 59 := binade (sS := S59.sS) (sC := S59.sC)
  ((tailF_spec S59.lo) |>.join (arcF_spec S59.a0) |>.join (arcF_spec S59.a1) |>.join (arcF_spec S59.a2)
    |>.join (arcF_spec S59.a3) |>.join (arcF_spec S59.a4) |>.join (arcF_spec S59.a5) |>.join (arcF_spec S59.a6)
    |>.join (arcF_spec S59.a7) |>.join (arcF_spec S59.a8) |>.join (arcF_spec S59.a9) |>.join (arcF_spec S59.a10)
    |>.join (arcF_spec S59.a11) |>.join (arcF_spec S59.a12) |>.join (arcF_spec S59.a13) |>.join (tailF_spec S59.hi)) S59.ps S59.pc

theorem done60 : Done 60 := binade (sS := S60.sS) (sC := S60.sC)
  ((tailF_spec S60.lo) |>.join (arcF_spec S60.a0) |>.join (arcF_spec S60.a1) |>.join (arcF_spec S60.a2)
    |>.join (arcF_spec S60.a3) |>.join (arcF_spec S60.a4) |>.join (arcF_spec S60.a5) |>.join (arcF_spec S60.a6)
    |>.join (arcF_spec S60.a7) |>.join (arcF_spec S60.a8) |>.join (arcF_spec S60.a9) |>.join (arcF_spec S60.a10)
    |>.join (arcF_spec S60.a11) |>.join (arcF_spec S60.a12) |>.join (arcF_spec S60.a13) |>.join (tailF_spec S60.hi)) S60.ps S60.pc

theorem done61 : Done 61 := binade (sS := S61.sS) (sC := S61.sC)
  ((tailF_spec S61.lo) |>.join (arcF_spec S61.a0) |>.join (arcF_spec S61.a1) |>.join (arcF_spec S61.a2)
    |>.join (arcF_spec S61.a3) |>.join (arcF_spec S61.a4) |>.join (arcF_spec S61.a5) |>.join (arcF_spec S61.a6)
    |>.join (arcF_spec S61.a7) |>.join (arcF_spec S61.a8) |>.join (arcF_spec S61.a9) |>.join (arcF_spec S61.a10)
    |>.join (arcF_spec S61.a11) |>.join (arcF_spec S61.a12) |>.join (arcF_spec S61.a13) |>.join (tailF_spec S61.hi)) S61.ps S61.pc

theorem done62 : Done 62 := binade (sS := S62.sS) (sC := S62.sC)
  ((tailF_spec S62.lo) |>.join (arcF_spec S62.a0) |>.join (arcF_spec S62.a1) |>.join (arcF_spec S62.a2)
    |>.join (arcF_spec S62.a3) |>.join (arcF_spec S62.a4) |>.join (arcF_spec S62.a5) |>.join (arcF_spec S62.a6)
    |>.join (arcF_spec S62.a7) |>.join (arcF_spec S62.a8) |>.join (arcF_spec S62.a9) |>.join (arcF_spec S62.a10)
    |>.join (arcF_spec S62.a11) |>.join (arcF_spec S62.a12) |>.join (tailF_spec S62.hi)) S62.ps S62.pc

theorem done63 : Done 63 := binade (sS := S63.sS) (sC := S63.sC)
  ((tailF_spec S63.lo) |>.join (arcF_spec S63.a0) |>.join (arcF_spec S63.a1) |>.join (arcF_spec S63.a2)
    |>.join (arcF_spec S63.a3) |>.join (arcF_spec S63.a4) |>.join (arcF_spec S63.a5) |>.join (arcF_spec S63.a6)
    |>.join (arcF_spec S63.a7) |>.join (arcF_spec S63.a8) |>.join (arcF_spec S63.a9) |>.join (arcF_spec S63.a10)
    |>.join (arcF_spec S63.a11) |>.join (arcF_spec S63.a12) |>.join (tailF_spec S63.hi)) S63.ps S63.pc

theorem done64 : Done 64 := binade (sS := S64.sS) (sC := S64.sC)
  ((tailF_spec S64.lo) |>.join (arcF_spec S64.a0) |>.join (arcF_spec S64.a1) |>.join (arcF_spec S64.a2)
    |>.join (arcF_spec S64.a3) |>.join (arcF_spec S64.a4) |>.join (arcF_spec S64.a5) |>.join (arcF_spec S64.a6)
    |>.join (arcF_spec S64.a7) |>.join (arcF_spec S64.a8) |>.join (arcF_spec S64.a9) |>.join (arcF_spec S64.a10)
    |>.join (arcF_spec S64.a11) |>.join (arcF_spec S64.a12) |>.join (arcF_spec S64.a13) |>.join (tailF_spec S64.hi)) S64.ps S64.pc

theorem done65 : Done 65 := binade (sS := S65.sS) (sC := S65.sC)
  ((tailF_spec S65.lo) |>.join (arcF_spec S65.a0) |>.join (arcF_spec S65.a1) |>.join (arcF_spec S65.a2)
    |>.join (arcF_spec S65.a3) |>.join (arcF_spec S65.a4) |>.join (arcF_spec S65.a5) |>.join (arcF_spec S65.a6)
    |>.join (arcF_spec S65.a7) |>.join (arcF_spec S65.a8) |>.join (arcF_spec S65.a9) |>.join (arcF_spec S65.a10)
    |>.join (arcF_spec S65.a11) |>.join (arcF_spec S65.a12) |>.join (arcF_spec S65.a13) |>.join (tailF_spec S65.hi)) S65.ps S65.pc

theorem done66 : Done 66 := binade (sS := S66.sS) (sC := S66.sC)
  ((tailF_spec S66.lo) |>.join (arcF_spec S66.a0) |>.join (arcF_spec S66.a1) |>.join (arcF_spec S66.a2)
    |>.join (arcF_spec S66.a3) |>.join (arcF_spec S66.a4) |>.join (arcF_spec S66.a5) |>.join (arcF_spec S66.a6)
    |>.join (arcF_spec S66.a7) |>.join (arcF_spec S66.a8) |>.join (arcF_spec S66.a9) |>.join (arcF_spec S66.a10)
    |>.join (arcF_spec S66.a11) |>.join (arcF_spec S66.a12) |>.join (arcF_spec S66.a13) |>.join (arcF_spec S66.a14)
    |>.join (tailF_spec S66.hi)) S66.ps S66.pc

theorem done67 : Done 67 := binade (sS := S67.sS) (sC := S67.sC)
  ((tailF_spec S67.lo) |>.join (arcF_spec S67.a0) |>.join (arcF_spec S67.a1) |>.join (arcF_spec S67.a2)
    |>.join (arcF_spec S67.a3) |>.join (arcF_spec S67.a4) |>.join (arcF_spec S67.a5) |>.join (arcF_spec S67.a6)
    |>.join (arcF_spec S67.a7) |>.join (arcF_spec S67.a8) |>.join (arcF_spec S67.a9) |>.join (arcF_spec S67.a10)
    |>.join (arcF_spec S67.a11) |>.join (arcF_spec S67.a12) |>.join (arcF_spec S67.a13) |>.join (tailF_spec S67.hi)) S67.ps S67.pc

theorem done68 : Done 68 := binade (sS := S68.sS) (sC := S68.sC)
  ((tailF_spec S68.lo) |>.join (arcF_spec S68.a0) |>.join (arcF_spec S68.a1) |>.join (arcF_spec S68.a2)
    |>.join (arcF_spec S68.a3) |>.join (arcF_spec S68.a4) |>.join (arcF_spec S68.a5) |>.join (arcF_spec S68.a6)
    |>.join (arcF_spec S68.a7) |>.join (arcF_spec S68.a8) |>.join (arcF_spec S68.a9) |>.join (arcF_spec S68.a10)
    |>.join (arcF_spec S68.a11) |>.join (arcF_spec S68.a12) |>.join (arcF_spec S68.a13) |>.join (tailF_spec S68.hi)) S68.ps S68.pc

theorem done69 : Done 69 := binade (sS := S69.sS) (sC := S69.sC)
  ((tailF_spec S69.lo) |>.join (arcF_spec S69.a0) |>.join (arcF_spec S69.a1) |>.join (arcF_spec S69.a2)
    |>.join (arcF_spec S69.a3) |>.join (arcF_spec S69.a4) |>.join (arcF_spec S69.a5) |>.join (arcF_spec S69.a6)
    |>.join (arcF_spec S69.a7) |>.join (arcF_spec S69.a8) |>.join (arcF_spec S69.a9) |>.join (arcF_spec S69.a10)
    |>.join (arcF_spec S69.a11) |>.join (tailF_spec S69.hi)) S69.ps S69.pc

theorem done70 : Done 70 := binade (sS := S70.sS) (sC := S70.sC)
  ((tailF_spec S70.lo) |>.join (arcF_spec S70.a0) |>.join (arcF_spec S70.a1) |>.join (arcF_spec S70.a2)
    |>.join (arcF_spec S70.a3) |>.join (arcF_spec S70.a4) |>.join (arcF_spec S70.a5) |>.join (arcF_spec S70.a6)
    |>.join (arcF_spec S70.a7) |>.join (arcF_spec S70.a8) |>.join (arcF_spec S70.a9) |>.join (arcF_spec S70.a10)
    |>.join (arcF_spec S70.a11) |>.join (arcF_spec S70.a12) |>.join (arcF_spec S70.a13) |>.join (tailF_spec S70.hi)) S70.ps S70.pc

theorem done71 : Done 71 := binade (sS := S71.sS) (sC := S71.sC)
  ((tailF_spec S71.lo) |>.join (arcF_spec S71.a0) |>.join (arcF_spec S71.a1) |>.join (arcF_spec S71.a2)
    |>.join (arcF_spec S71.a3) |>.join (arcF_spec S71.a4) |>.join (arcF_spec S71.a5) |>.join (arcF_spec S71.a6)
    |>.join (arcF_spec S71.a7) |>.join (arcF_spec S71.a8) |>.join (arcF_spec S71.a9) |>.join (arcF_spec S71.a10)
    |>.join (arcF_spec S71.a11) |>.join (arcF_spec S71.a12) |>.join (tailF_spec S71.hi)) S71.ps S71.pc

theorem done72 : Done 72 := binade (sS := S72.sS) (sC := S72.sC)
  ((tailF_spec S72.lo) |>.join (arcF_spec S72.a0) |>.join (arcF_spec S72.a1) |>.join (arcF_spec S72.a2)
    |>.join (arcF_spec S72.a3) |>.join (arcF_spec S72.a4) |>.join (arcF_spec S72.a5) |>.join (arcF_spec S72.a6)
    |>.join (arcF_spec S72.a7) |>.join (arcF_spec S72.a8) |>.join (arcF_spec S72.a9) |>.join (arcF_spec S72.a10)
    |>.join (arcF_spec S72.a11) |>.join (arcF_spec S72.a12) |>.join (tailF_spec S72.hi)) S72.ps S72.pc

theorem done73 : Done 73 := binade (sS := S73.sS) (sC := S73.sC)
  ((tailF_spec S73.lo) |>.join (arcF_spec S73.a0) |>.join (arcF_spec S73.a1) |>.join (arcF_spec S73.a2)
    |>.join (arcF_spec S73.a3) |>.join (arcF_spec S73.a4) |>.join (arcF_spec S73.a5) |>.join (arcF_spec S73.a6)
    |>.join (arcF_spec S73.a7) |>.join (arcF_spec S73.a8) |>.join (arcF_spec S73.a9) |>.join (arcF_spec S73.a10)
    |>.join (arcF_spec S73.a11) |>.join (arcF_spec S73.a12) |>.join (arcF_spec S73.a13) |>.join (arcF_spec S73.a14)
    |>.join (tailF_spec S73.hi)) S73.ps S73.pc

theorem done74 : Done 74 := binade (sS := S74.sS) (sC := S74.sC)
  ((tailF_spec S74.lo) |>.join (arcF_spec S74.a0) |>.join (arcF_spec S74.a1) |>.join (arcF_spec S74.a2)
    |>.join (arcF_spec S74.a3) |>.join (arcF_spec S74.a4) |>.join (arcF_spec S74.a5) |>.join (arcF_spec S74.a6)
    |>.join (arcF_spec S74.a7) |>.join (arcF_spec S74.a8) |>.join (arcF_spec S74.a9) |>.join (arcF_spec S74.a10)
    |>.join (arcF_spec S74.a11) |>.join (arcF_spec S74.a12) |>.join (arcF_spec S74.a13) |>.join (arcF_spec S74.a14)
    |>.join (tailF_spec S74.hi)) S74.ps S74.pc

theorem done75 : Done 75 := binade (sS := S75.sS) (sC := S75.sC)
  ((tailF_spec S75.lo) |>.join (arcF_spec S75.a0) |>.join (arcF_spec S75.a1) |>.join (arcF_spec S75.a2)
    |>.join (arcF_spec S75.a3) |>.join (arcF_spec S75.a4) |>.join (arcF_spec S75.a5) |>.join (arcF_spec S75.a6)
    |>.join (arcF_spec S75.a7) |>.join (arcF_spec S75.a8) |>.join (arcF_spec S75.a9) |>.join (arcF_spec S75.a10)
    |>.join (arcF_spec S75.a11) |>.join (arcF_spec S75.a12) |>.join (tailF_spec S75.hi)) S75.ps S75.pc

theorem done76 : Done 76 := binade (sS := S76.sS) (sC := S76.sC)
  ((tailF_spec S76.lo) |>.join (arcF_spec S76.a0) |>.join (arcF_spec S76.a1) |>.join (arcF_spec S76.a2)
    |>.join (arcF_spec S76.a3) |>.join (arcF_spec S76.a4) |>.join (arcF_spec S76.a5) |>.join (arcF_spec S76.a6)
    |>.join (arcF_spec S76.a7) |>.join (arcF_spec S76.a8) |>.join (arcF_spec S76.a9) |>.join (arcF_spec S76.a10)
    |>.join (arcF_spec S76.a11) |>.join (arcF_spec S76.a12) |>.join (arcF_spec S76.a13) |>.join (tailF_spec S76.hi)) S76.ps S76.pc

theorem done77 : Done 77 := binade (sS := S77.sS) (sC := S77.sC)
  ((tailF_spec S77.lo) |>.join (arcF_spec S77.a0) |>.join (arcF_spec S77.a1) |>.join (arcF_spec S77.a2)
    |>.join (arcF_spec S77.a3) |>.join (arcF_spec S77.a4) |>.join (arcF_spec S77.a5) |>.join (arcF_spec S77.a6)
    |>.join (arcF_spec S77.a7) |>.join (arcF_spec S77.a8) |>.join (arcF_spec S77.a9) |>.join (arcF_spec S77.a10)
    |>.join (arcF_spec S77.a11) |>.join (arcF_spec S77.a12) |>.join (arcF_spec S77.a13) |>.join (tailF_spec S77.hi)) S77.ps S77.pc

theorem done78 : Done 78 := binade (sS := S78.sS) (sC := S78.sC)
  ((tailF_spec S78.lo) |>.join (arcF_spec S78.a0) |>.join (arcF_spec S78.a1) |>.join (arcF_spec S78.a2)
    |>.join (arcF_spec S78.a3) |>.join (arcF_spec S78.a4) |>.join (arcF_spec S78.a5) |>.join (arcF_spec S78.a6)
    |>.join (arcF_spec S78.a7) |>.join (arcF_spec S78.a8) |>.join (arcF_spec S78.a9) |>.join (arcF_spec S78.a10)
    |>.join (arcF_spec S78.a11) |>.join (arcF_spec S78.a12) |>.join (arcF_spec S78.a13) |>.join (arcF_spec S78.a14)
    |>.join (tailF_spec S78.hi)) S78.ps S78.pc

theorem done79 : Done 79 := binade (sS := S79.sS) (sC := S79.sC)
  ((tailF_spec S79.lo) |>.join (arcF_spec S79.a0) |>.join (arcF_spec S79.a1) |>.join (arcF_spec S79.a2)
    |>.join (arcF_spec S79.a3) |>.join (arcF_spec S79.a4) |>.join (arcF_spec S79.a5) |>.join (arcF_spec S79.a6)
    |>.join (arcF_spec S79.a7) |>.join (arcF_spec S79.a8) |>.join (arcF_spec S79.a9) |>.join (arcF_spec S79.a10)
    |>.join (arcF_spec S79.a11) |>.join (arcF_spec S79.a12) |>.join (tailF_spec S79.hi)) S79.ps S79.pc

theorem done80 : Done 80 := binade (sS := S80.sS) (sC := S80.sC)
  ((tailF_spec S80.lo) |>.join (arcF_spec S80.a0) |>.join (arcF_spec S80.a1) |>.join (arcF_spec S80.a2)
    |>.join (arcF_spec S80.a3) |>.join (arcF_spec S80.a4) |>.join (arcF_spec S80.a5) |>.join (arcF_spec S80.a6)
    |>.join (arcF_spec S80.a7) |>.join (arcF_spec S80.a8) |>.join (arcF_spec S80.a9) |>.join (arcF_spec S80.a10)
    |>.join (arcF_spec S80.a11) |>.join (arcF_spec S80.a12) |>.join (arcF_spec S80.a13) |>.join (tailF_spec S80.hi)) S80.ps S80.pc

theorem done81 : Done 81 := binade (sS := S81.sS) (sC := S81.sC)
  ((tailF_spec S81.lo) |>.join (arcF_spec S81.a0) |>.join (arcF_spec S81.a1) |>.join (arcF_spec S81.a2)
    |>.join (arcF_spec S81.a3) |>.join (arcF_spec S81.a4) |>.join (arcF_spec S81.a5) |>.join (arcF_spec S81.a6)
    |>.join (arcF_spec S81.a7) |>.join (arcF_spec S81.a8) |>.join (arcF_spec S81.a9) |>.join (arcF_spec S81.a10)
    |>.join (arcF_spec S81.a11) |>.join (arcF_spec S81.a12) |>.join (tailF_spec S81.hi)) S81.ps S81.pc

theorem done82 : Done 82 := binade (sS := S82.sS) (sC := S82.sC)
  ((tailF_spec S82.lo) |>.join (arcF_spec S82.a0) |>.join (arcF_spec S82.a1) |>.join (arcF_spec S82.a2)
    |>.join (arcF_spec S82.a3) |>.join (arcF_spec S82.a4) |>.join (arcF_spec S82.a5) |>.join (arcF_spec S82.a6)
    |>.join (arcF_spec S82.a7) |>.join (arcF_spec S82.a8) |>.join (arcF_spec S82.a9) |>.join (arcF_spec S82.a10)
    |>.join (arcF_spec S82.a11) |>.join (arcF_spec S82.a12) |>.join (arcF_spec S82.a13) |>.join (arcF_spec S82.a14)
    |>.join (tailF_spec S82.hi)) S82.ps S82.pc

theorem done83 : Done 83 := binade (sS := S83.sS) (sC := S83.sC)
  ((tailF_spec S83.lo) |>.join (arcF_spec S83.a0) |>.join (arcF_spec S83.a1) |>.join (arcF_spec S83.a2)
    |>.join (arcF_spec S83.a3) |>.join (arcF_spec S83.a4) |>.join (arcF_spec S83.a5) |>.join (arcF_spec S83.a6)
    |>.join (arcF_spec S83.a7) |>.join (arcF_spec S83.a8) |>.join (arcF_spec S83.a9) |>.join (arcF_spec S83.a10)
    |>.join (arcF_spec S83.a11) |>.join (arcF_spec S83.a12) |>.join (arcF_spec S83.a13) |>.join (tailF_spec S83.hi)) S83.ps S83.pc

theorem done84 : Done 84 := binade (sS := S84.sS) (sC := S84.sC)
  ((tailF_spec S84.lo) |>.join (arcF_spec S84.a0) |>.join (arcF_spec S84.a1) |>.join (arcF_spec S84.a2)
    |>.join (arcF_spec S84.a3) |>.join (arcF_spec S84.a4) |>.join (arcF_spec S84.a5) |>.join (arcF_spec S84.a6)
    |>.join (arcF_spec S84.a7) |>.join (arcF_spec S84.a8) |>.join (arcF_spec S84.a9) |>.join (arcF_spec S84.a10)
    |>.join (arcF_spec S84.a11) |>.join (arcF_spec S84.a12) |>.join (arcF_spec S84.a13) |>.join (arcF_spec S84.a14)
    |>.join (tailF_spec S84.hi)) S84.ps S84.pc

theorem done85 : Done 85 := binade (sS := S85.sS) (sC := S85.sC)
  ((tailF_spec S85.lo) |>.join (arcF_spec S85.a0) |>.join (arcF_spec S85.a1) |>.join (arcF_spec S85.a2)
    |>.join (arcF_spec S85.a3) |>.join (arcF_spec S85.a4) |>.join (arcF_spec S85.a5) |>.join (arcF_spec S85.a6)
    |>.join (arcF_spec S85.a7) |>.join (arcF_spec S85.a8) |>.join (arcF_spec S85.a9) |>.join (arcF_spec S85.a10)
    |>.join (arcF_spec S85.a11) |>.join (arcF_spec S85.a12) |>.join (arcF_spec S85.a13) |>.join (tailF_spec S85.hi)) S85.ps S85.pc

theorem done86 : Done 86 := binade (sS := S86.sS) (sC := S86.sC)
  ((tailF_spec S86.lo) |>.join (arcF_spec S86.a0) |>.join (arcF_spec S86.a1) |>.join (arcF_spec S86.a2)
    |>.join (arcF_spec S86.a3) |>.join (arcF_spec S86.a4) |>.join (arcF_spec S86.a5) |>.join (arcF_spec S86.a6)
    |>.join (arcF_spec S86.a7) |>.join (arcF_spec S86.a8) |>.join (arcF_spec S86.a9) |>.join (arcF_spec S86.a10)
    |>.join (arcF_spec S86.a11) |>.join (arcF_spec S86.a12) |>.join (tailF_spec S86.hi)) S86.ps S86.pc

theorem done87 : Done 87 := binade (sS := S87.sS) (sC := S87.sC)
  ((tailF_spec S87.lo) |>.join (arcF_spec S87.a0) |>.join (arcF_spec S87.a1) |>.join (arcF_spec S87.a2)
    |>.join (arcF_spec S87.a3) |>.join (arcF_spec S87.a4) |>.join (arcF_spec S87.a5) |>.join (arcF_spec S87.a6)
    |>.join (arcF_spec S87.a7) |>.join (arcF_spec S87.a8) |>.join (arcF_spec S87.a9) |>.join (arcF_spec S87.a10)
    |>.join (arcF_spec S87.a11) |>.join (arcF_spec S87.a12) |>.join (arcF_spec S87.a13) |>.join (tailF_spec S87.hi)) S87.ps S87.pc

theorem done88 : Done 88 := binade (sS := S88.sS) (sC := S88.sC)
  ((tailF_spec S88.lo) |>.join (arcF_spec S88.a0) |>.join (arcF_spec S88.a1) |>.join (arcF_spec S88.a2)
    |>.join (arcF_spec S88.a3) |>.join (arcF_spec S88.a4) |>.join (arcF_spec S88.a5) |>.join (arcF_spec S88.a6)
    |>.join (arcF_spec S88.a7) |>.join (arcF_spec S88.a8) |>.join (arcF_spec S88.a9) |>.join (arcF_spec S88.a10)
    |>.join (arcF_spec S88.a11) |>.join (arcF_spec S88.a12) |>.join (tailF_spec S88.hi)) S88.ps S88.pc

theorem done89 : Done 89 := binade (sS := S89.sS) (sC := S89.sC)
  ((tailF_spec S89.lo) |>.join (arcF_spec S89.a0) |>.join (arcF_spec S89.a1) |>.join (arcF_spec S89.a2)
    |>.join (arcF_spec S89.a3) |>.join (arcF_spec S89.a4) |>.join (arcF_spec S89.a5) |>.join (arcF_spec S89.a6)
    |>.join (arcF_spec S89.a7) |>.join (arcF_spec S89.a8) |>.join (arcF_spec S89.a9) |>.join (arcF_spec S89.a10)
    |>.join (arcF_spec S89.a11) |>.join (arcF_spec S89.a12) |>.join (tailF_spec S89.hi)) S89.ps S89.pc

theorem done90 : Done 90 := binade (sS := S90.sS) (sC := S90.sC)
  ((tailF_spec S90.lo) |>.join (arcF_spec S90.a0) |>.join (arcF_spec S90.a1) |>.join (arcF_spec S90.a2)
    |>.join (arcF_spec S90.a3) |>.join (arcF_spec S90.a4) |>.join (arcF_spec S90.a5) |>.join (arcF_spec S90.a6)
    |>.join (arcF_spec S90.a7) |>.join (arcF_spec S90.a8) |>.join (arcF_spec S90.a9) |>.join (arcF_spec S90.a10)
    |>.join (arcF_spec S90.a11) |>.join (arcF_spec S90.a12) |>.join (arcF_spec S90.a13) |>.join (arcF_spec S90.a14)
    |>.join (tailF_spec S90.hi)) S90.ps S90.pc

theorem done91 : Done 91 := binade (sS := S91.sS) (sC := S91.sC)
  ((tailF_spec S91.lo) |>.join (arcF_spec S91.a0) |>.join (arcF_spec S91.a1) |>.join (arcF_spec S91.a2)
    |>.join (arcF_spec S91.a3) |>.join (arcF_spec S91.a4) |>.join (arcF_spec S91.a5) |>.join (arcF_spec S91.a6)
    |>.join (arcF_spec S91.a7) |>.join (arcF_spec S91.a8) |>.join (arcF_spec S91.a9) |>.join (arcF_spec S91.a10)
    |>.join (arcF_spec S91.a11) |>.join (arcF_spec S91.a12) |>.join (arcF_spec S91.a13) |>.join (tailF_spec S91.hi)) S91.ps S91.pc

theorem done92 : Done 92 := binade (sS := S92.sS) (sC := S92.sC)
  ((tailF_spec S92.lo) |>.join (arcF_spec S92.a0) |>.join (arcF_spec S92.a1) |>.join (arcF_spec S92.a2)
    |>.join (arcF_spec S92.a3) |>.join (arcF_spec S92.a4) |>.join (arcF_spec S92.a5) |>.join (arcF_spec S92.a6)
    |>.join (arcF_spec S92.a7) |>.join (arcF_spec S92.a8) |>.join (arcF_spec S92.a9) |>.join (arcF_spec S92.a10)
    |>.join (arcF_spec S92.a11) |>.join (arcF_spec S92.a12) |>.join (arcF_spec S92.a13) |>.join (tailF_spec S92.hi)) S92.ps S92.pc

theorem done93 : Done 93 := binade (sS := S93.sS) (sC := S93.sC)
  ((tailF_spec S93.lo) |>.join (arcF_spec S93.a0) |>.join (arcF_spec S93.a1) |>.join (arcF_spec S93.a2)
    |>.join (arcF_spec S93.a3) |>.join (arcF_spec S93.a4) |>.join (arcF_spec S93.a5) |>.join (arcF_spec S93.a6)
    |>.join (arcF_spec S93.a7) |>.join (arcF_spec S93.a8) |>.join (arcF_spec S93.a9) |>.join (arcF_spec S93.a10)
    |>.join (arcF_spec S93.a11) |>.join (arcF_spec S93.a12) |>.join (arcF_spec S93.a13) |>.join (tailF_spec S93.hi)) S93.ps S93.pc

theorem done94 : Done 94 := binade (sS := S94.sS) (sC := S94.sC)
  ((tailF_spec S94.lo) |>.join (arcF_spec S94.a0) |>.join (arcF_spec S94.a1) |>.join (arcF_spec S94.a2)
    |>.join (arcF_spec S94.a3) |>.join (arcF_spec S94.a4) |>.join (arcF_spec S94.a5) |>.join (arcF_spec S94.a6)
    |>.join (arcF_spec S94.a7) |>.join (arcF_spec S94.a8) |>.join (arcF_spec S94.a9) |>.join (arcF_spec S94.a10)
    |>.join (arcF_spec S94.a11) |>.join (arcF_spec S94.a12) |>.join (arcF_spec S94.a13) |>.join (arcF_spec S94.a14)
    |>.join (tailF_spec S94.hi)) S94.ps S94.pc

theorem done95 : Done 95 := binade (sS := S95.sS) (sC := S95.sC)
  ((tailF_spec S95.lo) |>.join (arcF_spec S95.a0) |>.join (arcF_spec S95.a1) |>.join (arcF_spec S95.a2)
    |>.join (arcF_spec S95.a3) |>.join (arcF_spec S95.a4) |>.join (arcF_spec S95.a5) |>.join (arcF_spec S95.a6)
    |>.join (arcF_spec S95.a7) |>.join (arcF_spec S95.a8) |>.join (arcF_spec S95.a9) |>.join (arcF_spec S95.a10)
    |>.join (arcF_spec S95.a11) |>.join (arcF_spec S95.a12) |>.join (arcF_spec S95.a13) |>.join (tailF_spec S95.hi)) S95.ps S95.pc

theorem done96 : Done 96 := binade (sS := S96.sS) (sC := S96.sC)
  ((tailF_spec S96.lo) |>.join (arcF_spec S96.a0) |>.join (arcF_spec S96.a1) |>.join (arcF_spec S96.a2)
    |>.join (arcF_spec S96.a3) |>.join (arcF_spec S96.a4) |>.join (arcF_spec S96.a5) |>.join (arcF_spec S96.a6)
    |>.join (arcF_spec S96.a7) |>.join (arcF_spec S96.a8) |>.join (arcF_spec S96.a9) |>.join (arcF_spec S96.a10)
    |>.join (arcF_spec S96.a11) |>.join (arcF_spec S96.a12) |>.join (arcF_spec S96.a13) |>.join (tailF_spec S96.hi)) S96.ps S96.pc

theorem done97 : Done 97 := binade (sS := S97.sS) (sC := S97.sC)
  ((tailF_spec S97.lo) |>.join (arcF_spec S97.a0) |>.join (arcF_spec S97.a1) |>.join (arcF_spec S97.a2)
    |>.join (arcF_spec S97.a3) |>.join (arcF_spec S97.a4) |>.join (arcF_spec S97.a5) |>.join (arcF_spec S97.a6)
    |>.join (arcF_spec S97.a7) |>.join (arcF_spec S97.a8) |>.join (arcF_spec S97.a9) |>.join (arcF_spec S97.a10)
    |>.join (arcF_spec S97.a11) |>.join (arcF_spec S97.a12) |>.join (arcF_spec S97.a13) |>.join (tailF_spec S97.hi)) S97.ps S97.pc

theorem done98 : Done 98 := binade (sS := S98.sS) (sC := S98.sC)
  ((tailF_spec S98.lo) |>.join (arcF_spec S98.a0) |>.join (arcF_spec S98.a1) |>.join (arcF_spec S98.a2)
    |>.join (arcF_spec S98.a3) |>.join (arcF_spec S98.a4) |>.join (arcF_spec S98.a5) |>.join (arcF_spec S98.a6)
    |>.join (arcF_spec S98.a7) |>.join (arcF_spec S98.a8) |>.join (arcF_spec S98.a9) |>.join (arcF_spec S98.a10)
    |>.join (arcF_spec S98.a11) |>.join (arcF_spec S98.a12) |>.join (arcF_spec S98.a13) |>.join (tailF_spec S98.hi)) S98.ps S98.pc

theorem done99 : Done 99 := binade (sS := S99.sS) (sC := S99.sC)
  ((tailF_spec S99.lo) |>.join (arcF_spec S99.a0) |>.join (arcF_spec S99.a1) |>.join (arcF_spec S99.a2)
    |>.join (arcF_spec S99.a3) |>.join (arcF_spec S99.a4) |>.join (arcF_spec S99.a5) |>.join (arcF_spec S99.a6)
    |>.join (arcF_spec S99.a7) |>.join (arcF_spec S99.a8) |>.join (arcF_spec S99.a9) |>.join (arcF_spec S99.a10)
    |>.join (arcF_spec S99.a11) |>.join (arcF_spec S99.a12) |>.join (tailF_spec S99.hi)) S99.ps S99.pc

theorem done100 : Done 100 := binade (sS := S100.sS) (sC := S100.sC)
  ((tailF_spec S100.lo) |>.join (arcF_spec S100.a0) |>.join (arcF_spec S100.a1) |>.join (arcF_spec S100.a2)
    |>.join (arcF_spec S100.a3) |>.join (arcF_spec S100.a4) |>.join (arcF_spec S100.a5) |>.join (arcF_spec S100.a6)
    |>.join (arcF_spec S100.a7) |>.join (arcF_spec S100.a8) |>.join (arcF_spec S100.a9) |>.join (arcF_spec S100.a10)
    |>.join (arcF_spec S100.a11) |>.join (arcF_spec S100.a12) |>.join (tailF_spec S100.hi)) S100.ps S100.pc

theorem done101 : Done 101 := binade (sS := S101.sS) (sC := S101.sC)
  ((tailF_spec S101.lo) |>.join (arcF_spec S101.a0) |>.join (arcF_spec S101.a1) |>.join (arcF_spec S101.a2)
    |>.join (arcF_spec S101.a3) |>.join (arcF_spec S101.a4) |>.join (arcF_spec S101.a5) |>.join (arcF_spec S101.a6)
    |>.join (arcF_spec S101.a7) |>.join (arcF_spec S101.a8) |>.join (arcF_spec S101.a9) |>.join (arcF_spec S101.a10)
    |>.join (arcF_spec S101.a11) |>.join (arcF_spec S101.a12) |>.join (arcF_spec S101.a13)
    |>.join (tailF_spec S101.hi)) S101.ps S101.pc

theorem done102 : Done 102 := binade (sS := S102.sS) (sC := S102.sC)
  ((tailF_spec S102.lo) |>.join (arcF_spec S102.a0) |>.join (arcF_spec S102.a1) |>.join (arcF_spec S102.a2)
    |>.join (arcF_spec S102.a3) |>.join (arcF_spec S102.a4) |>.join (arcF_spec S102.a5) |>.join (arcF_spec S102.a6)
    |>.join (arcF_spec S102.a7) |>.join (arcF_spec S102.a8) |>.join (arcF_spec S102.a9) |>.join (arcF_spec S102.a10)
    |>.join (arcF_spec S102.a11) |>.join (arcF_spec S102.a12) |>.join (arcF_spec S102.a13)
    |>.join (arcF_spec S102.a14) |>.join (tailF_spec S102.hi)) S102.ps S102.pc

theorem done103 : Done 103 := binade (sS := S103.sS) (sC := S103.sC)
  ((tailF_spec S103.lo) |>.join (arcF_spec S103.a0) |>.join (arcF_spec S103.a1) |>.join (arcF_spec S103.a2)
    |>.join (arcF_spec S103.a3) |>.join (arcF_spec S103.a4) |>.join (arcF_spec S103.a5) |>.join (arcF_spec S103.a6)
    |>.join (arcF_spec S103.a7) |>.join (arcF_spec S103.a8) |>.join (arcF_spec S103.a9) |>.join (arcF_spec S103.a10)
    |>.join (arcF_spec S103.a11) |>.join (arcF_spec S103.a12) |>.join (arcF_spec S103.a13)
    |>.join (tailF_spec S103.hi)) S103.ps S103.pc

theorem done104 : Done 104 := binade (sS := S104.sS) (sC := S104.sC)
  ((tailF_spec S104.lo) |>.join (arcF_spec S104.a0) |>.join (arcF_spec S104.a1) |>.join (arcF_spec S104.a2)
    |>.join (arcF_spec S104.a3) |>.join (arcF_spec S104.a4) |>.join (arcF_spec S104.a5) |>.join (arcF_spec S104.a6)
    |>.join (arcF_spec S104.a7) |>.join (arcF_spec S104.a8) |>.join (arcF_spec S104.a9) |>.join (arcF_spec S104.a10)
    |>.join (arcF_spec S104.a11) |>.join (arcF_spec S104.a12) |>.join (arcF_spec S104.a13)
    |>.join (tailF_spec S104.hi)) S104.ps S104.pc

theorem done105 : Done 105 := binade (sS := S105.sS) (sC := S105.sC)
  ((tailF_spec S105.lo) |>.join (arcF_spec S105.a0) |>.join (arcF_spec S105.a1) |>.join (arcF_spec S105.a2)
    |>.join (arcF_spec S105.a3) |>.join (arcF_spec S105.a4) |>.join (arcF_spec S105.a5) |>.join (arcF_spec S105.a6)
    |>.join (arcF_spec S105.a7) |>.join (arcF_spec S105.a8) |>.join (arcF_spec S105.a9) |>.join (arcF_spec S105.a10)
    |>.join (arcF_spec S105.a11) |>.join (arcF_spec S105.a12) |>.join (arcF_spec S105.a13)
    |>.join (tailF_spec S105.hi)) S105.ps S105.pc

theorem done106 : Done 106 := binade (sS := S106.sS) (sC := S106.sC)
  ((tailF_spec S106.lo) |>.join (arcF_spec S106.a0) |>.join (arcF_spec S106.a1) |>.join (arcF_spec S106.a2)
    |>.join (arcF_spec S106.a3) |>.join (arcF_spec S106.a4) |>.join (arcF_spec S106.a5) |>.join (arcF_spec S106.a6)
    |>.join (arcF_spec S106.a7) |>.join (arcF_spec S106.a8) |>.join (arcF_spec S106.a9) |>.join (arcF_spec S106.a10)
    |>.join (arcF_spec S106.a11) |>.join (arcF_spec S106.a12) |>.join (arcF_spec S106.a13)
    |>.join (tailF_spec S106.hi)) S106.ps S106.pc

theorem done107 : Done 107 := binade (sS := S107.sS) (sC := S107.sC)
  ((tailF_spec S107.lo) |>.join (arcF_spec S107.a0) |>.join (arcF_spec S107.a1) |>.join (arcF_spec S107.a2)
    |>.join (arcF_spec S107.a3) |>.join (arcF_spec S107.a4) |>.join (arcF_spec S107.a5) |>.join (arcF_spec S107.a6)
    |>.join (arcF_spec S107.a7) |>.join (arcF_spec S107.a8) |>.join (arcF_spec S107.a9) |>.join (arcF_spec S107.a10)
    |>.join (arcF_spec S107.a11) |>.join (arcF_spec S107.a12) |>.join (arcF_spec S107.a13)
    |>.join (tailF_spec S107.hi)) S107.ps S107.pc

theorem done108 : Done 108 := binade (sS := S108.sS) (sC := S108.sC)
  ((tailF_spec S108.lo) |>.join (arcF_spec S108.a0) |>.join (arcF_spec S108.a1) |>.join (arcF_spec S108.a2)
    |>.join (arcF_spec S108.a3) |>.join (arcF_spec S108.a4) |>.join (arcF_spec S108.a5) |>.join (arcF_spec S108.a6)
    |>.join (arcF_spec S108.a7) |>.join (arcF_spec S108.a8) |>.join (arcF_spec S108.a9) |>.join (arcF_spec S108.a10)
    |>.join (arcF_spec S108.a11) |>.join (arcF_spec S108.a12) |>.join (arcF_spec S108.a13)
    |>.join (tailF_spec S108.hi)) S108.ps S108.pc

theorem done109 : Done 109 := binade (sS := S109.sS) (sC := S109.sC)
  ((tailF_spec S109.lo) |>.join (arcF_spec S109.a0) |>.join (arcF_spec S109.a1) |>.join (arcF_spec S109.a2)
    |>.join (arcF_spec S109.a3) |>.join (arcF_spec S109.a4) |>.join (arcF_spec S109.a5) |>.join (arcF_spec S109.a6)
    |>.join (arcF_spec S109.a7) |>.join (arcF_spec S109.a8) |>.join (arcF_spec S109.a9) |>.join (arcF_spec S109.a10)
    |>.join (arcF_spec S109.a11) |>.join (arcF_spec S109.a12) |>.join (arcF_spec S109.a13)
    |>.join (arcF_spec S109.a14) |>.join (arcF_spec S109.a15) |>.join (tailF_spec S109.hi)) S109.ps S109.pc

theorem done110 : Done 110 := binade (sS := S110.sS) (sC := S110.sC)
  ((tailF_spec S110.lo) |>.join (arcF_spec S110.a0) |>.join (arcF_spec S110.a1) |>.join (arcF_spec S110.a2)
    |>.join (arcF_spec S110.a3) |>.join (arcF_spec S110.a4) |>.join (arcF_spec S110.a5) |>.join (arcF_spec S110.a6)
    |>.join (arcF_spec S110.a7) |>.join (arcF_spec S110.a8) |>.join (arcF_spec S110.a9) |>.join (arcF_spec S110.a10)
    |>.join (arcF_spec S110.a11) |>.join (arcF_spec S110.a12) |>.join (arcF_spec S110.a13)
    |>.join (tailF_spec S110.hi)) S110.ps S110.pc

theorem done111 : Done 111 := binade (sS := S111.sS) (sC := S111.sC)
  ((tailF_spec S111.lo) |>.join (arcF_spec S111.a0) |>.join (arcF_spec S111.a1) |>.join (arcF_spec S111.a2)
    |>.join (arcF_spec S111.a3) |>.join (arcF_spec S111.a4) |>.join (arcF_spec S111.a5) |>.join (arcF_spec S111.a6)
    |>.join (arcF_spec S111.a7) |>.join (arcF_spec S111.a8) |>.join (arcF_spec S111.a9) |>.join (arcF_spec S111.a10)
    |>.join (arcF_spec S111.a11) |>.join (tailF_spec S111.hi)) S111.ps S111.pc

theorem done112 : Done 112 := binade (sS := S112.sS) (sC := S112.sC)
  ((tailF_spec S112.lo) |>.join (arcF_spec S112.a0) |>.join (arcF_spec S112.a1) |>.join (arcF_spec S112.a2)
    |>.join (arcF_spec S112.a3) |>.join (arcF_spec S112.a4) |>.join (arcF_spec S112.a5) |>.join (arcF_spec S112.a6)
    |>.join (arcF_spec S112.a7) |>.join (arcF_spec S112.a8) |>.join (arcF_spec S112.a9) |>.join (arcF_spec S112.a10)
    |>.join (arcF_spec S112.a11) |>.join (arcF_spec S112.a12) |>.join (tailF_spec S112.hi)) S112.ps S112.pc

theorem done113 : Done 113 := binade (sS := S113.sS) (sC := S113.sC)
  ((tailF_spec S113.lo) |>.join (arcF_spec S113.a0) |>.join (arcF_spec S113.a1) |>.join (arcF_spec S113.a2)
    |>.join (arcF_spec S113.a3) |>.join (arcF_spec S113.a4) |>.join (arcF_spec S113.a5) |>.join (arcF_spec S113.a6)
    |>.join (arcF_spec S113.a7) |>.join (arcF_spec S113.a8) |>.join (arcF_spec S113.a9) |>.join (arcF_spec S113.a10)
    |>.join (arcF_spec S113.a11) |>.join (arcF_spec S113.a12) |>.join (arcF_spec S113.a13)
    |>.join (tailF_spec S113.hi)) S113.ps S113.pc

theorem done114 : Done 114 := binade (sS := S114.sS) (sC := S114.sC)
  ((tailF_spec S114.lo) |>.join (arcF_spec S114.a0) |>.join (arcF_spec S114.a1) |>.join (arcF_spec S114.a2)
    |>.join (arcF_spec S114.a3) |>.join (arcF_spec S114.a4) |>.join (arcF_spec S114.a5) |>.join (arcF_spec S114.a6)
    |>.join (arcF_spec S114.a7) |>.join (arcF_spec S114.a8) |>.join (arcF_spec S114.a9) |>.join (arcF_spec S114.a10)
    |>.join (arcF_spec S114.a11) |>.join (arcF_spec S114.a12) |>.join (arcF_spec S114.a13)
    |>.join (tailF_spec S114.hi)) S114.ps S114.pc

theorem done115 : Done 115 := binade (sS := S115.sS) (sC := S115.sC)
  ((tailF_spec S115.lo) |>.join (arcF_spec S115.a0) |>.join (arcF_spec S115.a1) |>.join (arcF_spec S115.a2)
    |>.join (arcF_spec S115.a3) |>.join (arcF_spec S115.a4) |>.join (arcF_spec S115.a5) |>.join (arcF_spec S115.a6)
    |>.join (arcF_spec S115.a7) |>.join (arcF_spec S115.a8) |>.join (arcF_spec S115.a9) |>.join (arcF_spec S115.a10)
    |>.join (arcF_spec S115.a11) |>.join (arcF_spec S115.a12) |>.join (arcF_spec S115.a13)
    |>.join (arcF_spec S115.a14) |>.join (arcF_spec S115.a15) |>.join (tailF_spec S115.hi)) S115.ps S115.pc

theorem done116 : Done 116 := binade (sS := S116.sS) (sC := S116.sC)
  ((tailF_spec S116.lo) |>.join (arcF_spec S116.a0) |>.join (arcF_spec S116.a1) |>.join (arcF_spec S116.a2)
    |>.join (arcF_spec S116.a3) |>.join (arcF_spec S116.a4) |>.join (arcF_spec S116.a5) |>.join (arcF_spec S116.a6)
    |>.join (arcF_spec S116.a7) |>.join (arcF_spec S116.a8) |>.join (arcF_spec S116.a9) |>.join (arcF_spec S116.a10)
    |>.join (arcF_spec S116.a11) |>.join (arcF_spec S116.a12) |>.join (arcF_spec S116.a13)
    |>.join (arcF_spec S116.a14) |>.join (tailF_spec S116.hi)) S116.ps S116.pc

theorem done117 : Done 117 := binade (sS := S117.sS) (sC := S117.sC)
  ((tailF_spec S117.lo) |>.join (arcF_spec S117.a0) |>.join (arcF_spec S117.a1) |>.join (arcF_spec S117.a2)
    |>.join (arcF_spec S117.a3) |>.join (arcF_spec S117.a4) |>.join (arcF_spec S117.a5) |>.join (arcF_spec S117.a6)
    |>.join (arcF_spec S117.a7) |>.join (arcF_spec S117.a8) |>.join (arcF_spec S117.a9) |>.join (arcF_spec S117.a10)
    |>.join (arcF_spec S117.a11) |>.join (arcF_spec S117.a12) |>.join (arcF_spec S117.a13)
    |>.join (tailF_spec S117.hi)) S117.ps S117.pc

theorem done118 : Done 118 := binade (sS := S118.sS) (sC := S118.sC)
  ((tailF_spec S118.lo) |>.join (arcF_spec S118.a0) |>.join (arcF_spec S118.a1) |>.join (arcF_spec S118.a2)
    |>.join (arcF_spec S118.a3) |>.join (arcF_spec S118.a4) |>.join (arcF_spec S118.a5) |>.join (arcF_spec S118.a6)
    |>.join (arcF_spec S118.a7) |>.join (arcF_spec S118.a8) |>.join (arcF_spec S118.a9) |>.join (arcF_spec S118.a10)
    |>.join (arcF_spec S118.a11) |>.join (arcF_spec S118.a12) |>.join (arcF_spec S118.a13)
    |>.join (tailF_spec S118.hi)) S118.ps S118.pc

theorem done119 : Done 119 := binade (sS := S119.sS) (sC := S119.sC)
  ((tailF_spec S119.lo) |>.join (arcF_spec S119.a0) |>.join (arcF_spec S119.a1) |>.join (arcF_spec S119.a2)
    |>.join (arcF_spec S119.a3) |>.join (arcF_spec S119.a4) |>.join (arcF_spec S119.a5) |>.join (arcF_spec S119.a6)
    |>.join (arcF_spec S119.a7) |>.join (arcF_spec S119.a8) |>.join (arcF_spec S119.a9) |>.join (arcF_spec S119.a10)
    |>.join (arcF_spec S119.a11) |>.join (arcF_spec S119.a12) |>.join (arcF_spec S119.a13)
    |>.join (tailF_spec S119.hi)) S119.ps S119.pc

theorem done120 : Done 120 := binade (sS := S120.sS) (sC := S120.sC)
  ((tailF_spec S120.lo) |>.join (arcF_spec S120.a0) |>.join (arcF_spec S120.a1) |>.join (arcF_spec S120.a2)
    |>.join (arcF_spec S120.a3) |>.join (arcF_spec S120.a4) |>.join (arcF_spec S120.a5) |>.join (arcF_spec S120.a6)
    |>.join (arcF_spec S120.a7) |>.join (arcF_spec S120.a8) |>.join (arcF_spec S120.a9) |>.join (arcF_spec S120.a10)
    |>.join (arcF_spec S120.a11) |>.join (arcF_spec S120.a12) |>.join (arcF_spec S120.a13)
    |>.join (tailF_spec S120.hi)) S120.ps S120.pc

theorem done121 : Done 121 := binade (sS := S121.sS) (sC := S121.sC)
  ((tailF_spec S121.lo) |>.join (arcF_spec S121.a0) |>.join (arcF_spec S121.a1) |>.join (arcF_spec S121.a2)
    |>.join (arcF_spec S121.a3) |>.join (arcF_spec S121.a4) |>.join (arcF_spec S121.a5) |>.join (arcF_spec S121.a6)
    |>.join (arcF_spec S121.a7) |>.join (arcF_spec S121.a8) |>.join (arcF_spec S121.a9) |>.join (arcF_spec S121.a10)
    |>.join (arcF_spec S121.a11) |>.join (tailF_spec S121.hi)) S121.ps S121.pc

theorem done122 : Done 122 := binade (sS := S122.sS) (sC := S122.sC)
  ((tailF_spec S122.lo) |>.join (arcF_spec S122.a0) |>.join (arcF_spec S122.a1) |>.join (arcF_spec S122.a2)
    |>.join (arcF_spec S122.a3) |>.join (arcF_spec S122.a4) |>.join (arcF_spec S122.a5) |>.join (arcF_spec S122.a6)
    |>.join (arcF_spec S122.a7) |>.join (arcF_spec S122.a8) |>.join (arcF_spec S122.a9) |>.join (arcF_spec S122.a10)
    |>.join (arcF_spec S122.a11) |>.join (arcF_spec S122.a12) |>.join (arcF_spec S122.a13)
    |>.join (tailF_spec S122.hi)) S122.ps S122.pc

theorem done123 : Done 123 := binade (sS := S123.sS) (sC := S123.sC)
  ((tailF_spec S123.lo) |>.join (arcF_spec S123.a0) |>.join (arcF_spec S123.a1) |>.join (arcF_spec S123.a2)
    |>.join (arcF_spec S123.a3) |>.join (arcF_spec S123.a4) |>.join (arcF_spec S123.a5) |>.join (arcF_spec S123.a6)
    |>.join (arcF_spec S123.a7) |>.join (arcF_spec S123.a8) |>.join (arcF_spec S123.a9) |>.join (arcF_spec S123.a10)
    |>.join (arcF_spec S123.a11) |>.join (arcF_spec S123.a12) |>.join (arcF_spec S123.a13)
    |>.join (tailF_spec S123.hi)) S123.ps S123.pc

theorem done124 : Done 124 := binade (sS := S124.sS) (sC := S124.sC)
  ((tailF_spec S124.lo) |>.join (arcF_spec S124.a0) |>.join (arcF_spec S124.a1) |>.join (arcF_spec S124.a2)
    |>.join (arcF_spec S124.a3) |>.join (arcF_spec S124.a4) |>.join (arcF_spec S124.a5) |>.join (arcF_spec S124.a6)
    |>.join (arcF_spec S124.a7) |>.join (arcF_spec S124.a8) |>.join (arcF_spec S124.a9) |>.join (arcF_spec S124.a10)
    |>.join (arcF_spec S124.a11) |>.join (arcF_spec S124.a12) |>.join (tailF_spec S124.hi)) S124.ps S124.pc

theorem done125 : Done 125 := binade (sS := S125.sS) (sC := S125.sC)
  ((tailF_spec S125.lo) |>.join (arcF_spec S125.a0) |>.join (arcF_spec S125.a1) |>.join (arcF_spec S125.a2)
    |>.join (arcF_spec S125.a3) |>.join (arcF_spec S125.a4) |>.join (arcF_spec S125.a5) |>.join (arcF_spec S125.a6)
    |>.join (arcF_spec S125.a7) |>.join (arcF_spec S125.a8) |>.join (arcF_spec S125.a9) |>.join (arcF_spec S125.a10)
    |>.join (arcF_spec S125.a11) |>.join (arcF_spec S125.a12) |>.join (arcF_spec S125.a13)
    |>.join (tailF_spec S125.hi)) S125.ps S125.pc

theorem done126 : Done 126 := binade (sS := S126.sS) (sC := S126.sC)
  ((tailF_spec S126.lo) |>.join (arcF_spec S126.a0) |>.join (arcF_spec S126.a1) |>.join (arcF_spec S126.a2)
    |>.join (arcF_spec S126.a3) |>.join (arcF_spec S126.a4) |>.join (arcF_spec S126.a5) |>.join (arcF_spec S126.a6)
    |>.join (arcF_spec S126.a7) |>.join (arcF_spec S126.a8) |>.join (arcF_spec S126.a9) |>.join (arcF_spec S126.a10)
    |>.join (arcF_spec S126.a11) |>.join (tailF_spec S126.hi)) S126.ps S126.pc

theorem done127 : Done 127 := binade (sS := S127.sS) (sC := S127.sC)
  ((tailF_spec S127.lo) |>.join (arcF_spec S127.a0) |>.join (arcF_spec S127.a1) |>.join (arcF_spec S127.a2)
    |>.join (arcF_spec S127.a3) |>.join (arcF_spec S127.a4) |>.join (arcF_spec S127.a5) |>.join (arcF_spec S127.a6)
    |>.join (arcF_spec S127.a7) |>.join (arcF_spec S127.a8) |>.join (arcF_spec S127.a9) |>.join (arcF_spec S127.a10)
    |>.join (arcF_spec S127.a11) |>.join (arcF_spec S127.a12) |>.join (arcF_spec S127.a13)
    |>.join (tailF_spec S127.hi)) S127.ps S127.pc

theorem done128 : Done 128 := binade (sS := S128.sS) (sC := S128.sC)
  ((tailF_spec S128.lo) |>.join (arcF_spec S128.a0) |>.join (arcF_spec S128.a1) |>.join (arcF_spec S128.a2)
    |>.join (arcF_spec S128.a3) |>.join (arcF_spec S128.a4) |>.join (arcF_spec S128.a5) |>.join (arcF_spec S128.a6)
    |>.join (arcF_spec S128.a7) |>.join (arcF_spec S128.a8) |>.join (arcF_spec S128.a9) |>.join (arcF_spec S128.a10)
    |>.join (arcF_spec S128.a11) |>.join (tailF_spec S128.hi)) S128.ps S128.pc

theorem done129 : Done 129 := binade (sS := S129.sS) (sC := S129.sC)
  ((tailF_spec S129.lo) |>.join (arcF_spec S129.a0) |>.join (arcF_spec S129.a1) |>.join (arcF_spec S129.a2)
    |>.join (arcF_spec S129.a3) |>.join (arcF_spec S129.a4) |>.join (arcF_spec S129.a5) |>.join (arcF_spec S129.a6)
    |>.join (arcF_spec S129.a7) |>.join (arcF_spec S129.a8) |>.join (arcF_spec S129.a9) |>.join (arcF_spec S129.a10)
    |>.join (arcF_spec S129.a11) |>.join (arcF_spec S129.a12) |>.join (arcF_spec S129.a13)
    |>.join (tailF_spec S129.hi)) S129.ps S129.pc

theorem done130 : Done 130 := binade (sS := S130.sS) (sC := S130.sC)
  ((tailF_spec S130.lo) |>.join (arcF_spec S130.a0) |>.join (arcF_spec S130.a1) |>.join (arcF_spec S130.a2)
    |>.join (arcF_spec S130.a3) |>.join (arcF_spec S130.a4) |>.join (arcF_spec S130.a5) |>.join (arcF_spec S130.a6)
    |>.join (arcF_spec S130.a7) |>.join (arcF_spec S130.a8) |>.join (arcF_spec S130.a9) |>.join (arcF_spec S130.a10)
    |>.join (arcF_spec S130.a11) |>.join (arcF_spec S130.a12) |>.join (arcF_spec S130.a13)
    |>.join (tailF_spec S130.hi)) S130.ps S130.pc

theorem done131 : Done 131 := binade (sS := S131.sS) (sC := S131.sC)
  ((tailF_spec S131.lo) |>.join (arcF_spec S131.a0) |>.join (arcF_spec S131.a1) |>.join (arcF_spec S131.a2)
    |>.join (arcF_spec S131.a3) |>.join (arcF_spec S131.a4) |>.join (arcF_spec S131.a5) |>.join (arcF_spec S131.a6)
    |>.join (arcF_spec S131.a7) |>.join (arcF_spec S131.a8) |>.join (arcF_spec S131.a9) |>.join (arcF_spec S131.a10)
    |>.join (arcF_spec S131.a11) |>.join (arcF_spec S131.a12) |>.join (arcF_spec S131.a13)
    |>.join (tailF_spec S131.hi)) S131.ps S131.pc

theorem done132 : Done 132 := binade (sS := S132.sS) (sC := S132.sC)
  ((tailF_spec S132.lo) |>.join (arcF_spec S132.a0) |>.join (arcF_spec S132.a1) |>.join (arcF_spec S132.a2)
    |>.join (arcF_spec S132.a3) |>.join (arcF_spec S132.a4) |>.join (arcF_spec S132.a5) |>.join (arcF_spec S132.a6)
    |>.join (arcF_spec S132.a7) |>.join (arcF_spec S132.a8) |>.join (arcF_spec S132.a9) |>.join (arcF_spec S132.a10)
    |>.join (arcF_spec S132.a11) |>.join (arcF_spec S132.a12) |>.join (arcF_spec S132.a13)
    |>.join (tailF_spec S132.hi)) S132.ps S132.pc

theorem done133 : Done 133 := binade (sS := S133.sS) (sC := S133.sC)
  ((tailF_spec S133.lo) |>.join (arcF_spec S133.a0) |>.join (arcF_spec S133.a1) |>.join (arcF_spec S133.a2)
    |>.join (arcF_spec S133.a3) |>.join (arcF_spec S133.a4) |>.join (arcF_spec S133.a5) |>.join (arcF_spec S133.a6)
    |>.join (arcF_spec S133.a7) |>.join (arcF_spec S133.a8) |>.join (arcF_spec S133.a9) |>.join (arcF_spec S133.a10)
    |>.join (arcF_spec S133.a11) |>.join (arcF_spec S133.a12) |>.join (arcF_spec S133.a13)
    |>.join (tailF_spec S133.hi)) S133.ps S133.pc

theorem done134 : Done 134 := binade (sS := S134.sS) (sC := S134.sC)
  ((tailF_spec S134.lo) |>.join (arcF_spec S134.a0) |>.join (arcF_spec S134.a1) |>.join (arcF_spec S134.a2)
    |>.join (arcF_spec S134.a3) |>.join (arcF_spec S134.a4) |>.join (arcF_spec S134.a5) |>.join (arcF_spec S134.a6)
    |>.join (arcF_spec S134.a7) |>.join (arcF_spec S134.a8) |>.join (arcF_spec S134.a9) |>.join (arcF_spec S134.a10)
    |>.join (arcF_spec S134.a11) |>.join (arcF_spec S134.a12) |>.join (arcF_spec S134.a13)
    |>.join (tailF_spec S134.hi)) S134.ps S134.pc

theorem done135 : Done 135 := binade (sS := S135.sS) (sC := S135.sC)
  ((tailF_spec S135.lo) |>.join (arcF_spec S135.a0) |>.join (arcF_spec S135.a1) |>.join (arcF_spec S135.a2)
    |>.join (arcF_spec S135.a3) |>.join (arcF_spec S135.a4) |>.join (arcF_spec S135.a5) |>.join (arcF_spec S135.a6)
    |>.join (arcF_spec S135.a7) |>.join (arcF_spec S135.a8) |>.join (arcF_spec S135.a9) |>.join (arcF_spec S135.a10)
    |>.join (arcF_spec S135.a11) |>.join (arcF_spec S135.a12) |>.join (arcF_spec S135.a13)
    |>.join (arcF_spec S135.a14) |>.join (tailF_spec S135.hi)) S135.ps S135.pc

theorem done136 : Done 136 := binade (sS := S136.sS) (sC := S136.sC)
  ((tailF_spec S136.lo) |>.join (arcF_spec S136.a0) |>.join (arcF_spec S136.a1) |>.join (arcF_spec S136.a2)
    |>.join (arcF_spec S136.a3) |>.join (arcF_spec S136.a4) |>.join (arcF_spec S136.a5) |>.join (arcF_spec S136.a6)
    |>.join (arcF_spec S136.a7) |>.join (arcF_spec S136.a8) |>.join (arcF_spec S136.a9) |>.join (arcF_spec S136.a10)
    |>.join (arcF_spec S136.a11) |>.join (arcF_spec S136.a12) |>.join (arcF_spec S136.a13)
    |>.join (arcF_spec S136.a14) |>.join (tailF_spec S136.hi)) S136.ps S136.pc

theorem done137 : Done 137 := binade (sS := S137.sS) (sC := S137.sC)
  ((tailF_spec S137.lo) |>.join (arcF_spec S137.a0) |>.join (arcF_spec S137.a1) |>.join (arcF_spec S137.a2)
    |>.join (arcF_spec S137.a3) |>.join (arcF_spec S137.a4) |>.join (arcF_spec S137.a5) |>.join (arcF_spec S137.a6)
    |>.join (arcF_spec S137.a7) |>.join (arcF_spec S137.a8) |>.join (arcF_spec S137.a9) |>.join (arcF_spec S137.a10)
    |>.join (arcF_spec S137.a11) |>.join (arcF_spec S137.a12) |>.join (tailF_spec S137.hi)) S137.ps S137.pc

theorem done138 : Done 138 := binade (sS := S138.sS) (sC := S138.sC)
  ((tailF_spec S138.lo) |>.join (arcF_spec S138.a0) |>.join (arcF_spec S138.a1) |>.join (arcF_spec S138.a2)
    |>.join (arcF_spec S138.a3) |>.join (arcF_spec S138.a4) |>.join (arcF_spec S138.a5) |>.join (arcF_spec S138.a6)
    |>.join (arcF_spec S138.a7) |>.join (arcF_spec S138.a8) |>.join (arcF_spec S138.a9) |>.join (arcF_spec S138.a10)
    |>.join (arcF_spec S138.a11) |>.join (arcF_spec S138.a12) |>.join (arcF_spec S138.a13)
    |>.join (tailF_spec S138.hi)) S138.ps S138.pc

theorem done139 : Done 139 := binade (sS := S139.sS) (sC := S139.sC)
  ((tailF_spec S139.lo) |>.join (arcF_spec S139.a0) |>.join (arcF_spec S139.a1) |>.join (arcF_spec S139.a2)
    |>.join (arcF_spec S139.a3) |>.join (arcF_spec S139.a4) |>.join (arcF_spec S139.a5) |>.join (arcF_spec S139.a6)
    |>.join (arcF_spec S139.a7) |>.join (arcF_spec S139.a8) |>.join (arcF_spec S139.a9) |>.join (arcF_spec S139.a10)
    |>.join (arcF_spec S139.a11) |>.join (arcF_spec S139.a12) |>.join (tailF_spec S139.hi)) S139.ps S139.pc

/-- **All binades.** -/
theorem all_done (t : ℕ) (lo : 11 ≤ t) (hi : t < 140) : Done t := by
  interval_cases t
  exacts [@done11, @done12, @done13, @done14, @done15, @done16, @done17, @done18, @done19, @done20,
    @done21, @done22, @done23, @done24, @done25, @done26, @done27, @done28, @done29, @done30,
    @done31, @done32, @done33, @done34, @done35, @done36, @done37, @done38, @done39, @done40,
    @done41, @done42, @done43, @done44, @done45, @done46, @done47, @done48, @done49, @done50,
    @done51, @done52, @done53, @done54, @done55, @done56, @done57, @done58, @done59, @done60,
    @done61, @done62, @done63, @done64, @done65, @done66, @done67, @done68, @done69, @done70,
    @done71, @done72, @done73, @done74, @done75, @done76, @done77, @done78, @done79, @done80,
    @done81, @done82, @done83, @done84, @done85, @done86, @done87, @done88, @done89, @done90,
    @done91, @done92, @done93, @done94, @done95, @done96, @done97, @done98, @done99, @done100,
    @done101, @done102, @done103, @done104, @done105, @done106, @done107, @done108, @done109, @done110,
    @done111, @done112, @done113, @done114, @done115, @done116, @done117, @done118, @done119, @done120,
    @done121, @done122, @done123, @done124, @done125, @done126, @done127, @done128, @done129, @done130,
    @done131, @done132, @done133, @done134, @done135, @done136, @done137, @done138, @done139]

end AsIfReal.Sinf
