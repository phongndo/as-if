import AsIf.MathCore.TgammaRingP
import AsIf.MathCore.TgammaRingN
import AsIf.MathCore.TgammaSpots
import AsIf.MathCore.TgammaEdges1
import AsIf.MathCore.TgammaEdges2
import AsIf.MathCore.TgammaEdges3
import AsIf.MathCore.TgammaEdges4
import AsIf.MathCore.TgammaEdges5
import AsIf.MathCore.TgammaEdges6
import AsIf.MathCore.TgammaEdges7
import AsIf.MathCore.TgammaEdges8
import AsIf.MathCore.TgammaEdges9
import AsIf.MathCore.TgammaEdges10
import AsIf.MathCore.TgammaEdges11
import AsIf.MathCore.TgammaHigh1
import AsIf.MathCore.TgammaHigh2
import AsIf.MathCore.TgammaHigh3
import AsIf.MathCore.TgammaSides1
import AsIf.MathCore.TgammaSides2
import AsIf.MathCore.TgammaSides3
import AsIf.MathCore.TgammaSides4
import AsIf.MathCore.TgammaPolar1
import AsIf.MathCore.TgammaPolar2
import AsIf.MathCore.TgammaPolar3
import AsIf.MathCore.TgammaPolar4
import AsIf.MathCore.TgammaPolar5
import AsIf.MathCore.TgammaPolar6
import AsIf.MathCore.TgammaPolar7
import AsIf.MathCore.TgammaPolar8
import AsIf.MathCore.TgammaPolar9
import AsIf.MathCore.TgammaPolar10
import AsIf.MathCore.TgammaPolar11
import AsIf.MathCore.TgammaPolar12
import AsIf.MathCore.TgammaPolar13
import AsIf.MathCore.TgammaPolar14
import AsIf.MathCore.TgammaPolar15
import AsIf.MathCore.TgammaPolar16
import AsIf.MathCore.TgammaPolar17
import AsIf.MathCore.TgammaPolar18
import AsIf.MathCore.TgammaPolar19
import AsIf.MathCore.TgammaPolar20
import AsIf.MathCore.TgammaPolar21
import AsIf.MathCore.TgammaPolar22
import AsIf.MathCore.TgammaPolar23
import AsIf.MathCore.TgammaPolar24
import AsIf.MathCore.TgammaPolar25
import AsIf.MathCore.TgammaPolar26
import AsIf.MathCore.TgammaPolar27
import AsIf.MathCore.TgammaPolar28

/-! The sweeps of `tgammaf` by number. Written by `.local/verify/tgam/gen.py`. -/

namespace AsIf.Tgamma

/-- The binades from 1/64 to 1. -/
theorem edges_plus : ∀ s, 1 ≤ s → s ≤ 6 → ∃ L, chain 0 L (2^23) = true ∧ ∀ h ∈ L, edgeOk false s h = true
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => edge_p1
  | 2, _, _ => edge_p2
  | 3, _, _ => edge_p3
  | 4, _, _ => edge_p4
  | 5, _, _ => edge_p5
  | 6, _, _ => edge_p6
  | s+7, _, h => absurd h (by omega)

theorem edges_minus : ∀ s, 2 ≤ s → s ≤ 6 → ∃ L, chain 0 L (2^23) = true ∧ ∀ h ∈ L, edgeOk true s h = true
  | 0, h, _ => absurd h (by omega)
  | 1, h, _ => absurd h (by omega)
  | 2, _, _ => edge_n2
  | 3, _, _ => edge_n3
  | 4, _, _ => edge_n4
  | 5, _, _ => edge_n5
  | 6, _, _ => edge_n6
  | s+7, _, h => absurd h (by omega)

theorem highs_ok : ∀ n, n ≤ 33 → ∃ h, highOk n h = true
  | 0, _ => high_2
  | 1, _ => high_3
  | 2, _ => high_4
  | 3, _ => high_5
  | 4, _ => high_6
  | 5, _ => high_7
  | 6, _ => high_8
  | 7, _ => high_9
  | 8, _ => high_10
  | 9, _ => high_11
  | 10, _ => high_12
  | 11, _ => high_13
  | 12, _ => high_14
  | 13, _ => high_15
  | 14, _ => high_16
  | 15, _ => high_17
  | 16, _ => high_18
  | 17, _ => high_19
  | 18, _ => high_20
  | 19, _ => high_21
  | 20, _ => high_22
  | 21, _ => high_23
  | 22, _ => high_24
  | 23, _ => high_25
  | 24, _ => high_26
  | 25, _ => high_27
  | 26, _ => high_28
  | 27, _ => high_29
  | 28, _ => high_30
  | 29, _ => high_31
  | 30, _ => high_32
  | 31, _ => high_33
  | 32, _ => high_34
  | 33, _ => high_35
  | n+34, h => absurd h (by omega)

theorem sides_plus : ∀ k, 1 ≤ k → k ≤ 42 → ∃ h : Side, h.neg = false ∧ h.k = k ∧ farOk h = true ∧ midOk h = true
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => side_p1
  | 2, _, _ => side_p2
  | 3, _, _ => side_p3
  | 4, _, _ => side_p4
  | 5, _, _ => side_p5
  | 6, _, _ => side_p6
  | 7, _, _ => side_p7
  | 8, _, _ => side_p8
  | 9, _, _ => side_p9
  | 10, _, _ => side_p10
  | 11, _, _ => side_p11
  | 12, _, _ => side_p12
  | 13, _, _ => side_p13
  | 14, _, _ => side_p14
  | 15, _, _ => side_p15
  | 16, _, _ => side_p16
  | 17, _, _ => side_p17
  | 18, _, _ => side_p18
  | 19, _, _ => side_p19
  | 20, _, _ => side_p20
  | 21, _, _ => side_p21
  | 22, _, _ => side_p22
  | 23, _, _ => side_p23
  | 24, _, _ => side_p24
  | 25, _, _ => side_p25
  | 26, _, _ => side_p26
  | 27, _, _ => side_p27
  | 28, _, _ => side_p28
  | 29, _, _ => side_p29
  | 30, _, _ => side_p30
  | 31, _, _ => side_p31
  | 32, _, _ => side_p32
  | 33, _, _ => side_p33
  | 34, _, _ => side_p34
  | 35, _, _ => side_p35
  | 36, _, _ => side_p36
  | 37, _, _ => side_p37
  | 38, _, _ => side_p38
  | 39, _, _ => side_p39
  | 40, _, _ => side_p40
  | 41, _, _ => side_p41
  | 42, _, _ => side_p42
  | k+43, _, h => absurd h (by omega)

theorem sides_minus : ∀ k, 1 ≤ k → k ≤ 41 → ∃ h : Side, h.neg = true ∧ h.k = k ∧ farOk h = true ∧ midOk h = true
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => side_n1
  | 2, _, _ => side_n2
  | 3, _, _ => side_n3
  | 4, _, _ => side_n4
  | 5, _, _ => side_n5
  | 6, _, _ => side_n6
  | 7, _, _ => side_n7
  | 8, _, _ => side_n8
  | 9, _, _ => side_n9
  | 10, _, _ => side_n10
  | 11, _, _ => side_n11
  | 12, _, _ => side_n12
  | 13, _, _ => side_n13
  | 14, _, _ => side_n14
  | 15, _, _ => side_n15
  | 16, _, _ => side_n16
  | 17, _, _ => side_n17
  | 18, _, _ => side_n18
  | 19, _, _ => side_n19
  | 20, _, _ => side_n20
  | 21, _, _ => side_n21
  | 22, _, _ => side_n22
  | 23, _, _ => side_n23
  | 24, _, _ => side_n24
  | 25, _, _ => side_n25
  | 26, _, _ => side_n26
  | 27, _, _ => side_n27
  | 28, _, _ => side_n28
  | 29, _, _ => side_n29
  | 30, _, _ => side_n30
  | 31, _, _ => side_n31
  | 32, _, _ => side_n32
  | 33, _, _ => side_n33
  | 34, _, _ => side_n34
  | 35, _, _ => side_n35
  | 36, _, _ => side_n36
  | 37, _, _ => side_n37
  | 38, _, _ => side_n38
  | 39, _, _ => side_n39
  | 40, _, _ => side_n40
  | 41, _, _ => side_n41
  | k+42, _, h => absurd h (by omega)

theorem polars_3 : ∀ t, t < 16 → ∃ S, polarOk 3 7 5 8 (t*8) S = true
  | 0, _ => polar_3_0
  | 1, _ => polar_3_8
  | 2, _ => polar_3_16
  | 3, _ => polar_3_24
  | 4, _ => polar_3_32
  | 5, _ => polar_3_40
  | 6, _ => polar_3_48
  | 7, _ => polar_3_56
  | 8, _ => polar_3_64
  | 9, _ => polar_3_72
  | 10, _ => polar_3_80
  | 11, _ => polar_3_88
  | 12, _ => polar_3_96
  | 13, _ => polar_3_104
  | 14, _ => polar_3_112
  | 15, _ => polar_3_120
  | t+16, h => absurd h (by omega)

theorem polars_2 : ∀ t, t < 32 → ∃ S, polarOk 2 12 9 4 (t*4) S = true
  | 0, _ => polar_2_0
  | 1, _ => polar_2_4
  | 2, _ => polar_2_8
  | 3, _ => polar_2_12
  | 4, _ => polar_2_16
  | 5, _ => polar_2_20
  | 6, _ => polar_2_24
  | 7, _ => polar_2_28
  | 8, _ => polar_2_32
  | 9, _ => polar_2_36
  | 10, _ => polar_2_40
  | 11, _ => polar_2_44
  | 12, _ => polar_2_48
  | 13, _ => polar_2_52
  | 14, _ => polar_2_56
  | 15, _ => polar_2_60
  | 16, _ => polar_2_64
  | 17, _ => polar_2_68
  | 18, _ => polar_2_72
  | 19, _ => polar_2_76
  | 20, _ => polar_2_80
  | 21, _ => polar_2_84
  | 22, _ => polar_2_88
  | 23, _ => polar_2_92
  | 24, _ => polar_2_96
  | 25, _ => polar_2_100
  | 26, _ => polar_2_104
  | 27, _ => polar_2_108
  | 28, _ => polar_2_112
  | 29, _ => polar_2_116
  | 30, _ => polar_2_120
  | 31, _ => polar_2_124
  | t+32, h => absurd h (by omega)

theorem polars_1 : ∀ t, t < 32 → ∃ S, polarOk 1 21 28 4 (t*4) S = true
  | 0, _ => polar_1_0
  | 1, _ => polar_1_4
  | 2, _ => polar_1_8
  | 3, _ => polar_1_12
  | 4, _ => polar_1_16
  | 5, _ => polar_1_20
  | 6, _ => polar_1_24
  | 7, _ => polar_1_28
  | 8, _ => polar_1_32
  | 9, _ => polar_1_36
  | 10, _ => polar_1_40
  | 11, _ => polar_1_44
  | 12, _ => polar_1_48
  | 13, _ => polar_1_52
  | 14, _ => polar_1_56
  | 15, _ => polar_1_60
  | 16, _ => polar_1_64
  | 17, _ => polar_1_68
  | 18, _ => polar_1_72
  | 19, _ => polar_1_76
  | 20, _ => polar_1_80
  | 21, _ => polar_1_84
  | 22, _ => polar_1_88
  | 23, _ => polar_1_92
  | 24, _ => polar_1_96
  | 25, _ => polar_1_100
  | 26, _ => polar_1_104
  | 27, _ => polar_1_108
  | 28, _ => polar_1_112
  | 29, _ => polar_1_116
  | 30, _ => polar_1_120
  | 31, _ => polar_1_124
  | t+32, h => absurd h (by omega)

end AsIf.Tgamma
