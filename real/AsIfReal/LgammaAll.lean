import AsIfReal.LgammaTiny
import AsIfReal.LgammaStrips
import AsIfReal.LgammaHighs
import AsIfReal.LgammaLaneAll
import AsIfReal.LgammaTable

/-! `lgammaf` on all finite inputs with a finite result: the ranges put together. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Lgamma
open AsIf.Digamma (word)
open AsIfReal.Digamma (word_form)
open Real (log Gamma)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : AsIf.MathCore.W} {c : ℕ}

/-! ### The binades -/

theorem ups (h0 : 26 ≤ c) (h1 : c < 134) : Up c 0 (2^23) := by
  interval_cases c
  exacts [p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142, p143, p144, p145, p146, p147, p148, p149, p150, p151, p152, p153, p154, p155, p156, p157, p158, p159, p160, p161, p162, p163, p164, p165, p166, p167, p168, p169, p170, p171, p172, p173, p174, p175, p176, p177, p178, p179, p180, p181, p182, p183, p184, p185, p186, p187, p188, p189, p190, p191, p192, p193, p194, p195, p196]

theorem highs (h0 : 134 ≤ c) (h1 : c ≤ 185) : Top c 0 (550*2^13) ∧ (c < 185 → Top c 0 (2^23)) := by
  have key {c : ℕ} (h : Top c 0 (2^23)) : Top c 0 (550*2^13) ∧ (c < 185 → Top c 0 (2^23)) :=
    ⟨fun i a b => h i a (b.trans (by norm_num)), fun _ => h⟩
  interval_cases c
  exacts [key p197, key p198, key p199, key p200, key p201, key p202, key p203, key p204, key p205, key p206, key p207, key p208, key p209, key p210, key p211, key p212, key p213, key p214, key p215, key p216, key p217, key p218, key p219, key p220, key p221, key p222, key p223, key p224, key p225, key p226, key p227, key p228, key p229, key p230, key p231, key p232, key p233, key p234, key p235, key p236, key p237, key p238, key p239, key p240, key p241, key p242, key p243, key p244, key p245, key p246, key p247, ⟨p248, fun h => absurd h (by omega)⟩]

theorem downs (h0 : 26 ≤ c) (h1 : c < 63) : Down c 0 (2^23) := by
  interval_cases c
  exacts [n89, n90, n91, n92, n93, n94, n95, n96, n97, n98, n99, n100, n101, n102, n103, n104, n105, n106, n107, n108, n109, n110, n111, n112, n113, n114, n115, n116, n117, n118, n119, n120, n121, n122, n123, n124, n125]

theorem lefts (h0 : 63 ≤ c) (h1 : c < 87) : On c 0 (2^23) := by
  interval_cases c
  exacts [left63, left64, left65, left66, left67, left68, left69, left70, left71, left72, left73, left74, left75, left76, left77, left78, left79, left80, left81, left82, left83, left84, left85, left86]

/-! ### All inputs -/

theorem value_real (x : AsIf.MathCore.W) : |real x| = (value AsIf.EFT.Lane.F.n (x.toNat % 2^31) : ℝ)/2^149 := by
  rw [abs_real, (val_code x).1]

/-- An input from `2^23` on is an integer. -/
theorem large_int (f : finite x) (h : 0x4b000000 ≤ x.toNat % 2^31) : ∃ n : ℤ, real x = n := by
  obtain ⟨m, s, hm, m2, -, -⟩ := mantissa f
  have l : 2^172 ≤ (val x).natAbs := by
    rw [(val_code x).1]
    calc 2^172 = value AsIf.EFT.Lane.F.n 0x4b000000 := by decide +kernel
      _ ≤ _ := value_le.mpr h
  have s1 : 149 ≤ s := by
    by_contra c
    have a : m*2^s ≤ m*2^148 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have b : m*2^148 < 2^24*2^148 := Nat.mul_lt_mul_of_pos_right m2 (Nat.pow_pos (by decide))
    rw [← hm] at a
    have e : 2^24*2^148 = 2^172 := by rw [← pow_add]
    omega
  have d : (2^149 : ℤ) ∣ val x := by
    rw [← Int.dvd_natAbs, hm]
    exact_mod_cast Dvd.dvd.mul_left (pow_dvd_pow 2 s1) m
  obtain ⟨n, hn⟩ := d
  exact ⟨n, by unfold real; rw [hn, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]⟩

/-- **Every finite input that is not a pole and has a finite result.** -/
theorem all_right (f : finite x) (np : ∀ n : ℕ, real x ≠ -(n:ℝ)) (lim : x.toNat < 0x7c44af8e ∨ 2^31 ≤ x.toNat) : Right x := by
  have T : (0:ℝ) < 2^149 := by positivity
  have fin : x.toNat % 2^31 < 0x7f800000 := by have := f; unfold finite at this; rwa [F_sign, F_inf] at this
  have lt := x.isLt
  by_cases low : x.toNat % 2^31 < 89*2^23
  · refine tiny_right ⟨f, fun z => np 0 (by unfold real; rw [z]; simp), ?_⟩
    rw [value_real, div_lt_iff₀ T]
    have : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) < 2^111 := by
      calc _ < value AsIf.EFT.Lane.F.n (89*2^23) := value_strict low
        _ = 2^111 := by decide +kernel
    calc (value AsIf.EFT.Lane.F.n (x.toNat % 2^31) : ℝ) < 2^111 := by exact_mod_cast this
      _ = _ := by norm_num
  have w := word_form (x := x) (by omega)
  have hi : x.toNat % 2^23 < 2^23 := Nat.mod_lt _ (by decide)
  rcases Nat.lt_or_ge x.toNat (2^31) with s | s
  · rw [decide_eq_false (by omega)] at w
    have l : x.toNat < 0x7c44af8e := by omega
    by_cases e : 0x7c44af4e ≤ x.toNat
    · exact ends_right e l
    by_cases c0 : x.toNat % 2^31/2^23 - 63 < 134
    · rw [w]; exact ups (by omega) c0 _ (Nat.zero_le _) hi
    · obtain ⟨a, b⟩ := highs (c := x.toNat % 2^31/2^23 - 63) (by omega) (by omega)
      rw [w]
      by_cases c1 : x.toNat % 2^31/2^23 - 63 < 185
      · exact b c1 _ (Nat.zero_le _) hi (by omega)
      · exact a _ (Nat.zero_le _) (by omega) (by omega)
  · by_cases c0 : x.toNat % 2^31/2^23 - 63 < 63
    · rw [decide_eq_true s] at w
      rw [w]; exact downs (by omega) c0 _ (Nat.zero_le _) hi
    have neg : real x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (val_code x).2.2 s) T.le
    have ni : ∀ n : ℤ, real x ≠ n := by
      intro n e
      have n0 : n ≤ 0 := by rw [e] at neg; exact_mod_cast neg
      refine np n.natAbs ?_
      rw [e]
      have : n = -(n.natAbs : ℤ) := by omega
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    have big : x.toNat % 2^31 < 0x4b000000 := by
      by_contra b
      obtain ⟨n, e⟩ := large_int f (not_lt.mp b)
      exact ni n e
    exact (lefts (c := x.toNat % 2^31/2^23 - 63) (by omega) (by omega)).word s (by omega) (by omega) ni

end AsIfReal.Lgamma
