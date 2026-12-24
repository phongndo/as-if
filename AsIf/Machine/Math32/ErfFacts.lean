import AsIf.Machine.Math32.Cases

/-!
Bounds of `asif_eval_erf_pos_df` and `asif_eval_erfcx_pos_df` for the arguments of `logerfcf` and
`logndtrf`, which take a logarithm of the result.
-/

namespace AsIf.Machine.ErfFacts

open AsIf.MathCore

variable {y : W}

/-- Up to 2 in size. -/
abbrev two : Span := [(0, 0x40000000), (0x80000000, 0xc0000000)]
/-- Up to 1 in size. -/
abbrev one : Span := [(0, 0x3f800000), (0x80000000, 0xbf800000)]
/-- Up to `2^-20` in size. -/
abbrev low : Span := [(0, 0x35800000), (0x80000000, 0xb5800000)]
/-- Up to `2^65` in size. -/
abbrev big : Span := [(0, 0x60000000), (0x80000000, 0xe0000000)]

/-- The path of the definition for the range of `y`, and then the bounds. -/
macro "erf_path" f:ident : tactic => `(tactic| (
  unfold $f
  simp only [Cases.askFlt, Cases.askSlt, Cases.loopStep, Bool.cond_true, Bool.cond_false]
  by_span))

/-! ### `erf y` -/

theorem erf_0 (h : Span.Is y [(0, 0x3effffff)]) : Span.Is (asif_eval_erf_pos_df y).hi two := by
  erf_path asif_eval_erf_pos_df
theorem erf_1 (h : Span.Is y [(0x3f000000, 0x3f7fffff)]) :
    Span.Is (asif_eval_erf_pos_df y).hi two := by
  erf_path asif_eval_erf_pos_df
theorem erf_2 (h : Span.Is y [(0x3f800000, 0x3fbfffff)]) :
    Span.Is (asif_eval_erf_pos_df y).hi two := by
  erf_path asif_eval_erf_pos_df
theorem erf_3 (h : Span.Is y [(0x3fc00000, 0x3fffffff)]) :
    Span.Is (asif_eval_erf_pos_df y).hi two := by
  erf_path asif_eval_erf_pos_df
theorem erf_0_lo (h : Span.Is y [(0, 0x3effffff)]) : Span.Is (asif_eval_erf_pos_df y).lo one := by
  erf_path asif_eval_erf_pos_df
theorem erf_1_lo (h : Span.Is y [(0x3f000000, 0x3f7fffff)]) :
    Span.Is (asif_eval_erf_pos_df y).lo one := by
  erf_path asif_eval_erf_pos_df
theorem erf_2_lo (h : Span.Is y [(0x3f800000, 0x3fbfffff)]) :
    Span.Is (asif_eval_erf_pos_df y).lo one := by
  erf_path asif_eval_erf_pos_df
theorem erf_3_lo (h : Span.Is y [(0x3fc00000, 0x3fffffff)]) :
    Span.Is (asif_eval_erf_pos_df y).lo one := by
  erf_path asif_eval_erf_pos_df

theorem parts (h : Span.Is y [(0, 0x3fffffff)]) :
    Span.Is y [(0, 0x3effffff)] ∨ Span.Is y [(0x3f000000, 0x3f7fffff)] ∨
      Span.Is y [(0x3f800000, 0x3fbfffff)] ∨ Span.Is y [(0x3fc00000, 0x3fffffff)] := by
  have r := (Word32.within_iff.mp h).2
  by_cases a : y.toNat < 0x3f000000
  · exact .inl (Word32.within_iff.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ a⟩)
  by_cases b : y.toNat < 0x3f800000
  · exact .inr (.inl (Word32.within_iff.mpr ⟨Nat.not_lt.mp a, Nat.le_of_lt_succ b⟩))
  by_cases c : y.toNat < 0x3fc00000
  · exact .inr (.inr (.inl (Word32.within_iff.mpr ⟨Nat.not_lt.mp b, Nat.le_of_lt_succ c⟩)))
  · exact .inr (.inr (.inr (Word32.within_iff.mpr ⟨Nat.not_lt.mp c, r⟩)))

theorem erf_minus (h : Span.Is y [(0x80000000, 0xb3800000)]) :
    Span.Is (asif_eval_erf_pos_df y).hi two := by
  erf_path asif_eval_erf_pos_df
theorem erf_minus_lo (h : Span.Is y [(0x80000000, 0xb3800000)]) :
    Span.Is (asif_eval_erf_pos_df y).lo one := by
  erf_path asif_eval_erf_pos_df

/-- `y` from 0 to 2, or a product that the bounds put a little below 0. -/
@[machine_range] theorem erf_hi (h : Span.Is y [(0, 0x3fffffff), (0x80000000, 0xb3800000)]) :
    Span.Is (asif_eval_erf_pos_df y).hi two := by
  rcases h.cases [(0, 0x3fffffff)] with h | h
  · rcases parts h with h | h | h | h
    · exact erf_0 h
    · exact erf_1 h
    · exact erf_2 h
    · exact erf_3 h
  · exact erf_minus h
@[machine_range] theorem erf_lo (h : Span.Is y [(0, 0x3fffffff), (0x80000000, 0xb3800000)]) :
    Span.Is (asif_eval_erf_pos_df y).lo one := by
  rcases h.cases [(0, 0x3fffffff)] with h | h
  · rcases parts h with h | h | h | h
    · exact erf_0_lo h
    · exact erf_1_lo h
    · exact erf_2_lo h
    · exact erf_3_lo h
  · exact erf_minus_lo h

/-- `erf y` for `y` below 1/4. -/
@[machine_range] theorem erf_small_hi (h : Span.Is y [(0, 0x3e7fffff)]) :
    Span.Is (asif_eval_erf_pos_df y).hi [(0, 0x3ec00000), (0x80000000, 0xb4000000)] := by
  erf_path asif_eval_erf_pos_df
@[machine_range] theorem erf_small_lo (h : Span.Is y [(0, 0x3e7fffff)]) :
    Span.Is (asif_eval_erf_pos_df y).lo low := by
  erf_path asif_eval_erf_pos_df

/-! ### `e^(y^2) erfc y` -/

@[machine_range] theorem ratio_hi (h : Span.Is y [(0x3fc00000, 0x40c00000)]) :
    Span.Is (asif_eval_erfcx_pos_df y).hi [(0, 0x3f000000)] := by
  erf_path asif_eval_erfcx_pos_df
@[machine_range] theorem ratio_lo (h : Span.Is y [(0x3fc00000, 0x40c00000)]) :
    Span.Is (asif_eval_erfcx_pos_df y).lo low := by
  erf_path asif_eval_erfcx_pos_df

theorem ratio_6 (h : Span.Is y [(0x3fc00000, 0x411fffff)]) :
    Span.Is (asif_eval_erfcx_pos_df y).hi big := by
  erf_path asif_eval_erfcx_pos_df
theorem ratio_10 (h : Span.Is y [(0x41200000, 0x44ffffff)]) :
    Span.Is (asif_eval_erfcx_pos_df y).hi big := by
  erf_path asif_eval_erfcx_pos_df
theorem ratio_2048 (h : Span.Is y [(0x45000000, 0x47ffffff)]) :
    Span.Is (asif_eval_erfcx_pos_df y).hi big := by
  erf_path asif_eval_erfcx_pos_df
theorem ratio_large (h : Span.Is y [(0x48000000, 0x4b800000)]) :
    Span.Is (asif_eval_erfcx_pos_df y).hi big := by
  erf_path asif_eval_erfcx_pos_df
theorem ratio_6_lo (h : Span.Is y [(0x3fc00000, 0x411fffff)]) :
    Span.Is (asif_eval_erfcx_pos_df y).lo big := by
  erf_path asif_eval_erfcx_pos_df
theorem ratio_10_lo (h : Span.Is y [(0x41200000, 0x44ffffff)]) :
    Span.Is (asif_eval_erfcx_pos_df y).lo big := by
  erf_path asif_eval_erfcx_pos_df
theorem ratio_2048_lo (h : Span.Is y [(0x45000000, 0x47ffffff)]) :
    Span.Is (asif_eval_erfcx_pos_df y).lo big := by
  erf_path asif_eval_erfcx_pos_df
theorem ratio_large_lo (h : Span.Is y [(0x48000000, 0x4b800000)]) :
    Span.Is (asif_eval_erfcx_pos_df y).lo big := by
  erf_path asif_eval_erfcx_pos_df

/-- `y` from 1.5 to `2^24`: a finite number. -/
@[machine_range] theorem ratio_big (h : Span.Is y [(0x3fc00000, 0x4b800000)]) :
    Span.Is (asif_eval_erfcx_pos_df y).hi big := by
  rcases h.cases [(0x3fc00000, 0x411fffff)] with h | h
  · exact ratio_6 h
  rcases h.cases [(0x41200000, 0x44ffffff)] with h | h
  · exact ratio_10 h
  rcases h.cases [(0x45000000, 0x47ffffff)] with h | h
  · exact ratio_2048 h
  · exact ratio_large (h.sub (by decide +kernel))
@[machine_range] theorem ratio_big_lo (h : Span.Is y [(0x3fc00000, 0x4b800000)]) :
    Span.Is (asif_eval_erfcx_pos_df y).lo big := by
  rcases h.cases [(0x3fc00000, 0x411fffff)] with h | h
  · exact ratio_6_lo h
  rcases h.cases [(0x41200000, 0x44ffffff)] with h | h
  · exact ratio_10_lo h
  rcases h.cases [(0x45000000, 0x47ffffff)] with h | h
  · exact ratio_2048_lo h
  · exact ratio_large_lo (h.sub (by decide +kernel))

/-! ### A power of 2 -/

theorem word_table : ∀ i < 65, Span.mem ((BitVec.ofNat 32 (0xffffffc0 + i) <<< 23 +
    0x3f800000#32).toNat) [(0x1f800000, 0x3f800000)] = true := by decide +kernel

/-- `2^k` as word for `k` from -64 to 0. -/
@[machine_range] theorem scale_word {k : W} (h : Span.Is k [(0, 0), (0xffffffc0, 0xffffffff)]) :
    Span.Is (k <<< 23 + 0x3f800000#32) [(0x1f800000, 0x3f800000)] := by
  have r : k.toNat = 0 ∨ 0xffffffc0 ≤ k.toNat := by
    unfold Span.Is at h
    rw [Span.mem, Span.mem, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff,
      Span.within_iff] at h
    omega
  have lt := k.isLt
  have e : ∃ i < 65, k = BitVec.ofNat 32 (0xffffffc0 + i) := by
    rcases r with r | r
    · exact ⟨64, by decide, BitVec.eq_of_toNat_eq r⟩
    · refine ⟨k.toNat - 0xffffffc0, by omega, BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.toNat_ofNat]
      omega
  obtain ⟨i, l, rfl⟩ := e
  exact word_table i l

/-! ### `-x * x` in two words -/

theorem fnmul_abs (x : W) :
    fnmul (x &&& 0x7fffffff#32) (x &&& 0x7fffffff#32) = fnmul x x := by
  rcases abs_cases x with h | h <;> rw [h]
  rw [fnmul_fneg_left, fmul_fneg_right]

@[machine_range] theorem square_error {x : W}
    (h : Span.Is x [(0, 0x40a00000), (0x80000000, 0xc0a00000)]) :
    Span.Is (fnmaf x x (fneg (fnmul x x))) [(0, 0x35800000), (0x80000000, 0xb5800000)] := by
  show Span.Is (fmaf (fneg x) x (fneg (fmul (fneg x) x))) _
  by_span

end AsIf.Machine.ErfFacts
