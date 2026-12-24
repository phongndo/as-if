import AsIf.GPU.PTX64.Specs
import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.Atan

/-! The functions behind the arc tangents in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

ptx_lift asif_m64_atan_unit

/-- The table of `atan_unit` in the module. -/
theorem atan_table {i : W} (h : i.toNat ≤ 128) :
    Lib.ASIF_M64_ATAN.chunk.get 8 (up i * 16#64) = get (get ASIF_M64_ATAN i) 0#32 ∧
      Lib.ASIF_M64_ATAN.chunk.get 8 (up i * 16#64 + 8#64) = get (get ASIF_M64_ATAN i) 1#32 :=
  index_cases (P := fun i =>
      Lib.ASIF_M64_ATAN.chunk.get 8 (up i * 16#64) = get (get ASIF_M64_ATAN i) 0#32 ∧
        Lib.ASIF_M64_ATAN.chunk.get 8 (up i * 16#64 + 8#64) = get (get ASIF_M64_ATAN i) 1#32)
    128 h (by decide +kernel)

theorem atan_has {i : W} (h : i.toNat ≤ 128) :
    Lib.ASIF_M64_ATAN.chunk.Has 8 (up i * 16#64) ∧
      Lib.ASIF_M64_ATAN.chunk.Has 8 (up i * 16#64 + 8#64) := by
  have := In.of_nat32 (Nat.zero_le _) h
  constructor <;> num64_range

/-- The index with `min`. -/
theorem atanIndex_min (h : W64) :
    (bif BitVec.ult (h &&& 255#64) 128#64 then h &&& 255#64 else 128#64) = up (atanIndex h) := by
  rw [← up_lo_and_lit h 255 (by decide), show 128#64 = up 128#32 from rfl, Machine.up_ult]
  unfold atanIndex
  cases BitVec.ult (lo h &&& 255#32) 128#32 <;> rfl

theorem atan_unit {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_atan_unit Specs.asif_m64_atan_unit := by
  ptx_start asif_m64_atan_unit [] [h, l]
  have := In.of_finite (Places.FiniteDD.hi hp)
  extract_lets x1 x2 x3 x4 x5 x6 x7 x8
  refine ⟨by num64_range, ?_⟩
  have e : x7 = up (atanIndex x1) * 16#64 := by rw [← atanIndex_min]
  obtain ⟨t0, t1⟩ := atan_table (atanIndex_le x1)
  obtain ⟨u0, u1⟩ := atan_has (atanIndex_le x1)
  clear_value x7
  subst e
  refine ⟨by ptx_aligned, u0, by ptx_aligned, u1, ?_⟩
  have src : asif_m64_atan_unit ⟨h, l⟩ = atanUnit ⟨h, l⟩
    (get (get ASIF_M64_ATAN (atanIndex x1)) 0#32)
    (get (get ASIF_M64_ATAN (atanIndex x1)) 1#32) := rfl
  rw [src]
  generalize get (get ASIF_M64_ATAN (atanIndex x1)) 0#32 = u at t0 ⊢
  generalize get (get ASIF_M64_ATAN (atanIndex x1)) 1#32 = v at t1 ⊢
  unfold x8
  rw [t0, t1]
  simp +zetaDelta only [atanUnit, asif_m64_two_prod, asif_m64_fast_two_sum, asif_m64_dd_div]
  simp only [machine_simp, machine_float]

ptx_lift asif_m64_atan_leg

theorem atan_leg {W : World} : Fulfils W Lib.asif_m64_atan_leg Specs.asif_m64_atan_leg := by
  ptx_start asif_m64_atan_leg [] [v]
  simp only [asif_m64_atan_leg, asif_m64_two_prod, asif_m64_fast_two_sum, asif_m64_dd_sqrt]
  simp only [machine_simp, machine_float]

ptx_lift asif_m64_atan_half_turns

theorem atan_half_turns {W : World} :
    Fulfils W Lib.asif_m64_atan_half_turns Specs.asif_m64_atan_half_turns := by
  ptx_start asif_m64_atan_half_turns [] [h, l]
  simp only [asif_m64_atan_half_turns, asif_m64_two_prod, asif_m64_dd_mul]
  simp only [machine_simp, machine_float]

/-- The quarter turns in the module. -/
theorem turn_table {i : W} (h : i.toNat ≤ 3) :
    Lib.ASIF_M64_ATAN_TURN.chunk.get 8 (up i * 16#64) = get (get ASIF_M64_ATAN_TURN i) 0#32 ∧
      Lib.ASIF_M64_ATAN_TURN.chunk.get 8 (up i * 16#64 + 8#64) =
        get (get ASIF_M64_ATAN_TURN i) 1#32 :=
  index_cases (P := fun i =>
      Lib.ASIF_M64_ATAN_TURN.chunk.get 8 (up i * 16#64) = get (get ASIF_M64_ATAN_TURN i) 0#32 ∧
        Lib.ASIF_M64_ATAN_TURN.chunk.get 8 (up i * 16#64 + 8#64) =
          get (get ASIF_M64_ATAN_TURN i) 1#32)
    3 h (by decide +kernel)

theorem turn_has {i : W} (h : i.toNat ≤ 3) :
    Lib.ASIF_M64_ATAN_TURN.chunk.Has 8 (up i * 16#64) ∧
      Lib.ASIF_M64_ATAN_TURN.chunk.Has 8 (up i * 16#64 + 8#64) := by
  have := In.of_nat32 (Nat.zero_le _) h
  constructor <;> num64_range

/-- The index of the quarter turn if `x` is not less than `y`. -/
theorem quarter_flat (w : W64) : w &&& 3#64 = up (atanQuarter false (lo w)) := by
  unfold atanQuarter
  rw [show 2#32 * bit false + lo w = lo w from BitVec.zero_add _]
  exact (up_lo_and_lit w 3 (by decide)).symm

ptx_lift asif_m64_atan_core

theorem atan_core {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_atan_core Specs.asif_m64_atan_core := by
  ptx_start asif_m64_atan_core [atan_unit h] [yh, yl, xh, xl, left]
  have fin : Places.FiniteDD _ := hp
  clear hp
  rw [atan_core_eq]
  simp only [same_steep, quarter_steep, quarter_flat]
  unfold atanQuotient at fin ⊢
  cases s : dlt xh yh
  all_goals
    obtain ⟨t0, t1⟩ := turn_table (atanQuarter_le (dlt xh yh) (lo left))
    obtain ⟨u0, u1⟩ := turn_has (atanQuarter_le (dlt xh yh) (lo left))
    rw [s] at t0 t1 u0 u1
    simp only [branch_true, branch_false]
    generalize get (get ASIF_M64_ATAN_TURN _) 0#32 = a0 at t0 ⊢
    generalize get (get ASIF_M64_ATAN_TURN _) 1#32 = a1 at t1 ⊢
    generalize (bit _ == lo left) = b
    rw [s] at fin
    refine ⟨by simpa only [asif_m64_dd_div, machine_simp, machine_float] using fin,
      by ptx_aligned, u0, by ptx_aligned, u1, ?_⟩
    rw [t0, t1]
    cases b <;> simp only [atanTurn, asif_m64_dd_div, asif_m64_fast_two_sum, machine_simp,
      machine_float]

ptx_lift asif_m64_atan_word

theorem atan_word {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_atan_word Specs.asif_m64_atan_word := by
  ptx_start asif_m64_atan_word [atan_unit h] [v]
  have fin := wordQuotient_finite hp
  rw [atan_word_eq]
  unfold wordQuotient at fin ⊢
  cases c : dlt 0x3ff0000000000000#64 v
  all_goals
    simp only [branch_true, branch_false]
    rw [c] at fin
    refine ⟨by simpa only [asif_m64_dd_div, machine_simp, machine_float] using fin,
      by ptx_aligned, by ptx_aligned, ?_⟩
    simp only [atanTurn, asif_m64_dd_div, asif_m64_fast_two_sum, machine_simp, machine_float]

ptx_lift asif_m64_atanpi_tiny

theorem atanpi_tiny {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_atanpi_tiny Specs.asif_m64_atanpi_tiny := by
  ptx_start asif_m64_atanpi_tiny [normalize, dd_code h] [u]
  obtain ⟨h0, h1⟩ : 0 < u.toNat ∧ u.toNat < 0x7ff0000000000000 := hp
  obtain ⟨-, m1, e1, -⟩ := normalize_eq h0 h1
  have fin := Places.atanpi_tiny m1
  have t := tiny_exponent e1
  refine ⟨⟨h0, by omega⟩, ?_⟩
  simp only [asif_m64_atanpi_tiny, asif_m64_dd_mul_d, asif_m64_two_prod, i2d_word,
    machine_simp, machine_float] at fin t ⊢
  exact ⟨⟨fin.hi, fin.lo, t⟩, word_lt _⟩

ptx_lift asif_m64_atan2_near

theorem atan2_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above) :
    Fulfils W Lib.asif_m64_atan2_near Specs.asif_m64_atan2_near := by
  ptx_start asif_m64_atan2_near [] [m, d, k, left, c]
  obtain ⟨e, l⟩ := near_limit (atan2_near_eq m d (lo k) (lo left) c)
    (Math64.atan2_above_mono ..) hp
  extract_lets x1 x2 w3 w4 x5 w6
  rw [show w3 = _ from neg_x86 (lo k), show x5 = midArg c from midArg_ptx rfl,
    show w6 = _ from midBits_10_ptx rfl]
  exact ⟨e, l.symm⟩

ptx_lift asif_m64_atanpi_near

theorem atanpi_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_atanpi_above Specs.asif_m64_atanpi_above) :
    Fulfils W Lib.asif_m64_atanpi_near Specs.asif_m64_atanpi_near := by
  ptx_start asif_m64_atanpi_near [] [u, c]
  obtain ⟨e, l⟩ := near_limit (atanpi_near_eq u c) (Math64.atanpi_above_mono ..) hp
  extract_lets x1 x2 x3 x4 x5 x6 w7
  obtain ⟨a, b⟩ := atanpi_max u
  rw [show lo x5 - lo x2 = _ from a, show lo x5 - 0x433#32 = _ from b,
    show x6 = midArg c from midArg_ptx rfl, show w7 = _ from midBits_10_ptx rfl]
  exact ⟨e, l.symm⟩

end AsIf.GPU.PTX64.Machine64
