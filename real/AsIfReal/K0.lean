import AsIfReal.BesselKBelow
import AsIfReal.BesselKTail
import AsIf.MathCore.BesselKTinyAll
import AsIf.MathCore.K0All

/-!
**The C function `as_if_k0f_cr` rounds `K_0 x` correctly for every binary32 input.** The proof is that of `K0e.lean`, without the
factor `e^x`. From 102 on the values are below half of the least positive number.
-/

namespace AsIfReal.K0
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselK AsIf.K0 AsIfReal.BesselK
open AsIf.Atan (ult_t ult_f)
open AsIfReal.BesselI (flt_nat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem table_value : ∀ l ∈ ASIF_HARD_K0, Nearest (Y false 0 (real (at1 l 0#32))) (at1 l 1#32) := by
  intro l hl
  rw [← List.take_append_drop 16 ASIF_HARD_K0] at hl
  rcases List.mem_append.mp hl with h | h
  · rw [table_deep] at h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    have d := List.all_eq_true.mp deep_table c hc
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at d
    obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := d
    exact deep_entry false d1 d2 d3 d4
  · obtain ⟨⟨len, small⟩, ok⟩ := table_ok
    obtain ⟨p, hp, m⟩ := zip_mem len h
    have e := List.all_eq_true.mp ok _ m
    dsimp only at e
    have hi := small p hp
    exact entry_nearest (v := false) (by norm_num) (by rw [Bool.cond_false]; omega) e

/-- Below 2. -/
theorem main_low {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x40000000) (nt : a ∉ hardWords) :
    Nearest (Y false 0 (real a)) (AsIf.K0.main a) := by
  have s : flt a 0x40000000#32 = true := by rw [flt_nat (by omega) (by decide)]; exact decide_eq_true a1
  unfold AsIf.K0.main
  rw [s, cond_t]
  rcases Nat.lt_or_ge a.toNat 0x26800000 with d | d
  · have u2 : BitVec.ult a 0x32800000#32 = true := ult_t (by change _ < 0x32800000; omega)
    rw [u2, cond_t]
    exact deep_nearest false deep_clear deep_run a0 d (fun h => nt (deep_hard a h))
  obtain ⟨i, m, i2, m1, m2, w⟩ := find_cell false (a := a) (by omega) (by rw [Bool.cond_false]; omega)
  obtain ⟨w1, -, -⟩ := word_real i2 m1 m2
  obtain ⟨f1, f2, -⟩ := cell_facts false i i2
  rw [w] at w1
  have i3 : i < 408 := by
    have codes : ∀ i < 520, 408 ≤ i → 0x40000000 ≤ (cellS false i+96-cellG false i)*2^23 + cellLo false i := by decide +kernel
    rw [Bool.cond_false] at i2
    by_contra h
    have := codes i i2 (by omega)
    omega
  obtain ⟨-, -, -, -, s, g⟩ := low_same i i3
  rw [s, g] at w1
  rcases Nat.lt_or_ge i 192 with c | c
  · have u2 : BitVec.ult a 0x32800000#32 = true := ult_t (by change _ < 0x32800000; omega)
    rw [u2, cond_t]
    obtain ⟨V, N, e⟩ := tiny_plain a0 (by omega)
    have k := (tiny0_value a0 (by omega)).2.1
    exact below_nearest (code := fun a => fadd (tiny0 a).hi (tiny0 a).lo) (fun _ _ => deepF_sound) i3 (lowClears_at i (by omega) i3)
      (deepRuns_at i (by omega) c) m1 m2 w nt N (by
        rw [show kapNear false i = 15 by unfold kapNear; rw [blt_true c, Bool.cond_true, Bool.cond_false], Y_plain]
        exact e.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)))
  · have u2 : BitVec.ult a 0x32800000#32 = false := ult_f (by change 0x32800000 ≤ _; omega)
    rw [u2, cond_f]
    obtain ⟨V, N, e⟩ := (zone_value c i3 m1 m2 w).1
    exact below_nearest (code := fun a => fadd (near0 a).hi (near0 a).lo) (fun _ _ => nearF_sound) i3 (lowClears_at i (by omega) i3)
      (nearRuns_at i c i3) m1 m2 w nt N e

theorem positive {x : BitVec 32} (lo : 0 < x.toNat) (hi : x.toNat < 0x7f800000) : Nearest (Y false 0 (real x)) (as_if_k0f_cr x) := by
  rcases Nat.lt_or_ge x.toNat 0x42cc0000 with top | top
  · rcases eq_main lo top with ⟨l, hl, e, r⟩ | ⟨nt, r⟩
    · rw [r, e]; exact table_value l hl
    rw [r]
    rcases Nat.lt_or_ge x.toNat 0x40000000 with c | c
    · exact main_low lo c nt
    · have s : flt x 0x40000000#32 = false := by
        rw [flt_nat (by omega) (by decide)]; exact decide_eq_false (by change ¬ x.toNat < 0x40000000; omega)
      unfold AsIf.K0.main
      rw [s, cond_f]
      exact far_nearest (by norm_num) farClears_at farRuns_at c top nt
  · rw [eq_zero top (by omega)]
    refine zero_nearest (by norm_num) ?_
    have := (BesselI.real_ge (a := x) (by omega) (c := 0x42cc0000) (v := 102) (by decide +kernel)).mp top
    exact_mod_cast this

end AsIfReal.K0

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane

set_option maxRecDepth 10000

/-- **`as_if_k0f_cr` is correctly rounded.** For every finite `x > 0`, subnormal numbers included, the result is the binary32
number nearest to `K_0 x`, ties to even. Here `besselK 0 x = ∫ t in 0..∞, e^(-x*cosh t)`. -/
theorem k0f_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : Nearest (besselK 0 (real x)) (as_if_k0f_cr x) := by
  obtain ⟨lo, hi⟩ := BesselK.positive_word fx pos
  have h := K0.positive lo hi
  rwa [BesselK.Y_plain] at h

/-- The remaining inputs. Zeros of either sign give `+inf`, `+inf` gives `+0`, negative numbers and `-inf` give the NaN
`0x7fc00000`, and so do the NaNs. -/
theorem k0f_special : as_if_k0f_cr 0#32 = 0x7f800000#32 ∧ as_if_k0f_cr 0x80000000#32 = 0x7f800000#32 ∧
    as_if_k0f_cr 0x7f800000#32 = 0#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_k0f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_k0f_cr x = 0x7fc00000#32 :=
  ⟨(BesselK.zeros_of AsIf.K0.shape).1, (BesselK.zeros_of AsIf.K0.shape).2, AsIf.K0.eq_zero (by decide) (by decide),
    fun _ h1 h2 => AsIf.K0.eq_neg h1 h2, fun _ h => by rw [AsIf.K0.eq_nan h]; exact BesselK.nan_sum h⟩

end AsIfReal
