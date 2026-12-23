import AsIfReal.BesselKFirst
import AsIfReal.BesselKTail
import AsIf.MathCore.BesselKRecip
import AsIf.MathCore.K1All

/-!
**The C function `as_if_k1f_cr` rounds `K_1 x` correctly for every binary32 input.**

`K_1` is the integral `besselK 1`. The code returns `1/x` below `2^-27`. The error is known from the series below 2 and from the
asymptotic polynomials above. The kernel shows that no value is that close to a rounding midpoint, except at listed inputs,
where it runs the code.
-/

namespace AsIfReal.K1
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselK AsIf.K1 AsIfReal.BesselK
open AsIf.Atan (ult_t ult_f)
open AsIfReal.BesselI (flt_nat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem table_value : ∀ l ∈ ASIF_HARD_K1, Nearest (Y false 1 (real (at1 l 0#32))) (at1 l 1#32) := by
  intro l h
  obtain ⟨⟨len, small⟩, ok⟩ := table_ok
  obtain ⟨p, hp, m⟩ := zip_mem len h
  have e := List.all_eq_true.mp ok _ m
  dsimp only at e
  have hi := small p hp
  exact entry_nearest (v := false) (by norm_num) (by rw [Bool.cond_false]; omega) e

/-- Below 2. -/
theorem main_low {a : BitVec 32} (a0 : 0x200000 < a.toNat) (a1 : a.toNat < 0x40000000) (nt : a ∉ hardWords) :
    Nearest (Y false 1 (real a)) (AsIf.K1.main a) := by
  have s : flt a 0x40000000#32 = true := by rw [flt_nat (by omega) (by decide)]; exact decide_eq_true a1
  unfold AsIf.K1.main
  rw [s, cond_t]
  rcases Nat.lt_or_ge a.toNat 0x32000000 with d | d
  · have u1 : BitVec.ult a 0x32000000#32 = true := ult_t (by change _ < 0x32000000; omega)
    rw [u1, cond_t]
    exact recip_nearest false recip_clears recip_runs a0 d
  have u1 : BitVec.ult a 0x32000000#32 = false := ult_f (by change 0x32000000 ≤ _; omega)
  rw [u1, cond_f]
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
  have c : 184 ≤ i := by omega
  obtain ⟨k1, k2⟩ := kap_bounds false i i3 c
  obtain ⟨V, N, e⟩ := (rise_value c i3 m1 m2 w).1
  exact cell_nearest (code := fun a => fadd (near1 a).hi (near1 a).lo) (fun _ _ => riseF_sound) (by norm_num) i2 k1 k2 (lowClears_at i c i3)
    (nearRuns_at i c i3) m1 m2 w nt N e

theorem positive {x : BitVec 32} (lo : 0 < x.toNat) (hi : x.toNat < 0x7f800000) : Nearest (Y false 1 (real x)) (as_if_k1f_cr x) := by
  rcases Nat.lt_or_ge x.toNat 0x42cc0000 with top | top
  · rcases Nat.lt_or_ge 0x200000 x.toNat with b | b
    · rcases eq_main b top with ⟨l, hl, e, r⟩ | ⟨nt, r⟩
      · rw [r, e]; exact table_value l hl
      rw [r]
      rcases Nat.lt_or_ge x.toNat 0x40000000 with c | c
      · exact main_low b c nt
      · have s : flt x 0x40000000#32 = false := by
          rw [flt_nat (by omega) (by decide)]; exact decide_eq_false (by change ¬ x.toNat < 0x40000000; omega)
        unfold AsIf.K1.main
        rw [s, cond_f]
        exact far_nearest (by norm_num) farClears_at farRuns_at c top nt
    · rw [eq_top b]
      exact top_nearest false (lt_of_lt_of_le (by positivity) (word_low lo (by omega))) (first_top b)
  · rw [eq_zero top (by omega)]
    refine zero_nearest (by norm_num) ?_
    have := (BesselI.real_ge (a := x) (by omega) (c := 0x42cc0000) (v := 102) (by decide +kernel)).mp top
    exact_mod_cast this

end AsIfReal.K1

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane

set_option maxRecDepth 10000

/-- **`as_if_k1f_cr` is correctly rounded.** For every finite `x > 0`, subnormal numbers included, the result is the binary32
number nearest to `K_1 x`, ties to even, and `+inf` where the value overflows. Here
`besselK 1 x = ∫ t in 0..∞, e^(-x*cosh t)*cosh t`. -/
theorem k1f_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : Nearest (besselK 1 (real x)) (as_if_k1f_cr x) := by
  obtain ⟨lo, hi⟩ := BesselK.positive_word fx pos
  have h := K1.positive lo hi
  rwa [BesselK.Y_plain] at h

/-- The remaining inputs. Zeros of either sign give `+inf`, `+inf` gives `+0`, negative numbers and `-inf` give the NaN
`0x7fc00000`, and so do the NaNs. -/
theorem k1f_special : as_if_k1f_cr 0#32 = 0x7f800000#32 ∧ as_if_k1f_cr 0x80000000#32 = 0x7f800000#32 ∧
    as_if_k1f_cr 0x7f800000#32 = 0#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_k1f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_k1f_cr x = 0x7fc00000#32 :=
  ⟨AsIf.K1.eq_top (by decide), AsIf.K1.eq_neg_zero, AsIf.K1.eq_zero (by decide) (by decide), fun _ h1 h2 => AsIf.K1.eq_neg h1 h2,
    fun _ h => by rw [AsIf.K1.eq_nan h]; exact BesselK.nan_sum h⟩

end AsIfReal
