import AsIfReal.BesselKFirst
import AsIfReal.BesselKTail
import AsIf.MathCore.BesselKRecip
import AsIf.MathCore.K1eAll

/-!
**The C function `as_if_k1ef_cr` rounds `e^x*K_1 x` correctly for every binary32 input.**

`K_1` is the integral `besselK 1`. The code returns `1/x` or `1/x + 1` below `2^-27`. The error is known from the series below 2 and
from the asymptotic polynomials above. The kernel shows that no value is that close to a rounding midpoint, except at listed
inputs, where it runs the code.
-/

namespace AsIfReal.K1e
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselK AsIf.K1e AsIfReal.BesselK
open AsIf.Atan (ult_t ult_f ule_t ule_f)
open AsIfReal.BesselI (flt_nat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem table_value : ∀ l ∈ ASIF_HARD_K1E, Nearest (Y true 1 (real (at1 l 0#32))) (at1 l 1#32) := by
  intro l h
  obtain ⟨⟨len, small⟩, ok⟩ := table_ok
  obtain ⟨p, hp, m⟩ := zip_mem len h
  have e := List.all_eq_true.mp ok _ m
  dsimp only at e
  exact entry_nearest (v := true) (by norm_num) (small p hp) e

/-- Below 2. -/
theorem main_low {a : BitVec 32} (a0 : 0x200000 < a.toNat) (a1 : a.toNat < 0x40000000) (nt : a ∉ hardWords) :
    Nearest (Y true 1 (real a)) (AsIf.K1e.main a) := by
  have s : flt a 0x40000000#32 = true := by rw [flt_nat (by omega) (by decide)]; exact decide_eq_true a1
  unfold AsIf.K1e.main
  rw [s, cond_t]
  rcases Nat.lt_or_ge a.toNat 0x26800000 with d | d
  · have u1 : BitVec.ult a 0x32000000#32 = true := ult_t (by change _ < 0x32000000; omega)
    have u2 : BitVec.ule 0x26800000#32 a = false := ule_f (by change _ < 0x26800000; omega)
    rw [u1, u2, cond_t, cond_f]
    exact recip_nearest true recip_clears recip_runs a0 d
  obtain ⟨i, m, i2, m1, m2, w⟩ := find_cell true (a := a) (by omega) (by rw [Bool.cond_true]; omega)
  obtain ⟨w1, -, -⟩ := word_real i2 m1 m2
  obtain ⟨f1, f2, -⟩ := cell_facts true i i2
  rw [w] at w1
  change a.toNat = (i/8+96-20)*2^23+m at w1
  have i3 : i < 408 := by omega
  obtain ⟨k1, k2⟩ := kap_bounds true i i3 (by rw [Bool.cond_true]; omega)
  have C := lowClears_at i (by omega) i3
  rcases Nat.lt_or_ge i 184 with c | c
  · have u1 : BitVec.ult a 0x32000000#32 = true := ult_t (by change _ < 0x32000000; omega)
    have u2 : BitVec.ule 0x26800000#32 a = true := ule_t (by change 0x26800000 ≤ _; omega)
    rw [u1, u2, cond_t, cond_t]
    obtain ⟨V, N, e⟩ := one_value d (by omega)
    have κ : kapRise true i = 10 := by unfold kapRise; rw [Bool.cond_true, blt_true c, Bool.cond_true]
    exact cell_nearest (code := recipOne) (fun _ _ => recipOneF_sound) (by norm_num) i2 k1 k2 C (oneRuns_at i (by omega) c) m1 m2 w nt N
      (by rw [κ]; exact e)
  have u1 : BitVec.ult a 0x32000000#32 = false := ult_f (by change 0x32000000 ≤ _; omega)
  rw [u1, cond_f]
  obtain ⟨s1, s2, s3, s4, -, -⟩ := low_same i i3
  obtain ⟨-, near, join⟩ := rise_value c i3 (s3 ▸ m1) (s4 ▸ m2) (a := a) (by rw [← w]; unfold cellWord; rw [s1, s2])
  rcases Nat.lt_or_ge i 192 with c' | c'
  · have u2 : BitVec.ult a 0x32800000#32 = true := ult_t (by change _ < 0x32800000; omega)
    rw [u2, cond_t]
    obtain ⟨V, N, e⟩ := join c'
    exact cell_nearest (code := fun a => nearOne (near1 a) a) (fun _ _ => riseOneF_sound) (by norm_num) i2 k1 k2 C (joinRuns_at i c c')
      m1 m2 w nt N e
  · have u2 : BitVec.ult a 0x32800000#32 = false := ult_f (by change 0x32800000 ≤ _; omega)
    rw [u2, cond_f]
    obtain ⟨V, N, e⟩ := near c'
    exact cell_nearest (code := fun a => nearOut (near1 a) a) (fun _ _ => riseOutF_sound) (by norm_num) i2 k1 k2 C (nearRuns_at i c' i3)
      m1 m2 w nt N e

theorem positive {x : BitVec 32} (lo : 0 < x.toNat) (hi : x.toNat < 0x7f800000) : Nearest (Y true 1 (real x)) (as_if_k1ef_cr x) := by
  rcases Nat.lt_or_ge 0x200000 x.toNat with b | b
  · rcases eq_main b hi with ⟨l, hl, e, r⟩ | ⟨nt, r⟩
    · rw [r, e]; exact table_value l hl
    rw [r]
    rcases Nat.lt_or_ge x.toNat 0x40000000 with c | c
    · exact main_low b c nt
    · have s : flt x 0x40000000#32 = false := by
        rw [flt_nat (by omega) (by decide)]; exact decide_eq_false (by change ¬ x.toNat < 0x40000000; omega)
      unfold AsIf.K1e.main
      rw [s, cond_f]
      exact wide_nearest (by norm_num) wideClears_at wideRuns_at tailRuns_at c hi nt (fun _ e => nt (by rw [e]; decide +kernel))
  · rw [eq_top b]
    exact top_nearest true (lt_of_lt_of_le (by positivity) (word_low lo (by omega))) (first_top b)

end AsIfReal.K1e

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane

set_option maxRecDepth 10000

/-- **`as_if_k1ef_cr` is correctly rounded.** For every finite `x > 0`, subnormal numbers included, the result is the binary32
number nearest to `e^x*K_1 x`, ties to even, and `+inf` where the value overflows. Here
`besselK 1 x = ∫ t in 0..∞, e^(-x*cosh t)*cosh t`. -/
theorem k1ef_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : Nearest (exp (real x)*besselK 1 (real x)) (as_if_k1ef_cr x) := by
  obtain ⟨lo, hi⟩ := BesselK.positive_word fx pos
  have h := K1e.positive lo hi
  rwa [BesselK.Y_scaled] at h

/-- The remaining inputs. Zeros of either sign give `+inf`, `+inf` gives `+0`, negative numbers and `-inf` give the NaN
`0x7fc00000`, and so do the NaNs. -/
theorem k1ef_special : as_if_k1ef_cr 0#32 = 0x7f800000#32 ∧ as_if_k1ef_cr 0x80000000#32 = 0x7f800000#32 ∧
    as_if_k1ef_cr 0x7f800000#32 = 0#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_k1ef_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_k1ef_cr x = 0x7fc00000#32 :=
  ⟨AsIf.K1e.eq_top (by decide), AsIf.K1e.eq_neg_zero, AsIf.K1e.eq_inf, fun _ h1 h2 => AsIf.K1e.eq_neg h1 h2,
    fun _ h => by rw [AsIf.K1e.eq_nan h]; exact BesselK.nan_sum h⟩

end AsIfReal
