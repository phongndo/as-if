import AsIfReal.BesselKBelow
import AsIfReal.BesselKTail
import AsIf.MathCore.BesselKTinyAll
import AsIf.MathCore.K0eAll

/-!
**The C function `as_if_k0ef_cr` rounds `e^x*K_0 x` correctly for every binary32 input.**

`K_0` is the integral `besselK 0`. The error of the code is known from the series below 2 and from the asymptotic
polynomials above. The kernel shows that no value is that close to a rounding midpoint, except at listed inputs, where it runs
the code.
-/

namespace AsIfReal.K0e
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.BesselK AsIf.K0e AsIfReal.BesselK
open AsIf.Atan (ult_t ult_f)
open AsIfReal.BesselI (flt_nat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem table_value : ∀ l ∈ ASIF_HARD_K0E, Nearest (Y true 0 (real (at1 l 0#32))) (at1 l 1#32) := by
  intro l hl
  rw [← List.take_append_drop 16 ASIF_HARD_K0E] at hl
  rcases List.mem_append.mp hl with h | h
  · rw [table_deep] at h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    have d := List.all_eq_true.mp deep_table c hc
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at d
    obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := d
    exact deep_entry true d1 d2 d3 d4
  · obtain ⟨⟨len, small⟩, ok⟩ := table_ok
    obtain ⟨p, hp, m⟩ := zip_mem len h
    have e := List.all_eq_true.mp ok _ m
    dsimp only at e
    exact entry_nearest (v := true) (by norm_num) (small p hp) e

theorem kap_tiny {v : Bool} {i : ℕ} (h : i < 192) : kapNear v i = cond v 18 15 := by
  unfold kapNear; rw [blt_true h, Bool.cond_true]

/-- Below 2. -/
theorem main_low {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x40000000) (nt : a ∉ hardWords) :
    Nearest (Y true 0 (real a)) (AsIf.K0e.main a) := by
  have s : flt a 0x40000000#32 = true := by rw [flt_nat (by omega) (by decide)]; exact decide_eq_true a1
  unfold AsIf.K0e.main
  rw [s, cond_t]
  rcases Nat.lt_or_ge a.toNat 0x26800000 with d | d
  · have u1 : BitVec.ult a 0x28000000#32 = true := ult_t (by change _ < 0x28000000; omega)
    have u2 : BitVec.ult a 0x32800000#32 = true := ult_t (by change _ < 0x32800000; omega)
    rw [u1, u2, cond_t, cond_t]
    exact deep_nearest true deep_clear deep_run a0 d (fun h => nt (deep_hard a h))
  obtain ⟨i, m, i2, m1, m2, w⟩ := find_cell true (a := a) (by omega) (by rw [Bool.cond_true]; omega)
  obtain ⟨w1, -, -⟩ := word_real i2 m1 m2
  obtain ⟨f1, f2, -⟩ := cell_facts true i i2
  rw [w] at w1
  change a.toNat = (i/8+96-20)*2^23+m at w1
  have i3 : i < 408 := by omega
  rcases Nat.lt_or_ge i 192 with c | c
  · have u2 : BitVec.ult a 0x32800000#32 = true := ult_t (by change _ < 0x32800000; omega)
    rcases Nat.lt_or_ge i 24 with c' | c'
    · have u1 : BitVec.ult a 0x28000000#32 = true := ult_t (by change _ < 0x28000000; omega)
      rw [u1, u2, cond_t, cond_t]
      obtain ⟨V, N, e⟩ := (tiny_scaled a0).1 (by omega)
      exact below_nearest (code := fun a => fadd (tiny0 a).hi (tiny0 a).lo) (fun _ _ => deepF_sound) i3 (lowClears_at i (by omega) i3)
        (deepRuns_at i (by omega) c') m1 m2 w nt N (by
          rw [kap_tiny c, Y_scaled]; exact e.trans (le_of_eq (by norm_num)))
    · have u1 : BitVec.ult a 0x28000000#32 = false := ult_f (by change 0x28000000 ≤ _; omega)
      rw [u1, u2, cond_f, cond_t, cond_t]
      obtain ⟨V, N, e⟩ := (tiny_scaled a0).2 (by omega)
      exact below_nearest (code := fun a => tinyOut (tiny0 a) a) (fun _ _ => tinyOutF_sound) i3 (lowClears_at i (by omega) i3)
        (midRuns_at i c' c) m1 m2 w nt N (by
          rw [kap_tiny c, Y_scaled]; exact e.trans (le_of_eq (by norm_num)))
  · have u1 : BitVec.ult a 0x28000000#32 = false := ult_f (by change 0x28000000 ≤ _; omega)
    have u2 : BitVec.ult a 0x32800000#32 = false := ult_f (by change 0x32800000 ≤ _; omega)
    rw [u1, u2, cond_f, cond_f, cond_f]
    obtain ⟨s1, s2, s3, s4, -, -⟩ := low_same i i3
    obtain ⟨V, N, e⟩ := (zone_value c i3 (s3 ▸ m1) (s4 ▸ m2) (a := a) (by rw [← w]; unfold cellWord; rw [s1, s2])).2
    exact below_nearest (code := fun a => nearOut (near0 a) a) (fun _ _ => nearF_sound) i3 (lowClears_at i (by omega) i3)
      (nearRuns_at i c i3) m1 m2 w nt N e

theorem positive {x : BitVec 32} (lo : 0 < x.toNat) (hi : x.toNat < 0x7f800000) : Nearest (Y true 0 (real x)) (as_if_k0ef_cr x) := by
  rcases eq_main lo hi with ⟨l, hl, e, r⟩ | ⟨nt, r⟩
  · rw [r, e]; exact table_value l hl
  rw [r]
  rcases Nat.lt_or_ge x.toNat 0x40000000 with c | c
  · exact main_low lo c nt
  · have s : flt x 0x40000000#32 = false := by
      rw [flt_nat (by omega) (by decide)]; exact decide_eq_false (by change ¬ x.toNat < 0x40000000; omega)
    unfold AsIf.K0e.main
    rw [s, cond_f]
    exact wide_nearest (by norm_num) wideClears_at wideRuns_at tailRuns_at c hi nt (fun h => absurd h (by norm_num))

end AsIfReal.K0e

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane

set_option maxRecDepth 10000

/-- **`as_if_k0ef_cr` is correctly rounded.** For every finite `x > 0`, subnormal numbers included, the result is the binary32
number nearest to `e^x*K_0 x`, ties to even. Here `besselK 0 x = ∫ t in 0..∞, e^(-x*cosh t)`. -/
theorem k0ef_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : Nearest (exp (real x)*besselK 0 (real x)) (as_if_k0ef_cr x) := by
  obtain ⟨lo, hi⟩ := BesselK.positive_word fx pos
  have h := K0e.positive lo hi
  rwa [BesselK.Y_scaled] at h

/-- The remaining inputs. Zeros of either sign give `+inf`, `+inf` gives `+0`, negative numbers and `-inf` give the NaN
`0x7fc00000`, and so do the NaNs. -/
theorem k0ef_special : as_if_k0ef_cr 0#32 = 0x7f800000#32 ∧ as_if_k0ef_cr 0x80000000#32 = 0x7f800000#32 ∧
    as_if_k0ef_cr 0x7f800000#32 = 0#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_k0ef_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_k0ef_cr x = 0x7fc00000#32 :=
  ⟨(BesselK.zeros_of AsIf.K0e.shape).1, (BesselK.zeros_of AsIf.K0e.shape).2, BesselK.inf_of AsIf.K0e.shape,
    fun _ h1 h2 => AsIf.K0e.eq_neg h1 h2, fun _ h => by rw [AsIf.K0e.eq_nan h]; exact BesselK.nan_sum h⟩

end AsIfReal
