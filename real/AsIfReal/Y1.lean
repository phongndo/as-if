import AsIfReal.BesselYFar
import AsIfReal.BesselJTop
import AsIfReal.BesselYTiny
import AsIfReal.Y1High
import AsIf.MathCore.Y1All

/-!
**The C function `as_if_y1f_cr` rounds the Bessel function `Y_1` correctly for every positive binary32 input.**
`besselY` is defined in `BesselY.lean` by its power series with the logarithm (DLMF 10.8.1), and `besselY_equation` is its differential
equation.
-/

namespace AsIfReal.Y1
open Real
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.BesselY AsIf.Y1 Softsign AsIfReal.Erf AsIfReal.BesselJ
open AsIfReal.BesselY

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The code below 8 -/

theorem low_case {z : Low} {X : ℚ} (hz : z.ok 1 TJ TR = true) {p : Part} (ok : p.low1 z X = true) {x : W} (lo : p.lo ≤ x.toNat) (hi : x.toNat < p.hi)
    (fx : finite x) (range : |2^p.C.s*real x - p.C.t| ≤ 1) :
    Near p.C.loc (besselY 1) ∧ main x = fadd (part p.r x).hi (part p.r x).lo ∧ Fine p (part p.r x) (real x) (besselY 1 (real x)) := by
  have pl := ok
  simp only [Part.low1, Bool.and_eq_true] at pl
  obtain ⟨r, l, u, -, -, N⟩ := place_facts pl.1.1.1.1.1
  rw [r]
  exact ⟨N, main0 (by omega) (by omega), low1_part ok hz (by decide) (by decide) (by decide) (by decide) fx lo hi range⟩

theorem part_fine : ∀ p ∈ AsIf.Y1.parts, ∀ {x : W}, p.lo ≤ x.toNat → x.toNat < p.hi → finite x → |2^p.C.s*real x - p.C.t| ≤ 1 →
    Near p.C.loc (besselY 1) ∧ main x = fadd (part p.r x).hi (part p.r x).lo ∧ Fine p (part p.r x) (real x) (besselY 1 (real x)) := by
  intro p hp x lo hi fx range
  unfold AsIf.Y1.parts at hp
  simp only [List.mem_append] at hp
  rcases hp with hp | hp | hp | hp | hp
  · exact low_case lowd_ok (List.all_eq_true.mp lowsd_ok p hp) lo hi fx range
  · exact low_case lowc_ok (List.all_eq_true.mp lowsc_ok p hp) lo hi fx range
  · exact low_case lowb_ok (List.all_eq_true.mp lowsb_ok p hp) lo hi fx range
  · exact low_case lowa_ok (List.all_eq_true.mp lowsa_ok p hp) lo hi fx range
  · exact high_fine p hp lo hi range

theorem below {x : W} (lo : 0x32800000 ≤ x.toNat) (hi : x.toNat < 0x41000000) (tab : ∀ l ∈ ASIF_HARD_Y1, l.getD 0 0 ≠ x) :
    Rounds (besselY 1 (real x)) (main x) := by
  by_cases t : ∃ l ∈ ties, l.getD 0 0 = x
  · obtain ⟨l, hl, rfl⟩ := t
    obtain ⟨p, hp, b1, b2, b3, q⟩ := tiesOk_spec ties_ok hl
    obtain ⟨-, e, -⟩ := part_fine p hp b1 b2 (by unfold finite; rw [F_sign, F_inf]; omega) (tie_range b3)
    obtain ⟨_, _, d, k⟩ := run_sound p.r q
    rw [e, tie_word d k]
    obtain ⟨C, h⟩ := entriesOk_spec ties_entries l hl hi
    exact BesselY.hard_rounds h
  obtain ⟨zs, a, e, ok, l1, l2, top, sub⟩ := zones_cover lo hi fun l hl q => t ⟨l, hl, BitVec.eq_of_toNat_eq q⟩
  obtain ⟨i, z, hz, m, m1, m2, r, fx, w, nat⟩ := BesselY.zone_place ok l1 l2 top
  obtain ⟨p, hp, ⟨c1, c2⟩, l, O⟩ := all_good z (sub z (List.mem_of_getElem? hz))
  have range := zone_range O m1 m2
  rw [← r] at range
  unfold Zone.at at c1 c2 nat
  obtain ⟨N, e, F⟩ := part_fine p hp (x := x) (by omega) (by omega) fx range
  rw [e]
  refine part_rounds N O m1 m2 r w F (fun k h => run_sound p.r h) fun l hl q => ?_
  rcases List.mem_append.mp hl with hl | hl
  · exact t ⟨l, hl, q⟩
  · exact tab l hl q

/-! ### From 8 on -/

/-- The form that the sweeps use. -/
theorem far1 : ∀ x, 8 ≤ x → |√(π*x)*besselY 1 x - sgn true true*lin (true == true) (amps p1A p1B x) (amps q1A q1B x) (cos x) (sin x)| ≤ 1/2^76 :=
  fun x hx => by
    change |√(π*x)*besselY 1 x - -1*lin true _ _ _ _| ≤ _
    have h := Y1_far hx
    rw [← abs_neg] at h
    refine le_of_eq_of_le ?_ h
    congr 1; ring

/-- What the slabs say about each input. -/
theorem seen {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) : Seen (true == true) (AsIf.BesselJ.cut e ds1) (Run.deepN true 1 hardsFar e) e M := by
  obtain ⟨p, hp, i, hi, rfl⟩ : ∃ p < 32, ∃ i < 2^18, M = 2^23+2^18*p+i := ⟨(M-2^23)/2^18, by omega, (M-2^23)%2^18, by omega, by omega⟩
  obtain ⟨K, K0, c⟩ := AsIf.Y1.swept e he p hp
  obtain ⟨V, hV, h⟩ := slab_ok true (sums1 e he) he hp (c _ (Nat.mod_lt (2^23+2^18*p+i) K0)) (List.mem_singleton_self p) i hi
  exact ⟨V, hV, h.imp id share_one⟩

/-! ### Every positive input -/

theorem positive {x : W} (h0 : 0 < x.toNat) (h1 : x.toNat < 0x7f800000) : Rounds (besselY 1 (real x)) (as_if_y1f_cr x) := by
  rcases eq_main h0 h1 with ⟨l, hl, e, r⟩ | ⟨n, r⟩
  · rw [r, e]
    change Rounds (besselY 1 (real (l.getD 0 0))) (l.getD 1 0)
    rcases Nat.lt_or_ge (l.getD 0 0).toNat 0x41000000 with c | c
    · obtain ⟨C, h⟩ := entriesOk_spec entries_ok l hl c
      exact BesselY.hard_rounds h
    · exact hardOk_rounds exact_ok1 far1 hard_far hl c
  · rw [r]
    have tab : ∀ l ∈ ASIF_HARD_Y1, l.getD 0 0 ≠ x := fun l hl e => n (List.mem_map.mpr ⟨l, hl, e⟩)
    rcases Nat.lt_or_ge x.toNat 0x32800000 with c | c
    · rw [main_tiny c]; exact tiny_rounds h0 c
    rcases Nat.lt_or_ge x.toNat 0x41000000 with d | d
    · exact below c d tab
    rw [main_far d]
    by_cases t : ∃ l ∈ farTies, l.getD 0 0 = x
    · obtain ⟨l, hl, rfl⟩ := t
      rw [farTies_code l hl]
      exact hardOk_rounds exact_ok1 far1 farTies_exact hl d
    · exact far_one far1 (fun e he M h0 h1 => seen he h0 h1) d h1 fun l hl q => (List.mem_append.mp hl).elim (fun h => t ⟨l, h, q⟩) (fun h => tab l h q)

end AsIfReal.Y1

namespace AsIfReal
open Real AsIf AsIf.MathCore AsIf.EFT.Lane

set_option maxRecDepth 10000

/-- **`y1f` is correctly rounded.** For every finite `x > 0`, subnormal numbers included, the result is a rounding of `Y_1 x` in the
sense of `Rounds`: the nearest binary32 number, ties to even, with the sign of the exact value. For the smallest inputs that is `-inf`,
because `Y_1 x` is below the range of binary32 there. `Y_1` has no zero at a binary32 number. -/
theorem y1f_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : Rounds (besselY 1 (real x)) (as_if_y1f_cr x) := by
  obtain ⟨lo, hi⟩ := BesselY.positive_word fx pos
  exact Y1.positive lo hi

/-- The remaining inputs. Zeros of either sign give `-inf`, `+inf` gives `+0`, negative numbers and `-inf` give the NaN `0x7fc00000`, and
so do the NaNs. -/
theorem y1f_special : as_if_y1f_cr 0#32 = 0xff800000#32 ∧ as_if_y1f_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_y1f_cr 0x7f800000#32 = 0#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_y1f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_y1f_cr x = 0x7fc00000#32 :=
  ⟨AsIf.Y1.eq_zero (by decide), AsIf.Y1.eq_zero (by decide), AsIf.Y1.eq_inf, fun _ h1 h2 => AsIf.Y1.eq_nan (by omega) (by omega),
    fun x h => AsIf.Y1.eq_nan (by have := Nat.mod_le x.toNat (2^31); omega) (by omega)⟩

end AsIfReal
