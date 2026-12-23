import AsIfReal.BesselJTop
import AsIfReal.BesselYFar
import AsIfReal.J0Tiny
import AsIf.MathCore.J0All
import AsIf.MathCore.J0Tiny

/-!
**The C function `as_if_j0f_cr` rounds the Bessel function `J_0` correctly for every binary32 input.**
`besselJ` is defined in `BesselJ.lean` by its power series, and `besselJ_equation` is its differential equation.
-/

namespace AsIfReal.J0
open Real
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.J0 Softsign AsIfReal.Erf AsIfReal.BesselJ
open AsIfReal.BesselI (code_parts rat_le)
open AsIf.Atan (mag mag_toNat ult_t ult_f ule_t ule_f)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The code below 8 -/

theorem words : real 0x40000000#32 = 2 ∧ real 0x40866666#32 = 8808038/2^21 ∧ real 0x41000000#32 = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x40866666#32 = 8808038*2^128 by decide +kernel]; norm_num
  · unfold real; rw [show val 0x41000000#32 = 2^152 by decide +kernel]; norm_num

/-- The code of the segment `s` against the exact function. -/
theorem part_near : ∀ (s : ℕ) {x : W}, [956301312, 1073741825, 1082549863, 1090519040].getD s (2^32) ≤ x.toNat →
    x.toNat < [956301312, 1073741825, 1082549863, 1090519040].getD (s+1) 0 → finite x →
    main x = fadd (part s x).hi (part s x).lo ∧ 1 ≤ (seg s).a ∧ finite (part s x).hi ∧ finite (part s x).lo ∧
      |dv (part s x) - besselJ 0 (real x)| ≤ (((seg s).a:ℝ) - 1)/2^60 + (seg s).b*|real x - ((seg s).z:ℝ)/2^149|/2^48
  | 0, x, lo, hi, fx => by
    change 956301312 ≤ x.toNat at lo
    change x.toNat < 1073741825 at hi
    have x0 : 0 ≤ real x := by rw [Atan.real_of_code (by omega)]; positivity
    have x2 : real x ≤ 2 := words.1 ▸ word_le (b := 0x40000000#32) (by change _ ≤ 1073741824; omega) (by decide)
    obtain ⟨F, e⟩ := evenOf_near square_ok (by omega) (by decide) (by decide) fx x0 x2
    refine ⟨by unfold main; rw [ule_t (by change _ ≤ 1073741824; omega), cond_t], by decide, F.hi, F.lo, ?_⟩
    change |dv (evenOf T0 x) - besselJ 0 (real x)| ≤ (((87474:ℕ):ℝ) - 1)/2^60 + ((0:ℕ):ℝ)*|real x - ((0:ℕ):ℝ)/2^149|/2^48
    rw [pow_zero, div_one, show BesselI.F 0 (-(real x^2/4)) = besselJ 0 (real x) by rw [besselJ_eq, pow_zero, one_mul]] at e
    refine e.trans ?_
    push_cast
    rw [zero_mul, zero_div, add_zero]
    norm_num
  | 1, x, lo, hi, fx => by
    change 1073741825 ≤ x.toNat at lo
    change x.toNat < 1082549863 at hi
    have x2 : 2 ≤ real x := words.1 ▸ word_le (a := 0x40000000#32) (by change 1073741824 ≤ _; omega) (by omega)
    have x4 : real x ≤ 8808038/2^21 := words.2.1 ▸ word_le (b := 0x40866666#32) (by change _ ≤ 1082549862; omega) (by decide)
    obtain ⟨g, m, g1, g2, -, -, -, eg, -, r, -⟩ := code_parts (a := x) (by omega) (by omega)
    have g22 : g ≤ 22 := by omega
    refine ⟨by unfold main; rw [ule_f (by change 1073741824 < _; omega), cond_f, ule_t (by change _ ≤ 1082549862; omega), cond_t], by decide, ?_⟩
    have x0' : 0 ≤ real x := by linarith
    have x8' : real x ≤ 8 := by norm_num [-abs_nonneg] at *; linarith
    refine around (Z := 1716140864290807443424251639159225587507134464) (jLocal_near (n := 0) (by omega)) zero1 fit1 tab1 (by decide) (by decide) (by decide) fx x0' x8' (jLocal_range 0 _ x0' x8') (k := (m*2^(22-g) : ℕ))
      ?_ (by decide) ?_ ?_ ?_
    · rw [r]; push_cast
      rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, show 22-g+g = 22 by omega]
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
    · have : |real x - ((1716140864290807443424251639159225587507134464:ℕ):ℝ)/2^149| ≤ 1.7952 := by
        rw [abs_le]; constructor <;> norm_num at * <;> linarith
      norm_num [-abs_nonneg] at *; linarith
  | 2, x, lo, hi, fx => by
    change 1082549863 ≤ x.toNat at lo
    change x.toNat < 1090519040 at hi
    have x4 : 8808038/2^21 ≤ real x := words.2.1 ▸ word_le (a := 0x40866666#32) (by change 1082549862 ≤ _; omega) (by omega)
    have x8 : real x ≤ 8 := words.2.2 ▸ word_le (b := 0x41000000#32) (by change _ ≤ 1090519040; omega) (by decide)
    obtain ⟨g, m, g1, g2, -, -, -, eg, -, r, -⟩ := code_parts (a := x) (by omega) (by omega)
    have g21 : g ≤ 21 := by omega
    refine ⟨by unfold main; rw [ule_f (by change 1073741824 < _; omega), cond_f, ule_f (by change 1082549862 < _; omega), cond_f,
      ult_t (by change _ < 1090519040; omega), cond_t], by decide, ?_⟩
    have x0' : 0 ≤ real x := by norm_num [-abs_nonneg] at *; linarith
    have x8' : real x ≤ 8 := x8
    refine around (Z := 3939259373231406010000942590259401329293131776) (jLocal_near (n := 0) (by omega)) zero2 fit2 tab2 (by decide) (by decide) (by decide) fx x0' x8' (jLocal_range 0 _ x0' x8') (k := (m*2^(21-g) : ℕ))
      ?_ (by decide) ?_ ?_ ?_
    · rw [r]; push_cast
      rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add, show 21-g+g = 21 by omega]
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
    · have : |real x - ((3939259373231406010000942590259401329293131776:ℕ):ℝ)/2^149| ≤ 2.4800 := by
        rw [abs_le]; constructor <;> norm_num at * <;> linarith
      norm_num [-abs_nonneg] at *; linarith
  | s+3, x, _, hi, _ => by
    have : x.toNat < 0 := hi
    omega

/-- A word is nearest to `y` when `y` lies between its two midpoints, and a tie goes to an even word. -/
theorem tie_nearest {y : ℝ} {w : W} (w0 : 0 < w.toNat) (w1 : w.toNat < 0x7f800000)
    (lo : cut (w.toNat-1) < y ∨ (w.toNat % 2 = 0 ∧ cut (w.toNat-1) = y))
    (hi : y < cut w.toNat ∨ (w.toNat % 2 = 0 ∧ y = cut w.toNat)) : Nearest y w := by
  have strict {i j : ℕ} (h : i < j) : cut i < cut j := by
    unfold cut
    have : mid i < mid j := Nat.add_lt_add (value_strict h) (value_strict (by omega))
    have : (mid i : ℝ) < mid j := by exact_mod_cast this
    gcongr
  refine ⟨by omega, fun i _ => ⟨fun lt => ?_, fun o => ?_⟩⟩
  · rcases Nat.lt_or_eq_of_le (show i ≤ w.toNat-1 by omega) with l | l
    · left; rcases lo with lo | lo <;> linarith [strict l]
    · rw [l]; rcases lo with lo | lo
      · exact .inl lo
      · exact .inr ⟨lo.2, by omega⟩
  · by_contra n
    rcases Nat.lt_or_eq_of_le (not_lt.mp n) with l | l
    · have := strict l
      rcases o with o | o <;> rcases hi with hi | hi <;> linarith [o]
    · rw [← l] at o
      rcases o with o | o <;> rcases hi with hi | hi
      · linarith
      · linarith
      · linarith [o.1]
      · omega

/-- **A tie.** The double-float of the code is a midpoint next to the even word `w` of the table `tiesJ0`, which
rounds the function correctly; so the sum, rounded with ties to even, is `w`. -/
theorem tie_rounds {l : List W} (hl : l ∈ tiesJ0) : Rounds (besselJ 0 (real (l.getD 0 0))) (main (l.getD 0 0)) := by
  have hw := lowOk_rounds (jLocal_near (n := 0) (by omega)) (show 4 ≤ 21 by norm_num) (jLocal_range 0) ties_low hl
    (by revert l; decide)
  have b : 956301312 ≤ (l.getD 0 0).toNat ∧ (l.getD 0 0).toNat < 1073741825 ∧ finite (l.getD 0 0) := by
    simp only [tiesJ0, List.mem_singleton] at hl
    subst hl
    unfold finite
    decide
  obtain ⟨e, -, f1, f2, -⟩ := part_near 0 b.1 b.2.1 b.2.2
  rw [e]
  have T := ties_ok l hl
  unfold tieOk at T
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at T
  obtain ⟨⟨⟨ev, w0⟩, w1⟩, R⟩ := T
  obtain ⟨s, t, d, k⟩ := run_sound 0 R
  rw [decide_eq_true_eq] at k
  obtain ⟨-, -, dvE⟩ := isD_real d
  generalize l.getD 1 0 = w at *
  have cutE (i : ℕ) (h : 2*(s+t) = (mid i : ℤ)) : dv (part 0 (l.getD 0 0)) = cut i := by
    rw [dvE]; unfold cut
    have h' : (2:ℝ)*((s+t : ℤ) : ℝ) = (mid i : ℝ) := by exact_mod_cast h
    rw [show (2:ℝ)^150 = 2*2^149 by norm_num, ← h']
    field_simp
  have midpos (i : ℕ) : 0 < cut i := by
    unfold cut
    have : 0 < mid i := by unfold mid; have := value_strict (show i < i+1 by omega); omega
    positivity
  have strict : cut (w.toNat-1) < cut w.toNat := by
    unfold cut
    have : mid (w.toNat-1) < mid w.toNat := by
      unfold mid
      exact Nat.add_lt_add (value_strict (by omega)) (value_strict (by omega))
    have : (mid (w.toNat-1) : ℝ) < mid w.toNat := by exact_mod_cast this
    gcongr
  have N : Nearest (dv (part 0 (l.getD 0 0))) w ∧ 0 < dv (part 0 (l.getD 0 0)) := by
    rcases k with k | k
    · rw [cutE _ k]; exact ⟨tie_nearest w0 w1 (.inl strict) (.inr ⟨ev, rfl⟩), midpos _⟩
    · rw [cutE _ k]; exact ⟨tie_nearest w0 w1 (.inr ⟨ev, rfl⟩) (.inl strict), midpos _⟩
  have ne : real (part 0 (l.getD 0 0)).hi + real (part 0 (l.getD 0 0)).lo ≠ 0 := by
    change dv (part 0 (l.getD 0 0)) ≠ 0; exact N.2.ne'
  have sum := nearest_sum f1 f2 ne
  change Rounds (dv (part 0 (l.getD 0 0))) _ at sum
  rcases sum with ⟨_, n⟩ | ⟨s, _⟩
  · rw [Nearest.unique n N.1]; exact hw
  · exact absurd s (not_lt.mpr N.2.le)

theorem below {x : W} (lo : 0x39000000 ≤ x.toNat) (hi : x.toNat < 0x41000000) (tab : ∀ l ∈ ASIF_HARD_J0, l.getD 0 0 ≠ x) :
    Rounds (besselJ 0 (real x)) (main x) := by
  by_cases tie : ∃ l ∈ tiesJ0, l.getD 0 0 = x
  · obtain ⟨l, hl, rfl⟩ := tie
    exact tie_rounds hl
  simp only [not_exists, not_and] at tie
  obtain ⟨i, z, hz, m, m1, m2, r, fx, w, c1, c2⟩ := zone_place zones_ok lo hi (by norm_num) (by norm_num)
  obtain ⟨l, G⟩ := all_good i z hz
  obtain ⟨e, a1, f1, f2, near⟩ := part_near z.seg c1 c2 fx
  rw [e]
  rw [r] at near ⊢
  exact zone_rounds G (jLocal_near (by omega)) f1 f2 m1 m2 a1 (by rw [show (jLocal 0).E = 0 from rfl, pow_zero, mul_one]; exact near)
    (fun k h => run_sound _ (w ▸ h)) (fun l hl => w ▸ (List.mem_append.mp hl).elim (tab l) (tie l))

/-! ### From 8 on -/

theorem far0 : ∀ x, 8 ≤ x → |√(π*x)*besselJ 0 x - sgn false false*lin (false == false) (amps p0A p0B x) (amps q0A q0B x) (cos x) (sin x)| ≤ 1/2^76 :=
  fun x hx => by
    change |√(π*x)*besselJ 0 x - 1*lin true _ _ _ _| ≤ _
    rw [one_mul]
    exact J0_far hx

/-- What the slab sweeps of `AsIf.J0.swept` say about every input from 8 on. -/
theorem seen {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) :
    Seen (false == false) (AsIf.BesselJ.cut e ds0) (Run.deepN false 0 hardsFar e) e M := by
  obtain ⟨p, hp, i, hi, rfl⟩ : ∃ p < 32, ∃ i < 2^18, M = 2^23+2^18*p+i :=
    ⟨(M-2^23)/2^18, by omega, (M-2^23)%2^18, by omega, by omega⟩
  obtain ⟨K, K0, c⟩ := AsIf.J0.swept e he p hp
  obtain ⟨V, hV, h⟩ := slab_ok true (sums0 e he) he hp (c _ (Nat.mod_lt (2^23+2^18*p+i) K0)) (List.mem_singleton_self p) i hi
  exact ⟨V, hV, h.imp id share_one⟩

/-- The input `0x4ba332e9` (`x = 21390802`): `J_0(x)` is about `2^-49`, too small for `Run.sameR`, so it is checked with
`hardT` of `J0Tiny`. -/
theorem tiny_rounds : Rounds (besselJ 0 (real 0x4ba332e9#32)) (farN false 0 0x4ba332e9#32) := by
  have r := hardT_rounds exact_ok0 far0 (by norm_num : 21 ≤ 124) (by norm_num : 2^23 ≤ 10695401) (by norm_num : 10695401 < 2^24) tiny_exact
  rw [← inp_real (by norm_num : 21 ≤ 124) (by norm_num : 2^23 ≤ 10695401) (by norm_num : 10695401 < 2^24)] at r
  have hw : inp 21 10695401 = 0x4ba332e9#32 := tiny_word
  rw [hw] at r
  rw [tiny_code]
  exact r

/-- **From 8 on.** The far ties, the tiny input and the swept inputs. -/
theorem far {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (tab : ∀ l ∈ ASIF_HARD_J0, l.getD 0 0 ≠ x) :
    Rounds (besselJ 0 (real x)) (farN false 0 x) := by
  by_cases t : ∃ l ∈ farTies, l.getD 0 0 = x
  · obtain ⟨l, hl, rfl⟩ := t
    rw [farTies_code l hl]
    exact hardOk_rounds exact_ok0 far0 farTies_exact hl lo
  by_cases u : x = 0x4ba332e9#32
  · rw [u]; exact tiny_rounds
  refine far_zero far0 (fun e he M h0 h1 => seen he h0 h1) lo hi fun l hl q => ?_
  rcases List.mem_append.mp hl with h | h
  · rcases List.mem_append.mp h with h | h
    · exact t ⟨l, h, q⟩
    · simp only [farTiny, List.mem_singleton] at h
      subst h
      exact u q.symm
  · exact tab l h q

theorem main_far {x : W} (h : 0x41000000 ≤ x.toNat) : main x = farN false 0 x := by
  unfold main
  rw [ule_f (by change 1073741824 < _; omega), cond_f, ule_f (by change 1082549862 < _; omega), cond_f,
    ult_f (by change 1090519040 ≤ _; omega), cond_f]

/-! ### Every input -/

theorem small {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1/2^13) : Rounds (besselJ 0 y) 0x3f800000#32 := by
  have sq : y^2/4 ≤ 1/2^28 := by
    calc y^2/4 ≤ (1/2^13)^2/4 := by gcongr
      _ = _ := by norm_num
  have h := BesselI.F_near 0 1 (z := -(y^2/4)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; norm_num [-abs_nonneg] at *; linarith)
  simp only [Finset.sum_range_one, pow_zero, pow_one, Nat.factorial, Nat.cast_one, mul_one, div_one, Nat.add_zero] at h
  rw [abs_neg, abs_of_nonneg (show 0 ≤ y^2/4 by positivity)] at h
  have h := abs_le.mp h
  rw [besselJ_eq, pow_zero, one_mul]
  refine .inl ⟨by norm_num [-abs_nonneg] at *; linarith [h.1], nearest_one ?_ ?_⟩ <;> norm_num at * <;> linarith [h.1, h.2]

theorem magnitude {x : W} (fin : x.toNat % 2^31 < 0x7f800000) : Rounds (besselJ 0 (real (mag x))) (as_if_j0f_cr x) := by
  have m := mag_toNat x
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with t | t
  · rw [eq_one t]
    have r := Atan.real_of_code (a := mag x) (by omega)
    have v : (Grid.value F.n (mag x).toNat : ℝ) ≤ Grid.value F.n 0x39000000 := by exact_mod_cast value_le.mpr (by omega : (mag x).toNat ≤ 0x39000000)
    rw [show Grid.value F.n 0x39000000 = 2^136 by decide +kernel] at v
    refine small (by rw [r]; positivity) ?_
    rw [r, div_le_iff₀ (by positivity)]
    exact v.trans (by norm_num)
  rcases eq_main t fin with ⟨l, hl, e, r⟩ | ⟨n, r⟩
  · rw [r, e]
    change Rounds (besselJ 0 (real (l.getD 0 0))) (l.getD 1 0)
    rcases Nat.lt_or_ge (l.getD 0 0).toNat 0x41000000 with c | c
    · exact lowOk_rounds (jLocal_near (by omega)) (show 4 ≤ 21 by norm_num) (jLocal_range 0) hard_low hl c
    · exact hardOk_rounds exact_ok0 far0 hard_far hl c
  · rw [r]
    have tab : ∀ l ∈ ASIF_HARD_J0, l.getD 0 0 ≠ mag x := fun l hl e => n (List.mem_map.mpr ⟨l, hl, e⟩)
    rcases Nat.lt_or_ge (mag x).toNat 0x41000000 with c | c
    · exact below (by omega) c tab
    · rw [main_far c]; exact far c (by omega) tab

end AsIfReal.J0

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane

/-- **`j0f` is correctly rounded for every finite input.** `J_0` has no zero at a binary32 number, so the result is a rounding in
the sense of `Rounds`: with the sign of the exact value. -/
theorem j0f_correct {x : BitVec 32} (fx : finite x) : Rounds (besselJ 0 (real x)) (as_if_j0f_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have h := J0.magnitude f
  have r : real (AsIf.Atan.mag x) = |real x| := Hypot1.real_mag x
  rw [r] at h
  rcases abs_choice (real x) with c | c
  · rwa [c] at h
  · rwa [c, BesselJ.besselJ_neg, pow_zero, one_mul] at h

/-- Both infinities give `+0`, both zeros give 1, and a NaN gives the default NaN. -/
theorem j0f_special : as_if_j0f_cr 0x7f800000#32 = 0#32 ∧ as_if_j0f_cr 0xff800000#32 = 0#32 ∧
    as_if_j0f_cr 0#32 = 0x3f800000#32 ∧ as_if_j0f_cr 0x80000000#32 = 0x3f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_j0f_cr x = 0x7fc00000#32 :=
  ⟨AsIf.J0.eq_inf (by decide), AsIf.J0.eq_inf (by decide), AsIf.J0.eq_one (by decide), AsIf.J0.eq_one (by decide), fun _ h => AsIf.J0.eq_nan h⟩

end AsIfReal
