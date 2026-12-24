import AsIf.Machine.Math32.Bessel
import AsIf.Machine.Math32.BesselCuts
import AsIf.Machine.Math32.DawsnRange
import AsIf.Machine.Math32.ExpFacts

/-!
# The result of `as_if_i1ef_cr` without the sign is a number

The program moves the result of `asif_mc_scale_df_pow2` to a word and adds the sign there. For a NaN
the two CPUs would have different words. `mag_range` excludes it with one interval for each of the
six ways to compute the pair, as in DawsnRange.lean.
-/

namespace AsIf.Machine.Math32.I1ef

open AsIf.MathCore Range32

/-- `asif_ibessel_eval_df` -/
def polyRange (c d : List W) (deg : W) (U : Range32.Pair) : Range32.Pair := U.use fun A B =>
  loop (fun k P => P.use fun C D => addPair (only ⟨at1 c ((deg - 1#32) - BitVec.ofNat 32 k),
      at1 d ((deg - 1#32) - BitVec.ofNat 32 k)⟩) (mulPair ⟨C, D⟩ ⟨A, B⟩))
    (stepsTo 0#32 (deg - 1#32)) (only ⟨at1 c deg, at1 d deg⟩)

theorem polyRange_has {U : Range32.Pair} {u : DF} (h : U.Has u) (c d : List W) (deg : W) :
    (polyRange c d deg U).Has (asif_ibessel_eval_df c d deg u) := by
  unfold polyRange asif_ibessel_eval_df
  rw [Pair.use_eq]
  refine Dawsn.loop_has (R := fun (P : Range32.Pair) (p : DF) => P.Has p) (fun k P p g => ?_) _
    (only_has _)
  rw [Pair.use_eq]
  exact addPair_has (only_has _) (mulPair_has g h)

/-- The magnitudes up to 4. -/
local notation "four" => ([(0, 0x40800000), (0x80000000, 0xc0800000)] : List (Nat × Nat))

theorem inv_sqrt {m : W} (h : Span.Is m [(0x3f800000, 0x407fffff)]) :
    (⟨hull four, hull four⟩ : Range32.Pair).Has (asif_bessel_inv_sqrt_norm m) := by
  have a : Span.Is (asif_bessel_inv_sqrt_norm m).hi four := by
    unfold asif_bessel_inv_sqrt_norm; simp only [Cases.askSpan]
  have b : Span.Is (asif_bessel_inv_sqrt_norm m).lo four := by
    unfold asif_bessel_inv_sqrt_norm; simp only [Cases.askSpan]
  exact ⟨hull_has a, hull_has b⟩

/-- The fraction of `a` with the exponent 0 or 1, so that the rest of the exponent is even. -/
theorem norm_range (a : W) : Span.Is (((((a >>> 23) - 127#32) -
    (2#32 * ((a >>> 23) - 127#32).sshiftRight 1) + 127#32) <<< 23) ||| (a &&& 0x7fffff#32))
    [(0x3f800000, 0x407fffff)] := by
  have e (k : W) : (a >>> 23 - 127#32) - 2#32 * k + 127#32 = a >>> 23 - k * 2#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [e, Bessel.even_positive]
  generalize a >>> 23 <<< 23 - 0x3f800000#32 = q
  have f : (a &&& 0x7fffff#32).toNat < 2^23 := by
    rw [BitVec.toNat_and]; exact Nat.and_lt_two_pow _ (by decide)
  have s : ((q &&& 0x800000#32) + 0x3f800000#32).toNat = 127 <<< 23 ∨
      ((q &&& 0x800000#32) + 0x3f800000#32).toNat = 128 <<< 23 := by
    have b := BitVec.and_twoPow q 23
    rw [show BitVec.twoPow 32 23 = 0x800000#32 from rfl] at b
    rw [b]
    cases q.getLsbD 23
    · exact .inl rfl
    · exact .inr rfl
  refine is_one.mpr ?_
  rw [BitVec.toNat_or]
  rcases s with s | s <;> rw [s, ← Nat.shiftLeft_add_eq_or_of_lt f, Nat.shiftLeft_eq] <;> omega

theorem word_has {S : Span} {a : W} (h : Span.Is a S) :
    (⟨hull S, point 0#32⟩ : Range32.Pair).Has ⟨a, 0#32⟩ := ⟨hull_has h, point_has 0#32⟩

/-- `asif_mc_scale_df_pow2` gives a number for a pair of two finite floats. -/
theorem scale {P : Range32.Pair} {v : DF} (h : P.Has v) (k : W)
    (e : (P.hi.inner.isSome && P.lo.inner.isSome) = true) :
    Exps.Num (asif_mc_scale_df_pow2 v k) := by
  have fin : ∀ {A : Abs} {w : W}, A.Has w → A.inner.isSome = true →
      w.toNat % 2^31 < 0x7f800000 := by
    intro A w h t
    obtain ⟨⟨_, _⟩, e⟩ := Option.isSome_iff_exists.mp t
    exact (h.inner e).1
  obtain ⟨a, b⟩ := (Bool.and_eq_true ..).mp e
  exact Exps.scale_num (fin h.1 a) (fin h.2 b) k

theorem mag_num {a : W} (h : Span.Is a [(0x1000000, 0x7f7fffff)]) : Exps.Num (mag a) := by
  unfold mag
  dsimp only
  cases e0 : flt a 0x41000000#32 with
  | true =>
    have g := h.yes (T := [(0x1000000, 0x40ffffff)]) (c := .test .flt 0x41000000 []) rfl
      (by decide +kernel) e0
    have n : Span.Is (fneg a) ExpFacts.arg := by simp only [Cases.askSpan]
    have z : Span.Is 0#32 ExpFacts.tail := rfl
    have r1 := hull_has (ExpFacts.exp_hi n z)
    have r2 := hull_has (ExpFacts.exp_lo n z)
    rw [Bool.cond_true]
    generalize asif_exp_df_scaled ⟨fneg a, 0#32⟩ = p at r1 r2 ⊢
    obtain ⟨r, k⟩ := p
    dsimp only at r1 r2 ⊢
    have t {P : Range32.Pair} {v : DF} (h : P.Has v) :=
      mulPair_has h (show Range32.Pair.Has ⟨_, _⟩ r from ⟨r1, r2⟩)
    cases e1 : flt a 0x40800000#32 with
    | true =>
      have g := g.yes (T := [(0x1000000, 0x407fffff)]) (c := .test .flt 0x40800000 []) rfl
        (by decide +kernel) e1
      exact scale (t (mulWord_has (polyRange_has (mulWord_has (addWord_has
        (Dawsn.squarePair_has (hull_has g)) (point_has (fneg 0x41000000#32)))
        (point_has 0x3e000000#32)) _ _ _) (hull_has g))) k (by decide +kernel)
    | false =>
    have g := g.no (T := [(0x40800000, 0x40ffffff)]) (c := .test .flt 0x40800000 []) rfl
      (by decide +kernel) e1
    cases e2 : flt a 0x40c00000#32 with
    | true =>
      have g := g.yes (T := [(0x40800000, 0x40bfffff)]) (c := .test .flt 0x40c00000 []) rfl
        (by decide +kernel) e2
      exact scale (t (polyRange_has (U := ⟨_, point 0#32⟩) ⟨subRange_has (hull_has g)
        (point_has 0x40a00000#32), point_has 0#32⟩ _ _ _)) k (by decide +kernel)
    | false =>
      have g := g.no (T := [(0x40c00000, 0x40ffffff)]) (c := .test .flt 0x40c00000 []) rfl
        (by decide +kernel) e2
      exact scale (t (polyRange_has (U := ⟨_, point 0#32⟩) ⟨subRange_has (hull_has g)
        (point_has 0x40e00000#32), point_has 0#32⟩ _ _ _)) k (by decide +kernel)
  | false =>
  have h := h.no (T := [(0x41000000, 0x7f7fffff)]) (c := .test .flt 0x41000000 []) rfl
    (by decide +kernel) e0
  rw [Bool.cond_false]
  have q := inv_sqrt (norm_range a)
  generalize asif_bessel_inv_sqrt_norm _ = r at q ⊢
  have t {P : Range32.Pair} {v : DF} (h : P.Has v) :=
    mulPair_has h (mulPair_has q (only_has ⟨0x3f4c422a#32, 0xb2c2bc9b#32⟩))
  cases e1 : flt a 0x4c800000#32 with
  | true =>
    have g := h.yes (T := [(0x41000000, 0x4c7fffff)]) (c := .test .flt 0x4c800000 []) rfl
      (by decide +kernel) e1
    cases e2 : fle 0x41800000#32 a with
    | true =>
      have g := g.yes (T := [(0x41800000, 0x4c7fffff)]) (c := .test .fge 0x41800000 []) rfl
        (by decide +kernel) e2
      exact scale (t (polyRange_has (addWord_has (mulWord_has (divPair_has
        (only_has ⟨0x3f800000#32, 0#32⟩) (word_has g)) (point_has 0x42000000#32))
        (point_has (fneg 0x3f800000#32))) _ _ _)) _ (by decide +kernel)
    | false =>
      have g := g.no (T := [(0x41000000, 0x417fffff)]) (c := .test .fge 0x41800000 []) rfl
        (by decide +kernel) e2
      exact scale (t (polyRange_has (addWord_has (mulWord_has (divPair_has
        (only_has ⟨0x3f800000#32, 0#32⟩) (word_has g)) (point_has 0x42000000#32))
        (point_has (fneg 0x40400000#32))) _ _ _)) _ (by decide +kernel)
  | false =>
  have h := h.no (T := [(0x4c800000, 0x7f7fffff)]) (c := .test .flt 0x4c800000 []) rfl
    (by decide +kernel) e1
  cases e2 : BitVec.ult a 0x57800000#32 with
  | true =>
    exact scale (t (fastSum_has (point_has 0x3f800000#32)
      (divRange_has (point_has (fneg 0x3ec00000#32)) (hull_has h)))) _ (by decide +kernel)
  | false => exact scale (t (only_has ⟨0x3f800000#32, 0#32⟩)) _ (by decide +kernel)

/-- The result without the sign is no NaN. -/
theorem mag_range {x : W} (h : Span.Is x [(0x1000000, 0x7f7fffff), (0x81000000, 0xff7fffff)]) :
    Span.Is (mag (x &&& 0x7fffffff#32)) [(0, 0x7f800000), (0x80000000, 0xff800000)] := by
  have n : Exps.Num (mag (x &&& 0x7fffffff#32)) := mag_num (by
    refine is_one.mpr ?_
    simp only [Span.Is, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff] at h
    rw [Range32.abs_toNat]
    omega)
  unfold Exps.Num at n
  have := (mag (x &&& 0x7fffffff#32)).isLt
  simp only [Span.Is, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff]
  omega

theorem num_ok {z : W} (h : Span.Is z [(0, 0x7f800000), (0x80000000, 0xff800000)]) :
    isNaN32 z = false := by
  word_cases []

/-- The same as an equality of words, for a word `z` with another form. A test of the result itself
makes the kernel compute it. -/
theorem mag_ok {x z : W} (h : Span.Is x [(0x1000000, 0x7f7fffff), (0x81000000, 0xff7fffff)])
    (e : z = mag (x &&& 0x7fffffff#32)) : isNaN32 z = false := by
  rw [e]
  exact num_ok (mag_range h)

end AsIf.Machine.Math32.I1ef
