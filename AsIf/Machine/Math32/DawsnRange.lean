import AsIf.Machine.Math32.Dawsn
import AsIf.Machine.Math32.DivRange
import AsIf.Machine.Math32.Scales
import AsIf.Machine.Math32.SineRange

/-!
# The last addition of `as_if_dawsnf_cr` gives a number

The program then uses the sum as a word, to add the sign. For a NaN the two CPUs would have
different words. `number` excludes it with intervals: one for each of the five polynomials, and one
for each power of two from 8 on.
-/

namespace AsIf.Machine.Math32.Dawsn

open AsIf.MathCore Range32

/-- `asif_df_2prod a a` -/
def squarePair (A : Abs) : Range32.Pair :=
  share A fun A => share (mulRange A A) fun S => ⟨S, prodError A A S⟩

theorem squarePair_has {A : Abs} {a : W} (h : A.Has a) :
    (squarePair A).Has (asif_df_2prod a a) := by
  have s := mulRange_has h h
  simp only [squarePair, share_eq]
  exact ⟨s, prodError_has h h s rfl⟩

theorem loop_has {α β : Type} {R : α → β → Prop} {F : Nat → α → α} {f : Nat → β → β}
    (step : ∀ k x y, R x y → R (F k x) (f k y)) : ∀ (n : Nat) {x : α} {y : β}, R x y →
    R (loop F n x) (loop f n y)
  | 0, _, _, h => h
  | n+1, _, _, h => step n _ _ (loop_has step n h)

/-- `asif_dawsn_eval_df_poly` -/
def polyRange (c : List (List W)) (deg : W) (T : Range32.Pair) : Range32.Pair := T.use fun A B =>
  loop (fun k P => P.use fun C D => addPair (mulPair ⟨C, D⟩ ⟨A, B⟩)
      (only ⟨at1 (at2 c (9#32 - BitVec.ofNat 32 k)) 0#32,
        at1 (at2 c (9#32 - BitVec.ofNat 32 k)) 1#32⟩)) 10
    ⟨loop (fun k S => share S fun S =>
        fmaRange S A (point (at1 (at2 c ((deg - 1#32) - BitVec.ofNat 32 k)) 0#32)))
      (stepsTo 10#32 (deg - 1#32)) (point (at1 (at2 c deg) 0#32)), point 0#32⟩

theorem polyRange_has {T : Range32.Pair} {t : DF} (h : T.Has t) (c : List (List W)) (deg : W) :
    (polyRange c deg T).Has (asif_dawsn_eval_df_poly c deg t) := by
  unfold polyRange asif_dawsn_eval_df_poly
  rw [Pair.use_eq]
  refine loop_has (R := fun (P : Range32.Pair) (p : DF) => P.Has p) (fun k P p g => ?_) 10
    ⟨loop_has (R := fun (A : Abs) (a : W) => A.Has a) (fun k A a g => ?_) _ (point_has _),
      point_has 0#32⟩
  · rw [Pair.use_eq]; exact addPair_has (mulPair_has g h) (only_has _)
  · rw [share_eq]; exact fmaRange_has g h.1 (point_has _)

/-- `tail` -/
def tailRange (A : Abs) : Range32.Pair := share A fun A =>
  (divPair (only ⟨0x3f000000#32, 0#32⟩) (squarePair A)).use fun V W =>
    divPair (loop (fun k (s : Range32.Pair × Range32.Pair) =>
        (mulWord (mulPair s.1 ⟨V, W⟩)
            (point (ofInt (2#32 * (1#32 + BitVec.ofNat 32 k) - 1#32)))).use fun T U =>
          (addPair s.2 ⟨T, U⟩).use fun X Y => (⟨T, U⟩, ⟨X, Y⟩)) 15
      (only ⟨0x3f800000#32, 0#32⟩, only ⟨0x3f800000#32, 0#32⟩)).2
      ⟨mulRange (point 0x40000000#32) A, point 0#32⟩

theorem tailRange_has {A : Abs} {a : W} (h : A.Has a) : (tailRange A).Has (tail a) := by
  have w := divPair_has (only_has ⟨0x3f000000#32, 0#32⟩) (squarePair_has h)
  unfold tailRange tail
  rw [share_eq, Pair.use_eq]
  refine divPair_has (loop_has
    (R := fun (P : Range32.Pair × Range32.Pair) (s : DF × DF) => P.1.Has s.1 ∧ P.2.Has s.2)
    (fun k P s g => ?_) 15 ⟨only_has _, only_has _⟩).2
    ⟨mulRange_has (point_has 0x40000000#32) h, point_has 0#32⟩
  have t := mulWord_has (mulPair_has g.1 w)
    (point_has (ofInt (2#32 * (1#32 + BitVec.ofNat 32 k) - 1#32)))
  have u := addPair_has g.2 t
  simp only [Pair.use_eq]
  exact ⟨t, u⟩

/-- The sum of the two words of `P` is a number. -/
def known (P : Range32.Pair) : Bool := P.use fun A B =>
  match addRange A B with
  | .any => false
  | .num _ _ => true

theorem known_sound {P : Range32.Pair} {p : DF} (h : P.Has p) (k : known P = true) :
    isNaN32 (fadd p.hi p.lo) = false := by
  have s := addRange_has h.1 h.2
  unfold known at k
  rw [Pair.use_eq] at k
  split at k
  · cases k
  · rename_i e
    rw [e] at s
    exact s.1

/-- One of the four polynomials around a point `w`. -/
theorem poly_number {S : Span} {a : W} (g : Span.Is a S) (c : List (List W)) (deg w : W)
    (k : known (polyRange c deg ⟨subRange (hull S) (point w), point 0#32⟩) = true) :
    isNaN32 (fadd (asif_dawsn_eval_df_poly c deg ⟨fsub a w, 0#32⟩).hi
      (asif_dawsn_eval_df_poly c deg ⟨fsub a w, 0#32⟩).lo) = false :=
  known_sound (polyRange_has (T := ⟨subRange (hull S) (point w), point 0#32⟩)
    ⟨subRange_has (hull_has g) (point_has w), point_has 0#32⟩ c deg) k

/-- The ends of the powers of two from 8 to 16384. -/
def ends : List Nat := (List.range 11).map fun i => 0x417fffff + 0x800000 * i

theorem number {a : W} (h : Span.Is a [(0x39000000, 0x467fffff)]) :
    isNaN32 (fadd (value a).hi (value a).lo) = false := by
  unfold value
  cases e0 : fle a 0x3fa00000#32 with
  | true =>
    have g := h.yes (T := [(0x39000000, 0x3fa00000)]) (c := .test .fle 0x3fa00000 []) rfl
      (by decide +kernel) e0
    exact known_sound (mulWord_has (polyRange_has (squarePair_has (hull_has g)) ASIF_DAWSN_M0 20#32)
      (hull_has g)) (by decide +kernel)
  | false =>
  have h := h.no (T := [(0x3fa00001, 0x467fffff)]) (c := .test .fle 0x3fa00000 []) rfl
    (by decide +kernel) e0
  rw [Bool.cond_false]
  cases e1 : flt a 0x40100000#32 with
  | true =>
    have g := h.yes (T := [(0x3fa00001, 0x400fffff)]) (c := .test .flt 0x40100000 []) rfl
      (by decide +kernel) e1
    exact poly_number g ASIF_DAWSN_P1 18#32 0x3fe00000#32 (by decide +kernel)
  | false =>
  have h := h.no (T := [(0x40100000, 0x467fffff)]) (c := .test .flt 0x40100000 []) rfl
    (by decide +kernel) e1
  rw [Bool.cond_false]
  cases e2 : flt a 0x40600000#32 with
  | true =>
    have g := h.yes (T := [(0x40100000, 0x405fffff)]) (c := .test .flt 0x40600000 []) rfl
      (by decide +kernel) e2
    exact poly_number g ASIF_DAWSN_P2 18#32 0x40380000#32 (by decide +kernel)
  | false =>
  have h := h.no (T := [(0x40600000, 0x467fffff)]) (c := .test .flt 0x40600000 []) rfl
    (by decide +kernel) e2
  rw [Bool.cond_false]
  cases e3 : flt a 0x40a80000#32 with
  | true =>
    have g := h.yes (T := [(0x40600000, 0x40a7ffff)]) (c := .test .flt 0x40a80000 []) rfl
      (by decide +kernel) e3
    exact poly_number g ASIF_DAWSN_P3 18#32 0x408c0000#32 (by decide +kernel)
  | false =>
  have h := h.no (T := [(0x40a80000, 0x467fffff)]) (c := .test .flt 0x40a80000 []) rfl
    (by decide +kernel) e3
  rw [Bool.cond_false]
  cases e4 : flt a 0x41000000#32 with
  | true =>
    have g := h.yes (T := [(0x40a80000, 0x40ffffff)]) (c := .test .flt 0x41000000 []) rfl
      (by decide +kernel) e4
    exact poly_number g ASIF_DAWSN_P4 18#32 0x40d40000#32 (by decide +kernel)
  | false =>
  have h := is_one.mp (h.no (T := [(0x41000000, 0x467fffff)]) (c := .test .flt 0x41000000 []) rfl
    (by decide +kernel) e4)
  exact Sine.sweep_sound (f := fun m n => known (tailRange (one m n)))
    (fun _ _ k h0 h1 => known_sound (tailRange_has (one_has h0 h1)) k) ends 0x41000000
    (by decide +kernel) h.1 (Nat.lt_of_le_of_lt h.2 (by decide +kernel))

/-! ### The results for a large argument

They come from other functions, and the program moves them to a word. -/

theorem tail_number {a : W} (h : Span.Is a [(0x46800000, 0x7dffffff)]) :
    isNaN32 (asif_mc_dawson_tail a (fdiv 0x3f000000#32 a)) = false := by
  have q := within_set (T := [(0, 0x40000000)])
    (divRange_has (point_has 0x3f000000#32) (hull_has h)).span (by decide +kernel)
  have q := (is_one.mp q).2
  have k : ∀ (c d b : Bool) (q : W), q.toNat ≤ 0x40000000 →
      isNaN32 (cond c q (cond d q (q + bit b))) = false := by
    intro c d b q h
    have s : (q + bit b).toNat ≤ 0x40000001 := by
      rw [BitVec.toNat_add]
      cases b with
      | true => show (q.toNat + 1) % 2^32 ≤ _; omega
      | false => show (q.toNat + 0) % 2^32 ≤ _; omega
    have small : ∀ w : W, w.toNat ≤ 0x40000001 → isNaN32 w = false := fun w h =>
      decide_eq_false (by omega)
    cases c with
    | true => exact small q (by omega)
    | false =>
      cases d with
      | true => exact small q (by omega)
      | false => exact small _ s
  exact k _ _ _ _ q

theorem scale_number (y k : W) : isNaN32 (asif_mc_scale_df_pow2 (asif_df_div ⟨0x3f800000#32, 0#32⟩
    ⟨(y &&& 0x7fffff#32) + 0x3f800000#32, 0#32⟩) k) = false := by
  have h : Span.Is ((y &&& 0x7fffff#32) + 0x3f800000#32) [(0x3f800000, 0x3fffffff)] := by
    refine is_one.mpr ?_
    have m : (y &&& 0x7fffff#32).toNat < 2^23 := by
      rw [BitVec.toNat_and]; exact Nat.and_lt_two_pow _ (by decide)
    rw [BitVec.toNat_add, show (0x3f800000#32 : W).toNat = 0x3f800000 from rfl]
    omega
  generalize (y &&& 0x7fffff#32) + 0x3f800000#32 = m at h ⊢
  have q : (⟨hull [(0x3f800000, 0x3fffffff)], point 0#32⟩ : Range32.Pair).Has ⟨m, 0#32⟩ :=
    ⟨hull_has h, point_has 0#32⟩
  have d := divPair_has (only_has ⟨0x3f800000#32, 0#32⟩) q
  have fin : ∀ {A : Abs} {w : W}, A.Has w → A.inner.isSome = true →
      w.toNat % 2^31 < 0x7f800000 := by
    intro A w h t
    obtain ⟨⟨_, _⟩, e⟩ := Option.isSome_iff_exists.mp t
    exact (h.inner e).1
  exact Exps.scale_not_nan (fin d.1 (by decide +kernel)) (fin d.2 (by decide +kernel)) k

end AsIf.Machine.Math32.Dawsn
