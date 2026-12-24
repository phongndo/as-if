import AsIf.Machine.Math64.Log1p

/-!
The guess of `as_if_log1p_cr`, the comparison with a midpoint behind it, and the ways through the
public function, in the terms of the machine code.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range PowerRound

/-! ### `log1p_guess` -/

/-- `|log1p x|`, and the number of bits that its error leaves. -/
def guessQ (x : W64) : Sdd :=
  ⟨cond (dlt x 0#64) (dneg (asif_m64_log1p_dd x).hi) (asif_m64_log1p_dd x).hi,
    cond (dlt x 0#64) (dneg (asif_m64_log1p_dd x).lo) (asif_m64_log1p_dd x).lo⟩
def guessB (x : W64) : W := cond (dlt (guessQ x).hi 0x3fd0000000000000#64) 64#32 69#32

theorem log1p_guess_eq (x : W64) :
    asif_m64_log1p_guess x = asif_m64_dd_near (guessQ x) (guessB x) := rfl

theorem AboveMinusOne.finite {x : W64} (h : AboveMinusOne x) :
    Places.FiniteDD (asif_m64_log1p_dd x) := by
  cases s : dlt (dabs x) 0x3f80000000000000#64 with
  | true =>
    have := Places.log1p_ratio s
    unfold asif_m64_log1p_dd
    rw [s]
    exact this
  | false =>
    cases l : dle 0x71f0000000000000#64 x with
    | true =>
      rw [log1p_large s l]
      exact (Places.ln (h.large l).2.1 (h.large l).2.2).finite (by decide)
    | false =>
      have r : In x (.num (-0x3fefffffffffffff) 0x71f0000000000000) := by
        obtain ⟨n, k0, k1⟩ := h.range.has
        refine .of_key n k0 ?_
        have := mt dle_key.mpr (by rw [l]; decide)
        have e : Range.key 0x71f0000000000000#64 = 0x71f0000000000000 := by decide +kernel
        have m : isNaN64 0x71f0000000000000#64 = false := by decide +kernel
        rw [e] at this
        exact Int.le_of_lt (Int.not_le.mp fun g => this ⟨m, n, g⟩)
      have := Places.log1p_dd r
      unfold asif_m64_log1p_dd
      rw [s, l]
      exact this

/-- What `dd_near` asks for. -/
theorem AboveMinusOne.guess {x : W64} (h : AboveMinusOne x) :
    Float64.finite (guessQ x).hi ∧ Float64.finite (guessQ x).lo ∧ 0 < (guessB x).toNat ∧
      (guessB x).toNat < 128 := by
  obtain ⟨a, b⟩ := h.finite
  have n {w : W64} (h : Float64.finite w) : Float64.finite (dneg w) := by
    have := In.of_finite h
    num64_range
  have t (p : Bool) : 0 < (cond p 64#32 69#32).toNat ∧ (cond p 64#32 69#32).toNat < 128 := by
    cases p <;> decide
  refine ⟨?_, ?_, t _⟩ <;> unfold guessQ <;> dsimp only <;> cases dlt x 0#64
  · exact a
  · exact n a
  · exact b
  · exact n b

/-! ### `log1p_near` -/

/-- `two_ways` without the first way. -/
theorem one_way {f : Nat → Option W64} {g : Nat → Option α} [Inhabited α] {F : α → W64}
    (eq : ∀ n, f n = (g n).bind fun above => some (F above)) (mono : Mono g) :
    Mono f ∧ (Ends f → Ends g ∧ F (limit g) = limit f) := by
  obtain rfl : f = fun n => (g n).bind fun above => some (F above) := funext eq
  refine ⟨Mono.bind mono fun _ => Mono.some _, fun h => ⟨Ends.of_bind h, ?_⟩⟩
  exact ((limit_bind mono (fun _ => Mono.some _) h).2.trans (limit_some fun _ => rfl)).symm

/-- The significand with 64 bits. -/
theorem fraction_top (u : W64) : (u &&& 0xfffffffffffff#64 ||| 0x10000000000000#64) <<< 11 =
    u <<< 11 ||| 0x8000000000000000#64 := by
  have key : ∀ i < 64, 11 ≤ i → ((0xfffffffffffff#64).getLsbD (i - 11) = !decide (i = 63)) ∧
      (0x10000000000000#64).getLsbD (i - 11) = decide (i = 63) := by decide +kernel
  have top : ∀ i < 64, (0x8000000000000000#64).getLsbD i = decide (i = 63) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, top i hi]
  by_cases c : i < 11
  · simp [c, show i ≠ 63 by omega]
  · obtain ⟨a, b⟩ := key i hi (by omega)
    rw [a, b]
    by_cases d : i = 63
    · subst d; simp
    · simp [d, c, hi]

theorem log1p_near_eq (n : Nat) (i : W) (u c : W64) : asif_m64_log1p_near n i u c =
    (asif_m64_hyper_above n (bit !i == 0#32) (asif_m64_mid c).m (0#32 - (asif_m64_mid c).e)
      (u <<< 11 ||| 0x8000000000000000#64) (lo (u >>> 52) - 0x43e#32)).bind
      fun above => some (cond (above == 0#32) (c + 1#64) c) := by
  have k (o : Option W) (g : W → W64) :
      (match o with | none => none | some above => some (g above)) =
        o.bind fun above => some (g above) := by cases o <;> rfl
  have b : cond (i == 0#32) 0#32 1#32 = bit !i == 0#32 := by cases i == 0#32 <;> rfl
  unfold asif_m64_log1p_near
  dsimp only
  rw [fraction_top, b]
  exact k _ _

theorem log1p_near_mono (i : W) (u c : W64) : Mono fun n => asif_m64_log1p_near n i u c :=
  (one_way (fun n => log1p_near_eq n i u c) (hyper_above_mono ..)).1

theorem add_bit (c : W64) (p : Bool) : c + bit64 p = cond p (c + 1#64) c := by
  cases p
  · exact BitVec.add_zero c
  · rfl

/-- The way through `log1p_near`. The code gives `y` and `s`. -/
theorem log1p_near_way {i : W} {u c y : W64} {s : W} (hy : y = (asif_m64_mid c).m)
    (hs : s = 0#32 - (asif_m64_mid c).e) (h : Ends fun n => asif_m64_log1p_near n i u c) :
    (Ends fun n => asif_m64_hyper_above n (bit !i == 0#32) y s
      (u <<< 11 ||| 0x8000000000000000#64) (lo (u >>> 52) - 0x43e#32)) ∧
    c + bit64 ((limit fun n => asif_m64_hyper_above n (bit !i == 0#32) y s
      (u <<< 11 ||| 0x8000000000000000#64) (lo (u >>> 52) - 0x43e#32)) == 0#32) =
      limit fun n => asif_m64_log1p_near n i u c := by
  subst hy hs
  obtain ⟨e, v⟩ := (one_way (fun n => log1p_near_eq n i u c) (hyper_above_mono ..)).2 h
  exact ⟨e, (add_bit ..).trans v⟩

/-! ### `as_if_log1p_cr` -/

/-- The result for an infinity, a NaN, and the numbers up to -1. -/
def log1pEdge (x : W64) : W64 :=
  cond (x == 0x7ff0000000000000#64) x
    (cond (x == 0xbff0000000000000#64) 0xfff0000000000000#64 0x7ff8000000000000#64)

/-- The two tests of the source. -/
abbrev log1pSmall (x : W64) : Bool :=
  BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3c90000000000000#64
abbrev log1pOut (x : W64) : Bool :=
  BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) ||
    BitVec.ule 0xbff0000000000000#64 x

theorem sign_bit (x : W64) :
    cond (x &&& 0x8000000000000000#64 == 0#64) 0#32 1#32 = bit (BitVec.slt x 0#64) := by
  have e : (x &&& 0x8000000000000000#64 == 0#64) = (x >>> 63 == 0#64) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor <;> intro h
    · have := congrArg (fun z : W64 => z >>> 63) h
      rw [BitVec.ushiftRight_and_distrib] at this
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat this
      have l := x.isLt
      rw [BitVec.toNat_and, show ((0x8000000000000000#64) >>> 63).toNat = 2^1 - 1 from by decide,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.zero_ushiftRight, BitVec.toNat_ofNat] at this ⊢
      omega
    · have key : ∀ i < 64, i ≠ 63 → (0x8000000000000000#64).getLsbD i = false := by decide +kernel
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and]
      by_cases c : i = 63
      · subst c
        have := congrArg (·.getLsbD 0) h
        simp only [BitVec.getLsbD_ushiftRight] at this
        rw [this]; rfl
      · rw [key i hi c, Bool.and_false, BitVec.getLsbD_zero]
  rw [e, top64]
  cases BitVec.slt x 0#64 <;> rfl

theorem log1p_eq (n : Nat) (x : W64) : as_if_log1p_cr n x =
    cond (log1pSmall x) (some x) (cond (log1pOut x) (some (log1pEdge x))
      (cond ((asif_m64_log1p_guess x).sure != 0#32)
        (some (x &&& 0x8000000000000000#64 ||| (asif_m64_log1p_guess x).c))
        ((asif_m64_log1p_near n (bit (BitVec.slt x 0#64)) (x &&& 0x7fffffffffffffff#64)
          (asif_m64_log1p_guess x).c).bind fun c =>
            some (x &&& 0x8000000000000000#64 ||| c)))) := by
  have k (o : Option W64) (g : W64 → W64) :
      (match o with | none => none | some above => some (g above)) =
        o.bind fun above => some (g above) := by cases o <;> rfl
  have o : cond (x == 0x7ff0000000000000#64) (some x) (cond (x == 0xbff0000000000000#64)
      (some 0xfff0000000000000#64) (some 0x7ff8000000000000#64)) = some (log1pEdge x) := by
    unfold log1pEdge
    cases x == 0x7ff0000000000000#64 <;> cases x == 0xbff0000000000000#64 <;> rfl
  unfold as_if_log1p_cr
  dsimp only
  rw [sign_bit, o]
  refine congrArg (fun z => cond (log1pSmall x) (some x) (cond (log1pOut x) (some (log1pEdge x))
    (cond ((asif_m64_log1p_guess x).sure != 0#32)
      (some (x &&& 0x8000000000000000#64 ||| (asif_m64_log1p_guess x).c)) z))) ?_
  exact k _ _

/-- The shape of the functions with a guess and a comparison behind it. -/
theorem guess_ways {f : Nat → Option W64} {g : Nat → Option W64} {p q r : Bool} {a b c : W64}
    {F : W64 → W64} (eq : ∀ n, f n = cond p (some a) (cond q (some b) (cond r (some c)
      ((g n).bind fun v => some (F v))))) (mono : Mono g) :
    Mono f ∧ (p = true → a = limit f) ∧ (p = false → (q = true → b = limit f) ∧
      (q = false → (r = true → c = limit f) ∧
        (r = false → Ends f → Ends g ∧ F (limit g) = limit f))) := by
  obtain rfl : f = fun n => cond p (some a) (cond q (some b) (cond r (some c)
      ((g n).bind fun v => some (F v)))) := funext eq
  refine ⟨Mono.cond (Mono.some _) (Mono.cond (Mono.some _) (Mono.cond (Mono.some _)
    (Mono.bind mono fun _ => Mono.some _))), ?_⟩
  cases p
  · refine ⟨nofun, fun _ => ?_⟩
    cases q
    · refine ⟨nofun, fun _ => ?_⟩
      cases r
      · exact ⟨nofun, fun _ => (one_way (fun _ => rfl) mono).2⟩
      · exact ⟨fun _ => (limit_some fun _ => rfl).symm, nofun⟩
    · exact ⟨fun _ => (limit_some fun _ => rfl).symm, nofun⟩
  · exact ⟨fun _ => (limit_some fun _ => rfl).symm, nofun⟩

theorem log1p_mono (x : W64) : Mono (as_if_log1p_cr · x) :=
  (guess_ways (log1p_eq · x) (log1p_near_mono ..)).1

/-- The numbers between the two tests. -/
theorem log1p_inside {x : W64} (o : log1pOut x = false) : AboveMinusOne x := by
  obtain ⟨a, b⟩ := (Bool.or_eq_false_iff ..).mp o
  rw [BitVec.ule_eq_not_ult, Bool.not_eq_false', ult_toNat, decide_eq_true_eq] at a b
  exact ⟨a, b⟩

/-- The two tests on the exponent field, as both machines make them. -/
theorem log1p_small_test (x : W64) :
    BitVec.ult (x >>> 52 &&& 0x7ff#64) 969#64 = log1pSmall x := by
  have a := abs_toNat x
  have e : (x >>> 52 &&& 0x7ff#64).toNat = x.toNat / 2^52 % 2^11 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7ff#64).toNat = 2^11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [log1pSmall, ult_toNat, ult_toNat, e, show (x &&& 0x7fffffffffffffff#64).toNat = _ from a]
  simp only [BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

theorem log1p_out_test (x : W64) :
    (BitVec.ult (x >>> 52) 0xbff#64 && BitVec.ult (x >>> 52 &&& 0x7ff#64) 0x7ff#64) =
      !log1pOut x := by
  have a := abs_toNat x
  have e : (x >>> 52 &&& 0x7ff#64).toNat = x.toNat / 2^52 % 2^11 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7ff#64).toNat = 2^11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [log1pOut, Bool.not_or, BitVec.ule_eq_not_ult, BitVec.ule_eq_not_ult, Bool.not_not,
    Bool.not_not, ult_toNat, ult_toNat, ult_toNat, ult_toNat, e, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (x &&& 0x7fffffffffffffff#64).toNat = _ from a,
    Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true]
  simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

/-- The field of 11 bits, as `ubfx` takes it. -/
theorem field_11 (x : W64) :
    BitVec.setWidth 64 (BitVec.setWidth 11 (x >>> 52)) = x >>> 52 &&& 0x7ff#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7ff#64).toNat = 2^11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

end AsIf.Machine.Math64
