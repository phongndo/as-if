import AsIf.Float.Packed

/-!
Packed lanes for the sweeps of `sinf` and `cosf`. The kernel combines packed numbers with integer
coefficients, shifts them, masks them and compares them with a constant; these lemmas give the
result lane by lane. A lane holds a signed number plus an offset, so that it is not negative.
-/

namespace AsIf.Trig
open AsIf.Packed

variable {w n : Nat}

/-- `p` packs the lanes `y`, each below `2^w`. -/
def Fits (w n : Nat) (y : Nat → Nat) (p : Nat) : Prop := p = pack w y n ∧ ∀ i < n, y i < 2^w

/-- Lanes with integer values, before carries between lanes. -/
def ipack (w : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => ipack w f n + f n * 2^(w*n)

theorem ipack_congr {f g : Nat → Int} (h : ∀ i < n, f i = g i) : ipack w f n = ipack w g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ipack, ipack, ih fun i hi => h i (by omega), h n (by omega)]

theorem ipack_cast (y : Nat → Nat) : ipack w (fun i => (y i : Int)) n = (pack w y n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ipack, pack, ih]; push_cast; try rfl

theorem ipack_add {f g : Nat → Int} :
    ipack w (fun i => f i + g i) n = ipack w f n + ipack w g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ipack, ih, Int.add_mul]; omega

theorem ipack_mul {f : Nat → Int} (a : Int) : ipack w (fun i => a * f i) n = a * ipack w f n := by
  induction n with
  | zero => simp [ipack]
  | succ n ih => simp only [ipack, ih, Int.mul_add, Int.mul_assoc]

/-- An integer combination of packed numbers. -/
def IFits (w n : Nat) (f : Nat → Int) (x : Int) : Prop := x = ipack w f n

theorem Fits.ifits {y : Nat → Nat} {p : Nat} (h : Fits w n y p) :
    IFits w n (fun i => (y i : Int)) (p : Int) := by
  rw [IFits, ipack_cast, h.1]

theorem IFits.add {f g : Nat → Int} {x z : Int} (h : IFits w n f x) (k : IFits w n g z) :
    IFits w n (fun i => f i + g i) (x + z) := by
  rw [IFits, ipack_add, ← h, ← k]

theorem IFits.smul {f : Nat → Int} {x : Int} (a : Int) (h : IFits w n f x) :
    IFits w n (fun i => a * f i) (a * x) := by
  rw [IFits, ipack_mul, ← h]

theorem IFits.sub {f g : Nat → Int} {x z : Int} (h : IFits w n f x) (k : IFits w n g z) :
    IFits w n (fun i => f i - g i) (x - z) := by
  have := h.add (k.smul (-1))
  simp only [Int.neg_one_mul, ← Int.sub_eq_add_neg] at this
  exact this

theorem IFits.congr {f g : Nat → Int} {x : Int} (h : IFits w n f x) (e : ∀ i < n, f i = g i) :
    IFits w n g x := by
  rw [IFits, h]; exact ipack_congr e

/-- `one` has 1 in every lane. -/
theorem fits_one (hw : 0 < w) : Fits w n (fun _ => 1) (pack w (fun _ => 1) n) :=
  ⟨rfl, fun _ _ => Nat.one_lt_two_pow (by omega)⟩

/-- A combination whose lanes stay in `[0, 2^w)` is a packed number again. -/
theorem IFits.fits {f : Nat → Int} {x : Int} (h : IFits w n f x) (lo : ∀ i < n, 0 ≤ f i)
    (hi : ∀ i < n, f i < 2^w) : Fits w n (fun i => (f i).toNat) x.toNat := by
  have cast : ((2^w : Nat) : Int) = 2^w := by norm_cast
  refine ⟨?_, fun i hi' => by dsimp only; have := hi i hi'; have := lo i hi'; omega⟩
  have e : ipack w f n = ipack w (fun i => ((f i).toNat : Int)) n :=
    ipack_congr fun i hi => (Int.toNat_of_nonneg (lo i hi)).symm
  rw [h, e, ipack_cast, Int.toNat_natCast]

/-- Shift every lane right by `P` bits: the bits that fall into the lane below are masked. -/
theorem Fits.shift {y : Nat → Nat} {p P : Nat} (h : Fits w n y p) (hP : P < w) :
    Fits w n (fun i => y i >>> P) ((p >>> P) &&& pack w (fun _ => 2^(w-P) - 1) n) := by
  obtain ⟨rfl, hy⟩ := h
  have small : ∀ i < n, y i >>> P < 2^w := fun i hi =>
    Nat.lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) (hy i hi)
  refine ⟨?_, small⟩
  have hw : 0 < w := by omega
  have hm : ∀ i < n, 2^(w-P) - 1 < 2^w := fun _ _ => by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w - P ≤ w by omega)
    have := Nat.one_le_two_pow (n := w - P)
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← Nat.div_add_mod j w]
  have hb := Nat.mod_lt j hw
  generalize j / w = i
  generalize j % w = b at hb
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pack hm hb, testBit_pack small hb,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases lt : b < w - P
  · rw [show P + (w*i + b) = w*i + (P + b) by omega, testBit_pack hy (by omega)]
    cases decide (i < n) <;> simp [lt]
  · simp only [lt, decide_false, Bool.and_false]
    by_cases hi : i < n
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hy i hi)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    · simp [hi]

theorem Fits.and {y z : Nat → Nat} {p q : Nat} (h : Fits w n y p) (k : Fits w n z q) (hw : 0 < w) :
    Fits w n (fun i => y i &&& z i) (p &&& q) := by
  refine ⟨?_, fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (h.2 i hi)⟩
  rw [h.1, k.1]
  exact pack_and hw h.2 k.2

/-- Twice as many lanes: `q` above `p`. -/
theorem Fits.append {y z : Nat → Nat} {p q : Nat} (h : Fits w n y p) (k : Fits w n z q) :
    Fits w (n+n) (fun i => if i < n then y i else z (i-n)) (p + 2^(w*n) * q) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [pack_append, h.1, k.1]
    congr 1
    · exact pack_congr fun i hi => by simp [hi]
    · congr 1
      exact pack_congr fun i _ => by
        simp only [show ¬ (n + i < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · by_cases lt : i < n
    · simp [lt, h.2 i lt]
    · simp only [lt, ↓reduceIte]; exact k.2 (i-n) (by omega)

theorem Fits.add {y z : Nat → Nat} {p q : Nat} (h : Fits w n y p) (k : Fits w n z q)
    (lt : ∀ i < n, y i + z i < 2^w) : Fits w n (fun i => y i + z i) (p + q) :=
  ⟨by rw [h.1, k.1, pack_add], lt⟩

theorem Fits.sub {y z : Nat → Nat} {p q : Nat} (h : Fits w n y p) (k : Fits w n z q)
    (le : ∀ i < n, z i ≤ y i) : Fits w n (fun i => y i - z i) (p - q) := by
  have e : pack w (fun i => y i - z i) n + pack w z n = pack w y n := by
    rw [← pack_add]; exact pack_congr fun i hi => Nat.sub_add_cancel (le i hi)
  refine ⟨?_, fun i hi => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (h.2 i hi)⟩
  rw [h.1, k.1]
  omega

theorem Fits.smul {y : Nat → Nat} {p : Nat} (h : Fits w n y p) (c : Nat)
    (lt : ∀ i < n, c * y i < 2^w) : Fits w n (fun i => c * y i) (c * p) :=
  ⟨by rw [h.1, pack_mul], lt⟩

/-- Lane `i` is 1 if `a ≤ y i`, else 0. -/
def atLeast (w t a one p : Nat) : Nat := ((p + (2^t - a) * one) >>> t) &&& (2^(w-t) - 1) * one

theorem Fits.atLeast {y : Nat → Nat} {p t a : Nat} (h : Fits w n y p) (hy : ∀ i < n, y i < 2^t)
    (ha : a ≤ 2^t) (ht : t < w) :
    Fits w n (fun i => if a ≤ y i then 1 else 0) (atLeast w t a (pack w (fun _ => 1) n) p) := by
  have sum : Fits w n (fun i => y i + (2^t - a)) (p + (2^t - a) * pack w (fun _ => 1) n) := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [h.1, ← pack_const, ← pack_add]
    · show y i + (2^t - a) < 2^w
      have := hy i hi
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show t+1 ≤ w by omega)
      rw [Nat.pow_succ] at this
      omega
  have s := sum.shift ht
  unfold AsIf.Trig.atLeast
  rw [show (2^(w-t) - 1) * pack w (fun _ => 1) n = pack w (fun _ => 2^(w-t) - 1) n from
    (pack_const _).symm]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [s.1]
    apply pack_congr
    intro i hi
    have := hy i hi
    rw [Nat.shiftRight_eq_div_pow]
    split
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  · have := Nat.one_lt_two_pow (n := w) (by omega)
    dsimp only
    split <;> omega

end AsIf.Trig
