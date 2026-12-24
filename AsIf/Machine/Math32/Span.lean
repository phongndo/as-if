import AsIf.Machine.Math32.Flags
import AsIf.Float.Exact32

/-!
Conditions on one word of 32 bits, decided with intervals. `Cond.set c` is the set of the words `x`
with `c.holds x`, as a list of intervals, and `Cond.holds_eq` says so. The conditions are
comparisons with a constant, of words with and without sign and of binary32 numbers. The word that
is compared can be `x` without its sign, with the other sign, shifted, or plus a constant.

`word_cases` keeps the set of the values that `x` can have on a path of the program. With it a later
condition of the program or of the definition is true, false or open, and a path that no `x` takes
has an empty set.
-/

namespace AsIf.Machine

open AsIf.MathCore Grid EFT EFT.Lane

/-- Intervals of numbers, with both ends. -/
abbrev Span := List (Nat × Nat)

namespace Span

def within (a b n : Nat) : Bool := Nat.ble a n && Nat.ble n b

def mem (n : Nat) : Span → Bool
  | [] => false
  | (a, b)::l => within a b n || mem n l

/-- `[a, b]`, or nothing. -/
def one (a b : Nat) (l : Span) : Span := cond (Nat.ble a b) ((a, b)::l) l

def cut (a b : Nat) : Span → Span
  | [] => []
  | (c, d)::l => one (Nat.max a c) (Nat.min b d) (cut a b l)

def remove (a b : Nat) : Span → Span
  | [] => []
  | (c, d)::l => cond (Nat.blt b c || Nat.blt d a || Nat.blt b a) ((c, d)::remove a b l)
      (cond (Nat.blt c a) ((c, a-1)::one (b+1) d (remove a b l)) (one (b+1) d (remove a b l)))

def inter (S : Span) : Span → Span
  | [] => []
  | (a, b)::l => cut a b S ++ inter S l

def minus (S : Span) : Span → Span
  | [] => S
  | (a, b)::l => remove a b (minus S l)

variable (n a b : Nat) (S T : Span)

theorem mem_append : mem n (S ++ T) = (mem n S || mem n T) := by
  induction S with
  | nil => rfl
  | cons p l ih => rw [List.cons_append, mem, mem, ih, Bool.or_assoc]

theorem within_iff : within a b n = true ↔ a ≤ n ∧ n ≤ b := by
  unfold within; rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]

theorem mem_one (l : Span) : mem n (one a b l) = (within a b n || mem n l) := by
  unfold one
  cases h : Nat.ble a b with
  | true => rfl
  | false =>
    have h : ¬ a ≤ b := fun g => by rw [Nat.ble_eq.mpr g] at h; cases h
    have : within a b n = false := by
      rw [← Bool.not_eq_true, within_iff]; omega
    rw [this, Bool.false_or]; rfl

theorem mem_cut : mem n (cut a b S) = (mem n S && within a b n) := by
  induction S with
  | nil => rfl
  | cons p l ih =>
    rw [cut, mem_one, ih, mem, Bool.and_or_distrib_right]
    congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, within_iff, within_iff, within_iff]
    change max a p.1 ≤ n ∧ n ≤ min b p.2 ↔ _
    omega

theorem mem_remove : mem n (remove a b S) = (mem n S && !within a b n) := by
  induction S with
  | nil => rfl
  | cons p l ih =>
    have iff : ∀ {x y : Bool}, (x = true ↔ y = true) → x = y := fun h => Bool.eq_iff_iff.mpr h
    rw [remove, mem]
    cases h : Nat.blt b p.1 || Nat.blt p.2 a || Nat.blt b a with
    | true =>
      rw [Bool.cond_true, mem, ih]
      apply iff
      simp only [Bool.or_eq_true, Nat.blt_eq] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        within_iff]
      generalize mem n l = m
      cases m <;> simp <;> omega
    | false =>
      rw [Bool.cond_false]
      have h : ¬ (b < p.1 ∨ p.2 < a) ∧ ¬ b < a := by
        rw [← Bool.not_eq_true] at h
        simp only [Bool.or_eq_true, Nat.blt_eq] at h
        omega
      cases g : Nat.blt p.1 a with
      | true =>
        have g := Nat.blt_eq.mp g
        rw [Bool.cond_true, mem, mem_one, ih]
        apply iff
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          within_iff]
        generalize mem n l = m
        cases m <;> simp <;> omega
      | false =>
        have g : ¬ p.1 < a := fun e => by rw [Nat.blt_eq.mpr e] at g; cases g
        rw [Bool.cond_false, mem_one, ih]
        apply iff
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          within_iff]
        generalize mem n l = m
        cases m <;> simp <;> omega

theorem mem_inter : mem n (inter S T) = (mem n S && mem n T) := by
  induction T with
  | nil => rw [inter, mem, Bool.and_false]
  | cons p l ih => rw [inter, mem_append, mem_cut, ih, mem, Bool.and_or_distrib_left]

theorem mem_minus : mem n (minus S T) = (mem n S && !mem n T) := by
  induction T with
  | nil => rw [minus, mem, Bool.not_false, Bool.and_true]
  | cons p l ih =>
    rw [minus, mem_remove, ih, mem, Bool.not_or, Bool.and_assoc, Bool.and_comm (!mem n l)]

/-! ### The words that a step takes into a set -/

/-- What is done with a word before it is compared. -/
inductive Step
  /-- `x &&& 0x7fffffff` -/
  | abs
  /-- `x ^^^ 0x80000000` -/
  | neg
  /-- `x &&& 0x80000000` -/
  | sign
  /-- `x >>> k` -/
  | shr (k : Nat)
  /-- `x >>> k` without the sign, for `k < 31` -/
  | exponent (k : Nat)
  /-- `x + c` and `x - c` -/
  | add (c : Nat)
  | sub (c : Nat)

def Step.eval : Step → W → W
  | abs, x => x &&& 0x7fffffff#32
  | neg, x => x ^^^ 0x80000000#32
  | sign, x => x &&& 0x80000000#32
  | shr k, x => x >>> k
  | exponent k, x => cond (Nat.blt k 31) (x >>> k &&& BitVec.ofNat 32 (2^(31-k) - 1)) x
  | add c, x => x + BitVec.ofNat 32 c
  | sub c, x => x - BitVec.ofNat 32 c

/-- `f` on both ends of each interval. -/
def ends (f : Nat → Nat) (g : Nat → Nat) : Span → Span
  | [] => []
  | (a, b)::l => (f a, g b)::ends f g l

/-- The words that are in `T` without their sign. -/
def signless (T : Span) : Span :=
  cut 0 0x7fffffff T ++ ends (· + 0x80000000) (· + 0x80000000) (cut 0 0x7fffffff T)

/-- The words with `x + c` in `T`. -/
def plus (c : Nat) (T : Span) : Span :=
  ends (· - c % 2^32) (· - c % 2^32) (cut (c % 2^32) 0xffffffff T) ++
  ends (· + (2^32 - c % 2^32)) (· + (2^32 - c % 2^32))
    (cut 0 (c % 2^32 - 1) (cond (Nat.beq (c % 2^32) 0) [] T))

def Step.pre : Step → Span → Span
  | abs, T => signless T
  | neg, T => ends (· - 0x80000000) (· - 0x80000000) (cut 0x80000000 0xffffffff T) ++
      ends (· + 0x80000000) (· + 0x80000000) (cut 0 0x7fffffff T)
  | sign, T => cond (mem 0 T) [(0, 0x7fffffff)] [] ++
      cond (mem 0x80000000 T) [(0x80000000, 0xffffffff)] []
  | shr k, T => ends (· * 2^k) (· * 2^k + (2^k - 1)) T
  | exponent k, T => cond (Nat.blt k 31) (signless (ends (· * 2^k) (· * 2^k + (2^k - 1)) T)) T
  | add c, T => plus c T
  | sub c, T => plus (2^32 - c % 2^32) T

theorem mem_up (d : Nat) : mem n (ends (· + d) (· + d) T) = (Nat.ble d n && mem (n - d) T) := by
  induction T with
  | nil => exact (Bool.and_false _).symm
  | cons p l ih =>
    rw [ends, mem, mem, ih, Bool.and_or_distrib_left]
    congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, within_iff, within_iff, Nat.ble_eq]
    change p.1 + d ≤ n ∧ n ≤ p.2 + d ↔ _
    omega

theorem mem_down (d b : Nat) :
    mem n (ends (· - d) (· - d) (cut d b T)) = (mem (n + d) T && Nat.ble (n + d) b) := by
  induction T with
  | nil => rfl
  | cons p l ih =>
    rw [cut, one]
    cases h : Nat.ble (Nat.max d p.1) (Nat.min b p.2) with
    | true =>
      have h : max d p.1 ≤ min b p.2 := Nat.ble_eq.mp h
      rw [Bool.cond_true, ends, mem, mem, ih, Bool.and_or_distrib_right]
      congr 1
      rw [Bool.eq_iff_iff, Bool.and_eq_true, within_iff, within_iff, Nat.ble_eq]
      change max d p.1 - d ≤ n ∧ n ≤ min b p.2 - d ↔ _
      omega
    | false =>
      have h : ¬ max d p.1 ≤ min b p.2 := fun g => by
        rw [show Nat.ble (Nat.max d p.1) (Nat.min b p.2) = true from Nat.ble_eq.mpr g] at h; cases h
      rw [Bool.cond_false, ih, mem, Bool.and_or_distrib_right]
      rw [show (within p.1 p.2 (n + d) && Nat.ble (n + d) b) = false from ?_, Bool.false_or]
      rw [← Bool.not_eq_true, Bool.and_eq_true, within_iff, Nat.ble_eq]
      omega

theorem mem_mul (k : Nat) :
    mem n (ends (· * 2^k) (· * 2^k + (2^k - 1)) T) = mem (n / 2^k) T := by
  have pos := Nat.two_pow_pos k
  induction T with
  | nil => rfl
  | cons p l ih =>
    rw [ends, mem, mem, ih]
    congr 1
    rw [Bool.eq_iff_iff, within_iff, within_iff, Nat.le_div_iff_mul_le pos,
      ← Nat.lt_succ_iff (n := p.2), Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    change p.1 * 2^k ≤ n ∧ n ≤ p.2 * 2^k + (2^k - 1) ↔ _
    omega

theorem mem_if (c : Bool) : mem n (cond c S []) = (c && mem n S) := by cases c <;> rfl

theorem beq_zero {p : Nat} : (Nat.beq p 0 = true ↔ p = 0) ∧ (Nat.beq p 0 = false ↔ p ≠ 0) := by
  cases p with
  | zero => decide
  | succ p => exact ⟨by constructor <;> nofun, by constructor <;> intro _ <;> first | rfl | nofun⟩

theorem ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h
theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega
theorem within_true {a b : Nat} (h : a ≤ n ∧ n ≤ b) : within a b n = true := (within_iff ..).mpr h
theorem within_false {a b : Nat} (h : ¬ (a ≤ n ∧ n ≤ b)) : within a b n = false := by
  rw [← Bool.not_eq_true, within_iff]; exact h

theorem mem_signless (x : W) : mem x.toNat (signless T) = mem (x &&& 0x7fffffff#32).toNat T := by
  have lt := x.isLt
  have e : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  rw [signless, mem_append, e, mem_up, mem_cut, mem_cut]
  by_cases h : x.toNat < 2^31
  · rw [Nat.mod_eq_of_lt h, within_true _ (by omega), ble_false (by omega), Bool.and_true,
      Bool.false_and, Bool.or_false]
  · rw [within_false _ (by omega), ble_true (by omega), within_true _ (by omega), Bool.and_true,
      Bool.and_false, Bool.false_or, Bool.true_and,
      show x.toNat % 2^31 = x.toNat - 0x80000000 by omega]

theorem exponent_shr (x : W) (k : Nat) (h : k < 31) :
    x >>> k &&& BitVec.ofNat 32 (2^(31-k) - 1) = (x &&& 0x7fffffff#32) >>> k := by
  have two : 2^31 = 2^k * 2^(31-k) := by rw [← Nat.pow_add]; congr 1; omega
  have pos := Nat.two_pow_pos (31-k)
  have le : 2^(31-k) ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_and, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  change _ = (x.toNat &&& (2^31 - 1)) >>> k
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, two,
    Nat.mod_mul_right_div_self]

theorem mem_plus (c : Nat) (x : W) :
    mem x.toNat (plus c T) = mem (x + BitVec.ofNat 32 c).toNat T := by
  have lt := x.isLt
  have e : (x + BitVec.ofNat 32 c).toNat = (x.toNat + c % 2^32) % 2^32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have l := Nat.mod_lt c (Nat.two_pow_pos 32)
  rw [plus, mem_append, mem_up, mem_down, mem_cut, e]
  generalize c % 2^32 = d at *
  by_cases h : x.toNat + d < 2^32
  · rw [ble_true (by omega), ble_false (by omega), Bool.and_true, Bool.false_and, Bool.or_false,
      Nat.mod_eq_of_lt h]
  · rw [ble_false (by omega), ble_true (by omega), within_true _ (by omega), Bool.and_false,
      Bool.false_or, Bool.and_true, Bool.true_and,
      show (x.toNat + d) % 2^32 = x.toNat - (2^32 - d) by omega,
      beq_zero.2.mpr (show d ≠ 0 by omega)]
    rfl

theorem Step.mem_pre (s : Step) (x : W) : mem x.toNat (s.pre T) = mem (s.eval x).toNat T := by
  have lt := x.isLt
  cases s with
  | abs => exact mem_signless T x
  | exponent k =>
    rw [pre, eval]
    cases h : Nat.blt k 31 with
    | true =>
      rw [Bool.cond_true, Bool.cond_true, exponent_shr x k (Nat.blt_eq.mp h), mem_signless, mem_mul,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    | false => rfl
  | neg =>
    have e : (x ^^^ 0x80000000#32).toNat = x.toNat ^^^ 2^31 := BitVec.toNat_xor ..
    have m : (x ^^^ 0x80000000#32).toNat % 2^31 = x.toNat % 2^31 := by
      rw [e, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
    have z : 2^31 ≤ (x ^^^ 0x80000000#32).toNat ↔ ¬ 2^31 ≤ x.toNat := neg_zero_iff x
    have l := (x ^^^ 0x80000000#32).isLt
    rw [pre, eval, mem_append, mem_up, mem_down, mem_cut]
    by_cases h : x.toNat < 2^31
    · rw [ble_true (by omega), ble_false (by omega), Bool.and_true, Bool.false_and, Bool.or_false,
        show (x ^^^ 0x80000000#32).toNat = x.toNat + 0x80000000 by omega]
    · rw [ble_false (by omega), ble_true (by omega), within_true _ (by omega), Bool.and_false,
        Bool.false_or, Bool.and_true, Bool.true_and,
        show (x ^^^ 0x80000000#32).toNat = x.toNat - 0x80000000 by omega]
  | sign =>
    have e : (x &&& 0x80000000#32).toNat = x.toNat / 2^31 * 2^31 := by
      rw [BitVec.toNat_and]
      change x.toNat &&& 2^31 = _
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
      by_cases h : 31 = i
      · subst h; rw [decide_eq_true rfl, decide_eq_true (Nat.le_refl _), Bool.and_true,
        Bool.true_and]
      · rw [decide_eq_false h, Bool.and_false]
        by_cases g : 31 ≤ i
        · rw [decide_eq_true g, Bool.true_and, show i - 31 + 31 = i by omega,
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide)
              (show 32 ≤ i by omega)))]
        · rw [decide_eq_false g, Bool.false_and]
    rw [pre, eval, mem_append, mem_if, mem_if, mem, mem, mem, mem, Bool.or_false, Bool.or_false, e]
    by_cases h : x.toNat < 2^31
    · rw [within_true _ (by omega), within_false _ (by omega), Bool.and_true, Bool.and_false,
        Bool.or_false, show x.toNat / 2^31 * 2^31 = 0 by omega]
    · rw [within_false _ (by omega), within_true _ (by omega), Bool.and_true, Bool.and_false,
        Bool.false_or, show x.toNat / 2^31 * 2^31 = 0x80000000 by omega]
  | shr k => rw [pre, eval, mem_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  | add c => exact mem_plus T c x
  | sub c =>
    have e : x - BitVec.ofNat 32 c = x + BitVec.ofNat 32 (2^32 - c % 2^32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [pre, eval, e]; exact mem_plus T _ x

/-! ### Comparisons with a constant -/

/-- The words with the places from `lo` to `hi`, for `1 ≤ lo`. -/
def codes (lo hi : Nat) : Span :=
  cond (Nat.ble 0x7f800001 hi) [(lo - 0x7f800001, Nat.min 0x7f800000 (hi - 0x7f800001))] [] ++
  cond (Nat.ble lo 0x7f800001) [(0x80000000 + (0x7f800001 - hi),
    0x80000000 + Nat.min 0x7f800000 (0x7f800001 - lo))] []

/-- The place of the number with the code `n`, as `rank`. -/
def place (n : Nat) : Nat := cond (Nat.blt 0x7f800000 (n % 0x80000000)) 0
  (cond (Nat.ble 0x80000000 n) (0x7f800001 - n % 0x80000000) (0x7f800001 + n))

theorem rank_place (a : W) : rank a = place a.toNat := by
  have lt := a.isLt
  unfold place
  by_cases h : 0x7f800000 < a.toNat % 2^31
  · rw [show Nat.blt 0x7f800000 (a.toNat % 0x80000000) = true from Nat.blt_eq.mpr h, Bool.cond_true]
    exact Ordered.word_nan h
  · rw [show Nat.blt 0x7f800000 (a.toNat % 0x80000000) = false by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h, Bool.cond_false]
    have e := Ordered.word_of_nonnan F (d := a.toNat) (by change a.toNat < 2 * 2^31; omega)
      (by change a.toNat % 2^31 ≤ 0x7f800000; omega)
    unfold rank
    rw [e]
    unfold Ordered.signed Ordered.zero
    change (if decide (2^31 ≤ a.toNat) = true then 0x7f800000 + 1 - a.toNat % 2^31
      else 0x7f800000 + 1 + a.toNat % 2^31) = _
    by_cases g : 2^31 ≤ a.toNat
    · rw [ble_true g, decide_eq_true g]; rfl
    · rw [ble_false (by omega), decide_eq_false g, Nat.mod_eq_of_lt (by omega)]; rfl

theorem mem_codes {lo hi : Nat} (h : 1 ≤ lo) (l : n < 2^32) :
    mem n (codes lo hi) = (Nat.ble lo (place n) && Nat.ble (place n) hi) := by
  unfold codes place
  rw [mem_append, mem_if, mem_if, mem, mem, mem, mem, Bool.or_false, Bool.or_false]
  have rule : ∀ {p q : Prop} {x y z u : Bool}, (x = true ↔ p) → True := fun _ => trivial
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, within_iff, Nat.ble_eq]
  have m (a b : Nat) : Nat.min a b = min a b := rfl
  rw [m, m]
  cases h1 : Nat.blt 0x7f800000 (n % 0x80000000) with
  | true => have h1 := Nat.blt_eq.mp h1; rw [Bool.cond_true]; omega
  | false =>
    have h1 : ¬ 0x7f800000 < n % 0x80000000 := fun g => by rw [Nat.blt_eq.mpr g] at h1; cases h1
    rw [Bool.cond_false]
    cases h2 : Nat.ble 0x80000000 n with
    | true => have h2 := Nat.ble_eq.mp h2; rw [Bool.cond_true]; omega
    | false =>
      have h2 : ¬ 0x80000000 ≤ n := fun g => by rw [Nat.ble_eq.mpr g] at h2; cases h2
      rw [Bool.cond_false]; omega

/-- A comparison with the constant `k`. -/
inductive Test
  /-- `x < k` -/
  | ult
  /-- `k < x`, `x ≤ k` and `k ≤ x` -/
  | ugt | ule | uge
  /-- `x = k`, with the constant on the right or on the left -/
  | eq | eq'
  /-- `x < k` with signs -/
  | slt
  /-- `k < x` with signs -/
  | sgt
  /-- `x ≤ k` and `k ≤ x` with signs -/
  | sle | sge
  /-- `x < k`, `k < x`, `x ≤ k`, `k ≤ x` and `x = k` as floats -/
  | flt | fgt | fle | fge | feq | feq'
  /-- `x` is a NaN -/
  | nan

def Test.eval (t : Test) (k : Nat) (x : W) : Bool :=
  match t with
  | ult => BitVec.ult x (BitVec.ofNat 32 k)
  | ugt => BitVec.ult (BitVec.ofNat 32 k) x
  | ule => BitVec.ule x (BitVec.ofNat 32 k)
  | uge => BitVec.ule (BitVec.ofNat 32 k) x
  | eq => x == BitVec.ofNat 32 k
  | eq' => BitVec.ofNat 32 k == x
  | slt => BitVec.slt x (BitVec.ofNat 32 k)
  | sgt => BitVec.slt (BitVec.ofNat 32 k) x
  | sle => BitVec.sle x (BitVec.ofNat 32 k)
  | sge => BitVec.sle (BitVec.ofNat 32 k) x
  | flt => MathCore.flt x (BitVec.ofNat 32 k)
  | fgt => MathCore.flt (BitVec.ofNat 32 k) x
  | fle => MathCore.fle x (BitVec.ofNat 32 k)
  | fge => MathCore.fle (BitVec.ofNat 32 k) x
  | feq => MathCore.feq x (BitVec.ofNat 32 k)
  | feq' => MathCore.feq (BitVec.ofNat 32 k) x
  | nan => isNaN32 x

/-- The words with a sign that are below `k`. -/
def below (k : Nat) : Span :=
  cond (Nat.ble 0x80000000 k) (one 0x80000000 (k-1) []) ((0x80000000, 0xffffffff)::one 0 (k-1) [])

def full : Span := [(0, 0xffffffff)]

def notAbove (k : Nat) : Span := cond (Nat.beq k 0x7fffffff) full
  (cond (Nat.beq k 0xffffffff) [(0x80000000, 0xffffffff)] (below (k+1)))

def Test.set (t : Test) (k : Nat) : Span :=
  let k := k % 0x100000000
  match t with
  | ult => cond (Nat.beq k 0) [] [(0, k-1)]
  | uge => one k 0xffffffff []
  | ule => [(0, k)]
  | ugt => one (k+1) 0xffffffff []
  | eq | eq' => [(k, k)]
  | slt => cond (Nat.beq k 0) [(0x80000000, 0xffffffff)] (below k)
  | sge => minus full (cond (Nat.beq k 0) [(0x80000000, 0xffffffff)] (below k))
  | sle => notAbove k
  | sgt => minus full (notAbove k)
  | flt => cond (Nat.beq (place k) 0) [] (codes 1 (place k - 1))
  | fgt => cond (Nat.beq (place k) 0) [] (codes (place k + 1) 0xff000001)
  | fle => cond (Nat.beq (place k) 0) [] (codes 1 (place k))
  | fge => cond (Nat.beq (place k) 0) [] (codes (place k) 0xff000001)
  | feq | feq' => cond (Nat.beq (place k) 0) [] (codes (place k) (place k))
  | nan => minus full (codes 1 0xff000001)

theorem place_le (n : Nat) (h : n < 2^32) : place n ≤ 0xff000001 := by
  unfold place
  cases h1 : Nat.blt 0x7f800000 (n % 0x80000000) with
  | true => exact Nat.zero_le _
  | false =>
    have h1 : ¬ 0x7f800000 < n % 0x80000000 := fun g => by rw [Nat.blt_eq.mpr g] at h1; cases h1
    rw [Bool.cond_false]
    cases h2 : Nat.ble 0x80000000 n with
    | true => rw [Bool.cond_true]; omega
    | false =>
      have h2 : ¬ 0x80000000 ≤ n := fun g => by rw [Nat.ble_eq.mpr g] at h2; cases h2
      rw [Bool.cond_false]; omega

theorem mem_all (h : n < 2^32) : mem n full = true := by
  rw [full, mem, within_true _ (by omega)]; rfl

theorem mem_place {lo hi : Nat} {p : Nat} (x : W) {b : Bool} (h : p ≠ 0 → 1 ≤ lo)
    (e : b = true ↔ p ≠ 0 ∧ lo ≤ rank x ∧ rank x ≤ hi) :
    mem x.toNat (cond (Nat.beq p 0) [] (codes lo hi)) = b := by
  rw [rank_place] at e
  rw [Bool.eq_iff_iff, e]
  cases z : Nat.beq p 0 with
  | true => rw [Bool.cond_true, mem]; simp [beq_zero.1.mp z]
  | false =>
    have z := beq_zero.2.mp z
    rw [Bool.cond_false, mem_codes _ (h z) x.isLt, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    simp [z]

theorem mem_below {k : Nat} (h : k < 2^32) (z : k ≠ 0) (x : W) :
    mem x.toNat (below k) = BitVec.slt x (BitVec.ofNat 32 k) := by
  have lt := x.isLt
  have e : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond, e]
  unfold below
  cases g : Nat.ble 0x80000000 k with
  | true =>
    have g := Nat.ble_eq.mp g
    rw [Bool.cond_true, mem_one, mem, Bool.or_false, within_iff]
    split <;> split <;> omega
  | false =>
    have g : ¬ 0x80000000 ≤ k := fun e => by rw [Nat.ble_eq.mpr e] at g; cases g
    rw [Bool.cond_false, mem, mem_one, mem, Bool.or_false, Bool.or_eq_true, within_iff, within_iff]
    split <;> split <;> omega

theorem mem_slt {k : Nat} (h : k < 2^32) (x : W) :
    mem x.toNat (cond (Nat.beq k 0) [(0x80000000, 0xffffffff)] (below k)) =
      BitVec.slt x (BitVec.ofNat 32 k) := by
  have lt := x.isLt
  cases z : Nat.beq k 0 with
  | true =>
    rw [beq_zero.1.mp z, Bool.cond_true, Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt,
      BitVec.toInt_eq_toNat_cond, mem, mem, Bool.or_false, within_iff]
    change _ ↔ _ < (0 : Int)
    split <;> omega
  | false => rw [Bool.cond_false, mem_below h (beq_zero.2.mp z)]

theorem slt_not (a b : W) : BitVec.sle a b = !BitVec.slt b a := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, BitVec.slt_iff_toInt_lt,
    BitVec.sle_iff_toInt_le]
  omega

theorem mem_sle {k : Nat} (m : k < 2^32) (x : W) :
    mem x.toNat (notAbove k) = BitVec.sle x (BitVec.ofNat 32 k) := by
  have lt := x.isLt
  have e : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m]
  have key : BitVec.sle x (BitVec.ofNat 32 k) = true ↔
      (if 2 * x.toNat < 2^32 then (x.toNat : Int) else x.toNat - 2^32) ≤
        if 2 * k < 2^32 then (k : Int) else k - 2^32 := by
    rw [BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e]
    split <;> split <;> omega
  unfold notAbove
  rw [Bool.eq_iff_iff, key]
  cases a : Nat.beq k 0x7fffffff with
  | true =>
    rw [Bool.cond_true, mem_all _ lt, Nat.eq_of_beq_eq_true a]
    split <;> split <;> simp <;> omega
  | false =>
    have a : k ≠ 0x7fffffff := Nat.ne_of_beq_eq_false a
    rw [Bool.cond_false]
    cases b : Nat.beq k 0xffffffff with
    | true =>
      rw [Bool.cond_true, mem, mem, Bool.or_false, within_iff, Nat.eq_of_beq_eq_true b]
      split <;> split <;> omega
    | false =>
      have b : k ≠ 0xffffffff := Nat.ne_of_beq_eq_false b
      have e' : (BitVec.ofNat 32 (k+1)).toNat = k+1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [Bool.cond_false, mem_below (by omega) (by omega),
        BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e']
      split <;> split <;> split <;> omega

theorem Test.mem_set (t : Test) (k : Nat) (x : W) : mem x.toNat (t.set k) = t.eval k x := by
  have lt := x.isLt
  have r : rank (BitVec.ofNat 32 k) = place (k % 0x100000000) := by
    rw [rank_place, BitVec.toNat_ofNat]
  have m : k % 0x100000000 < 2^32 := Nat.mod_lt _ (by decide)
  have top := place_le _ lt
  rw [← rank_place] at top
  have back : BitVec.ofNat 32 k = BitVec.ofNat 32 (k % 0x100000000) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  unfold Test.set Test.eval
  cases t <;> dsimp only
  case ult =>
    rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
    cases z : Nat.beq (k % 0x100000000) 0 with
    | true => have z := beq_zero.1.mp z; rw [Bool.cond_true, mem]; simp; omega
    | false =>
      have z := beq_zero.2.mp z
      rw [Bool.cond_false, mem, mem, Bool.or_false, within_iff]; omega
  case ugt =>
    rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, mem_one, mem,
      Bool.or_false, within_iff]
    omega
  case ule =>
    rw [Bool.eq_iff_iff, BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, mem, mem,
      Bool.or_false, within_iff]
    omega
  case uge =>
    rw [Bool.eq_iff_iff, BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, mem_one, mem,
      Bool.or_false, within_iff]
    omega
  case eq =>
    rw [Bool.eq_iff_iff, beq_iff_eq, mem, mem, Bool.or_false, within_iff, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat]
    omega
  case eq' =>
    rw [Bool.eq_iff_iff, beq_iff_eq, mem, mem, Bool.or_false, within_iff, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat]
    omega
  case slt => rw [back, mem_slt m]
  case sge => rw [back, mem_minus, mem_all _ lt, mem_slt m, slt_not, Bool.true_and]
  case sle => rw [back, mem_sle m]
  case sgt => rw [back, mem_minus, mem_all _ lt, mem_sle m, slt_not, Bool.true_and, Bool.not_not]
  case flt =>
    refine mem_place x (fun _ => Nat.le_refl _) ?_
    rw [flt_rank, decide_eq_true_eq, r]; omega
  case fgt =>
    refine mem_place x (fun _ => by omega) ?_
    rw [flt_rank, decide_eq_true_eq, r]; omega
  case fle =>
    refine mem_place x (fun _ => Nat.le_refl _) ?_
    rw [fle_rank, decide_eq_true_eq, r]; omega
  case fge =>
    refine mem_place x (fun _ => by omega) ?_
    rw [fle_rank, decide_eq_true_eq, r]; omega
  case feq =>
    refine mem_place x (fun _ => by omega) ?_
    rw [feq_rank, decide_eq_true_eq, r]; omega
  case feq' =>
    refine mem_place x (fun _ => by omega) ?_
    rw [feq_rank, decide_eq_true_eq, r]; omega
  case nan =>
    rw [mem_minus, mem_all _ lt, Bool.true_and, mem_codes _ (Nat.le_refl _) lt, isNaN32_rank,
      ← rank_place, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.ble_eq, decide_eq_true_eq]
    omega

/-! ### Conditions -/

/-- A condition on one word. -/
inductive Cond
  /-- The test `t` with the constant `k`, after the steps from the last to the first. -/
  | test (t : Test) (k : Nat) (l : List Step)
  | and (a b : Cond)
  | or (a b : Cond)
  /-- `a != b` -/
  | xor (a b : Cond)
  /-- `a == b` -/
  | iff (a b : Cond)
  | not (a : Cond)
  | lit (b : Bool)

def steps (x : W) : List Step → W
  | [] => x
  | s::l => s.eval (steps x l)

def Cond.holds (x : W) : Cond → Bool
  | test t k l => t.eval k (steps x l)
  | and a b => a.holds x && b.holds x
  | or a b => a.holds x || b.holds x
  | xor a b => a.holds x != b.holds x
  | iff a b => a.holds x == b.holds x
  | not a => !a.holds x
  | lit b => b

def pres (T : Span) : List Step → Span
  | [] => T
  | s::l => pres (s.pre T) l

def Cond.set : Cond → Span
  | test t k l => pres (t.set k) l
  | and a b => inter a.set b.set
  | or a b => a.set ++ minus b.set a.set
  | xor a b => minus a.set b.set ++ minus b.set a.set
  | iff a b => minus full (minus a.set b.set ++ minus b.set a.set)
  | not a => minus full a.set
  | lit b => cond b full []

theorem mem_pres (l : List Step) (x : W) :
    ∀ T, mem x.toNat (pres T l) = mem (steps x l).toNat T := by
  induction l with
  | nil => exact fun _ => rfl
  | cons s l ih => exact fun T => (ih _).trans (s.mem_pre T _)

theorem Cond.mem_set (c : Cond) (x : W) : mem x.toNat c.set = c.holds x := by
  induction c with
  | test t k l => exact (mem_pres l x _).trans (t.mem_set k _)
  | and a b ha hb => rw [set, holds, mem_inter, ha, hb]
  | or a b ha hb =>
    rw [set, holds, mem_append, mem_minus, ha, hb]; cases a.holds x <;> cases b.holds x <;> rfl
  | xor a b ha hb =>
    rw [set, holds, mem_append, mem_minus, mem_minus, ha, hb]
    cases a.holds x <;> cases b.holds x <;> rfl
  | iff a b ha hb =>
    rw [set, holds, mem_minus, mem_all _ x.isLt, mem_append, mem_minus, mem_minus, ha, hb]
    cases a.holds x <;> cases b.holds x <;> rfl
  | not a ha => rw [set, holds, mem_minus, ha, mem_all _ x.isLt, Bool.true_and]
  | lit b => cases b with
    | false => rfl
    | true => exact mem_all _ x.isLt

/-! ### Use -/

/-- `x` is in the set `S`. `word_cases` keeps a hypothesis of this form for each word that the
program compares with constants. -/
def Is (x : W) (S : Span) : Prop := mem x.toNat S = true

theorem Is.start (x : W) : Is x full := mem_all _ x.isLt

section
variable {x : W} {S T : Span} {c : Cond} {b : Bool}

theorem Is.yes (h : Is x S) (hc : c.holds x = b) (e : inter S c.set = T) (hb : b = true) :
    Is x T := by
  unfold Is at *
  rw [← e, mem_inter, h, c.mem_set, hc, hb]; rfl

theorem Is.no (h : Is x S) (hc : c.holds x = b) (e : minus S c.set = T) (hb : b = false) :
    Is x T := by
  unfold Is at *
  rw [← e, mem_minus, h, c.mem_set, hc, hb]; rfl

/-- A constant. -/
theorem Is.const {k : Nat} (h : k < 2^32) : Is (BitVec.ofNat 32 k) [(k, k)] := by
  unfold Is mem mem
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, within_true _ ⟨Nat.le_refl _, Nat.le_refl _⟩]; rfl

theorem Is.point {k : Nat} (h : Is x [(k, k)]) : x = BitVec.ofNat 32 k := by
  unfold Is mem mem at h
  rw [Bool.or_false, within_iff] at h
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_ofNat]; omega

/-- The words that are no NaN. -/
def numbers : Span := [(0, 0x7f800000), (0x80000000, 0xff800000)]

theorem Is.number (h : Is x S) (e : minus S numbers = []) : isNaN32 x = false := by
  have h' : mem x.toNat (minus S numbers) = false := by rw [e]; rfl
  rw [mem_minus, show mem x.toNat S = true from h, Bool.true_and, Bool.not_eq_false'] at h'
  unfold numbers mem mem mem at h'
  rw [Bool.or_false, Bool.or_eq_true, within_iff, within_iff] at h'
  refine decide_eq_false ?_
  change ¬ 0x7f800000 < x.toNat % 2^31
  omega

/-- The words that are a NaN. -/
def nans : Span := [(0x7f800001, 0x7fffffff), (0xff800001, 0xffffffff)]

theorem Is.nan (h : isNaN32 x = true) : Is x nans := by
  have h : 0x7f800000 < x.toNat % 2^31 := of_decide_eq_true h
  have := x.isLt
  unfold Is nans mem mem mem
  rw [Bool.or_false, Bool.or_eq_true, within_iff, within_iff]
  omega

theorem Is.absurd (h : Is x []) : False := nomatch h

/-- Two sets of values of the same word. -/
theorem Is.meet {U : Span} (h : Is x S) (g : Is x T) (e : inter S T = U) : Is x U := by
  unfold Is at *
  rw [← e, mem_inter, h, g]; rfl

theorem Is.not_minus (h : Is x S) (e : mem 0x80000000 S = false) : x ≠ 0x80000000#32 := fun g => by
  subst g
  exact nomatch (show mem 0x80000000 S = true from h).symm.trans e

theorem Is.true (h : Is x S) (hc : c.holds x = b) (e : minus S c.set = []) : b = true := by
  cases g : b with
  | true => rfl
  | false => exact (h.no hc e g).absurd.elim

theorem Is.false (h : Is x S) (hc : c.holds x = b) (e : inter S c.set = []) : b = false := by
  cases g : b with
  | false => rfl
  | true => exact (h.yes hc e g).absurd.elim
end

end Span

end AsIf.Machine
