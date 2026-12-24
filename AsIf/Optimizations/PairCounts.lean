import AsIf.Optimizations.SharedCorrWords

/-!
# Distances of rows of zeros and ones from four counts

SciPy's distances of two boolean rows add one term for each column in binary64. The patch counts how
often the pairs (1,1), (1,0), (0,1) and (0,0) occur and adds four products instead.

`weighted` proves that both sums are the same word, for each term that is 0 or 1 and up to 2^53
columns. `from_ones` gives the four counts from the ones in each row and in both, which
`ByteCounts` counts. Words round to nearest and products are not fused. Not covered: the compiled code, the packing of a row into words, and terms
that are not 0 or 1, such as those of `minkowski` with a negative power.
-/

namespace AsIf.Optimizations.PairCounts

set_option exponentiation.threshold 2100

open AsIf.Float64 SharedCorrWords EFT
open Fused hiding sign
open Grid hiding step
open List

/-! Whole numbers up to 2^53 -/

/-- The word of the number `n` -/
def whole (n : Nat) : Word := store ((n * 2^1074 : Nat) : Int) false

variable {a b n : Nat}

theorem fits (h : n ≤ 2^53) : Fits F ((n * 2^1074 : Nat) : Int) := by
  have top : value F.n (F.inf - 1) = (2^53 - 1) * 2^2045 := by decide +kernel
  have room : n * 2^1074 ≤ value F.n (F.inf - 1) := by
    rw [top]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (by decide +kernel)
  unfold Fits
  rw [Int.natAbs_natCast]
  rcases Nat.lt_or_eq_of_le h with lt | rfl
  · exact exists_code_of_mant F (by simpa [F, Format.binary64] using lt) room
  · have e : 2^53 * 2^1074 = 2^52 * 2^1075 := by decide +kernel
    rw [e] at room ⊢
    exact exists_code_of_mant F (by decide) room

theorem whole_val (h : n ≤ 2^53) :
    finite (whole n) ∧ val (whole n) = ((n * 2^1074 : Nat) : Int) :=
  (store_result _ _).exact (fits h)

private theorem nonneg (x : Nat) : negative (x : Int) false = false := by
  simp [negative]

theorem whole_sign (n : Nat) : sign (whole n) = false := by
  unfold sign whole
  rw [stored, nonneg]
  have le := (round_correct F (by decide : 0 < 1) ((n * 2^1074 : Nat) : Int).natAbs).1
  have lt := Nat.lt_of_le_of_lt le F.room
  simp only [Format.pack, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Nat.not_le]
  exact lt

theorem whole_zero : whole 0 = 0#64 := by decide +kernel
theorem whole_one : whole 1 = one := by decide +kernel

theorem whole_up (n : Nat) : Up (whole n) := by
  intro e
  have s := whole_sign n
  rw [e] at s
  exact absurd s (by decide)

theorem add_whole (h : a + b ≤ 2^53) : add (whole a) (whole b) = whole (a + b) := by
  obtain ⟨fa, va⟩ := whole_val (n := a) (by omega)
  obtain ⟨fb, vb⟩ := whole_val (n := b) (by omega)
  rw [add_store fa fb, va, vb, whole_sign, whole_sign]
  unfold whole
  rw [Nat.add_mul, Int.natCast_add]
  rfl

theorem mul_whole (ha : a ≤ 2^53) (hb : b ≤ 2^53) (h : a * b ≤ 2^53) :
    mul (whole a) (whole b) = whole (a * b) := by
  obtain ⟨fa, va⟩ := whole_val ha
  obtain ⟨fb, vb⟩ := whole_val hb
  obtain ⟨i, hi, e⟩ := fits h
  have le := Nat.le_of_lt hi
  rw [Int.natAbs_natCast] at e
  apply BitVec.eq_of_toNat_eq
  rw [mul_code fa fb, va, vb, whole_sign, whole_sign, ← Int.natCast_mul, Bool.xor_self, nonneg,
    Int.natAbs_natCast]
  unfold whole
  rw [stored, nonneg, Int.natAbs_natCast]
  have s : Product.scale F = 2^1074 := by decide +kernel
  have p : a * 2^1074 * (b * 2^1074) = Product.scale F * value F.n i := by
    rw [e, s, Nat.mul_right_comm, ← Nat.mul_assoc, Nat.mul_comm (2^1074)]
  have q : a * b * 2^1074 = 1 * value F.n i := by rw [e, Nat.one_mul]
  rw [p, q, round_exact F (Product.positive F) le, round_exact F (by decide) le]

/-! The sum over the columns -/

/-- A sum from left to right of terms +0, -0 and 1 is their number, whatever their order. -/
theorem fold (t : List Word) (h : ∀ w ∈ t, w = 0#64 ∨ w = minusZero ∨ w = one) :
    ∀ n, n + t.length ≤ 2^53 → t.foldl add (whole n) = whole (n + t.countP (· == one)) := by
  induction t with
  | nil => intro n _; rfl
  | cons w t ih =>
    intro n le
    rw [length_cons] at le
    have rest := ih fun v m => h v (mem_cons_of_mem _ m)
    rw [foldl_cons, countP_cons]
    have fin := (whole_val (n := n) (by omega)).1
    rcases h w mem_cons_self with rfl | rfl | rfl
    · rw [add_small fin (whole_up n) (show Small 0#64 from rfl), rest n (by omega)]
      simp [show ((0#64 : Word) == one) = false by decide]
    · rw [add_small fin (whole_up n) (by unfold Small; decide), rest n (by omega)]
      simp [show (minusZero == one) = false by decide]
    · rw [← whole_one, add_whole (by omega), rest (n + 1) (by omega)]
      rw [whole_one]
      simp only [BEq.rfl, ↓reduceIte]
      congr 1; omega

def bit (e : Bool) : Word := if e then one else 0#64

/-- How many columns of `l` have `p` in the row `x` and `q` in the row `y` -/
def kind (x y : Nat → Bool) (l : List Nat) (p q : Bool) : Nat :=
  l.countP fun j => x j == p && y j == q

theorem kinds (e : Bool → Bool → Bool) (x y : Nat → Bool) (l : List Nat) :
    l.countP (fun j => e (x j) (y j)) =
      kind x y l true true * (e true true).toNat + kind x y l true false * (e true false).toNat +
      kind x y l false true * (e false true).toNat + kind x y l false false * (e false false).toNat ∧
    kind x y l true true + kind x y l true false + kind x y l false true + kind x y l false false =
      l.length := by
  induction l with
  | nil => simp [kind]
  | cons j l ih =>
    obtain ⟨s, m⟩ := ih
    unfold kind at *
    have t (p : Bool) : (if p = true then 1 else 0) = p.toNat := by cases p <;> rfl
    simp only [countP_cons, length_cons, s, t]
    generalize countP (fun j => x j == true && y j == true) l = a at m ⊢
    generalize countP (fun j => x j == true && y j == false) l = b at m ⊢
    generalize countP (fun j => x j == false && y j == true) l = c at m ⊢
    generalize countP (fun j => x j == false && y j == false) l = d at m ⊢
    constructor
    · cases x j <;> cases y j <;> simp [Nat.add_mul] <;> omega
    · cases x j <;> cases y j <;> simp <;> omega

/-- The new counts: ones in each row and in both of them -/
theorem from_ones (x y : Nat → Bool) (l : List Nat) :
    let both := l.countP fun j => x j && y j
    kind x y l true true = both ∧ kind x y l true false = l.countP x - both ∧
    kind x y l false true = l.countP y - both ∧
    (kind x y l false false : Int) = (l.length : Int) - l.countP x - l.countP y + both := by
  have b := (kinds (fun p q => p && q) x y l).1
  have r := (kinds (fun p _ => p) x y l).1
  have c := (kinds (fun _ q => q) x y l).1
  have m := (kinds (fun p _ => p) x y l).2
  simp only [Bool.and_self, Bool.and_false, Bool.and_true, Bool.toNat_true, Bool.toNat_false,
    Nat.mul_one, Nat.mul_zero, Nat.add_zero] at b r c
  change countP x l = _ at r
  change countP y l = _ at c
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The sum of a term over all columns is the sum of four products. -/
theorem weighted (e : Bool → Bool → Bool) (x y : Nat → Bool) (m : Nat) (h : m ≤ 2^53) :
    let k := kind x y (range m)
    ((range m).map fun j => bit (e (x j) (y j))).foldl add 0#64 =
      add (add (add (mul (whole (k true true)) (bit (e true true)))
        (mul (whole (k true false)) (bit (e true false))))
        (mul (whole (k false true)) (bit (e false true))))
        (mul (whole (k false false)) (bit (e false false))) := by
  intro k
  obtain ⟨s, len⟩ := kinds e x y (range m)
  rw [length_range] at len
  have bits (p : Bool) : bit p = whole p.toNat := by
    cases p
    · exact whole_zero.symm
    · exact whole_one.symm
  have le (p : Bool) (c : Nat) : c * p.toNat ≤ c := by cases p <;> simp
  have product (p : Bool) (c : Nat) (hc : c ≤ 2^53) :
      mul (whole c) (bit p) = whole (c * p.toNat) := by
    rw [bits]
    exact mul_whole hc (by cases p <;> decide) (Nat.le_trans (le p c) hc)
  have h1 := le (e true true) (k true true)
  have h2 := le (e true false) (k true false)
  have h3 := le (e false true) (k false true)
  have h4 := le (e false false) (k false false)
  change k true true + k true false + k false true + k false false = m at len
  rw [product _ _ (by omega), product _ _ (by omega), product _ _ (by omega),
    product _ _ (by omega), add_whole (by omega), add_whole (by omega), add_whole (by omega),
    ← whole_zero, fold]
  · rw [Nat.zero_add, countP_map]
    congr 1
    rw [← s]
    apply countP_congr
    intro j _
    cases h : e (x j) (y j) <;> simp [bit, h] <;> decide
  · intro w hw
    obtain ⟨j, -, rfl⟩ := mem_map.mp hw
    cases e (x j) (y j)
    · exact .inl rfl
    · exact .inr (.inr rfl)
  · simpa using h

/-- One column more is too many: the sum from left to right stays at 2^53. -/
theorem too_many : add (whole (2^53)) one = whole (2^53) ∧ whole (2^53) ≠ whole (2^53 + 2) := by
  decide +kernel

end AsIf.Optimizations.PairCounts
