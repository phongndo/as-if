import AsIf.Float64.Real

/-!
Polynomials that follow rational values, in units of `2^-320`: `AsIf/Float/Model.lean` with a unit
fine enough for double-double results, and room for 256 symbols. The symbols lie in `[-1,1]`. There
is one for each input, its position in an interval, and one for each rounding. A value is a
polynomial in the symbols plus a remainder, so errors that cancel in the program cancel here.

The layout is chosen for the Lean kernel, which evaluates the analysis. All coefficients are
natural numbers, with the negative ones in a second list. A product of symbols is one number with
six bits for each exponent.
-/

namespace AsIf.Float64.Model

set_option exponentiation.threshold 2200

/-- A coefficient and the exponents of its symbols. -/
abbrev Term := Nat × Nat

variable {ρ : Nat → Rat} {a b x y r s A B : Rat}

theorem _root_.AsIf.Float64.Within.add (h : Within x r) (g : Within y s) : Within (x+y) (r+s) := by
  unfold Within at *; grind

theorem _root_.AsIf.Float64.Within.neg (h : Within x r) : Within (-x) r := by
  unfold Within at *; grind

theorem _root_.AsIf.Float64.Within.mul (h : Within x r) (g : Within y s) : Within (x*y) (r*s) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  have p1 := Rat.mul_nonneg (show 0 ≤ r-x by grind) (show 0 ≤ s+y by grind)
  have p2 := Rat.mul_nonneg (show 0 ≤ r+x by grind) (show 0 ≤ s-y by grind)
  have p3 := Rat.mul_nonneg (show 0 ≤ r-x by grind) (show 0 ≤ s-y by grind)
  have p4 := Rat.mul_nonneg (show 0 ≤ r+x by grind) (show 0 ≤ s+y by grind)
  constructor <;> grind

theorem within_nat (n : Nat) : Within n n := by
  have : (0:Rat) ≤ n := by exact_mod_cast Nat.zero_le n
  constructor <;> grind

theorem within_zero (n : Nat) : Within (0-0) n := by
  have : (0:Rat) ≤ n := by exact_mod_cast Nat.zero_le n
  constructor <;> grind

theorem beq_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by subst h; simp

theorem beq_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)

theorem ble_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun e => Nat.not_le_of_lt h (Nat.le_of_ble_eq_true e)

theorem cast_sub {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = a - b := by
  have : (((a-b)+b : Nat) : Rat) = a := by rw [Nat.sub_add_cancel h]
  push_cast at this
  grind

theorem within_of_eq (h : x = 0) (n : Nat) : Within x n := by
  have : (0:Rat) ≤ n := by exact_mod_cast Nat.zero_le n
  constructor <;> grind

/-- All symbols lie in `[-1,1]`. -/
def Bounded (ρ : Nat → Rat) : Prop := ∀ i, Within (ρ i) 1

def power (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => x * power x n

theorem power_add (x : Rat) (m n : Nat) : power x (m+n) = power x m * power x n := by
  induction m with
  | zero => simp [power]
  | succ m ih => rw [Nat.succ_add]; simp only [power, ih]; grind

theorem power_within (h : Within x 1) (n : Nat) : Within (power x n) 1 := by
  induction n with
  | zero => exact within_nat 1
  | succ n ih => simpa [power] using h.mul ih

/-- The product that the number `c` stands for, over `n` symbols from `i`. -/
def monoFrom (ρ : Nat → Rat) : Nat → Nat → Nat → Rat
  | 0, _, _ => 1
  | n+1, i, c => power (ρ i) (c%64) * monoFrom ρ n (i+1) (c/64)

/-- The number of symbols. -/
def symbols : Nat := 256

def mono (ρ : Nat → Rat) (c : Nat) : Rat := monoFrom ρ symbols 0 c

theorem monoFrom_within (h : Bounded ρ) (n i c : Nat) : Within (monoFrom ρ n i c) 1 := by
  induction n generalizing i c with
  | zero => exact within_nat 1
  | succ n ih => simpa [monoFrom] using (power_within (h i) (c%64)).mul (ih (i+1) (c/64))

theorem mono_within (h : Bounded ρ) (c : Nat) : Within (mono ρ c) 1 := monoFrom_within h _ _ _

theorem monoFrom_zero (n i : Nat) : monoFrom ρ n i 0 = 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [monoFrom, Nat.zero_div, power, ih, Rat.mul_one]

theorem mono_zero : mono ρ 0 = 1 := monoFrom_zero _ _

theorem monoFrom_symbol {n k : Nat} (i : Nat) (h : k < n) :
    monoFrom ρ n i (64^k) = ρ (i+k) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [monoFrom, power, monoFrom_zero]
    | succ k =>
      rw [monoFrom, Nat.pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide),
        ih (i+1) (by omega), show i+1+k = i+(k+1) by omega]
      simp [power]

theorem mono_symbol {k : Nat} (h : k < symbols) : mono ρ (64^k) = ρ k := by
  rw [mono, monoFrom_symbol 0 h, Nat.zero_add]

/-- The top bit of each of `n` exponents. -/
def topsOf : Nat → Nat
  | 0 => 0
  | n+1 => topsOf n * 64 + 32

theorem monoFrom_add {n : Nat} (i a b : Nat) (ha : a &&& topsOf n = 0) (hb : b &&& topsOf n = 0) :
    monoFrom ρ n i (a+b) = monoFrom ρ n i a * monoFrom ρ n i b := by
  induction n generalizing i a b with
  | zero => simp [monoFrom]
  | succ n ih =>
    have split {c : Nat} (h : c &&& topsOf (n+1) = 0) :
        c%64 < 32 ∧ (c/64) &&& topsOf n = 0 := by
      have l := congrArg (· % 2^6) h
      have r := congrArg (· / 2^6) h
      simp only [Nat.and_mod_two_pow, Nat.and_div_two_pow, topsOf] at l r
      rw [show (topsOf n * 64 + 32) % 2^6 = 32 by omega] at l
      rw [show (topsOf n * 64 + 32) / 2^6 = topsOf n by omega] at r
      refine ⟨?_, by simpa using r⟩
      have small : c % 2^6 < 2^6 := Nat.mod_lt _ (by decide)
      have all : ∀ y : Fin 64, y.val &&& 32 = 0 → y.val < 32 := by decide
      exact all ⟨c%64, small⟩ (by simpa using l)
    have ⟨la, ra⟩ := split ha
    have ⟨lb, rb⟩ := split hb
    simp only [monoFrom]
    rw [show (a+b)%64 = a%64 + b%64 by omega, show (a+b)/64 = a/64 + b/64 by omega,
      ih _ _ _ ra rb, power_add]
    grind

/-- `topsOf symbols`, as a number. -/
def tops : Nat := (64^256-1)/63*32

theorem mono_add {a b : Nat} (ha : a &&& tops = 0) (hb : b &&& tops = 0) :
    mono ρ (a+b) = mono ρ a * mono ρ b :=
  have e : tops = topsOf symbols := by decide +kernel
  monoFrom_add 0 a b (e ▸ ha) (e ▸ hb)

/-! Sums of terms. Recursors are written out, because the kernel unfolds them faster. -/

def sum (ρ : Nat → Rat) : List Term → Rat
  | [] => 0
  | t::l => t.1 * mono ρ t.2 + sum ρ l

noncomputable def mag (l : List Term) : Nat := List.rec 0 (fun t _ ih => Nat.add t.1 ih) l

theorem mag_cons (t : Term) (l : List Term) : mag (t::l) = t.1 + mag l := rfl

theorem sum_within (h : Bounded ρ) (l : List Term) : Within (sum ρ l) (mag l) := by
  induction l with
  | nil => exact within_nat 0
  | cons t l ih =>
    have := ((within_nat t.1).mul (mono_within h t.2)).add ih
    simpa [sum, mag_cons] using this

/-- The coefficient of the constant term, if it comes first. -/
def head : List Term → Nat
  | [] => 0
  | t::_ => bif Nat.beq t.2 0 then t.1 else 0

theorem head_le (h : Bounded ρ) (l : List Term) :
    Within (sum ρ l - head l) (mag l - head l : Nat) ∧ head l ≤ mag l := by
  cases l with
  | nil => exact ⟨within_zero 0, Nat.le_refl _⟩
  | cons t l =>
    obtain ⟨c, m⟩ := t
    have rest := sum_within h (l := l)
    by_cases z : m = 0
    · subst z
      simp only [head, beq_of_eq, Bool.cond_true, mag_cons, sum, mono_zero]
      refine ⟨?_, Nat.le_add_right _ _⟩
      rw [Nat.add_sub_cancel_left]
      unfold Within at *; grind
    · simp only [head, beq_of_ne z, Bool.cond_false]
      have all := sum_within h (l := (c, m)::l)
      refine ⟨?_, Nat.zero_le _⟩
      rw [Nat.sub_zero]
      unfold Within at *; push_cast; grind

/-- Merge two sorted lists. The order only decides which terms are combined. -/
noncomputable def merge (l k : List Term) : List Term :=
  List.rec (motive := fun _ => List Term → List Term) (fun k => k)
    (fun a l f k => List.rec (motive := fun _ => List Term) (a::l)
      (fun b k g => bif Nat.beq a.2 b.2 then (Nat.add a.1 b.1, a.2) :: f k
        else bif Nat.ble a.2 b.2 then a :: f (b::k) else b::g) k) l k

theorem merge_nil (k : List Term) : merge [] k = k := rfl
theorem merge_cons_nil (a : Term) (l : List Term) : merge (a::l) [] = a::l := rfl
theorem merge_cons (a b : Term) (l k : List Term) : merge (a::l) (b::k) =
    bif Nat.beq a.2 b.2 then (a.1+b.1, a.2) :: merge l k
    else bif Nat.ble a.2 b.2 then a :: merge l (b::k) else b :: merge (a::l) k := rfl

theorem sum_merge (l k : List Term) : sum ρ (merge l k) = sum ρ l + sum ρ k := by
  induction l generalizing k with
  | nil => simp only [merge_nil, sum]; grind
  | cons a l ih =>
    induction k with
    | nil => simp only [merge_cons_nil, sum]; grind
    | cons b k ih2 =>
      rw [merge_cons]
      by_cases e : a.2 = b.2
      · rw [beq_of_eq e]; simp only [Bool.cond_true, sum, ih, e]; push_cast; grind
      · rw [beq_of_ne e, Bool.cond_false]
        cases Nat.ble a.2 b.2
        · simp only [Bool.cond_false, sum, ih2]; grind
        · simp only [Bool.cond_true, sum, ih]; grind

/-- Subtract two sorted lists. The result is again a positive and a negative list. -/
noncomputable def cancel (l k : List Term) : List Term × List Term :=
  List.rec (motive := fun _ => List Term → List Term × List Term) (fun k => ([], k))
    (fun a l f k => List.rec (motive := fun _ => List Term × List Term) (a::l, [])
      (fun b k g => bif Nat.beq a.2 b.2 then
          bif Nat.ble b.1 a.1 then Prod.rec (fun p n => ((Nat.sub a.1 b.1, a.2)::p, n)) (f k)
          else Prod.rec (fun p n => (p, (Nat.sub b.1 a.1, a.2)::n)) (f k)
        else bif Nat.ble a.2 b.2 then Prod.rec (fun p n => (a::p, n)) (f (b::k))
        else Prod.rec (fun p n => (p, b::n)) g) k) l k

theorem sum_cancel (l k : List Term) :
    sum ρ (cancel l k).1 - sum ρ (cancel l k).2 = sum ρ l - sum ρ k := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    induction k with
    | nil => rfl
    | cons b k ih2 =>
      change sum ρ (bif Nat.beq a.2 b.2 then
          bif Nat.ble b.1 a.1 then ((a.1 - b.1, a.2)::(cancel l k).1, (cancel l k).2)
          else ((cancel l k).1, (b.1 - a.1, a.2)::(cancel l k).2)
        else bif Nat.ble a.2 b.2 then (a::(cancel l (b::k)).1, (cancel l (b::k)).2)
        else ((cancel (a::l) k).1, b::(cancel (a::l) k).2)).1 - sum ρ (bif Nat.beq a.2 b.2 then
          bif Nat.ble b.1 a.1 then ((a.1 - b.1, a.2)::(cancel l k).1, (cancel l k).2)
          else ((cancel l k).1, (b.1 - a.1, a.2)::(cancel l k).2)
        else bif Nat.ble a.2 b.2 then (a::(cancel l (b::k)).1, (cancel l (b::k)).2)
        else ((cancel (a::l) k).1, b::(cancel (a::l) k).2)).2 = _
      have i1 := ih k
      have i2 := ih (b::k)
      simp only [sum] at i2 ih2 ⊢
      by_cases e : a.2 = b.2
      · by_cases le : b.1 ≤ a.1
        · rw [beq_of_eq e, Nat.ble_eq_true_of_le le]
          simp only [Bool.cond_true, sum, cast_sub le, e]
          grind
        · have lt := Nat.lt_of_not_le le
          rw [beq_of_eq e, ble_of_lt lt]
          simp only [Bool.cond_true, Bool.cond_false, sum, cast_sub (Nat.le_of_lt lt), e]
          grind
      · rw [beq_of_ne e, Bool.cond_false]
        cases Nat.ble a.2 b.2
        · simp only [Bool.cond_false, sum]; grind
        · simp only [Bool.cond_true, sum]; grind

/-- Move the terms below `T` into the remainder. -/
noncomputable def trim (T : Nat) (l : List Term) : List Term × Nat :=
  List.rec ([], 0) (fun t _ ih => Prod.rec (fun k e =>
    bif Nat.ble T t.1 then (t::k, e) else (k, Nat.add e t.1)) ih) l

theorem trim_cons (T : Nat) (t : Term) (l : List Term) : trim T (t::l) =
    bif Nat.ble T t.1 then (t::(trim T l).1, (trim T l).2) else ((trim T l).1, (trim T l).2 + t.1) :=
  rfl

theorem trim_sound (h : Bounded ρ) (T : Nat) (l : List Term) :
    Within (sum ρ l - sum ρ (trim T l).1) (trim T l).2 := by
  induction l with
  | nil => exact within_zero 0
  | cons t l ih =>
    rw [trim_cons]
    have := (within_nat t.1).mul (mono_within h t.2)
    cases Nat.ble T t.1
    · simp only [Bool.cond_false, sum]
      push_cast
      unfold Within at *; grind
    · simp only [Bool.cond_true, sum]
      unfold Within at *; grind

/-! Products. -/

def one : Nat := 2^320

def unit : Rat := 2^320

theorem one_eq : ((one : Nat) : Rat) = unit := by decide +kernel

theorem unit_pos : 0 < unit := by decide +kernel

theorem floor_within (n : Nat) : Within ((n : Rat)/unit - (n/one : Nat)) 1 := by
  have lo := Rat.natCast_le_natCast.mpr (Nat.mul_div_le n one)
  have hi := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_mul_div_succ n (by decide : 0 < one)))
  push_cast at lo hi
  rw [one_eq] at lo hi
  generalize ((n/one : Nat) : Rat) = q at *
  have pos := unit_pos
  have cancel : unit * ((n:Rat)/unit) = n := by grind
  generalize (n:Rat)/unit = d at *
  constructor
  · apply Rat.le_of_mul_le_mul_left _ pos
    grind
  · apply Rat.le_of_mul_le_mul_left _ pos
    grind

/-- All exponents are below 32. -/
noncomputable def fits (z : Nat) (l : List Term) : Bool :=
  List.rec true (fun t _ ih => bif Nat.beq (Nat.land t.2 z) 0 then ih else false) l

theorem fits_cons {z : Nat} {t : Term} {l : List Term} (h : fits z (t::l) = true) :
    t.2 &&& z = 0 ∧ fits z l = true := by
  change (bif Nat.beq (t.2 &&& z) 0 then fits z l else false) = true at h
  by_cases e : t.2 &&& z = 0
  · rw [beq_of_eq e] at h; exact ⟨e, h⟩
  · rw [beq_of_ne e] at h; cases h

/-- Keep a new term `q` with exponents `d` when it reaches `T`. Both are reduced once. -/
noncomputable def place (T q d : Nat) (k : List Term) (e : Nat) : List Term × Nat :=
  Nat.rec (motive := fun _ => List Term × Nat) (k, Nat.succ e) (fun q _ =>
    bif Nat.ble T (Nat.succ q) then
      Nat.rec (motive := fun _ => List Term × Nat) ((Nat.succ q, 0)::k, Nat.succ e)
        (fun d _ => ((Nat.succ q, Nat.succ d)::k, Nat.succ e)) d
    else (k, Nat.add e (Nat.succ (Nat.succ q)))) q

theorem place_eq (T q d : Nat) (k : List Term) (e : Nat) : place T q d k e =
    if q = 0 then (k, e+1) else bif Nat.ble T q then ((q, d)::k, e+1) else (k, e+(q+1)) := by
  cases q with
  | zero => rfl
  | succ q => cases d <;> rfl

/-- A sum times `c` times the symbols `m`, divided by `2^320`. -/
noncomputable def row (T c m : Nat) (l : List Term) : List Term × Nat :=
  List.rec ([], 0) (fun t _ ih => Prod.rec (fun k e =>
    place T (Nat.div (Nat.mul c t.1) one) (Nat.add m t.2) k e) ih) l

theorem row_cons (T c m : Nat) (t : Term) (l : List Term) : row T c m (t::l) =
    if c*t.1/one = 0 then ((row T c m l).1, (row T c m l).2 + 1)
    else bif Nat.ble T (c*t.1/one) then ((c*t.1/one, m+t.2)::(row T c m l).1, (row T c m l).2 + 1)
    else ((row T c m l).1, (row T c m l).2 + (c*t.1/one + 1)) :=
  place_eq T (c*t.1/one) (m+t.2) (row T c m l).1 (row T c m l).2

theorem row_sound (h : Bounded ρ) (T c : Nat) {m : Nat} (hm : m &&& tops = 0) (l : List Term)
    (fit : fits tops l = true) :
    Within (c * mono ρ m * sum ρ l / unit - sum ρ (row T c m l).1) (row T c m l).2 := by
  induction l with
  | nil =>
    change Within (c * mono ρ m * 0 / unit - 0) (0:Nat)
    rw [Rat.mul_zero, show (0:Rat)/unit = 0 by decide +kernel]
    exact within_zero 0
  | cons t l ih =>
    have ⟨ht, hl⟩ := fits_cons fit
    have ih := ih hl
    have pos := unit_pos
    have fl := (floor_within (c*t.1)).mul (mono_within h (m+t.2))
    have big := (within_nat (c*t.1/one)).mul (mono_within h (m+t.2))
    have split : c * mono ρ m * (t.1 * mono ρ t.2 + sum ρ l) / unit =
        ((c*t.1 : Nat) : Rat)/unit * mono ρ (m+t.2) + c * mono ρ m * sum ρ l / unit := by
      rw [mono_add hm ht]; push_cast; grind
    rw [row_cons]
    simp only [sum, split]
    generalize c * mono ρ m * sum ρ l / unit = rest at *
    generalize ((c*t.1 : Nat) : Rat)/unit = d at *
    generalize hz : mono ρ (m+t.2) = z at *
    generalize c*t.1/one = q at *
    by_cases zero : q = 0
    · rw [zero, show ((0:Nat):Rat) = 0 from rfl] at fl
      simp only [zero, ↓reduceIte]
      push_cast
      unfold Within at *; grind
    · simp only [zero, ↓reduceIte]
      cases Nat.ble T q
      · simp only [Bool.cond_false]
        push_cast
        unfold Within at *; grind
      · simp only [Bool.cond_true, sum, hz]
        push_cast
        unfold Within at *; grind

/-- One row for each term of `k`. Rows that are small as a whole become a remainder. -/
noncomputable def rows (T : Nat) (l : List Term) (mass : Nat) (k : List Term) :
    List (List Term) × Nat :=
  List.rec ([], 0) (fun t _ ih => Prod.rec (fun x e =>
    bif Nat.ble (Nat.mul T one) (Nat.mul t.1 mass) then
      Prod.rec (fun y f => (y::x, Nat.add e f)) (row T t.1 t.2 l)
    else (x, Nat.add e (Nat.succ (Nat.div (Nat.mul t.1 mass) one)))) ih) k

theorem rows_cons (T : Nat) (l : List Term) (mass : Nat) (t : Term) (k : List Term) :
    rows T l mass (t::k) = bif Nat.ble (T*one) (t.1*mass) then
      ((row T t.1 t.2 l).1::(rows T l mass k).1, (rows T l mass k).2 + (row T t.1 t.2 l).2)
    else ((rows T l mass k).1, (rows T l mass k).2 + (t.1*mass/one + 1)) := rfl

def total (ρ : Nat → Rat) : List (List Term) → Rat
  | [] => 0
  | l::x => sum ρ l + total ρ x

theorem rows_sound (h : Bounded ρ) (T : Nat) {l k : List Term} (fl : fits tops l = true)
    (fk : fits tops k = true) :
    Within (sum ρ k * sum ρ l / unit - total ρ (rows T l (mag l) k).1) (rows T l (mag l) k).2 := by
  induction k with
  | nil =>
    change Within (0 * sum ρ l / unit - 0) (0:Nat)
    rw [Rat.zero_mul, show (0:Rat)/unit = 0 by decide +kernel]
    exact within_zero 0
  | cons t k ih =>
    have ⟨ht, hk⟩ := fits_cons fk
    have ih := ih hk
    have pos := unit_pos
    have split : (t.1 * mono ρ t.2 + sum ρ k) * sum ρ l / unit =
        t.1 * mono ρ t.2 * sum ρ l / unit + sum ρ k * sum ρ l / unit := by grind
    rw [rows_cons]
    simp only [sum, split]
    cases Nat.ble (T*one) (t.1 * mag l)
    · simp only [Bool.cond_false]
      have all := (((within_nat t.1).mul (mono_within h t.2)).mul (sum_within h l))
      have top := (floor_within (t.1 * mag l)).2
      have small : Within (t.1 * mono ρ t.2 * sum ρ l / unit) (((t.1 * mag l : Nat) : Rat)/unit) := by
        push_cast
        generalize t.1 * mono ρ t.2 * sum ρ l = x at *
        rw [Rat.mul_one] at all
        generalize (t.1 : Rat) * mag l = r at *
        have : unit * (x/unit) = x := by grind
        have : unit * (r/unit) = r := by grind
        constructor <;> apply Rat.le_of_mul_le_mul_left _ pos <;> unfold Within at all <;> grind
      push_cast at top small ⊢
      unfold Within at *; grind
    · simp only [Bool.cond_true, total]
      have := row_sound h T t.1 ht l fl
      push_cast
      unfold Within at *; grind

noncomputable def pairs (x : List (List Term)) : List (List Term) :=
  Prod.rec (motive := fun _ => List (List Term)) (fun y o => Option.rec y (fun k => k::y) o)
    (List.rec (motive := fun _ => List (List Term) × Option (List Term)) ([], none)
      (fun l _ ih => Prod.rec (fun y o => Option.rec (y, some l)
        (fun k => (merge l k::y, none)) o) ih) x)

/-- Balanced merging of sorted lists. -/
noncomputable def collect : Nat → List (List Term) → List Term
  | 0, x => List.rec (motive := fun _ => List Term) [] (fun l _ ih => merge l ih) x
  | n+1, x => List.rec (motive := fun _ => List Term) [] (fun l y _ =>
      List.rec (motive := fun _ => List Term) l (fun _ _ _ => collect n (pairs x)) y) x

theorem total_pairs (x : List (List Term)) : total ρ (pairs x) = total ρ x := by
  have key : ∀ x : List (List Term), ∃ y o,
      List.rec (motive := fun _ => List (List Term) × Option (List Term)) ([], none)
        (fun l _ ih => Prod.rec (fun y o => Option.rec (y, some l)
          (fun k => (merge l k::y, none)) o) ih) x = (y, o) ∧
      total ρ x = total ρ y + (match o with | none => 0 | some l => sum ρ l) := by
    intro x
    induction x with
    | nil => exact ⟨[], none, rfl, by simp only [total]; grind⟩
    | cons l x ih =>
      obtain ⟨y, o, e, s⟩ := ih
      cases o with
      | none => exact ⟨y, some l, by simp only [e], by simp only [total, s]; grind⟩
      | some k => exact ⟨merge l k::y, none, by simp only [e], by
          simp only [total, s, sum_merge]; grind⟩
  obtain ⟨y, o, e, s⟩ := key x
  unfold pairs
  simp only [e]
  cases o with
  | none => simp only [s]; grind
  | some l => simp only [s, total]; grind

theorem sum_collect (n : Nat) (x : List (List Term)) : sum ρ (collect n x) = total ρ x := by
  induction n generalizing x with
  | zero =>
    induction x with
    | nil => rfl
    | cons l x ih =>
      change sum ρ (merge l (collect 0 x)) = _
      rw [sum_merge, ih]; rfl
  | succ n ih =>
    match x with
    | [] => rfl
    | [l] => change sum ρ l = sum ρ l + 0; grind
    | l::k::y =>
      change sum ρ (collect n (pairs (l::k::y))) = _
      rw [ih, total_pairs]

/-! Values followed by a polynomial and a remainder. -/

structure Model where
  pos : List Term
  neg : List Term
  rem : Nat

namespace Model
variable {M N : Model} {v w : Rat}

def poly (ρ : Nat → Rat) (M : Model) : Rat := sum ρ M.pos - sum ρ M.neg

end Model
open Model

/-- `v` is the value of the polynomial, up to the remainder. -/
def Holds (ρ : Nat → Rat) (M : Model) (v : Rat) : Prop := Within (v*unit - poly ρ M) M.rem

namespace Model

noncomputable def mass (M : Model) : Nat := mag M.pos + mag M.neg

noncomputable def size (M : Model) : Nat := M.mass + M.rem

theorem poly_within (h : Bounded ρ) (M : Model) : Within (poly ρ M) M.mass := by
  have p := sum_within h M.pos
  have n := sum_within h M.neg
  unfold poly mass
  push_cast
  unfold Within at *; grind

theorem size_sound (h : Bounded ρ) (m : Holds ρ M v) : Within (v*unit) M.size := by
  have := (poly_within h M).add m
  unfold size
  push_cast
  unfold Within at *; grind

/-- A lower bound for the value, or zero. -/
noncomputable def least (M : Model) : Nat := 2*head M.pos - M.size

theorem least_sound (h : Bounded ρ) (m : Holds ρ M v) (p : 0 < M.least) : M.least ≤ v*unit := by
  have ⟨a, le⟩ := head_le h M.pos
  have b := sum_within h M.neg
  have e : ((M.least + M.size : Nat) : Rat) = ((2*head M.pos : Nat) : Rat) := by
    unfold least at *; congr 1; omega
  have c := cast_sub le
  unfold size mass at e
  push_cast at e
  rw [c] at a
  have m1 := m.1
  unfold poly at m1
  unfold Within at a b
  grind

noncomputable def const (c : Int) : Model :=
  match c with
  | .ofNat n => ⟨[(n, 0)], [], 0⟩
  | .negSucc n => ⟨[], [(n+1, 0)], 0⟩

theorem const_sound (c : Int) : Holds ρ (const c) (c/unit) := by
  have pos := unit_pos
  have : (c:Rat)/unit*unit = c := by grind
  unfold Holds
  rw [this]
  cases c with
  | ofNat n =>
    simp only [const, poly, sum, mono_zero]
    constructor <;> push_cast <;> grind
  | negSucc n =>
    simp only [const, poly, sum, mono_zero, Int.negSucc_eq]
    constructor <;> push_cast <;> grind

/-- Combine equal products of symbols from the two lists. -/
noncomputable def settle (p n : List Term) (r : Nat) : Model :=
  Prod.rec (fun a b => ⟨a, b, r⟩) (cancel p n)

theorem settle_poly (p n : List Term) (r : Nat) :
    poly ρ (settle p n r) = sum ρ p - sum ρ n ∧ (settle p n r).rem = r :=
  ⟨sum_cancel p n, rfl⟩

noncomputable def trimmed (T : Nat) (M : Model) : Model :=
  ⟨(trim T M.pos).1, (trim T M.neg).1, M.rem + (trim T M.pos).2 + (trim T M.neg).2⟩

theorem trimmed_sound (h : Bounded ρ) (T : Nat) (m : Holds ρ M v) : Holds ρ (M.trimmed T) v := by
  have a := trim_sound h T M.pos
  have b := trim_sound h T M.neg
  unfold Holds at *
  unfold trimmed poly at *
  push_cast
  unfold Within at *; grind

noncomputable def add (M N : Model) : Model :=
  settle (merge M.pos N.pos) (merge M.neg N.neg) (M.rem + N.rem)

theorem add_sound (m : Holds ρ M v) (n : Holds ρ N w) : Holds ρ (M.add N) (v+w) := by
  have e := settle_poly (ρ := ρ) (merge M.pos N.pos) (merge M.neg N.neg) (M.rem + N.rem)
  unfold Holds at *
  unfold add
  rw [e.1, e.2, sum_merge, sum_merge]
  unfold poly at *
  push_cast
  unfold Within at *; grind

def neg' (M : Model) : Model := ⟨M.neg, M.pos, M.rem⟩

theorem neg_sound (m : Holds ρ M v) : Holds ρ M.neg' (-v) := by
  unfold Holds neg' poly at *
  unfold Within at *; grind

/-- Split at a size, so that most small rows are skipped as a whole. -/
noncomputable def part (S : Nat) (l : List Term) : List Term × List Term :=
  List.rec ([], []) (fun t _ ih => Prod.rec (fun a b =>
    bif Nat.ble S t.1 then (t::a, b) else (a, t::b)) ih) l

theorem part_cons (S : Nat) (t : Term) (l : List Term) : part S (t::l) =
    bif Nat.ble S t.1 then (t::(part S l).1, (part S l).2) else ((part S l).1, t::(part S l).2) :=
  rfl

theorem sum_part (S : Nat) (l : List Term) :
    sum ρ (part S l).1 + sum ρ (part S l).2 = sum ρ l := by
  induction l with
  | nil => change (0:Rat)+0 = 0; grind
  | cons t l ih =>
    rw [part_cons]
    cases Nat.ble S t.1 <;> simp only [Bool.cond_false, Bool.cond_true, sum] <;> grind

theorem fits_part {z : Nat} (S : Nat) {l : List Term} (h : fits z l = true) :
    fits z (part S l).1 = true ∧ fits z (part S l).2 = true := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons t l ih =>
    have ⟨a, b⟩ := fits_cons h
    have ⟨c, d⟩ := ih b
    have key {k : List Term} (hk : fits z k = true) : fits z (t::k) = true := by
      change (bif Nat.beq (t.2 &&& z) 0 then fits z k else false) = true
      rw [beq_of_eq a, hk]; rfl
    rw [part_cons]
    cases Nat.ble S t.1
    · exact ⟨c, key d⟩
    · exact ⟨key c, d⟩

/-- The products of two lists, in rows. -/
noncomputable def cross (T S : Nat) (l k : List Term) : List (List Term) × Nat :=
  let a := part S l
  let x := rows T a.1 (mag a.1) k
  let y := rows T a.2 (mag a.2) k
  (x.1 ++ y.1, x.2 + y.2)

theorem total_append (x y : List (List Term)) : total ρ (x ++ y) = total ρ x + total ρ y := by
  induction x with
  | nil => simp only [List.nil_append, total]; grind
  | cons l x ih => simp only [List.cons_append, total, ih]; grind

theorem cross_sound (h : Bounded ρ) (T S : Nat) {l k : List Term} (fl : fits tops l = true)
    (fk : fits tops k = true) :
    Within (sum ρ l * sum ρ k / unit - total ρ (cross T S l k).1) (cross T S l k).2 := by
  have ⟨fa, fb⟩ := fits_part S fl
  have a := rows_sound h T fa fk
  have b := rows_sound h T fb fk
  have s := sum_part (ρ := ρ) S l
  have pos := unit_pos
  unfold cross
  simp only [total_append]
  push_cast
  rw [← s]
  unfold Within at *; grind

/-- Coefficients from here on count as large. -/
def split : Nat := 2^280

noncomputable def mul (T : Nat) (M N : Model) : Model :=
  bif fits tops M.pos && fits tops M.neg && (fits tops N.pos && fits tops N.neg) then
    let a := cross T split M.pos N.pos
    let b := cross T split M.neg N.neg
    let c := cross T split M.pos N.neg
    let d := cross T split M.neg N.pos
    settle (collect 12 (a.1 ++ b.1)) (collect 12 (c.1 ++ d.1))
      (a.2 + b.2 + (c.2 + d.2) + ((M.mass * N.rem + M.rem * N.size)/one + 1))
  else ⟨[], [], M.size*N.size/one + 1⟩

theorem mul_sound (h : Bounded ρ) (T : Nat) (m : Holds ρ M v) (n : Holds ρ N w) :
    Holds ρ (M.mul T N) (v*w) := by
  have pos := unit_pos
  have scale {x : Rat} {r : Nat} (hx : Within x r) : Within (x/unit) ((r/one : Nat) + 1) := by
    have top := (floor_within r).2
    have : unit * (x/unit) = x := by grind
    have : unit * ((r:Rat)/unit) = r := by grind
    have : Within (x/unit) ((r:Rat)/unit) := by
      constructor <;> apply Rat.le_of_mul_le_mul_left _ pos <;> unfold Within at hx <;> grind
    exact this.mono (by grind)
  unfold mul
  cases ok : fits tops M.pos && fits tops M.neg && (fits tops N.pos && fits tops N.neg) with
  | false =>
    have := scale (r := M.size*N.size) (by
      push_cast; exact (size_sound h m).mul (size_sound h n))
    unfold Holds poly
    simp only [Bool.cond_false, sum]
    push_cast
    rw [show v*w*unit - (0-0) = v*unit*(w*unit)/unit by grind]
    exact this
  | true =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := ok
    have a := cross_sound h T split f1 f3
    have b := cross_sound h T split f2 f4
    have c := cross_sound h T split f1 f4
    have d := cross_sound h T split f2 f3
    have r := scale (r := M.mass*N.rem + M.rem*N.size)
      (x := poly ρ M * (w*unit - poly ρ N) + (v*unit - poly ρ M)*(w*unit)) (by
        push_cast; exact ((poly_within h M).mul n).add (Within.mul m (size_sound h n)))
    unfold Holds
    simp only [Bool.cond_true]
    generalize cross T split M.pos N.pos = a' at *
    generalize cross T split M.neg N.neg = b' at *
    generalize cross T split M.pos N.neg = c' at *
    generalize cross T split M.neg N.pos = d' at *
    have e := settle_poly (ρ := ρ) (collect 12 (a'.1 ++ b'.1)) (collect 12 (c'.1 ++ d'.1))
      (a'.2 + b'.2 + (c'.2 + d'.2) + ((M.mass * N.rem + M.rem * N.size)/one + 1))
    rw [e.1, e.2]
    simp only [sum_collect, total_append]
    generalize (M.mass * N.rem + M.rem * N.size)/one = r' at *
    have form : v*w*unit = (poly ρ M * (w*unit - poly ρ N) + (v*unit - poly ρ M)*(w*unit))/unit
        + (sum ρ M.pos * sum ρ N.pos/unit + sum ρ M.neg * sum ρ N.neg/unit
        - (sum ρ M.pos * sum ρ N.neg/unit + sum ρ M.neg * sum ρ N.pos/unit)) := by
      unfold poly; grind
    rw [form]
    push_cast
    unfold Within at *; grind

end Model

end AsIf.Float64.Model
