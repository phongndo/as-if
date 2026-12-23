import AsIf.Float64.Model

/-!
Error analysis of straight-line binary64 programs. Every register is a word, and the analysis keeps
a `Model` for each. A rounding adds one new symbol, with a coefficient that bounds the rounding
error of any result of that size: half of the distance between two words below the next power of
two.

The error words of TwoSum, FastTwoSum and TwoProd follow the negative of that symbol, so a
double-double computation cancels its rounding errors here as it does in the program.

* TwoSum is exact below `2^998`.
* FastTwoSum is exact when the models show that the first operand is zero or not the smaller one.
  Otherwise the two roundings of its error word become a remainder.
* TwoProd is within `2^-1075` of the exact product for all operands of any size and sign. The
  remainder grows by one unit, `2^-320`.
-/

namespace AsIf.Float64.Program
open Grid Model Model.Model

set_option exponentiation.threshold 4000

/-- Operands are absolute register numbers. -/
inductive Op
  | const (w : Word)
  | neg (a : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  /-- A product with register `b`, a constant power of two. It adds no symbol. -/
  | scale (a b : Nat)
  | fused (a b c : Nat)
  | div (a b : Nat)
  /-- Two registers: a rounded product, and its error from a fused operation. -/
  | twoProd (a b : Nat)
  /-- Two registers: a rounded sum, and its error from five more operations. -/
  | twoSum (a b : Nat)
  /-- Two registers: a rounded sum, and its error from two more operations. -/
  | fastTwoSum (a b : Nat)
  deriving DecidableEq, Repr

abbrev reg (l : List Word) (i : Nat) : Word := l.getD i 0

/-- The second result of FastTwoSum. -/
def rest (a b : Word) : Word := Float64.sub b (Float64.sub (Float64.add a b) a)

def exec (l : List Word) : Op → List Word
  | .const w => [w]
  | .neg a => [Float64.neg (reg l a)]
  | .add a b => [Float64.add (reg l a) (reg l b)]
  | .sub a b => [Float64.sub (reg l a) (reg l b)]
  | .mul a b => [Float64.mul (reg l a) (reg l b)]
  | .scale a b => [Float64.mul (reg l a) (reg l b)]
  | .fused a b c => [Float64.fused (reg l a) (reg l b) (reg l c)]
  | .div a b => [Float64.div (reg l a) (reg l b)]
  | .twoProd a b => [Float64.mul (reg l a) (reg l b), prodError (reg l a) (reg l b)]
  | .twoSum a b => [Float64.add (reg l a) (reg l b), residual (reg l a) (reg l b)]
  | .fastTwoSum a b => [Float64.add (reg l a) (reg l b), rest (reg l a) (reg l b)]

def run : List Op → List Word → List Word
  | [], l => l
  | o::p, l => run p (l ++ exec l o)

/-- A program only appends registers. -/
theorem reg_run (p : List Op) {l : List Word} {i : Nat} (h : i < l.length) :
    reg (run p l) i = reg l i := by
  induction p generalizing l with
  | nil => rfl
  | cons o p ih =>
    rw [run, ih (by rw [List.length_append]; omega)]
    simp only [reg, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The first result before rounding. -/
def exact (l : List Word) : Op → Rat
  | .const w => rv w
  | .neg a => -rv (reg l a)
  | .add a b | .twoSum a b | .fastTwoSum a b => rv (reg l a) + rv (reg l b)
  | .sub a b => rv (reg l a) - rv (reg l b)
  | .mul a b | .scale a b | .twoProd a b => rv (reg l a) * rv (reg l b)
  | .fused a b c => rv (reg l a) * rv (reg l b) + rv (reg l c)
  | .div a b => rv (reg l a) / rv (reg l b)

abbrev at' (l : List Model) (i : Nat) : Model := l.getD i ⟨[], [], 0⟩

/-! Every number is reduced to a literal before it is used again. -/

noncomputable def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) n

noncomputable def forceTerms {α : Type} (l : List Term) (f : List Term → α) : α :=
  List.rec (motive := fun _ => (List Term → α) → α) (fun f => f [])
    (fun t _ ih f => forceNat t.1 fun c => forceNat t.2 fun m => ih fun l => f ((c, m)::l)) l f

noncomputable def forceModel {α : Type} (M : Model) (f : Model → α) : α :=
  forceTerms M.pos fun p => forceTerms M.neg fun n => forceNat M.rem fun r => f ⟨p, n, r⟩

noncomputable def forceModels {α : Type} : List Model → (List Model → α) → α
  | [], f => f []
  | M::l, f => forceModel M fun M => forceModels l fun l => f (M::l)

theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl

theorem forceTerms_eq {α : Type} (l : List Term) (f : List Term → α) : forceTerms l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons t l ih =>
    change forceNat t.1 (fun c => forceNat t.2 fun m => forceTerms l fun l => f ((c, m)::l)) = _
    rw [forceNat_eq, forceNat_eq, ih]

theorem forceModel_eq {α : Type} (M : Model) (f : Model → α) : forceModel M f = f M := by
  simp only [forceModel, forceTerms_eq, forceNat_eq]

theorem forceModels_eq {α : Type} (l : List Model) (f : List Model → α) :
    forceModels l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons M l ih => simp only [forceModels, forceModel_eq, ih]

/-- Newton steps for the reciprocal of `b`. Nothing depends on convergence. -/
noncomputable def invert (T : Nat) (b : Model) : Nat → Model → Model
  | 0, q => q
  | n+1, q => forceModel ((q.mul T (((Model.const (2*one)).add (b.mul T q).neg').trimmed T)).trimmed T)
      fun q => invert T b n q

/-- A model of `a/b` for `b` with a positive lower bound, from a trial quotient. -/
noncomputable def quotient (T : Nat) (a b : Model) : Model :=
  forceModel ((a.mul T (invert T b 5 (Model.const (one*one / head b.pos : Nat)))).trimmed T) fun q =>
  ⟨q.pos, q.neg, (a.add (b.mul T ⟨q.pos, q.neg, 0⟩).neg').size * one / b.least + 1⟩

/-- The model of a constant. A word that is no multiple of the unit has a remainder. -/
noncomputable def word (w : Word) : Model :=
  forceNat (value F.n (w.toNat % F.sign)) fun n =>
  let r := cond (Nat.beq (n % 2^754) 0) 0 1
  cond (Nat.ble F.sign w.toNat) ⟨[], [(n / 2^754, 0)], r⟩ ⟨[(n / 2^754, 0)], [], r⟩

/-- The model of `exact`. -/
noncomputable def ideal (T : Nat) (l : List Model) : Op → Model
  | .const w => word w
  | .neg a => (at' l a).neg'
  | .add a b | .twoSum a b | .fastTwoSum a b => (at' l a).add (at' l b)
  | .sub a b => (at' l a).add (at' l b).neg'
  | .mul a b | .scale a b | .twoProd a b => (at' l a).mul T (at' l b)
  | .fused a b c => ((at' l a).mul T (at' l b)).add (at' l c)
  | .div a b => cond (Nat.blt 0 (least (at' l b))) (quotient T (at' l a) (at' l b))
      (quotient T (at' l a).neg' (at' l b).neg')

/-- `2^998`, in units. Sums of two such numbers and their parts do not overflow. -/
def ceiling : Nat := 2^1318

/-- Find the length of `x` by halving. Nothing has to be proved about it. -/
noncomputable def guess : List Nat → Nat → Nat → Nat
  | [], _, e => e
  | s::l, x, e => cond (Nat.ble (Nat.pow 2 s) x)
    (forceNat (Nat.div x (Nat.pow 2 s)) fun x => forceNat (Nat.add e s) fun e => guess l x e)
    (guess l x e)

noncomputable def log (x : Nat) : Nat := guess [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] x 0

/-- The least `K` with `s ≤ 2^K`, or `s` itself, which will do too. -/
noncomputable def power (s : Nat) : Nat :=
  forceNat (Nat.succ (log (Nat.pred s))) fun K => cond (Nat.ble s (Nat.pow 2 K)) K s

theorem power_le (s : Nat) : s ≤ 2^power s := by
  unfold power
  rw [forceNat_eq]
  cases h : Nat.ble s (Nat.pow 2 (Nat.succ (log (Nat.pred s)))) with
  | true => exact Nat.ble_eq.mp h
  | false => exact Nat.le_of_lt Nat.lt_two_pow_self

/-- The largest rounding error of a result of at most `2^K` units. -/
def slack (K : Nat) : Nat := 2^(K-54)

/-- A constant power of two. -/
noncomputable def isPower : Model → Bool
  | ⟨[(c, 0)], [], 0⟩ => Nat.beq c (Nat.pow 2 (log c))
  | ⟨[], [(c, 0)], 0⟩ => Nat.beq c (Nat.pow 2 (log c))
  | _ => false

/-- What the analysis needs to know about the operands. -/
noncomputable def sane (l : List Model) : Op → Bool
  | .const w => Nat.blt (w.toNat % F.sign) F.inf
  | .div _ b => Nat.blt 0 (least (at' l b)) || Nat.blt 0 (least (at' l b).neg')
  | .twoSum a b => Nat.ble (at' l a).size ceiling && Nat.ble (at' l b).size ceiling
  | .scale _ b => isPower (at' l b)
  | _ => true

/-- The models show that `a` is zero or not smaller than `b`. -/
noncomputable def ordered (A B : Model) : Bool :=
  Nat.beq A.size 0 || Nat.ble B.size (least A) || Nat.ble B.size (least A.neg')

/-- The size of the inner difference of FastTwoSum, as a power of two. -/
noncomputable def inner (B : Model) (K : Nat) : Nat := power (B.size + slack K)

/-- The size of its error word, as a power of two. -/
noncomputable def outer (B : Model) (K : Nat) : Nat := power (slack K + slack (inner B K))

/-- FastTwoSum with operands in any order needs room for its two differences. -/
noncomputable def safe (l : List Model) (K : Nat) : Op → Bool
  | .fastTwoSum a b => ordered (at' l a) (at' l b) ||
      (Nat.ble (inner (at' l b) K) 1320 && Nat.ble (outer (at' l b) K) 1320)
  | _ => true

/-- What the error word of FastTwoSum may lack. -/
noncomputable def lack (A B : Model) (K : Nat) : Nat :=
  cond (ordered A B) 0 (slack (inner B K) + slack (outer B K))

/-- The number of new symbols. -/
def used : Op → Nat
  | .const _ | .neg _ | .scale _ _ => 0
  | _ => 1

/-- The models after an operation, where `M` is the trimmed ideal one and `n` the new symbol. -/
noncomputable def next (l : List Model) (M : Model) (K n : Nat) : Op → List Model
  | .const _ => [M]
  | .neg _ => [M]
  | .scale _ _ => [⟨M.pos, M.neg, M.rem + 1⟩]
  | .twoProd _ _ => [⟨merge M.pos [(slack K, 64^n)], M.neg, M.rem⟩, ⟨[], [(slack K, 64^n)], 1⟩]
  | .twoSum _ _ => [⟨merge M.pos [(slack K, 64^n)], M.neg, M.rem⟩, ⟨[], [(slack K, 64^n)], 0⟩]
  | .fastTwoSum a b => [⟨merge M.pos [(slack K, 64^n)], M.neg, M.rem⟩,
      ⟨[], [(slack K, 64^n)], lack (at' l a) (at' l b) K⟩]
  | _ => [⟨merge M.pos [(slack K, 64^n)], M.neg, M.rem⟩]

variable {ρ : Nat → Rat} {ms : List Model} {ws : List Word}

/-- Every register is finite and follows its model. -/
def Follows (ρ : Nat → Rat) (ms : List Model) (ws : List Word) : Prop :=
  ms.length = ws.length ∧ ∀ i, finite (reg ws i) ∧ Holds ρ (at' ms i) (rv (reg ws i))

theorem unit_eq : unit = 2^320 := rfl

/-- A bound in units is a bound of the value. -/
theorem within_unit {t r : Rat} (h : Within (t*unit) r) : Within t (r/2^320) := by
  have up := unit_pos
  rw [← unit_eq]
  generalize unit = u at *
  have e : r/u*u = r := by grind
  unfold Within at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

theorem unit_within {t r : Rat} (h : Within t (r/2^320)) : Within (t*unit) r := by
  have up := unit_pos
  rw [← unit_eq] at h
  generalize unit = u at *
  have e : r/u*u = r := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right h.1 (Rat.le_of_lt up)
  have h2 := Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt up)
  constructor <;> grind

theorem size_within (h : Bounded ρ) {M : Model} {v : Rat} (m : Holds ρ M v) {K : Nat}
    (le : M.size ≤ 2^K) : Within v (2^K/2^320) := by
  refine within_unit ((size_sound h m).mono ?_)
  have := Rat.natCast_le_natCast.mpr le
  push_cast at this
  exact this

theorem quotient_sound (h : Bounded ρ) (T : Nat) {a b : Model} {v w : Rat} (m : Holds ρ a v)
    (n : Holds ρ b w) (pos : 0 < least b) : Holds ρ (quotient T a b) (v/w) := by
  have up := unit_pos
  have lb := Model.least_sound h n pos
  unfold quotient
  rw [forceModel_eq]
  generalize (a.mul T _).trimmed T = Q
  have rest := size_sound h (add_sound m (neg_sound (mul_sound (N := ⟨Q.pos, Q.neg, 0⟩)
    (w := poly ρ Q/unit) h T n (by
      have : poly ρ Q/unit*unit = poly ρ Q := by grind
      unfold Holds
      rw [this]
      change Within (poly ρ Q - poly ρ Q) (0:Nat)
      constructor <;> grind))))
  unfold Holds
  change Within (v/w*unit - poly ρ Q) _
  generalize poly ρ Q = q at *
  generalize (a.add (b.mul T ⟨Q.pos, Q.neg, 0⟩).neg').size = r at *
  generalize least b = d at *
  have dpos : (0:Rat) < d := by exact_mod_cast pos
  have wpos : 0 < w := by
    apply Rat.lt_of_mul_lt_mul_right (c := unit) _ (Rat.le_of_lt up)
    grind
  have over : (r:Rat)*unit ≤ d*((r*one/d : Nat) + 1 : Rat) := by
    have := Nat.le_of_lt (Nat.lt_mul_div_succ (r*one) (by exact_mod_cast pos : 0 < d))
    have cast : ((r*one : Nat) : Rat) ≤ ((d*(r*one/d+1) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr this
    have o : ((one : Nat) : Rat) = unit := one_eq
    push_cast [o] at cast
    exact cast
  push_cast
  generalize ((r*one/d : Nat) : Rat) = c at *
  have eq : (v/w*unit - q)*w = (v + -(w*(q/unit)))*unit := by grind
  rw [← eq] at rest
  generalize v/w*unit - q = x at *
  have key (y : Rat) (h : y*w ≤ r) : y ≤ c+1 := by
    rcases Rat.le_total (a := y) (b := 0) with neg | nonneg
    · have : 0 ≤ (r:Rat) := by exact_mod_cast Nat.zero_le r
      apply Rat.le_of_mul_le_mul_left _ dpos
      have := Rat.mul_nonneg this (Rat.le_of_lt up)
      have := Rat.mul_nonneg (show 0 ≤ -y by grind) (Rat.le_of_lt dpos)
      grind
    · apply Rat.le_of_mul_le_mul_left _ dpos
      have := Rat.mul_le_mul_of_nonneg_left lb nonneg
      have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt up)
      grind
  have hi := key x rest.2
  have lo := key (-x) (by have := rest.1; grind)
  exact ⟨by grind, hi⟩

theorem word_sound (w : Word) : Holds ρ (word w) (rv w) := by
  unfold word rv val EFT.signedVal
  rw [forceNat_eq]
  dsimp only
  generalize value F.n (w.toNat % F.sign) = n
  have d := Nat.div_add_mod n (2^754)
  have lt := Nat.mod_lt n (Nat.pow_pos (n := 754) (show 0 < 2 by decide))
  have key : Within ((n:Rat)/2^1074*unit - (n/2^754 : Nat)) (cond (Nat.beq (n % 2^754) 0) 0 1 : Nat) := by
    have low : ((n % 2^754 : Nat) : Rat) < 2^754 := by
      have := Rat.natCast_lt_natCast.mpr lt
      push_cast at this
      exact this
    have zero : (0:Rat) ≤ (n % 2^754 : Nat) := by exact_mod_cast Nat.zero_le _
    have d := congrArg (Nat.cast : Nat → Rat) d
    rw [Rat.natCast_add, Rat.natCast_mul, rat_pow_cast] at d
    have s : (2:Rat)^1074 = 2^754*2^320 := by rw [← rat_pow_add]
    have p := rat_pow_pos 754
    have p2 := rat_pow_pos 320
    rw [unit_eq, s]
    generalize hr : n % 2^754 = r at *
    generalize ((n / 2^754 : Nat) : Rat) = q at *
    generalize (2:Rat)^754 = a at *
    generalize (2:Rat)^320 = b at *
    have e : (n:Rat)/(a*b)*b - q = r/a := by
      have : (n:Rat) = a*q + r := d.symm
      rw [this]; grind
    rw [e]
    by_cases z : r = 0
    · subst z
      have : (((0:Nat):Rat))/a = 0 := by grind
      rw [this]
      constructor <;> decide
    · rw [beq_of_ne z]
      have c : (r:Rat)/a*a = r := by grind
      constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;> rw [c] <;>
        simp only [Bool.cond_false] <;> push_cast <;> grind
  unfold Holds poly
  by_cases s : F.sign ≤ w.toNat
  · rw [show Nat.ble F.sign w.toNat = true from Nat.ble_eq.mpr s, ite_eq_left s]
    simp only [Bool.cond_true, sum, mono_zero]
    have k := key.neg
    push_cast at k ⊢
    generalize (2:Rat)^1074 = u at *
    generalize ((n / 2^754 : Nat) : Rat) = q at *
    generalize ((cond (Nat.beq (n % 2^754) 0) 0 1 : Nat) : Rat) = c at *
    unfold Within at *
    constructor <;> grind
  · rw [show Nat.ble F.sign w.toNat = false by
      cases h : Nat.ble F.sign w.toNat with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h) s, ite_eq_right s]
    simp only [Bool.cond_false, sum, mono_zero]
    push_cast at key ⊢
    generalize (2:Rat)^1074 = u at *
    generalize ((n / 2^754 : Nat) : Rat) = q at *
    generalize ((cond (Nat.beq (n % 2^754) 0) 0 1 : Nat) : Rat) = c at *
    unfold Within at *
    constructor <;> grind

theorem ideal_sound (h : Bounded ρ) (T : Nat) (f : Follows ρ ms ws) {o : Op}
    (ok : sane ms o = true) : Holds ρ (ideal T ms o) (exact ws o) := by
  have g := fun i => (f.2 i).2
  cases o with
  | const w => exact word_sound w
  | neg a => exact neg_sound (g a)
  | add a b | twoSum a b | fastTwoSum a b => exact add_sound (g a) (g b)
  | sub a b =>
    have := add_sound (g a) (neg_sound (g b))
    rwa [← Rat.sub_eq_add_neg] at this
  | mul a b | scale a b | twoProd a b => exact mul_sound h T (g a) (g b)
  | fused a b c => exact add_sound (mul_sound h T (g a) (g b)) (g c)
  | div a b =>
    simp only [sane, Bool.or_eq_true, Nat.blt_eq] at ok
    simp only [ideal, exact]
    cases c : Nat.blt 0 (least (at' ms b)) with
    | true => exact quotient_sound h T (g a) (g b) (Nat.blt_eq.mp c)
    | false =>
      have n : 0 < least (at' ms b).neg' := by
        rcases ok with k | k
        · exact absurd (Nat.blt_eq.mpr k) (by rw [c]; decide)
        · exact k
      have := quotient_sound h T (neg_sound (g a)) (neg_sound (g b)) n
      rwa [show -rv (reg ws a) / -rv (reg ws b) = rv (reg ws a) / rv (reg ws b) by grind] at this

theorem finite_iff (w : Word) : finite w ↔ Nat.blt (w.toNat % F.sign) F.inf = true := by
  unfold finite; simp

/-- The normalized rounding error that the new symbol stands for. -/
def symbol (t v : Rat) (e : Nat) : Rat := (v-t)*unit/e

theorem slack_pos (K : Nat) : 0 < slack K := Nat.pow_pos (by decide)

/-- Rounding a value of at most `2^K` units moves it by at most `slack K` units. -/
theorem slack_sound {t v : Rat} {K : Nat} (c : Close t v K) : Within ((v-t)*unit) (slack K : Nat) := by
  have key : (2:Rat)^K/2^374 = 2^K/2^54/2^320 := by
    rw [show (2:Rat)^374 = 2^54*2^320 by rw [← rat_pow_add]]
    have := rat_pow_pos 54
    have := rat_pow_pos 320
    generalize (2:Rat)^54 = a at *
    generalize (2:Rat)^320 = b at *
    grind
  unfold Close at c
  rw [key] at c
  refine (unit_within c).mono ?_
  have le : 2^K ≤ slack K*2^54 := by
    unfold slack
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le := Rat.natCast_le_natCast.mpr le
  rw [Rat.natCast_mul, rat_pow_cast, rat_pow_cast] at le
  have := rat_pow_pos 54
  generalize (2:Rat)^54 = a at *
  generalize (2:Rat)^K = b at *
  apply Rat.le_of_mul_le_mul_right _ this
  rwa [show b/a*a = b by grind]

theorem symbol_within {t v : Rat} {K : Nat} (c : Close t v K) : Within (symbol t v (slack K)) 1 := by
  have := slack_sound c
  have pos : (0:Rat) < (slack K : Nat) := by exact_mod_cast slack_pos K
  unfold symbol
  generalize (v-t)*unit = x at *
  generalize ((slack K : Nat) : Rat) = e at *
  have : e*(x/e) = x := by grind
  constructor <;> apply Rat.le_of_mul_le_mul_left _ pos <;> unfold Within at * <;> grind

theorem rounded_sound {M : Model} {t v : Rat} {K n : Nat} (hn : n < symbols) (m : Holds ρ M t)
    (s : ρ n = symbol t v (slack K)) :
    Holds ρ ⟨merge M.pos [(slack K, 64^n)], M.neg, M.rem⟩ v ∧
    Holds ρ ⟨[], [(slack K, 64^n)], 0⟩ (t-v) := by
  have pos : (0:Rat) < (slack K : Nat) := by exact_mod_cast slack_pos K
  simp only [Holds, poly, sum_merge, sum, mono_symbol hn, s, symbol]
  push_cast
  generalize ((slack K : Nat) : Rat) = e at *
  have : e*((v-t)*unit/e) = (v-t)*unit := by grind
  unfold Holds poly at m
  unfold Within at *
  constructor <;> grind

/-- A value near one that follows a model. -/
theorem holds_near {p n : List Term} {r s : Nat} {v w : Rat} (h : Holds ρ ⟨p, n, r⟩ v)
    (near : Within ((w-v)*unit) s) : Holds ρ ⟨p, n, r+s⟩ w := by
  unfold Holds poly at *
  push_cast
  unfold Within at *
  constructor <;> grind

theorem Follows.append (f : Follows ρ ms ws) {N : Model} {v : Word} (hv : finite v)
    (hN : Holds ρ N (rv v)) : Follows ρ (ms ++ [N]) (ws ++ [v]) := by
  have zero : finite 0 ∧ Holds ρ ⟨[], [], 0⟩ (rv 0) :=
    ⟨by unfold finite; decide, by
      simp only [Holds, poly, sum, rv_zero]
      exact ⟨by decide +kernel, by decide +kernel⟩⟩
  refine ⟨by simp [f.1], fun i => ?_⟩
  have old := f.2 i
  simp only [reg, at', List.getD_eq_getElem?_getD, List.getElem?_append, f.1] at old ⊢
  by_cases lt : i < ws.length
  · simpa [lt] using old
  · simp only [lt, ↓reduceIte]
    cases i - ws.length with
    | zero => exact ⟨hv, hN⟩
    | succ k => exact zero

/-- The first result of an operation is finite and close to the exact one. -/
theorem step_close (h : Bounded ρ) (T : Nat) (f : Follows ρ ms ws) {o : Op} {K : Nat}
    (ok : sane ms o = true) (le : ((ideal T ms o).trimmed T).size ≤ 2^K) (room : K ≤ 1320) :
    finite (reg (exec ws o) 0) ∧ Close (exact ws o) (rv (reg (exec ws o) 0)) K := by
  have within := size_within h (trimmed_sound h T (ideal_sound h T f ok)) le
  clear le
  have same {t : Rat} : Close t t K := by
    unfold Close
    rw [Rat.sub_self]
    have a := rat_pow_pos K
    have b := rat_pow_pos 374
    generalize (2:Rat)^K = x at *
    generalize (2:Rat)^374 = y at *
    have : 0 ≤ x/y := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.le_of_lt a) (Rat.le_of_lt (Rat.inv_pos.mpr b))
    constructor <;> grind
  have g := fun i => (f.2 i).2
  have fin := fun i => (f.2 i).1
  cases o with
  | const w => exact ⟨(finite_iff w).mpr ok, same⟩
  | neg a => exact ⟨finite_neg (fin a), by
      simp only [exact, exec, reg, List.getD_cons_zero, rv_neg]; exact same⟩
  | add a b | twoSum a b | fastTwoSum a b => exact add_close (fin a) (fin b) room within
  | sub a b => exact sub_close (fin a) (fin b) room within
  | mul a b | scale a b | twoProd a b => exact mul_close (fin a) (fin b) room within
  | fused a b c => exact fused_close (fin a) (fin b) (fin c) room within
  | div a b =>
    simp only [sane, Bool.or_eq_true, Nat.blt_eq] at ok
    refine div_close (fin a) (fin b) ?_ room within
    intro z
    rcases ok with k | k
    · have := Model.least_sound h (g b) k
      have p : (0:Rat) < (least (at' ms b) : Nat) := by exact_mod_cast k
      rw [z] at this; grind
    · have := Model.least_sound h (neg_sound (g b)) k
      have p : (0:Rat) < (least (at' ms b).neg' : Nat) := by exact_mod_cast k
      rw [z] at this; grind

/-! The second results. -/

theorem slack_small {K : Nat} (room : K ≤ 1320) : slack K ≤ 2^1266 :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- The error word of TwoSum is exact. -/
theorem residual_exact {a b : Word} (ha : finite a) (hb : finite b) {A B : Model} (h : Bounded ρ)
    (ma : Holds ρ A (rv a)) (mb : Holds ρ B (rv b)) (sa : A.size ≤ ceiling)
    (sb : B.size ≤ ceiling) (hs : finite (Float64.add a b)) :
    finite (residual a b) ∧ rv (residual a b) = rv a + rv b - rv (Float64.add a b) := by
  have wa := size_within h ma sa
  have wb := size_within h mb sb
  have hv : finite (Float64.sub (Float64.add a b) a) := by
    have s := add_close (K := 1319) ha hb (by decide) (by
      have e : (2:Rat)^1319/2^320 = 2^1318/2^320 + 2^1318/2^320 := by decide +kernel
      rw [e]; exact wa.add wb)
    refine (sub_close (K := 1320) hs ha (by decide) ?_).1
    have c := s.2
    unfold Close at c
    have e : (2:Rat)^1319/2^374 ≤ 2^1318/2^320 := by decide +kernel
    have e2 : (2:Rat)^1318/2^320 + 2^1318/2^320 ≤ 2^1320/2^320 := by decide +kernel
    have := (c.add wb).mono (show _ ≤ (2:Rat)^1320/2^320 by grind)
    rwa [show rv (Float64.add a b) - (rv a + rv b) + rv b = rv (Float64.add a b) - rv a by grind]
      at this
  obtain ⟨-, fin, eq⟩ := twoSum_exact ha hb hs hv
  refine ⟨fin, ?_⟩
  have eq : ((val (Float64.add a b) + val (residual a b) : Int) : Rat) = ((val a + val b : Int) : Rat) :=
    congrArg _ eq
  unfold rv
  push_cast at eq
  have := rat_pow_pos 1074
  generalize (2:Rat)^1074 = u at *
  grind

/-- FastTwoSum for operands in order. -/
theorem rest_exact {a b : Word} (ha : finite a) (hb : finite b) (hs : finite (Float64.add a b))
    (order : rv a = 0 ∨ (val b).natAbs ≤ (val a).natAbs) :
    finite (rest a b) ∧ rv (rest a b) = rv a + rv b - rv (Float64.add a b) := by
  rcases order with z | order
  · obtain ⟨-, e⟩ := add_zero_exact ha hb (.inl z)
    have t := add_zero_exact hs (finite_neg ha) (.inr (by rw [rv_neg, z]; rfl))
    change finite (Float64.sub _ a) ∧ rv (Float64.sub _ a) = _ at t
    rw [rv_neg, e, z] at t
    have hv : val b + val (Float64.neg (Float64.sub (Float64.add a b) a)) = 0 := by
      have eq : rv (Float64.sub (Float64.add a b) a) = rv b := by rw [t.2]; grind
      have p := rat_pow_pos 1074
      unfold rv at eq
      rw [neg_val]
      have : (val (Float64.sub (Float64.add a b) a) : Rat) = val b := by
        generalize (2:Rat)^1074 = u at *
        grind
      have := Rat.intCast_inj.mp this
      omega
    have w := add_cancel_exact hb (finite_neg t.1) (by rw [hv]; omega) (by rw [hv]; omega)
    change finite (rest a b) ∧ rv (rest a b) = _ at w
    refine ⟨w.1, ?_⟩
    rw [w.2, rv_neg, t.2, e, z]
    grind
  · obtain ⟨-, fin, eq⟩ := fastTwoSum_exact ha hb hs order
    refine ⟨fin, ?_⟩
    have eq := congrArg (Int.cast : Int → Rat) eq
    unfold rest rv
    push_cast at eq
    have := rat_pow_pos 1074
    generalize (2:Rat)^1074 = u at *
    grind

theorem ordered_sound {a b : Word} {A B : Model} (h : Bounded ρ) (ma : Holds ρ A (rv a))
    (mb : Holds ρ B (rv b)) (ok : ordered A B = true) :
    rv a = 0 ∨ (val b).natAbs ≤ (val a).natAbs := by
  have up := unit_pos
  have zero {v : Rat} {M : Model} (m : Holds ρ M v) (z : M.size = 0) : v = 0 := by
    have := size_sound h m
    rw [z] at this
    unfold Within at this
    have e : v*unit = 0 := by
      have : ((0:Nat):Rat) = 0 := rfl
      grind
    rcases Rat.mul_eq_zero.mp e with h | h
    · exact h
    · grind
  have wb := size_sound h mb
  have key {L : Nat} (sz : B.size ≤ L) {v : Rat} (lo : (L:Rat) ≤ v*unit) : Within (rv b) v := by
    have sz := Rat.natCast_le_natCast.mpr sz
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind
  rcases Nat.eq_zero_or_pos B.size with z | pos
  · right
    rw [val_of_rv (zero mb z)]
    exact Nat.zero_le _
  simp only [ordered, Bool.or_eq_true, Nat.ble_eq] at ok
  rcases ok with (ok | ok) | ok
  · exact .inl (zero ma (Nat.eq_of_beq_eq_true ok))
  · right
    exact order_of (key ok (Model.least_sound h ma (by omega))) (.inl Rat.le_refl)
  · right
    have lo := Model.least_sound h (neg_sound ma) (by omega)
    exact order_of (key ok lo) (.inr Rat.le_refl)

/-- FastTwoSum for operands in any order. -/
theorem rest_close {a b : Word} (ha : finite a) (hb : finite b) (hs : finite (Float64.add a b))
    {B : Model} {K : Nat} (h : Bounded ρ) (mb : Holds ρ B (rv b))
    (c : Close (rv a + rv b) (rv (Float64.add a b)) K) (r1 : inner B K ≤ 1320)
    (r2 : outer B K ≤ 1320) : finite (rest a b) ∧
      Within ((rv (rest a b) - (rv a + rv b - rv (Float64.add a b)))*unit)
        (slack (inner B K) + slack (outer B K) : Nat) := by
  have e1 := slack_sound c
  have wb := size_sound h mb
  have cast (n : Nat) : ((n : Nat) : Rat) ≤ 2^power n := by
    have := Rat.natCast_le_natCast.mpr (power_le n)
    push_cast at this
    exact this
  obtain ⟨ft, ct⟩ := sub_close (K := inner B K) hs ha r1 (by
    refine within_unit (Within.mono (r := (B.size : Rat) + slack K) ?_ ?_)
    · rw [show (rv (Float64.add a b) - rv a)*unit =
        rv b*unit + (rv (Float64.add a b) - (rv a + rv b))*unit by grind]
      exact wb.add e1
    · have := cast (B.size + slack K)
      push_cast at this
      exact this)
  have e2 := slack_sound ct
  obtain ⟨fr, cr⟩ := sub_close (K := outer B K) hb ft r2 (by
    refine within_unit (Within.mono (r := (slack K : Rat) + slack (inner B K)) ?_ ?_)
    · have := (e1.add e2).neg
      rwa [show -((rv (Float64.add a b) - (rv a + rv b))*unit +
          (rv (Float64.sub (Float64.add a b) a) - (rv (Float64.add a b) - rv a))*unit) =
        (rv b - rv (Float64.sub (Float64.add a b) a))*unit by grind] at this
    · have := cast (slack K + slack (inner B K))
      push_cast at this
      exact this)
  have e3 := slack_sound cr
  refine ⟨fr, ?_⟩
  have := e2.neg.add e3
  rw [Rat.natCast_add]
  rwa [show -((rv (Float64.sub (Float64.add a b) a) - (rv (Float64.add a b) - rv a))*unit) +
      (rv (Float64.sub b (Float64.sub (Float64.add a b) a)) -
        (rv b - rv (Float64.sub (Float64.add a b) a)))*unit =
    (rv (rest a b) - (rv a + rv b - rv (Float64.add a b)))*unit by unfold rest; grind] at this

/-- A constant power of two is one as a word too. -/
theorem power_word {b : Word} {B : Model} (mb : Holds ρ B (rv b)) (ok : isPower B = true) :
    ∃ s, (val b).natAbs = 2^s := by
  have key {c : Nat} {v : Rat} (sg : v = rv b ∨ v = -rv b) (near : Within (v*unit - c) (0:Nat))
      (ok : Nat.beq c (Nat.pow 2 (log c)) = true) : ∃ s, (val b).natAbs = 2^s := by
    have c2 : c = 2^log c := Nat.eq_of_beq_eq_true ok
    refine ⟨log c + 754, ?_⟩
    have e : v*unit = c := by
      have : ((0:Nat):Rat) = 0 := rfl
      unfold Within at near
      grind
    have s : (2:Rat)^1074 = 2^754*2^320 := by rw [← rat_pow_add]
    have p := rat_pow_pos 754
    have p2 := rat_pow_pos 320
    have form : (val b : Rat) = c*2^754 ∨ (val b : Rat) = -(c*2^754) := by
      rw [unit_eq] at e
      unfold rv at sg
      rw [s] at sg
      generalize (2:Rat)^754 = x at *
      generalize (2:Rat)^320 = y at *
      rcases sg with h | h
      · left; rw [← e, h]; grind
      · right; rw [← e, h]; grind
    have nat : ((c*2^754 : Nat) : Rat) = c*2^754 := by push_cast; rfl
    have form : val b = ((c*2^754 : Nat) : Int) ∨ val b = -((c*2^754 : Nat) : Int) := by
      rcases form with h | h
      · left
        rw [← nat, ← Rat.intCast_natCast] at h
        exact Rat.intCast_inj.mp h
      · right
        rw [← nat, ← Rat.intCast_natCast, ← Rat.intCast_neg] at h
        exact Rat.intCast_inj.mp h
    have abs : (val b).natAbs = c*2^754 := by
      generalize c*2^754 = z at *
      omega
    rw [abs, Nat.pow_add, ← c2]
  unfold isPower at ok
  split at ok
  · refine key (.inl rfl) ?_ ok
    unfold Holds poly at mb
    simp only [sum, mono_zero] at mb
    rwa [show ∀ c : Rat, c*1 + 0 - 0 = c by intro c; grind] at mb
  · refine key (.inr rfl) ?_ ok
    unfold Holds poly at mb
    simp only [sum, mono_zero] at mb
    have := mb.neg
    rwa [show ∀ x c : Rat, -(x - (0 - (c*1 + 0))) = -x - c by intro x c; grind, ← Rat.neg_mul]
      at this
  · cases ok

/-- The words follow the new models when the new symbol is the rounding error. -/
theorem step_follows (h : Bounded ρ) (T : Nat) (f : Follows ρ ms ws) {o : Op} {K n : Nat}
    (hn : n < symbols) (ok : sane ms o = true)
    (le : ((ideal T ms o).trimmed T).size ≤ 2^K) (room : K ≤ 1320) (more : safe ms K o = true)
    (s : used o = 1 → ρ n = symbol (exact ws o) (rv (reg (exec ws o) 0)) (slack K)) :
    Follows ρ (ms ++ next ms ((ideal T ms o).trimmed T) K n o) (ws ++ exec ws o) := by
  have close := step_close h T f ok le room
  have fin := close.1
  have ideal := trimmed_sound h T (ideal_sound h T f ok)
  generalize (Program.ideal T ms o).trimmed T = M at *
  have g := fun i => (f.2 i).2
  cases o with
  | const w => exact f.append fin ideal
  | neg a => exact f.append fin (by simp only [reg, rv_neg]; exact ideal)
  | scale a b =>
    obtain ⟨k, hk⟩ := power_word (g b) ok
    have near := (mul_pow_close (f.2 a).1 (f.2 b).1 hk room (size_within h ideal le)).2
    refine f.append fin (holds_near (s := 1) ideal ?_)
    have := unit_within near
    exact this
  | twoProd a b =>
    have r := rounded_sound hn ideal (s rfl)
    have low := prodError_close (f.2 a).1 (f.2 b).1 fin
    have q := holds_near (s := 1) r.2 (unit_within low.2)
    rw [Nat.zero_add] at q
    have := (f.append fin r.1).append low.1 q
    simpa [next, exec] using this
  | twoSum a b =>
    have r := rounded_sound hn ideal (s rfl)
    simp only [sane, Bool.and_eq_true, Nat.ble_eq] at ok
    have low := residual_exact (f.2 a).1 (f.2 b).1 h (g a) (g b) ok.1 ok.2 fin
    have := (f.append fin r.1).append low.1 (by rw [low.2]; exact r.2)
    simpa [next, exec] using this
  | fastTwoSum a b =>
    have r := rounded_sound hn ideal (s rfl)
    have low : finite (rest (reg ws a) (reg ws b)) ∧ Holds ρ
        ⟨[], [(slack K, 64^n)], lack (at' ms a) (at' ms b) K⟩ (rv (rest (reg ws a) (reg ws b))) := by
      unfold lack
      cases c : ordered (at' ms a) (at' ms b) with
      | true =>
        have low := rest_exact (f.2 a).1 (f.2 b).1 fin (ordered_sound h (g a) (g b) c)
        exact ⟨low.1, by rw [low.2]; exact r.2⟩
      | false =>
        simp only [safe, c, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at more
        have low := rest_close (f.2 a).1 (f.2 b).1 fin h (g b) close.2 more.1 more.2
        have q := holds_near r.2 low.2
        rw [Nat.zero_add] at q
        exact ⟨low.1, q⟩
    have := (f.append fin r.1).append low.1 low.2
    simpa [next, exec] using this
  | _ => exact f.append fin (rounded_sound hn ideal (s rfl)).1

/-! The analysis. -/

/-- Analyze a program and ask `f` about the models of all registers. `T` is the size below which a
coefficient joins the remainder, and `n` the first free symbol. -/
noncomputable def check (T : Nat) : List Op → Nat → List Model → (List Model → Bool) → Bool
  | [], _, ms, f => f ms
  | o::p, n, ms, f => Nat.blt n symbols && sane ms o &&
      forceModel ((ideal T ms o).trimmed T) fun M => forceNat (power M.size) fun K =>
        Nat.ble K 1320 && safe ms K o &&
          forceModels (next ms M K n o) fun new => check T p (n + used o) (ms ++ new) f

theorem check_sound (T : Nat) (p : List Op) (f : List Model → Bool) {ρ₀ : Nat → Rat} {n : Nat}
    (b : Bounded ρ₀) (start : ∀ ρ, Bounded ρ → (∀ i < n, ρ i = ρ₀ i) → Follows ρ ms ws)
    (ok : check T p n ms f = true) :
    ∃ ρ ms', Bounded ρ ∧ (∀ i < n, ρ i = ρ₀ i) ∧ Follows ρ ms' (run p ws) ∧ f ms' = true := by
  induction p generalizing ms ws ρ₀ n with
  | nil => exact ⟨ρ₀, ms, b, fun _ _ => rfl, start ρ₀ b fun _ _ => rfl, ok⟩
  | cons o p ih =>
    simp only [check, forceModel_eq, forceModels_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at ok
    obtain ⟨⟨few, sane⟩, ⟨room, safe⟩, ok⟩ := ok
    have le := power_le ((ideal T ms o).trimmed T).size
    generalize power ((ideal T ms o).trimmed T).size = K at *
    have near := (step_close b T (start ρ₀ b fun _ _ => rfl) sane le room).2
    let x := symbol (exact ws o) (rv (reg (exec ws o) 0)) (slack K)
    have hx : Within x 1 := symbol_within near
    have b₁ : Bounded fun i => if i = n then x else ρ₀ i := by
      intro i
      by_cases e : i = n
      · simpa [e] using hx
      · simpa [e] using b i
    obtain ⟨ρ, ms', hb, agree, follows, last⟩ := ih (ws := ws ++ exec ws o) b₁ (by
      intro ρ hb agree
      have old : Follows ρ ms ws := start ρ hb fun i lt => by
        rw [agree i (by omega), ite_eq_right (by omega)]
      exact step_follows hb T old few sane le room safe (fun u => by
        rw [agree _ (by omega), ite_eq_left rfl])) ok
    exact ⟨ρ, ms', hb, fun i lt => by rw [agree i (by omega), ite_eq_right (by omega)], follows, last⟩

end AsIf.Float64.Program
