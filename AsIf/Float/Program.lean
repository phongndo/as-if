import AsIf.Float.Model
import AsIf.Float.LaneTwoSum

/-!
Error analysis of straight-line binary32 programs. Every register is a word. The
analysis keeps a `Model` for each. A rounding adds one new symbol, with a
coefficient that bounds the rounding error of any result of that size.
-/

namespace AsIf.Program
open Grid Real32 Model Model.Model EFT.Lane

/-- Operands are absolute register numbers. -/
inductive Op
  | const (w : Word)
  | neg (a : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | fused (a b c : Nat)
  | div (a b : Nat)
  /-- Two registers: a rounded product, and its error from a fused operation. -/
  | twoProd (a b : Nat)
  /-- Two registers: a rounded sum, and its error from five more operations. -/
  | twoSum (a b : Nat)

abbrev get (l : List Word) (i : Nat) : Word := l.getD i 0

def exec (l : List Word) : Op → List Word
  | .const w => [w]
  | .neg a => [EFT.Lane.neg (get l a)]
  | .add a b => [EFT.Lane.add (get l a) (get l b)]
  | .sub a b => [EFT.Lane.sub (get l a) (get l b)]
  | .mul a b => [EFT.Lane.mul (get l a) (get l b)]
  | .fused a b c => [EFT.Lane.fused (get l a) (get l b) (get l c)]
  | .div a b => [Real32.div (get l a) (get l b)]
  | .twoProd a b => [EFT.Lane.mul (get l a) (get l b), prodError (get l a) (get l b)]
  | .twoSum a b => [EFT.Lane.add (get l a) (get l b), residual (get l a) (get l b)]

def run : List Op → List Word → List Word
  | [], l => l
  | o::p, l => run p (l ++ exec l o)

/-- A program only appends registers. -/
theorem get_run (p : List Op) {l : List Word} {i : Nat} (h : i < l.length) :
    get (run p l) i = get l i := by
  induction p generalizing l with
  | nil => rfl
  | cons o p ih =>
    rw [run, ih (by rw [List.length_append]; omega)]
    simp only [get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The first result before rounding. -/
def exact (l : List Word) : Op → Rat
  | .const w => rv w
  | .neg a => -rv (get l a)
  | .add a b => rv (get l a) + rv (get l b)
  | .sub a b => rv (get l a) - rv (get l b)
  | .mul a b => rv (get l a) * rv (get l b)
  | .fused a b c => rv (get l a) * rv (get l b) + rv (get l c)
  | .div a b => rv (get l a) / rv (get l b)
  | .twoProd a b => rv (get l a) * rv (get l b)
  | .twoSum a b => rv (get l a) + rv (get l b)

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
  forceModel ((a.mul T (invert T b 3 (Model.const (one*one / head b.pos : Nat)))).trimmed T) fun q =>
  ⟨q.pos, q.neg, (a.add (b.mul T ⟨q.pos, q.neg, 0⟩).neg').size * one / b.least + 1⟩

/-- The model of `exact`. -/
noncomputable def ideal (T : Nat) (l : List Model) : Op → Model
  | .const w => Model.const (val w * 2^11)
  | .neg a => (at' l a).neg'
  | .add a b => (at' l a).add (at' l b)
  | .sub a b => (at' l a).add (at' l b).neg'
  | .mul a b => (at' l a).mul T (at' l b)
  | .fused a b c => ((at' l a).mul T (at' l b)).add (at' l c)
  | .div a b => quotient T (at' l a) (at' l b)
  | .twoProd a b => (at' l a).mul T (at' l b)
  | .twoSum a b => (at' l a).add (at' l b)

/-- `2^-40`, in units. -/
def floor : Nat := 2^120

/-- `2^98`, in units. Sums of two such numbers and their parts do not overflow. -/
def ceiling : Nat := 2^258

/-- What the analysis needs to know about the operands. -/
noncomputable def sane (l : List Model) : Op → Bool
  | .const w => Nat.blt (w.toNat % F.sign) F.inf
  | .div a b => Nat.ble floor (least (at' l a)) && Nat.ble floor (least (at' l b))
  | .twoProd a b => Nat.ble floor (least (at' l a)) && Nat.ble floor (least (at' l b))
  | .twoSum a b => Nat.ble (at' l a).size ceiling && Nat.ble (at' l b).size ceiling
  | _ => true

/-- The largest rounding error of a result of size `s`. -/
def slack (s : Nat) : Nat := s*8388609/2^47 + 2^11 + 1

/-- The models after an operation, where `M` is the trimmed ideal one. -/
noncomputable def next (M : Model) (n : Nat) : Op → List Model
  | .const _ => [M]
  | .neg _ => [M]
  | .twoProd _ _ => [⟨merge M.pos [(slack M.size, 64^n)], M.neg, M.rem⟩,
      ⟨[], [(slack M.size, 64^n)], 0⟩]
  | .twoSum _ _ => [⟨merge M.pos [(slack M.size, 64^n)], M.neg, M.rem⟩,
      ⟨[], [(slack M.size, 64^n)], 0⟩]
  | _ => [⟨merge M.pos [(slack M.size, 64^n)], M.neg, M.rem⟩]

variable {ρ : Nat → Rat} {ms : List Model} {ws : List Word}

/-- Every register is finite and follows its model. -/
def Follows (ρ : Nat → Rat) (ms : List Model) (ws : List Word) : Prop :=
  ms.length = ws.length ∧ ∀ i, finite (get ws i) ∧ Holds ρ (at' ms i) (rv (get ws i))

/-- A word of at least `2^-40` is a multiple of `2^86` grid steps. -/
theorem dvd_of_large {w : Word} (h : 1/2^40 ≤ rv w) : (2^86 : Int) ∣ val w := by
  have : (0:Rat) < 1/2^40 := by decide +kernel
  obtain ⟨_, eq, pos⟩ := code_of_pos (show 0 < rv w by grind)
  have big : 2^109 ≤ value F.n w.toNat := by
    have : ((2^109 : Int) : Rat) ≤ val w := by unfold rv at h; push_cast; grind
    have := Rat.intCast_le_intCast.mp this
    rw [eq] at this
    exact_mod_cast this
  rw [eq]
  unfold value spacing at big ⊢
  have lt := Nat.mod_lt w.toNat (show 0 < F.n by decide)
  generalize w.toNat % F.n = r at *
  generalize w.toNat / F.n - 1 = e at *
  have : 86 ≤ e := by
    apply Decidable.byContradiction
    intro no
    have : (2:Nat)^e ≤ 2^85 := Nat.pow_le_pow_right (by decide) (by omega)
    have n : F.n = 2^23 := rfl
    have : (if w.toNat / F.n = 0 then 0 else F.n) + r < 2^24 := by split <;> omega
    exact absurd (Nat.lt_of_le_of_lt big (Nat.mul_lt_mul_of_lt_of_le this ‹(2:Nat)^e ≤ 2^85›
      (by decide))) (by decide)
  have : (2:Nat)^86 ∣ 2^e := Nat.pow_dvd_pow 2 this
  exact_mod_cast Nat.dvd_mul_left_of_dvd this _

/-- The error of a product of such words is itself a word. -/
theorem prodError_exact {a b : Word} (ha : finite a) (hb : finite b)
    (hp : finite (EFT.Lane.mul a b)) (la : 1/2^40 ≤ rv a) (lb : 1/2^40 ≤ rv b) :
    finite (prodError a b) ∧ rv (prodError a b) = rv a * rv b - rv (EFT.Lane.mul a b) := by
  have r := product_result ha hb hp
  obtain ⟨x, hx⟩ := dvd_of_large la
  obtain ⟨y, hy⟩ := dvd_of_large lb
  have eq := r.exact.mpr ⟨2^23*x*y, by
    rw [hx, hy]
    change _ = (2^149 : Int)*_
    grind⟩
  refine ⟨r.low, ?_⟩
  have eq : ((val a * val b : Int) : Rat) = ((2^149 * (val (EFT.Lane.mul a b) +
    val (prodError a b)) : Int) : Rat) := congrArg _ eq
  unfold rv
  push_cast at eq
  grind

/-- A model of size at most `2^98` bounds its value. -/
theorem small (h : Bounded ρ) {M : Model} {v : Rat} (m : Holds ρ M v)
    (ok : M.size ≤ ceiling) : -2^98 ≤ v ∧ v ≤ 2^98 := by
  have b := size_sound h m
  have ok : ((M.size : Nat) : Rat) ≤ (ceiling : Nat) := Rat.natCast_le_natCast.mpr ok
  rw [show ((ceiling : Nat) : Rat) = 2^98*unit by decide +kernel] at ok
  have up := unit_pos
  unfold Within at b
  constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

/-- The error of a sum of such words is itself a word. -/
theorem residual_exact {a b : Word} (ha : finite a) (hb : finite b)
    (la : -2^98 ≤ rv a ∧ rv a ≤ 2^98) (lb : -2^98 ≤ rv b ∧ rv b ≤ 2^98) :
    finite (residual a b) ∧ rv (residual a b) = rv a + rv b - rv (EFT.Lane.add a b) := by
  have s := add_close (B := 2^99) ha hb (by decide +kernel) (by grind) (by grind)
  have e : u*2^99 + tiny ≤ 2^76 := by decide +kernel
  have near := s.2
  unfold Close at near
  have d := sub_close (B := 2^100) s.1 ha (by decide +kernel) (by grind) (by grind)
  have safe : ¬excepted a b := fun bad => ((exceptional_iff ha hb).mpr bad).2 d.1
  have c := (sum_error ha hb s.1 safe).2.2.2.2
  refine ⟨c.error, ?_⟩
  have eq : ((val (EFT.Lane.add a b) + val (residual a b) : Int) : Rat) =
      ((val a + val b : Int) : Rat) := congrArg _ c.exact
  unfold rv
  push_cast at eq
  grind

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

theorem ideal_sound (h : Bounded ρ) (T : Nat) (f : Follows ρ ms ws) {o : Op}
    (ok : sane ms o = true) : Holds ρ (ideal T ms o) (exact ws o) := by
  have g := fun i => (f.2 i).2
  cases o with
  | const w =>
    have := const_sound (ρ := ρ) (val w * 2^11)
    have eq : ((val w * 2^11 : Int) : Rat)/unit = rv w := by
      unfold rv unit; push_cast; grind
    rwa [eq] at this
  | neg a => exact neg_sound (g a)
  | add a b => exact add_sound (g a) (g b)
  | sub a b =>
    have := add_sound (g a) (neg_sound (g b))
    rwa [← Rat.sub_eq_add_neg] at this
  | mul a b => exact mul_sound h T (g a) (g b)
  | fused a b c => exact add_sound (mul_sound h T (g a) (g b)) (g c)
  | div a b =>
    simp only [sane, Bool.and_eq_true, Nat.ble_eq] at ok
    exact quotient_sound h T (g a) (g b) (Nat.lt_of_lt_of_le (by decide) ok.2)
  | twoProd a b => exact mul_sound h T (g a) (g b)
  | twoSum a b => exact add_sound (g a) (g b)

theorem finite_iff (w : Word) : finite w ↔ Nat.blt (w.toNat % F.sign) F.inf = true := by
  unfold finite; simp

theorem large (h : Bounded ρ) {M : Model} {v : Rat} (m : Holds ρ M v)
    (ok : floor ≤ least M) : 1/2^40 ≤ v := by
  have lo := Model.least_sound h m (Nat.lt_of_lt_of_le (by decide) ok)
  have ok : ((floor : Nat) : Rat) ≤ M.least := Rat.natCast_le_natCast.mpr ok
  rw [show ((floor : Nat) : Rat) = 1/2^40*unit by decide +kernel] at ok
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans ok lo) unit_pos

/-- Rounding a value of size at most `s` moves it by at most `slack s`. -/
theorem slack_sound {t v : Rat} {s : Nat} (c : Close t v (s/unit)) :
    Within ((v-t)*unit) (slack s : Nat) := by
  have up := unit_pos
  have big : ((s*8388609 : Nat) : Rat) ≤ 2^47*((s*8388609/2^47 : Nat) + 1 : Rat) := by
    have := Rat.natCast_le_natCast.mpr
      (Nat.le_of_lt (Nat.lt_mul_div_succ (s*8388609) (by decide : 0 < 2^47)))
    push_cast at this ⊢
    exact this
  unfold slack
  push_cast at big ⊢
  generalize ((s*8388609/2^47 : Nat) : Rat) = q at *
  obtain ⟨c1, c2⟩ := c
  have eq : (u*(s/unit) + tiny)*unit = s*8388609/2^47 + 2^11 := by
    unfold u tiny unit; grind
  have := Rat.mul_le_mul_of_nonneg_right c1 (Rat.le_of_lt up)
  have := Rat.mul_le_mul_of_nonneg_right c2 (Rat.le_of_lt up)
  constructor <;> grind

/-- The normalized rounding error that the new symbol stands for. -/
def symbol (t v : Rat) (e : Nat) : Rat := (v-t)*unit/e

theorem symbol_within {t v : Rat} {s : Nat} (c : Close t v (s/unit)) :
    Within (symbol t v (slack s)) 1 := by
  have := slack_sound c
  have pos : (0:Rat) < (slack s : Nat) := by
    exact_mod_cast (show 0 < slack s by unfold slack; omega)
  unfold symbol
  generalize (v-t)*unit = x at *
  generalize ((slack s : Nat) : Rat) = e at *
  have : e*(x/e) = x := by grind
  constructor <;> apply Rat.le_of_mul_le_mul_left _ pos <;> unfold Within at * <;> grind

theorem rounded_sound {M : Model} {t v : Rat} {n : Nat} (hn : n < symbols) (m : Holds ρ M t)
    (s : ρ n = symbol t v (slack M.size)) :
    Holds ρ ⟨merge M.pos [(slack M.size, 64^n)], M.neg, M.rem⟩ v ∧
    Holds ρ ⟨[], [(slack M.size, 64^n)], 0⟩ (t-v) := by
  have pos : (0:Rat) < (slack M.size : Nat) := by
    exact_mod_cast (show 0 < slack M.size by unfold slack; omega)
  simp only [Holds, poly, sum_merge, sum, mono_symbol hn, s, symbol]
  push_cast
  generalize ((slack M.size : Nat) : Rat) = e at *
  have : e*((v-t)*unit/e) = (v-t)*unit := by grind
  unfold Holds poly at m
  unfold Within at *
  constructor <;> grind

/-- Results at most `2^100` do not overflow. -/
def limit : Nat := 2^260

theorem Follows.append (f : Follows ρ ms ws) {N : Model} {v : Word} (hv : finite v)
    (hN : Holds ρ N (rv v)) : Follows ρ (ms ++ [N]) (ws ++ [v]) := by
  have zero : finite 0 ∧ Holds ρ ⟨[], [], 0⟩ (rv 0) :=
    ⟨by unfold finite; decide, by
      simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
      exact ⟨by decide +kernel, by decide +kernel⟩⟩
  refine ⟨by simp [f.1], fun i => ?_⟩
  have old := f.2 i
  simp only [get, at', List.getD_eq_getElem?_getD, List.getElem?_append, f.1] at old ⊢
  by_cases lt : i < ws.length
  · simpa [lt] using old
  · simp only [lt, ↓reduceIte]
    cases i - ws.length with
    | zero => exact ⟨hv, hN⟩
    | succ k => exact zero

/-- The first result of an operation is finite and close to the exact one. -/
theorem step_close (h : Bounded ρ) (T : Nat) (f : Follows ρ ms ws) {o : Op}
    (ok : sane ms o = true) (room : ((ideal T ms o).trimmed T).size ≤ limit) :
    finite (get (exec ws o) 0) ∧
      Close (exact ws o) (rv (get (exec ws o) 0)) (((ideal T ms o).trimmed T).size/unit) := by
  have ideal := trimmed_sound h T (ideal_sound h T f ok)
  generalize (Program.ideal T ms o).trimmed T = M at *
  have up := unit_pos
  have bound := size_sound h ideal
  have room : (M.size:Rat)/unit ≤ 2^100 := by
    have : ((M.size : Nat) : Rat) ≤ (limit : Nat) := Rat.natCast_le_natCast.mpr room
    have e : ((limit : Nat) : Rat) = 2^100*unit := by decide +kernel
    have : unit*((M.size:Rat)/unit) = M.size := by grind
    apply Rat.le_of_mul_le_mul_left _ up
    grind
  have within : -((M.size:Rat)/unit) ≤ exact ws o ∧ exact ws o ≤ (M.size:Rat)/unit := by
    have : unit*((M.size:Rat)/unit) = M.size := by grind
    unfold Within at bound
    constructor <;> apply Rat.le_of_mul_le_mul_left _ up <;> grind
  have same {t : Rat} : Close t t (M.size/unit) := by
    have : (0:Rat) ≤ M.size/unit := by grind
    have : (0:Rat) ≤ u ∧ (0:Rat) ≤ tiny := by decide +kernel
    have := Rat.mul_nonneg this.1 ‹(0:Rat) ≤ M.size/unit›
    constructor <;> grind
  have g := fun i => (f.2 i).2
  have fin := fun i => (f.2 i).1
  cases o with
  | const w => exact ⟨(finite_iff w).mpr ok, same⟩
  | neg a => exact ⟨finite_neg (fin a), by
      simp only [exact, exec, get, List.getD_cons_zero, rv_neg]; exact same⟩
  | add a b => exact add_close (fin a) (fin b) room within.1 within.2
  | sub a b => exact sub_close (fin a) (fin b) room within.1 within.2
  | mul a b => exact mul_close (fin a) (fin b) room within.1 within.2
  | fused a b c => exact fused_close (fin a) (fin b) (fin c) room within.1 within.2
  | div a b =>
    simp only [sane, Bool.and_eq_true, Nat.ble_eq] at ok
    have pa := large h (g a) ok.1
    have pb := large h (g b) ok.2
    have z : (0:Rat) < 1/2^40 := by decide +kernel
    exact div_close (fin a) (fin b) (by grind) (by grind) room within.2
  | twoProd a b => exact mul_close (fin a) (fin b) room within.1 within.2
  | twoSum a b => exact add_close (fin a) (fin b) room within.1 within.2

/-- The words follow the new models when the new symbol is the rounding error. -/
theorem step_follows (h : Bounded ρ) (T : Nat) (f : Follows ρ ms ws) {o : Op}
    (hn : ms.length < symbols)
    (ok : sane ms o = true) (room : ((ideal T ms o).trimmed T).size ≤ limit)
    (s : ρ ms.length = symbol (exact ws o) (rv (get (exec ws o) 0))
      (slack ((ideal T ms o).trimmed T).size)) :
    Follows ρ (ms ++ next ((ideal T ms o).trimmed T) ms.length o) (ws ++ exec ws o) := by
  have fin := (step_close h T f ok room).1
  have ideal := trimmed_sound h T (ideal_sound h T f ok)
  generalize (Program.ideal T ms o).trimmed T = M at *
  have g := fun i => (f.2 i).2
  have r := rounded_sound hn ideal s
  cases o with
  | const w => exact f.append fin ideal
  | neg a => exact f.append fin (by simp only [get, rv_neg]; exact ideal)
  | twoProd a b =>
    simp only [sane, Bool.and_eq_true, Nat.ble_eq] at ok
    have low := prodError_exact (f.2 a).1 (f.2 b).1 fin (large h (g a) ok.1)
      (large h (g b) ok.2)
    have := (f.append fin r.1).append low.1 (by rw [low.2]; exact r.2)
    simpa [next, exec] using this
  | twoSum a b =>
    simp only [sane, Bool.and_eq_true, Nat.ble_eq] at ok
    have low := residual_exact (f.2 a).1 (f.2 b).1 (small h (g a) ok.1) (small h (g b) ok.2)
    have := (f.append fin r.1).append low.1 (by rw [low.2]; exact r.2)
    simpa [next, exec] using this
  | _ => exact f.append fin r.1

/-! The analysis. -/

/-- Analyze a program and ask `f` about the models of all registers. -/
noncomputable def check (T : Nat) : List Op → List Model → (List Model → Bool) → Bool
  | [], ms, f => f ms
  | o::p, ms, f => Nat.blt ms.length symbols && sane ms o && forceModel ((ideal T ms o).trimmed T) fun M =>
      Nat.ble M.size limit && forceModels (next M ms.length o) fun new => check T p (ms ++ new) f

theorem next_length (M : Model) (n : Nat) (o : Op) : 0 < (next M n o).length := by
  cases o <;> simp [next]

theorem check_sound (T : Nat) (p : List Op) (f : List Model → Bool) {ρ₀ : Nat → Rat}
    (b : Bounded ρ₀) (start : ∀ ρ, Bounded ρ → (∀ i < ms.length, ρ i = ρ₀ i) → Follows ρ ms ws)
    (ok : check T p ms f = true) :
    ∃ ρ ms', Bounded ρ ∧ (∀ i < ms.length, ρ i = ρ₀ i) ∧ Follows ρ ms' (run p ws) ∧
      f ms' = true := by
  induction p generalizing ms ws ρ₀ with
  | nil => exact ⟨ρ₀, ms, b, fun _ _ => rfl, start ρ₀ b fun _ _ => rfl, ok⟩
  | cons o p ih =>
    simp only [check, forceModel_eq, forceModels_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
    obtain ⟨⟨few, sane⟩, room, ok⟩ := ok
    have near := (step_close b T (start ρ₀ b fun _ _ => rfl) sane room).2
    let x := symbol (exact ws o) (rv (get (exec ws o) 0)) (slack ((ideal T ms o).trimmed T).size)
    have hx : Within x 1 := symbol_within near
    have b₁ : Bounded fun i => if i = ms.length then x else ρ₀ i := by
      intro i
      by_cases e : i = ms.length
      · simpa [e] using hx
      · simpa [e] using b i
    have more := next_length ((ideal T ms o).trimmed T) ms.length o
    obtain ⟨ρ, ms', hb, agree, follows, last⟩ := ih (ws := ws ++ exec ws o) b₁ (by
      intro ρ hb agree
      rw [List.length_append] at agree
      have old : Follows ρ ms ws := start ρ hb fun i lt => by
        rw [agree i (by omega), ite_eq_right (by omega)]
      exact step_follows hb T old few sane room (by rw [agree _ (by omega), ite_eq_left rfl])) ok
    rw [List.length_append] at agree
    exact ⟨ρ, ms', hb, fun i lt => by rw [agree i (by omega), ite_eq_right (by omega)], follows, last⟩

end AsIf.Program
