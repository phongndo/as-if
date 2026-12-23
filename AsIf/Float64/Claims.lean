import AsIf.Float64.Program

/-!
Bounds for a straight-line binary64 program whose inputs lie in given intervals. `analyze` runs the
error analysis of `Program` once, in the kernel, and `analyze_sound` turns it into bounds for
expressions in the registers. All numbers are integers in units of `2^-320`.

* An input is a word in an interval: a center and a radius. Radius 0 stands for one exact word.
* A claim is an expression in the registers, inputs included, and an interval for its value.
  Expressions have exact sums, products and polynomials, so a claim may say that the last two
  registers together are close to a polynomial in the first two together.
* `table` runs one program for many rows, each with its own intervals and claims: the rows of a
  constant table, or pieces of an interval. `table_part` splits a long table.
* `relate` bounds expressions in rational numbers without a program.
-/

namespace AsIf.Float64.Program
open Grid Model Model.Model

/-- A center and a radius. -/
abbrev Range := Int × Nat

def In (b : Range) (x : Rat) : Prop := Within (x*unit - b.1) b.2

/-- Each number lies in its interval. -/
def Box : List Range → List Rat → Prop
  | [], [] => True
  | b::l, x::v => In b x ∧ Box l v
  | _, _ => False

theorem in_zero : In (0, 0) 0 := by
  unfold In
  exact within_of_eq (by simp; decide +kernel) 0

theorem Box.at {l : List Range} {v : List Rat} (h : Box l v) :
    l.length = v.length ∧ ∀ k, In (l.getD k (0, 0)) (v.getD k 0) := by
  induction l generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl, fun k => by simpa using in_zero⟩
    | cons x v => exact h.elim
  | cons b l ih =>
    cases v with
    | nil => exact h.elim
    | cons x v =>
      obtain ⟨a, r⟩ := ih h.2
      refine ⟨by simp [a], fun k => ?_⟩
      cases k with
      | zero => exact h.1
      | succ k => simpa using r k

/-- The position of `x` in its interval, between -1 and 1. -/
def position (b : Range) (x : Rat) : Rat := (x*unit - b.1)/b.2

theorem position_within {b : Range} {x : Rat} (h : In b x) : Within (position b x) 1 := by
  obtain ⟨c, r⟩ := b
  unfold In at h
  unfold position
  dsimp only at *
  rcases Nat.eq_zero_or_pos r with rfl | pos
  · have : (x*unit - c)/((0:Nat):Rat) = 0 := by
      rw [show ((0:Nat):Rat) = 0 from rfl]; grind
    rw [this]; exact ⟨by decide +kernel, by decide +kernel⟩
  · have pos : (0:Rat) < r := by exact_mod_cast pos
    generalize x*unit - c = y at *
    have : (r:Rat)*(y/r) = y := by grind
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_left _ pos <;> grind

/-- The model of a number: its center plus its radius times a symbol of its own. -/
def spread (i : Nat) (b : Range) : Model :=
  match b.1 with
  | .ofNat n => ⟨[(n, 0), (b.2, 64^i)], [], 0⟩
  | .negSucc n => ⟨[(b.2, 64^i)], [(n+1, 0)], 0⟩

theorem spread_sound {ρ : Nat → Rat} {i : Nat} (hi : i < symbols) {b : Range} {x : Rat}
    (h : In b x) (s : ρ i = position b x) : Holds ρ (spread i b) x := by
  have eq : (b.2:Rat)*ρ i = x*unit - b.1 := by
    rw [s]
    unfold position
    rcases Nat.eq_zero_or_pos b.2 with z | pos
    · unfold In Within at h
      rw [z] at h ⊢
      have : ((0:Nat):Rat) = 0 := rfl
      grind
    · have pos : (0:Rat) < b.2 := by exact_mod_cast pos
      grind
  obtain ⟨c, r⟩ := b
  dsimp only at eq
  unfold Holds
  cases c with
  | ofNat n =>
    simp only [spread, poly, sum, mono_zero, mono_symbol hi]
    apply within_of_eq
    simp only [Int.ofNat_eq_natCast, Rat.intCast_natCast] at eq
    grind
  | negSucc n =>
    simp only [spread, poly, sum, mono_zero, mono_symbol hi]
    apply within_of_eq
    rw [Int.negSucc_eq] at eq
    push_cast at eq ⊢
    grind

def start : Nat → List Range → List Model
  | _, [] => []
  | i, b::l => spread i b :: start (i+1) l

theorem start_length (i : Nat) (l : List Range) : (start i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih => simp [start, ih]

theorem zero_holds (ρ : Nat → Rat) : Holds ρ ⟨[], [], 0⟩ 0 := by
  simp only [Holds, poly, sum]
  exact within_of_eq (by simp; decide +kernel) 0

theorem start_sound {ρ : Nat → Rat} {i : Nat} {l : List Range} {v : List Rat} (h : Box l v)
    (few : i + l.length ≤ symbols)
    (s : ∀ k < l.length, ρ (i+k) = position (l.getD k (0, 0)) (v.getD k 0)) (k : Nat) :
    Holds ρ (at' (start i l) k) (v.getD k 0) := by
  induction l generalizing v i k with
  | nil =>
    cases v with
    | nil => simpa [start, at'] using zero_holds ρ
    | cons x v => exact h.elim
  | cons b l ih =>
    cases v with
    | nil => exact h.elim
    | cons x v =>
      rw [List.length_cons] at few s
      cases k with
      | zero => exact spread_sound (by omega) h.1 (s 0 (by omega))
      | succ k =>
        have := ih (i := i+1) h.2 (by omega) (fun k hk => by
          have := s (k+1) (by omega)
          rw [show i+1+k = i+(k+1) by omega]
          simpa using this) k
        simpa [start, at'] using this

/-- Expressions in numbered variables. -/
inductive Ex
  | var (i : Nat)
  | const (c : Int)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  /-- A polynomial, with the constant term first. -/
  | poly (l : List Int) (a : Ex)

/-- A polynomial with coefficients in units of `2^-320`. -/
def horner : List Int → Rat → Rat
  | [], _ => 0
  | c::l, x => (c:Rat)/unit + x*horner l x

def Ex.value (v : Nat → Rat) : Ex → Rat
  | .var i => v i
  | .const c => (c:Rat)/unit
  | .add a b => a.value v + b.value v
  | .sub a b => a.value v - b.value v
  | .mul a b => a.value v * b.value v
  | .poly l a => horner l (a.value v)

noncomputable def hornerModel (T : Nat) (A : Model) : List Int → Model
  | [] => ⟨[], [], 0⟩
  | c::l => forceModel (hornerModel T A l) fun H =>
      ((Model.const c).add (A.mul T H)).trimmed T

theorem horner_sound {ρ : Nat → Rat} (h : Bounded ρ) (T : Nat) {A : Model} {x : Rat}
    (a : Holds ρ A x) (l : List Int) : Holds ρ (hornerModel T A l) (horner l x) := by
  induction l with
  | nil => exact zero_holds ρ
  | cons c l ih =>
    rw [hornerModel, forceModel_eq, horner]
    exact trimmed_sound h T (add_sound (const_sound c) (mul_sound h T a ih))

noncomputable def Ex.model (T : Nat) (ms : List Model) : Ex → Model
  | .var i => at' ms i
  | .const c => Model.const c
  | .add a b => forceModel (a.model T ms) fun A => forceModel (b.model T ms) fun B => A.add B
  | .sub a b => forceModel (a.model T ms) fun A => forceModel (b.model T ms) fun B => A.add B.neg'
  | .mul a b => forceModel (a.model T ms) fun A => forceModel (b.model T ms) fun B =>
      (A.mul T B).trimmed T
  | .poly l a => forceModel (a.model T ms) fun A => hornerModel T A l

theorem Ex.sound {ρ : Nat → Rat} (h : Bounded ρ) (T : Nat) {ms : List Model} {v : Nat → Rat}
    (s : ∀ i, Holds ρ (at' ms i) (v i)) (e : Ex) : Holds ρ (e.model T ms) (e.value v) := by
  induction e with
  | var i => exact s i
  | const c => exact const_sound c
  | add a b ha hb => simp only [Ex.model, forceModel_eq]; exact add_sound ha hb
  | sub a b ha hb =>
    simp only [Ex.model, forceModel_eq, Ex.value]
    rw [Rat.sub_eq_add_neg]
    exact add_sound ha (neg_sound hb)
  | mul a b ha hb =>
    simp only [Ex.model, forceModel_eq]
    exact trimmed_sound h T (mul_sound h T ha hb)
  | poly l a ha => simp only [Ex.model, forceModel_eq]; exact horner_sound h T ha l

/-- An expression and an interval for its value. -/
abbrev Claim := Ex × Range

noncomputable def claims (T : Nat) (ms : List Model) (l : List Claim) : Bool :=
  l.all fun q => forceModel (q.1.model T ms) fun M =>
    Nat.ble (M.add (Model.const (-q.2.1))).size q.2.2

theorem claims_sound {ρ : Nat → Rat} (h : Bounded ρ) {T : Nat} {ms : List Model} {v : Nat → Rat}
    (s : ∀ i, Holds ρ (at' ms i) (v i)) {l : List Claim} (ok : claims T ms l = true) :
    ∀ q ∈ l, In q.2 (q.1.value v) := by
  intro q mem
  have := List.all_eq_true.mp ok q mem
  rw [forceModel_eq, Nat.ble_eq] at this
  have := (size_sound h (add_sound (Ex.sound h T s q.1) (const_sound (ρ := ρ) (-q.2.1)))).mono
    (Rat.natCast_le_natCast.mpr this)
  unfold In
  have up := unit_pos
  have e : (q.1.value v + ((-q.2.1 : Int) : Rat)/unit)*unit = q.1.value v*unit - q.2.1 := by
    push_cast; grind
  rwa [e] at this

/-- Analyze a program on a box and check the claims about its registers. -/
noncomputable def analyze (T : Nat) (p : List Op) (box : List Range) (l : List Claim) : Bool :=
  Nat.ble box.length symbols && forceModels (start 0 box) fun ms =>
    check T p box.length ms fun ms => claims T ms l

theorem analyze_sound {T : Nat} {p : List Op} {box : List Range} {l : List Claim}
    (ok : analyze T p box l = true) {ws : List Word} (fin : ∀ i, finite (reg ws i))
    (h : Box box (ws.map rv)) :
    (∀ i, finite (reg (run p ws) i)) ∧
      ∀ q ∈ l, In q.2 (q.1.value fun i => rv (reg (run p ws) i)) := by
  simp only [analyze, forceModels_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨few, ok⟩ := ok
  obtain ⟨len, at'⟩ := h.at
  rw [List.length_map] at len
  have rv0 : rv 0 = 0 := rv_zero
  have here (k : Nat) : (ws.map rv).getD k 0 = rv (reg ws k) := by
    simp only [reg, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ws[k]? with
    | none => exact rv0.symm
    | some w => rfl
  obtain ⟨ρ, ms, bρ, -, f, last⟩ := check_sound (ws := ws) (n := box.length) T p (fun ms => claims T ms l)
    (ρ₀ := fun k => position (box.getD k (0, 0)) ((ws.map rv).getD k 0))
    (fun k => position_within (at' k)) (fun ρ _ agree => by
      refine ⟨by rw [start_length, len], fun k => ⟨fin k, ?_⟩⟩
      rw [← here]
      exact start_sound h (by omega) (fun k hk => by rw [Nat.zero_add]; exact agree k hk) k) ok
  exact ⟨fun i => (f.2 i).1, claims_sound bρ (fun i => (f.2 i).2) last⟩

/-- Check claims about rational numbers in a box. -/
noncomputable def relate (T : Nat) (box : List Range) (l : List Claim) : Bool :=
  Nat.ble box.length symbols && forceModels (start 0 box) fun ms => claims T ms l

theorem relate_sound {T : Nat} {box : List Range} {l : List Claim} (ok : relate T box l = true)
    {v : List Rat} (h : Box box v) : ∀ q ∈ l, In q.2 (q.1.value fun i => v.getD i 0) := by
  simp only [relate, forceModels_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨few, ok⟩ := ok
  obtain ⟨len, at'⟩ := h.at
  exact claims_sound (ρ := fun k => position (box.getD k (0, 0)) (v.getD k 0))
    (fun k => position_within (at' k))
    (fun k => start_sound h (by omega) (fun k _ => by rw [Nat.zero_add]) k) ok

/-! Many rows. -/

/-- One check for each row: intervals for the inputs, and claims. -/
noncomputable def table (T : Nat) (p : List Op) (rows : List (List Range × List Claim)) : Bool :=
  rows.all fun r => analyze T p r.1 r.2

theorem table_sound {T : Nat} {p : List Op} {rows : List (List Range × List Claim)}
    (ok : table T p rows = true) {r : List Range × List Claim} (mem : r ∈ rows) {ws : List Word}
    (fin : ∀ i, finite (reg ws i)) (h : Box r.1 (ws.map rv)) :
    (∀ i, finite (reg (run p ws) i)) ∧
      ∀ q ∈ r.2, In q.2 (q.1.value fun i => rv (reg (run p ws) i)) :=
  analyze_sound (List.all_eq_true.mp ok r mem) fin h

/-- A long table in groups of `n` rows, so that no theorem keeps the kernel busy for long. -/
theorem table_part {T : Nat} {p : List Op} {rows : List (List Range × List Claim)} (n c : Nat)
    (n0 : 0 < n) (len : rows.length ≤ n*c)
    (h : ∀ i < c, table T p ((rows.drop (n*i)).take n) = true) : table T p rows = true := by
  unfold table at *
  rw [List.all_eq_true]
  intro u hu
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  have d := Nat.div_add_mod k n
  have m := Nat.mod_lt k n0
  refine List.all_eq_true.mp (h (k/n) ((Nat.div_lt_iff_lt_mul n0).mpr
    (by rw [Nat.mul_comm]; omega))) _ ?_
  refine List.mem_of_getElem (i := k % n) (h := by simp; omega) ?_
  simp [d]

end AsIf.Float64.Program
