import AsIf.Float64.Codes
import AsIf.Optimizations.SharedCorr

/-!
The masked lanes of `corr_lanes` in `benchmarks/pandas/shared_corr.pyx` on
binary64 words. `SharedCorr.lane_eq_runMasked` needs eight facts about zeros and
finite values. Here they are theorems about the word operations of
`AsIf.Float64`, which round to nearest and give one fixed NaN. So a lane whose
last state is finite has the words of the loop over one pair, for all inputs.

Scope: the C of the loop without fused operations. Not covered: fused
operations, other rounding modes, the compiled code, and which NaN a machine
gives. A state with a NaN is not finite, so the code does not use such a lane.
-/

namespace AsIf.Optimizations.SharedCorrWords

open AsIf.Float64 SharedCorr Fused EFT
open Grid hiding step

variable {α : Type} {a b : Word}

def one : Word := 0x3ff0000000000000#64
def nan : Word := 0x7ff8000000000000#64
def minusZero : Word := 0x8000000000000000#64

/-- +0 or -0 -/
def Small (w : Word) : Prop := w.toNat % F.sign = 0

/-- Not -0 -/
def Up (w : Word) : Prop := w ≠ minusZero

def ops (inv : Nat → Word) : Ops Word := ⟨add, sub, mul, inv, 0#64⟩

/-! Codes and signs of finite words -/

def sign (a : Word) : Bool := decide (F.sign ≤ a.toNat)

theorem abs_val (a : Word) : (val a).natAbs = value F.n (a.toNat % F.sign) := by
  unfold val signedVal
  split <;> simp

theorem code (ha : finite a) : round F 1 (val a).natAbs = a.toNat % F.sign := by
  have e := round_exact F (d := 1) (by decide) (Nat.le_of_lt ha)
  rwa [Nat.one_mul, ← abs_val] at e

theorem pack_self (a : Word) : F.pack (sign a) (a.toNat % F.sign) = a.toNat := by
  have lt := a.isLt
  unfold sign Format.pack
  rw [show F.sign = 9223372036854775808 from rfl]
  by_cases h : 9223372036854775808 ≤ a.toNat
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem sign_val (a : Word) : (sign a = true → val a ≤ 0) ∧ (sign a = false → 0 ≤ val a) := by
  unfold sign val signedVal
  constructor
  · intro h
    rw [decide_eq_true_eq] at h
    simp only [h, ↓reduceIte]; omega
  · intro h
    rw [decide_eq_false_iff_not] at h
    simp only [h, ↓reduceIte]; omega

/-- The sign of a finite word as `Fused.negative` sees it is its sign bit. -/
theorem negative_sign (a : Word) : negative (val a) (sign a) = sign a := by
  obtain ⟨n, p⟩ := sign_val a
  unfold negative
  cases h : sign a
  · have := p h
    simp; omega
  · have := n h
    simp; omega

theorem minus_zero (h : val a = 0) (s : sign a = true) : a = minusZero := by
  have e := pack_self a
  rw [(val_zero_iff a).mp h, s] at e
  apply BitVec.eq_of_toNat_eq
  rw [← e]
  rfl

theorem small_val (h : Small b) : finite b ∧ val b = 0 :=
  ⟨by unfold finite; rw [h]; decide, (val_zero_iff b).mpr h⟩

theorem add_store (ha : finite a) (hb : finite b) :
    add a b = store (val a + val b) (sign a && sign b) := by
  unfold add
  rw [read_val ha, read_val hb]
  change store _ (negative (val a) (sign a) && negative (val b) (sign b)) = _
  rw [negative_sign, negative_sign]

theorem mul_code (ha : finite a) (hb : finite b) : (mul a b).toNat =
    F.pack (negative (val a * val b) (sign a ^^ sign b))
      (round F (Product.scale F) (val a * val b).natAbs) := by
  unfold mul
  rw [read_val ha, read_val hb]
  change (BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 (.finite (val a * val b)
    (negative (val a) (sign a) ^^ negative (val b) (sign b))))).toNat = _
  rw [negative_sign, negative_sign, write_code]

/-! The eight facts -/

theorem add_small (ha : finite a) (up : Up a) (hb : Small b) : add a b = a := by
  obtain ⟨fb, vb⟩ := small_val hb
  apply BitVec.eq_of_toNat_eq
  rw [add_store ha fb, stored, vb, Int.add_zero, code ha]
  suffices h : negative (val a) (sign a && sign b) = sign a by rw [h, pack_self]
  obtain ⟨n, p⟩ := sign_val a
  cases h : sign a
  · have := p h
    simp [negative]; omega
  · have := n h
    have : val a ≠ 0 := fun z => up (minus_zero z h)
    simp [negative]; omega

theorem mul_one (ha : finite a) : mul a one = a := by
  have f1 : finite one := by unfold finite; decide
  have v1 : val one = (Product.scale F : Int) := by decide +kernel
  have s1 : sign one = false := by decide
  have pos : (0 : Int) < (Product.scale F : Int) := by exact_mod_cast Product.positive F
  apply BitVec.eq_of_toNat_eq
  rw [mul_code ha f1, v1, s1, Bool.xor_false]
  have m : (val a * (Product.scale F : Int)).natAbs =
      Product.scale F * value F.n (a.toNat % F.sign) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, abs_val, Nat.mul_comm]
  rw [m, round_exact F (Product.positive F) (Nat.le_of_lt ha)]
  suffices h : negative (val a * (Product.scale F : Int)) (sign a) = sign a by rw [h, pack_self]
  conv => rhs; rw [← negative_sign a]
  unfold negative
  have l : val a * (Product.scale F : Int) < 0 ↔ val a < 0 := by
    constructor
    · intro h
      apply Int.lt_of_not_ge
      intro g
      have := Int.mul_nonneg g (Int.le_of_lt pos)
      omega
    · intro h
      exact Int.mul_neg_of_neg_of_pos h pos
  have z : val a * (Product.scale F : Int) = 0 ↔ val a = 0 := by
    rw [Int.mul_eq_zero]
    omega
  rw [decide_eq_decide.mpr l, decide_eq_decide.mpr z]

theorem mul_small (ha : finite a) (hb : Small b) : Small (mul a b) := by
  obtain ⟨fb, vb⟩ := small_val hb
  unfold Small
  have r : round F (Product.scale F) 0 = 0 := by
    have := round_exact F (i := 0) (Product.positive F) (Nat.zero_le _)
    rwa [show value F.n 0 = 0 by simp [value], Nat.mul_zero] at this
  rw [mul_code ha fb, vb, Int.mul_zero, Int.natAbs_zero, r]
  exact (Format.packed _ (by decide)).1

/-- An operand that is not finite gives a result that is not finite. -/
theorem out (h : ¬ (finite a ∧ finite b)) :
    (add a b = posInf ∨ add a b = negInf ∨ add a b = nan) ∧
      (mul a b = posInf ∨ mul a b = negInf ∨ mul a b = nan) := by
  have rp : read F posInf.toNat = .infinity false := by decide +kernel
  have rn : read F negInf.toNat = .infinity true := by decide +kernel
  by_cases n : isNaN a ∨ isNaN b
  · obtain ⟨s, m, -⟩ := nan_result n 0
    exact ⟨.inr (.inr s), .inr (.inr m)⟩
  have ca := word_cases a
  have cb := word_cases b
  have inf (s : Bool) : BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 (.infinity s)) = posInf ∨
      BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 (.infinity s)) = negInf := by
    cases s
    · exact .inl (by decide +kernel)
    · exact .inr (by decide +kernel)
  have three (e : Exact) (h : e = .nan ∨ ∃ s, e = .infinity s) :
      BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 e) = posInf ∨
      BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 e) = negInf ∨
      BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 e) = nan := by
    rcases h with rfl | ⟨s, rfl⟩
    · exact .inr (.inr rfl)
    · rcases inf s with h | h
      · exact .inl h
      · exact .inr (.inl h)
  have key (x y : Exact) (h : (∃ s, x = .infinity s) ∨ ∃ s, y = .infinity s)
      (nx : x ≠ .nan) (ny : y ≠ .nan) :
      (((x.add .nearest y).scale F.q) = .nan ∨ ∃ s, ((x.add .nearest y).scale F.q) = .infinity s) ∧
      (x.mul y = .nan ∨ ∃ s, x.mul y = .infinity s) := by
    cases x with
    | nan => exact absurd rfl nx
    | infinity s =>
      cases y with
      | nan => exact absurd rfl ny
      | infinity t => cases s <;> cases t <;> simp [Exact.add, Exact.mul, Exact.scale]
      | finite v z =>
        by_cases hv : v = 0 <;> simp [Exact.add, Exact.mul, Exact.scale, hv]
    | finite v z =>
      cases y with
      | nan => exact absurd rfl ny
      | infinity t =>
        by_cases hv : v = 0 <;> simp [Exact.add, Exact.mul, Exact.scale, hv]
      | finite w y => simp at h
  have ra : read F a.toNat ≠ .nan ∧ (¬ finite a → ∃ s, read F a.toNat = .infinity s) := by
    rcases ca with f | rfl | rfl | f
    · rw [read_val f]; exact ⟨by simp, fun g => absurd f g⟩
    · rw [rp]; exact ⟨by simp, fun _ => ⟨_, rfl⟩⟩
    · rw [rn]; exact ⟨by simp, fun _ => ⟨_, rfl⟩⟩
    · exact absurd (.inl f) n
  have rb : read F b.toNat ≠ .nan ∧ (¬ finite b → ∃ s, read F b.toNat = .infinity s) := by
    rcases cb with f | rfl | rfl | f
    · rw [read_val f]; exact ⟨by simp, fun g => absurd f g⟩
    · rw [rp]; exact ⟨by simp, fun _ => ⟨_, rfl⟩⟩
    · rw [rn]; exact ⟨by simp, fun _ => ⟨_, rfl⟩⟩
    · exact absurd (.inr f) n
  have some : (∃ s, read F a.toNat = .infinity s) ∨ ∃ s, read F b.toNat = .infinity s := by
    by_cases ha : finite a
    · exact .inr (rb.2 fun hb => h ⟨ha, hb⟩)
    · exact .inl (ra.2 ha)
  have k := key _ _ some ra.1 rb.1
  exact ⟨three _ k.1, three _ k.2⟩

theorem not_finite {w : Word} (h : w = posInf ∨ w = negInf ∨ w = nan) : ¬ finite w ∧ Up w := by
  unfold Up finite
  rcases h with rfl | rfl | rfl <;> decide

theorem fin_add (h : finite (add a b)) : finite a ∧ finite b := by
  apply Classical.byContradiction
  exact fun n => (not_finite (out n).1).1 h

theorem fin_mul (h : finite (mul a b)) : finite a ∧ finite b := by
  apply Classical.byContradiction
  exact fun n => (not_finite (out n).2).1 h

theorem up_add (up : Up a) : Up (add a b) := by
  by_cases h : finite a ∧ finite b
  · obtain ⟨ha, hb⟩ := h
    intro e
    have t := stored (val a + val b) (sign a && sign b)
    rw [← add_store ha hb, e] at t
    have lt := Nat.lt_of_le_of_lt (round_correct F (by decide : 0 < 1) (val a + val b).natAbs).1 F.room
    have p := Format.packed (negative (val a + val b) (sign a && sign b)) lt
    rw [← t] at p
    have r : round F 1 (val a + val b).natAbs = 0 := by rw [← p.1]; decide
    have s : negative (val a + val b) (sign a && sign b) = true := by rw [← p.2]; decide
    have zero : val a + val b = 0 := by
      apply Classical.byContradiction
      intro nz
      have m := round_mono F (d := 1) (e := 1) (a := 1) (b := (val a + val b).natAbs)
        (by decide) (by decide) (by omega)
      have i := round_exact F (d := 1) (i := 1) (by decide) (by decide)
      rw [show 1 * value F.n 1 = 1 by decide +kernel] at i
      omega
    rw [zero] at s
    simp [negative] at s
    have va := (sign_val a).1 s.1
    have vb := (sign_val b).1 s.2
    exact up (minus_zero (by omega) s.1)
  · exact (not_finite (out h).1).2

/-- **The hypotheses of `lane_eq_runMasked` hold for binary64 words**, whatever `inv` is. -/
theorem zeros (inv : Nat → Word) : Zeros (ops inv) one finite Small Up where
  mul_one _ ha := mul_one ha
  mul_zero _ ha := mul_small ha (show Small 0#64 from rfl)
  mul_small _ _ ha hb := mul_small ha hb
  add_small _ _ ha up hb := add_small ha up hb
  up_zero := show (0#64 : Word) ≠ minusZero by decide
  up_add _ _ up := up_add up
  fin_add _ _ h := fin_add h
  fin_mul _ _ h := fin_mul h

/-- Without `finite a` the fourth fact is false: a signaling NaN does not stay as it is. -/
theorem signaling : ¬ ∀ a b, Up a → Small b → add a b = a := by
  intro h
  have e := h 0x7ff0000000000001#64 0 (by unfold Up; decide) (show Small 0#64 from rfl)
  rw [(nan_result (b := 0) (.inl (by unfold isNaN; decide)) 0).1] at e
  exact absurd e (by decide)

/-! The loop as the code runs it

`corr_lanes` leaves out a row in which column `x` misses, and `corr_masked` stores
zero for a missing value. `SharedCorr.lane` has neither. -/

/-- `corr_lanes` for one `y`: `mx` is `xone`, `my` is `one`, and `vy` holds zero where `y` misses. -/
def codeLane (o : Ops α) (one : α) (mx my : Nat → Bool) (x y : Nat → α) : Nat → Nat × Pair α
  | 0 => (0, start o)
  | n + 1 =>
    let s := codeLane o one mx my x y n
    if mx n then
      let k := if my n then s.1 + 1 else s.1
      (k, laneStep o k s.2 (x n) (if my n then y n else o.zero) (if my n then one else o.zero))
    else s

/-- What was finite after a step was finite before it. -/
theorem before {o : Ops α} {one : α} {Fin Small Up : α → Prop} (h : Zeros o one Fin Small Up)
    {k : Nat} {s : Pair α} {x y ok : α} (f : All Fin (laneStep o k s x y ok)) : All Fin s :=
  ⟨(h.fin_add _ _ f.1).1, (h.fin_add _ _ f.2.1).1, (h.fin_add _ _ f.2.2.1).1,
    (h.fin_add _ _ f.2.2.2.1).1, (h.fin_add _ _ f.2.2.2.2).1⟩

/-- One row of a lane, valid or not -/
theorem row {o : Ops α} {one : α} {Fin Small Up : α → Prop} (h : Zeros o one Fin Small Up)
    {k : Nat} {s : Pair α} {x y : α} {b : Bool} (u : All Up s)
    (f : All Fin (laneStep o k s x y (if b then one else o.zero))) :
    laneStep o k s x y (if b then one else o.zero) = (if b then step o k s x y else s) ∧
      All Up (laneStep o k s x y (if b then one else o.zero)) := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  have g := before h f
  refine ⟨?_, h.up_add _ _ u1, h.up_add _ _ u2, h.up_add _ _ u3, h.up_add _ _ u4, h.up_add _ _ u5⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  obtain ⟨f1, f2, f3, f4, f5⟩ := f
  simp only [laneStep] at f1 f2 f3 f4 f5
  obtain ⟨r1, d1⟩ := h.fin_mul _ _ (h.fin_add _ _ f1).2
  obtain ⟨r2, d2⟩ := h.fin_mul _ _ (h.fin_add _ _ f2).2
  have q1 := (h.fin_mul _ _ d1).1
  have q2 := (h.fin_mul _ _ d2).1
  have e3 := (h.fin_mul _ _ (h.fin_add _ _ f3).2).1
  have e4 := (h.fin_mul _ _ (h.fin_add _ _ f4).2).1
  have e5 := (h.fin_mul _ _ (h.fin_add _ _ f5).2).1
  cases b
  · simp only [Bool.false_eq_true, ite_false] at *
    have dx := h.mul_zero _ q1
    have dy := h.mul_zero _ q2
    have mx := h.add_small _ _ g1 u1 (h.mul_small _ _ r1 dx)
    have my := h.add_small _ _ g2 u2 (h.mul_small _ _ r2 dy)
    rw [mx] at e3 e5
    rw [my] at e4
    simp only [laneStep, mx, my, h.add_small _ _ g3 u3 (h.mul_small _ _ e3 dx),
      h.add_small _ _ g4 u4 (h.mul_small _ _ e4 dy), h.add_small _ _ g5 u5 (h.mul_small _ _ e5 dy)]
  · simp only [laneStep, step, ite_true, h.mul_one _ q1, h.mul_one _ q2]

theorem codeLane_eq {o : Ops α} {one : α} {Fin Small Up : α → Prop} (h : Zeros o one Fin Small Up)
    (mx my : Nat → Bool) (x y : Nat → α) (n : Nat) (f : All Fin (codeLane o one mx my x y n).2) :
    codeLane o one mx my x y n = runMasked o x y (fun i => mx i && my i) n ∧
      All Up (codeLane o one mx my x y n).2 := by
  induction n with
  | zero => exact ⟨rfl, h.up_zero, h.up_zero, h.up_zero, h.up_zero, h.up_zero⟩
  | succ n ih =>
    rw [codeLane] at f ⊢
    rw [runMasked]
    cases ex : mx n
    · simp only [ex, Bool.false_eq_true, ite_false, Bool.false_and] at f ⊢
      exact ih f
    · simp only [ex, ite_true, Bool.true_and] at f ⊢
      obtain ⟨e, u⟩ := ih (before h f)
      obtain ⟨r, v⟩ := row h u f
      refine ⟨?_, v⟩
      rw [r, ← e]
      cases my n <;> rfl

/-- **Every lane that the code keeps has the count and the words of the loop over one pair**, for
all binary64 words in the table and any missing values. -/
theorem lane_words (inv : Nat → Word) (mx my : Nat → Bool) (x y : Nat → Word) (n : Nat)
    (f : All finite (codeLane (ops inv) one mx my x y n).2) :
    codeLane (ops inv) one mx my x y n = runMasked (ops inv) x y (fun i => mx i && my i) n :=
  (codeLane_eq (zeros inv) mx my x y n f).1

/-- `rec[0]` must be finite. The quotient `1 / 0` in its place spoils a lane that begins with a row
in which `y` misses, and the code would send it to the old loop. -/
theorem first_missing : ¬ All finite (codeLane (ops fun n => if n = 0 then posInf else one) one
    (fun _ => true) (fun _ => false) (fun _ => one) (fun _ => one) 1).2 := by
  intro h
  exact absurd h.1 (by unfold finite; decide +kernel)

end AsIf.Optimizations.SharedCorrWords
