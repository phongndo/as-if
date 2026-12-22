import AsIf.MathCore.Cut
import AsIf.MathCore.Compare
import AsIf.MathCore.Eval
import AsIf.Float.Sweep

/-!
What the logarithms share. A result is compared with an integer `P`, the value of a polynomial
in units of `2^-448`. Both may be negative.
-/

namespace AsIf.LogTools
open Poly Program MathCore EFT EFT.Lane Grid Fused

set_option exponentiation.threshold 600

/-! Polynomials. -/

/-- The coefficients of `p(a*x)`. -/
def stretch (a : Int) : List Int → List Int
  | [] => []
  | c::l => c :: scale a (stretch a l)

theorem eval_stretch (a : Int) (l : List Int) (x : Int) : eval (stretch a l) x = eval l (a*x) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [stretch, eval, eval_scale, ih]; grind

/-- A bound for `(p(x) - p(y))/(x - y)` when `|x|, |y| ≤ B`. -/
def slope (B : Nat) : List Int → Nat
  | [] => 0
  | _::l => B*slope B l + size l B

theorem slope_sound {B : Nat} {x y : Int} (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) (l : List Int) :
    ∃ q : Int, eval l x - eval l y = (x-y)*q ∧ q.natAbs ≤ slope B l := by
  induction l with
  | nil => exact ⟨0, by simp [eval], by simp [slope]⟩
  | cons c l ih =>
    obtain ⟨q, e, b⟩ := ih
    refine ⟨x*q + eval l y, by simp only [eval]; grind, ?_⟩
    have s := size_bound l hy
    have m := Nat.mul_le_mul hx b
    have := Int.natAbs_add_le (x*q) (eval l y)
    rw [Int.natAbs_mul] at this
    unfold slope
    omega

/-- A polynomial with a dominant linear term increases. -/
theorem rises {B : Nat} {x y : Int} (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) {c d : Int}
    {l : List Int} (h : (slope B (0::0::l) : Int) ≤ d) (le : y ≤ x) :
    eval (c::d::l) y ≤ eval (c::d::l) x := by
  obtain ⟨q, e, b⟩ := slope_sound hx hy (0::0::l)
  have a : eval (c::d::l) x - eval (c::d::l) y = (x-y)*(d+q) := by
    simp only [eval] at e ⊢
    grind
  have : 0 ≤ (x-y)*(d+q) := Int.mul_nonneg (by omega) (by omega)
  omega

/-! Rounding, for results of either sign. -/

/-- `y` is the word that the comparisons of midpoints with `P/2^448` select, by a margin of
`2^-80`, and it has the sign of `P`. -/
def Side (P : Int) (y : W) : Prop :=
  (2^368 < P ∧ Right P 31 0 0 y) ∨
  (P < -2^368 ∧ 2^31 ≤ y.toNat ∧ Right (-P) 31 0 0 (y &&& 0x7fffffff#32))

/-- The magnitude and the sign bit of a rounded sum. -/
theorem sum_code {h l : W} (fh : finite h) (fl : finite l) (ne : val h + val l ≠ 0) :
    (fadd h l).toNat = round F 1 (val h + val l).natAbs + (if val h + val l < 0 then 2^31 else 0) ∧
      round F 1 (val h + val l).natAbs ≤ 0x7f800000 := by
  have top := (round_correct F (show 0 < 1 by decide) (val h + val l).natAbs).1
  rw [F_inf] at top
  refine ⟨?_, top⟩
  rw [show fadd h l = add h l from rfl, add_val fh fl, stored]
  generalize val h + val l = S at *
  generalize round F 1 S.natAbs = c at *
  unfold negative Format.pack
  rw [F_sign]
  by_cases n : S < 0 <;> simp [n, ne] <;> omega

/-- A sweep around `P` decides the rounding of a number `S` that is close to `P`. The midpoints near
a result between `2^24*H` and `2^25*H` are the odd multiples of `H = 2^(448-a)`. -/
theorem side_of_sum {S : Int} {w : W} (code : S ≠ 0 → w.toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
    round F 1 S.natAbs ≤ 0x7f800000) {P : Int} {a D : Nat}
    (a150 : a ≤ 150) (near : (S*((2^299 : Nat) : Int) - P).natAbs + 2^368 < D)
    (fine : 2*D ≤ 2^(448-a)) (away : ∀ z : Int, z % 2 = 1 → D ≤ (P - z*((2^(448-a) : Nat) : Int)).natAbs)
    (low : 2^24*2^(448-a) ≤ P.natAbs) (high : P.natAbs ≤ 2^25*2^(448-a)) :
    Side P w := by
  have main (S Q : Int) (near : (S*((2^299 : Nat) : Int) - Q).natAbs + 2^368 < D) (pos : 0 ≤ Q)
      (away : ∀ z : Int, z % 2 = 1 → D ≤ (Q - z*((2^(448-a) : Nat) : Int)).natAbs)
      (low : 2^24*2^(448-a) ≤ Q.natAbs) (high : Q.natAbs ≤ 2^25*2^(448-a))
      (y : W) (hy : y.toNat = round F 1 S.natAbs) : 0 < S ∧ 2^368 < Q ∧ Right Q 31 0 0 y := by
    generalize G : 2^(448-a) = H at *
    have S0 : 0 < S := by
      apply Int.lt_of_not_ge
      intro n
      have := Int.mul_le_mul_of_nonneg_right n (Int.natCast_nonneg (2^299))
      omega
    have e : ((S.natAbs*2^(51+8*31) : Nat) : Int) = S*((2^299 : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natAbs_of_nonneg (Int.le_of_lt S0)]
    refine ⟨S0, by omega, right_normal (v := S.natAbs) (a := a) ?_ a150 (by omega) ?_ ?_ ?_ ?_⟩
    · rw [hy, Nat.pow_zero, Nat.mul_one]
    all_goals rw [show 200+8*31-a = 448-a by omega, G]
    · intro z hz
      rw [e]
      have := away z hz
      rw [show 120+8*31 = 368 from rfl]
      unfold Agree
      generalize S*((2^299 : Nat) : Int) = V at *
      generalize z*(H:Int) = Z at *
      omega
    · rw [show 120+8*31 = 368 from rfl]; omega
    · rw [e]; generalize S*((2^299 : Nat) : Int) = V at *; omega
    · omega
  have neg0 : S = 0 → False := by
    intro z
    rw [z] at near
    omega
  obtain ⟨code, top⟩ := code neg0
  rcases Int.lt_or_le P 0 with n | p
  · have r := main (-S) (-P) (by rw [Int.neg_mul]; omega) (by omega) (fun z hz => by
      have := away (-z) (by omega)
      rw [Int.neg_mul] at this
      omega) (by omega) (by omega) (w &&& 0x7fffffff#32) (by
        rw [mag_eq, code, Int.natAbs_neg]
        split <;> omega)
    right
    rw [ite_eq_left (by omega)] at code
    exact ⟨by omega, by omega, r.2.2⟩
  · by_cases s : S < 0
    · have := main S P near p away low high (w &&& 0x7fffffff#32) (by
        rw [mag_eq, code, ite_eq_left s]; omega)
      omega
    · rw [ite_eq_right s] at code
      exact .inl (main S P near p away low high w code).2

/-- The same for the rounded sum of two words. -/
theorem side_of_sweep {h l : W} (fh : finite h) (fl : finite l) {P : Int} {a D : Nat}
    (a150 : a ≤ 150) (near : ((val h + val l)*((2^299 : Nat) : Int) - P).natAbs + 2^368 < D)
    (fine : 2*D ≤ 2^(448-a)) (away : ∀ z : Int, z % 2 = 1 → D ≤ (P - z*((2^(448-a) : Nat) : Int)).natAbs)
    (low : 2^24*2^(448-a) ≤ P.natAbs) (high : P.natAbs ≤ 2^25*2^(448-a)) :
    Side P (fadd h l) := side_of_sum (sum_code fh fl) a150 near fine away low high

/-- `y` lies between the two midpoints around `P`. -/
def sideOk (P : Int) (y : W) : Bool :=
  let c := y.toNat % 2^31
  let p := P.natAbs
  decide (0 < c) && decide (c ≤ 0x7f800000) && decide (mid (c-1)*2^298 + 2^368 < p) &&
    decide (p + 2^368 < mid c*2^298) && (decide (P < 0) == decide (2^31 ≤ y.toNat))

theorem side_of_check {P : Int} {y : W} (h : sideOk P y = true) : Side P y := by
  simp only [sideOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at h
  obtain ⟨⟨⟨⟨pos, top⟩, low⟩, high⟩, sign⟩ := h
  have right (z : W) (hz : z.toNat = y.toNat % 2^31) (Q : Int) (hQ : Q = P.natAbs) :
      Right Q 31 0 0 z := by
    subst hQ
    have low' : mid (z.toNat-1)*2^298 + 2^368 < P.natAbs := by rw [hz]; exact low
    have high' : P.natAbs + 2^368 < mid z.toNat*2^298 := by rw [hz]; exact high
    clear low high
    refine right_of_check (by omega) (by omega) ?_ ?_
    all_goals
      rw [Nat.pow_zero, Int.natCast_one, Int.mul_one]
      exact_mod_cast ‹_›
  have lt := y.isLt
  by_cases n : P < 0
  · have := sign.mp n
    exact .inr ⟨by omega, this, right _ (mag_eq y) _ (by omega)⟩
  · have : y.toNat < 2^31 := by have := mt sign.mpr n; omega
    exact .inl ⟨by omega, right _ (by omega) _ (by omega)⟩

/-! The kernel keeps every number of a computation until its theorem is checked, so a theorem
covers a part of a list only. -/

/-- The `i`-th group of `n` elements. -/
def part {α : Type} (l : List α) (n i : Nat) : List α := (l.drop (n*i)).take n

theorem of_parts {α : Type} {l : List α} {p : α → Bool} (n c : Nat) (len : l.length ≤ n*c)
    (h : ∀ i < c, (part l n i).all p = true) : l.all p = true := by
  rw [List.all_eq_true]
  intro u hu
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with z | z
    · rw [z, Nat.zero_mul] at len; omega
    · exact z
  have d := Nat.div_add_mod k n
  have m := Nat.mod_lt k n0
  refine List.all_eq_true.mp (h (k/n) ((Nat.div_lt_iff_lt_mul n0).mpr (by rw [Nat.mul_comm]; omega))) _ ?_
  unfold part
  refine List.mem_of_getElem (i := k % n) (h := by simp; omega) ?_
  simp [d]

/-! Error analysis of a program whose inputs lie in intervals. -/

open Real32 Model Model.Model

/-- The model of an input within `r` of `c`, both in units of `2^-160`. Its symbol is `i`. -/
noncomputable def input (i : Nat) (b : Int × Nat) : Model :=
  (Model.const b.1).add ⟨[(b.2, 64^i)], [], 0⟩

noncomputable def inputs : Nat → List (Int × Nat) → List Model
  | _, [] => []
  | i, b::l => input i b :: inputs (i+1) l

theorem inputs_length (i : Nat) (l : List (Int × Nat)) : (inputs i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih => simp [inputs, ih]

/-- Every word is finite and lies in its interval. -/
def Inside : List W → List (Int × Nat) → Prop
  | [], [] => True
  | w::ws, b::l => (finite w ∧ Within (rv w*unit - b.1) b.2) ∧ Inside ws l
  | _, _ => False

theorem Inside.length {ws : List W} {l : List (Int × Nat)} (h : Inside ws l) : ws.length = l.length := by
  induction ws generalizing l with
  | nil => cases l <;> simp_all [Inside]
  | cons w ws ih => cases l with
    | nil => simp [Inside] at h
    | cons b l => simp [ih h.2]

/-- The symbol of each input. -/
def symbolsOf : List W → List (Int × Nat) → Nat → Rat
  | w::_, b::_, 0 => (rv w*unit - b.1)/b.2
  | _::ws, _::l, i+1 => symbolsOf ws l i
  | _, _, _ => 0

theorem symbols_bounded {ws : List W} {l : List (Int × Nat)} (h : Inside ws l) :
    Bounded (symbolsOf ws l) := by
  induction ws generalizing l with
  | nil => intro i; cases l <;> simp only [symbolsOf] <;> constructor <;> decide +kernel
  | cons w ws ih => cases l with
    | nil => simp [Inside] at h
    | cons b l =>
      intro i
      cases i with
      | succ i => exact ih h.2 i
      | zero =>
        have n := h.1.2
        have r0 : (0:Rat) ≤ b.2 := by exact_mod_cast Nat.zero_le _
        simp only [symbolsOf]
        by_cases z : (b.2 : Rat) = 0
        · rw [z, Rat.div_def, Rat.inv_zero, Rat.mul_zero]; constructor <;> decide +kernel
        · have p : (0:Rat) < b.2 := by grind
          have e : (rv w*unit - b.1)/b.2*b.2 = rv w*unit - b.1 := by grind
          unfold Within at *
          constructor <;> refine Rat.le_of_mul_le_mul_right ?_ p <;> grind

theorem inputs_follow {ρ : Nat → Rat} {ws : List W} {l : List (Int × Nat)} (h : Inside ws l) (k : Nat)
    (few : k + l.length ≤ symbols) (agree : ∀ i < l.length, ρ (k+i) = symbolsOf ws l i) (i : Nat) :
    finite (get ws i) ∧ Holds ρ (at' (inputs k l) i) (rv (get ws i)) := by
  induction ws generalizing l k i with
  | nil =>
    cases l with
    | cons b l => simp [Inside] at h
    | nil =>
      refine ⟨by change finite 0; unfold finite; decide, ?_⟩
      change Holds ρ ⟨[], [], 0⟩ (rv 0)
      simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
      constructor <;> decide +kernel
  | cons w ws ih =>
    cases l with
    | nil => simp [Inside] at h
    | cons b l =>
      rw [List.length_cons] at few agree
      cases i with
      | succ i =>
        exact ih h.2 (k+1) (by omega) (fun i hi => by
          have := agree (i+1) (by omega)
          rw [show k+1+i = k+(i+1) by omega, this]; rfl) i
      | zero =>
        refine ⟨h.1.1, ?_⟩
        change Holds ρ (input k b) (rv w)
        have c := const_sound (ρ := ρ) b.1
        have s : Holds ρ ⟨[(b.2, 64^k)], [], 0⟩ ((rv w*unit - b.1)/unit) := by
          have m : mono ρ (64^k) = ρ k := mono_symbol (by omega)
          have a := agree 0 (by omega)
          rw [Nat.add_zero] at a
          have up := unit_pos
          have e : (rv w*unit - b.1)/unit*unit = rv w*unit - b.1 := by grind
          simp only [Holds, poly, sum, m, a, symbolsOf, e]
          apply within_of_eq
          by_cases z : (b.2 : Rat) = 0
          · have n := h.1.2
            unfold Within at n
            rw [z] at n ⊢
            grind
          · grind
        have t := Model.add_sound c s
        have up := unit_pos
        rwa [show (b.1:Rat)/unit + (rv w*unit - b.1)/unit = rv w by grind] at t

/-- Analyze a program for inputs in intervals. -/
noncomputable def analyze (T : Nat) (p : List Op) (l : List (Int × Nat)) (f : List Model → Bool) : Bool :=
  forceModels (inputs 0 l) fun ms => check T p ms f

theorem analyze_sound {T : Nat} {p : List Op} {l : List (Int × Nat)} {f : List Model → Bool}
    (ok : analyze T p l f = true) (few : l.length ≤ symbols) {ws : List W} (h : Inside ws l) :
    ∃ ρ ms, Bounded ρ ∧ Follows ρ ms (run p ws) ∧ f ms = true := by
  unfold analyze at ok
  rw [forceModels_eq] at ok
  obtain ⟨ρ, ms, b, -, g, last⟩ := check_sound (ws := ws) T p f (symbols_bounded h) (fun ρ _ agree =>
    ⟨by rw [inputs_length, h.length], inputs_follow h 0 (by omega) (by
      rw [inputs_length] at agree
      intro i hi; rw [Nat.zero_add]; exact agree i hi)⟩) ok
  exact ⟨ρ, ms, b, g, last⟩

theorem rat_pow_add (x : Rat) (a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem pow_two_pos (a : Nat) : (0:Rat) < 2^a := by
  have : ((2^a : Nat) : Rat) = 2^a := by push_cast; rfl
  rw [← this]
  exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)

/-- A polynomial with coefficients in units of `2^-100`. -/
def series : List Int → Rat → Rat
  | [], _ => 0
  | c::l, x => (c:Rat)/2^100 + x*series l x

noncomputable def horner (T : Nat) (X : Model) : List Int → Model
  | [] => ⟨[], [], 0⟩
  | c::l => forceModel (((X.mul T (horner T X l)).add (Model.const (c*2^60))).trimmed T) id

theorem horner_sound {ρ : Nat → Rat} (b : Bounded ρ) (T : Nat) {X : Model} {x : Rat} (h : Holds ρ X x)
    (l : List Int) : Holds ρ (horner T X l) (series l x) := by
  induction l with
  | nil =>
    simp only [horner, series, Holds, poly, sum]
    constructor <;> decide +kernel
  | cons c l ih =>
    have t := trimmed_sound b T (Model.add_sound (mul_sound b T h ih) (const_sound (c*2^60)))
    have e : x*series l x + ((c*2^60 : Int) : Rat)/unit = series (c::l) x := by
      simp only [series]; unfold unit; push_cast; grind
    rw [e] at t
    simpa only [horner, forceModel_eq, id] using t

/-- The sum of registers `i` and `j` is within `gap`, in units of `2^-160`, of the model `S`. -/
noncomputable def gapOk (T gap : Nat) (ms : List Model) (i j : Nat) (S : Model) : Bool :=
  forceModel S fun S => Nat.ble ((((at' ms i).add (at' ms j)).trimmed T).add S.neg').size gap

theorem gap_sound {ρ : Nat → Rat} (b : Bounded ρ) {T gap i j : Nat} {ms : List Model} {ws : List W}
    (f : Follows ρ ms ws) {S : Model} {s : Rat} (h : Holds ρ S s) (ok : gapOk T gap ms i j S = true) :
    Within ((rv (get ws i) + rv (get ws j) - s)*unit) gap := by
  simp only [gapOk, forceModel_eq, Nat.ble_eq] at ok
  have t := size_sound b (Model.add_sound (trimmed_sound b T (Model.add_sound (f.2 i).2 (f.2 j).2)) (neg_sound h))
  rw [← Rat.sub_eq_add_neg] at t
  exact t.mono (by exact_mod_cast ok)

theorem reg_bound {ρ : Nat → Rat} (b : Bounded ρ) {ms : List Model} {ws : List W} (f : Follows ρ ms ws)
    {i r : Nat} (ok : Nat.ble (at' ms i).size r = true) : Within (rv (get ws i)*unit) r :=
  (size_sound b (f.2 i).2).mono (by exact_mod_cast Nat.ble_eq.mp ok)

end AsIf.LogTools
