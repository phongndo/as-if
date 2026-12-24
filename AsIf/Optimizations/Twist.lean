/-
MT19937 in blocks. The refresh of the 624 state words is a serial loop in which each step reads words
that earlier steps wrote. `block` shows when `w` steps equal one vector step that reads all its inputs
first; `twist_low` and `twist_high` apply it to the two loops of the generator, and `sharp` shows that
the second bound, 227 words, cannot grow. `mod_correct` is the remainder by an invariant divisor that
`random_(from, to)` needs, for all 32-bit words and all divisors from 1 to 2^32 - 1.
-/
namespace AsIf.Optimizations.Twist

/-- `w` serial steps from word `j`: step `k` writes `g k` of the current state to word `k`. -/
def serial {α : Type} (g : Nat → (Nat → α) → α) (j : Nat) : Nat → (Nat → α) → Nat → α
  | 0, p => p
  | w + 1, p => fun k => if k = j + w then g k (serial g j w p) else serial g j w p k

/-- One vector step of `w` lanes: every lane reads the state before the step. -/
def vector {α : Type} (g : Nat → (Nat → α) → α) (j w : Nat) (p : Nat → α) : Nat → α :=
  fun k => if j ≤ k ∧ k < j + w then g k p else p k

/-- `g` does not look at the words that the earlier lanes of the same vector write. -/
def Clear {α : Type} (g : Nat → (Nat → α) → α) (j w : Nat) : Prop :=
  ∀ i, i < w → ∀ q q' : Nat → α, (∀ k, ¬(j ≤ k ∧ k < j + i) → q k = q' k) → g (j + i) q = g (j + i) q'

theorem block {α : Type} (g : Nat → (Nat → α) → α) (j w : Nat) (h : Clear g j w) (p : Nat → α) :
    serial g j w p = vector g j w p := by
  induction w with
  | zero => funext k; simp [serial, vector]; omega
  | succ w ih =>
    have ih := ih (fun i hi => h i (by omega))
    funext k
    simp only [serial, ih]
    by_cases hk : k = j + w
    · subst hk
      have e := h w (by omega) (vector g j w p) p (by
        intro k hk; simp only [vector]; rw [ite_eq_right hk])
      simp only [ite_true, e, vector]
      rw [ite_eq_left (by omega)]
    · simp only [ite_eq_right hk, vector]
      by_cases a : j ≤ k ∧ k < j + w
      · rw [ite_eq_left a, ite_eq_left (by omega)]
      · rw [ite_eq_right a, ite_eq_right (by omega)]

/-- The recurrence of the generator for any mixing function `f`: `p[k] = f p[r] p[k] p[k+1]`. -/
def step {α : Type} (f : α → α → α → α) (r : Nat → Nat) : Nat → (Nat → α) → α :=
  fun k p => f (p (r k)) (p k) (p (k + 1))

/-- First loop, `p[k+397]`: any vector length. -/
theorem twist_low {α : Type} (f : α → α → α → α) (j w : Nat) (p : Nat → α) :
    serial (step f (· + 397)) j w p = vector (step f (· + 397)) j w p := by
  apply block
  intro i _ q q' e
  simp only [step]
  rw [e (j + i + 397) (by omega), e (j + i) (by omega), e (j + i + 1) (by omega)]

/-- Second loop, `p[k-227]`: any vector of at most 227 words that starts at word 227 or later. -/
theorem twist_high {α : Type} (f : α → α → α → α) (j w : Nat) (hj : 227 ≤ j) (hw : w ≤ 227) (p : Nat → α) :
    serial (step f (· - 227)) j w p = vector (step f (· - 227)) j w p := by
  apply block
  intro i hi q q' e
  simp only [step]
  rw [e (j + i - 227) (by omega), e (j + i) (by omega), e (j + i + 1) (by omega)]

/-- 228 lanes are too many: the last one reads what the first one writes. -/
theorem sharp : ∃ (f : Nat → Nat → Nat → Nat) (p : Nat → Nat),
    serial (step f (· - 227)) 227 228 p 454 ≠ vector (step f (· - 227)) 227 228 p 454 := by
  refine ⟨fun a _ _ => a + 1, fun _ => 0, ?_⟩
  have h := twist_high (fun a _ _ => a + 1) 227 227 (by omega) (by omega) (fun _ : Nat => 0)
  show (if 454 = 227 + 227 then step _ _ 454 (serial _ 227 227 _) else _) ≠ _
  rw [ite_eq_left (by omega), h]
  simp [step, vector]

/-- The multiplier for divisor `d` with `2^(l-1) < d ≤ 2^l`, without its leading one (bit 32). -/
def magic (d l : Nat) : Nat := (2 ^ l - d) * 2 ^ 32 / d + 1

/-- The remainder as computed: high half of a product, one average, one shift, one product. -/
def mod (d l v : Nat) : Nat :=
  let t := magic d l * v / 2 ^ 32
  v - (t + (v - t) / 2 ^ min l 1) / 2 ^ (l - 1) * d

theorem magic_lt (d l : Nat) (h0 : 0 < d) (hl : 2 ^ l < 2 * d) : magic d l ≤ 2 ^ 32 := by
  unfold magic
  have : (2 ^ l - d) * 2 ^ 32 / d < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul h0, Nat.mul_comm (2 ^ 32) d]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
  omega

/-- The full multiplier is `2^(32+l) / d`, rounded up by less than `2^l / d`. -/
theorem quotient (d l v : Nat) (h0 : 0 < d) (hd : d ≤ 2 ^ l) (hv : v < 2 ^ 32) :
    (2 ^ 32 + magic d l) * v / (2 ^ 32 * 2 ^ l) = v / d := by
  have hm : ∃ e, (2 ^ 32 + magic d l) * d = 2 ^ 32 * 2 ^ l + e ∧ 0 < e ∧ e ≤ d := by
    have a := Nat.div_add_mod ((2 ^ l - d) * 2 ^ 32) d
    have b := Nat.mod_lt ((2 ^ l - d) * 2 ^ 32) h0
    refine ⟨d - (2 ^ l - d) * 2 ^ 32 % d, ?_, by omega, by omega⟩
    unfold magic
    generalize hq : (2 ^ l - d) * 2 ^ 32 / d = q at *
    generalize hr : (2 ^ l - d) * 2 ^ 32 % d = r at *
    have c : (2 ^ l - d) * 2 ^ 32 + d * 2 ^ 32 = 2 ^ 32 * 2 ^ l := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd, Nat.mul_comm]
    have : (2 ^ 32 + (q + 1)) * d = d * 2 ^ 32 + d * q + d := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ 32) d, Nat.mul_comm q d, Nat.add_assoc]
    omega
  obtain ⟨e, he, e0, e1⟩ := hm
  generalize 2 ^ 32 + magic d l = M at he
  have hP : 0 < 2 ^ 32 * 2 ^ l := Nat.mul_pos (Nat.two_pow_pos 32) (Nat.two_pow_pos l)
  have hle : e ≤ 2 ^ l := Nat.le_trans e1 hd
  generalize hK : 2 ^ 32 * 2 ^ l = P at *
  have hv' : v * e < P := by
    rw [← hK]
    exact Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right e0).2 hv) (Nat.mul_le_mul_left _ hle)
  have a := Nat.div_add_mod v d
  have b := Nat.mod_lt v h0
  generalize v / d = q at *
  generalize v % d = r at *
  -- d * (M * v) = P * v + v * e, and v = d * q + r
  have k : d * (M * v) = P * v + v * e := by
    rw [← Nat.mul_assoc, Nat.mul_comm d M, he, Nat.add_mul, Nat.mul_comm e v]
  apply Nat.div_eq_of_lt_le
  · -- q * P ≤ M * v
    refine Nat.le_of_mul_le_mul_left ?_ h0
    rw [k]
    have : d * (q * P) ≤ P * v := by
      rw [← Nat.mul_assoc, Nat.mul_comm P v]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · -- M * v < (q + 1) * P
    refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
    rw [k]
    have : P * v + P ≤ d * ((q + 1) * P) := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_comm (d * q + d) P, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- For every 32-bit word and every divisor, the vector remainder is the remainder. -/
theorem mod_correct (d l v : Nat) (h0 : 0 < d) (hd : d ≤ 2 ^ l) (hl : 2 ^ l < 2 * d) (hv : v < 2 ^ 32) :
    mod d l v = v % d := by
  have q := quotient d l v h0 hd hv
  have hm := magic_lt d l h0 hl
  have ht : magic d l * v / 2 ^ 32 ≤ v := by
    apply Nat.div_le_of_le_mul; exact Nat.mul_le_mul_right v hm
  have hs : (v + magic d l * v / 2 ^ 32) / 2 ^ l = v / d := by
    rw [← q, Nat.add_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide)]
  unfold mod
  simp only
  generalize magic d l * v / 2 ^ 32 = t at *
  have key : (t + (v - t) / 2 ^ min l 1) / 2 ^ (l - 1) = v / d := by
    cases l with
    | zero =>
      have d1 : d = 1 := by simp at hd; omega
      subst d1
      simp only [Nat.pow_zero, Nat.div_one] at hs ⊢
      simp; omega
    | succ l =>
      have : min (l + 1) 1 = 1 := by omega
      have p : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.add_sub_cancel, ← hs, p, ← Nat.div_div_eq_div_mul]
      congr 1; omega
  rw [key]
  have := Nat.div_add_mod v d
  rw [Nat.mul_comm] at this; omega

/-! ### Jump ahead

A polynomial over GF(2) is a list of coefficients, lowest first. It acts on a sequence of words by
xor. If `p` maps the sequence to zero and `t^J = g + q p`, then word `i + J` is the xor of the words
`i + k` over the terms `t^k` of `g`. That the characteristic polynomial maps the state words of
MT19937 to zero, and that the C++ computes `g`, is tested and not proved. -/

/-- The xor of `s (i + k)` over the terms `k` of a polynomial. -/
def act : List Bool → (Nat → Nat) → Nat → Nat
  | [], _, _ => 0
  | b :: g, s, i => (if b then s i else 0) ^^^ act g s (i + 1)

def add : List Bool → List Bool → List Bool
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a ^^ b) :: add p q

def mul : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: p, q => add (if a then q else []) (false :: mul p q)

/-- `t^n`. -/
def power : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: power n

theorem xor_pair (x y z : Nat) : (x ^^^ y) ^^^ (x ^^^ z) = y ^^^ z := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> cases z.testBit k <;> rfl

theorem xor_swap (x y z : Nat) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> cases z.testBit k <;> rfl

theorem act_add (p q : List Bool) (s : Nat → Nat) (i : Nat) :
    act (add p q) s i = act p s i ^^^ act q s i := by
  induction p generalizing q i with
  | nil => simp [add, act]
  | cons a p ih =>
    cases q with
    | nil => simp [add, act]
    | cons b q =>
      simp only [add, act, ih]
      cases a <;> cases b
      · simp
      · simpa using xor_swap (s i) (act p s (i + 1)) (act q s (i + 1))
      · simpa using (Nat.xor_assoc (s i) (act p s (i + 1)) (act q s (i + 1))).symm
      · simpa using (xor_pair (s i) (act p s (i + 1)) (act q s (i + 1))).symm

theorem act_mul (p q : List Bool) (s : Nat → Nat) (i : Nat) :
    act (mul p q) s i = act p (act q s) i := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    simp only [mul, act_add, act, ih]
    cases a <;> simp [act]

theorem act_zero (p : List Bool) (s : Nat → Nat) (h : ∀ i, s i = 0) (i : Nat) : act p s i = 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => simp [act, ih, h]

theorem act_power (n : Nat) (s : Nat → Nat) (i : Nat) : act (power n) s i = s (i + n) := by
  induction n generalizing i with
  | zero => simp [power, act]
  | succ n ih =>
    simp only [power, act, ih]
    simp [Nat.add_comm, Nat.add_left_comm]

theorem act_false (p : List Bool) (s : Nat → Nat) (h : ∀ k, p.getD k false = false) (i : Nat) :
    act p s i = 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    have ha : a = false := by simpa using h 0
    have ht : ∀ k, p.getD k false = false := fun k => by simpa using h (k + 1)
    simp [act, ha, ih ht]

/-- Lists that differ only in zeros at the end are the same polynomial. -/
theorem act_same (p q : List Bool) (s : Nat → Nat) (h : ∀ k, p.getD k false = q.getD k false)
    (i : Nat) : act p s i = act q s i := by
  induction p generalizing q i with
  | nil => exact (act_false q s (fun k => by simpa using (h k).symm) i).symm
  | cons a p ih =>
    cases q with
    | nil => exact act_false (a :: p) s (fun k => by simpa using h k) i
    | cons b q =>
      have ha : a = b := by simpa using h 0
      have ht : ∀ k, p.getD k false = q.getD k false := fun k => by simpa using h (k + 1)
      simp only [act, ha, ih q ht]

theorem jump (s : Nat → Nat) (p q g : List Bool) (J : Nat) (hp : ∀ i, act p s i = 0)
    (h : ∀ k, (power J).getD k false = (add g (mul q p)).getD k false) (i : Nat) :
    s (i + J) = act g s i := by
  rw [← act_power J s i, act_same _ _ s h i, act_add, act_mul, act_zero q (act p s) hp i, Nat.xor_zero]

/-- The hypotheses can be met: a period of 3, as `t^2 + t + 1` maps to zero, moved by 4 words. -/
example (s : Nat → Nat) (hp : ∀ i, act [true, true, true] s i = 0) (i : Nat) :
    s (i + 4) = act [false, true] s i :=
  jump s [true, true, true] [false, true, true] [false, true] 4 hp
    (fun k => by
      match k with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | k + 5 => simp [power, add, mul]) i

/-- The multiplier fits in 32 bits, as the C++ stores it, for every 32-bit divisor. -/
theorem magic_fits (d l : Nat) (h0 : 0 < d) (hl : 2 ^ l < 2 * d) (h32 : d < 2 ^ 32) : magic d l < 2 ^ 32 := by
  unfold magic
  have : (2 ^ l - d) * 2 ^ 32 / d < 2 ^ 32 - 1 := by
    rw [Nat.div_lt_iff_lt_mul h0]
    have a : 2 ^ l - d ≤ d - 1 := by omega
    have b := Nat.mul_le_mul_right (2 ^ 32) a
    omega
  omega

/-- Without the bound on the divisor it need not fit: `magic_lt` cannot be made strict. -/
example : magic (2 ^ 33 + 1) 34 = 2 ^ 32 := by decide

theorem act_shift (g : List Bool) (s : Nat → Nat) (a i : Nat) :
    act g (fun k => s (k + a)) i = act g s (i + a) := by
  induction g generalizing i with
  | nil => rfl
  | cons b g ih => simp only [act, ih, Nat.add_right_comm]

theorem act_mask (g : List Bool) (s : Nat → Nat) (m i : Nat) :
    act g (fun k => s k &&& m) i = act g s i &&& m := by
  induction g generalizing i with
  | nil => simp [act]
  | cons b g ih =>
    simp only [act, ih]
    cases b
    · simp
    · simp [Nat.and_xor_distrib_right]

/-- The jump for a state as MT19937 has it: the recurrence never reads the low 31 bits of word 0, so the polynomial maps
only the top bit of that word to zero. All other words come out whole, and word 0 in the bits `m`. -/
theorem jump_state (s : Nat → Nat) (p q g : List Bool) (J m : Nat)
    (h0 : act p s 0 &&& m = 0) (h1 : ∀ i, act p s (i + 1) = 0)
    (h : ∀ k, (power J).getD k false = (add g (mul q p)).getD k false) :
    (∀ i, s (i + 1 + J) = act g s (i + 1)) ∧ s J &&& m = act g s 0 &&& m := by
  constructor
  · intro i
    have := jump (fun k => s (k + 1)) p q g J (fun i => by rw [act_shift]; exact h1 i) h i
    rw [act_shift] at this
    rw [← this]; congr 1; omega
  · have := jump (fun k => s k &&& m) p q g J (fun i => by
      rw [act_mask]
      cases i with
      | zero => exact h0
      | succ i => rw [h1 i, Nat.zero_and]) h 0
    rw [act_mask] at this
    simpa using this

end AsIf.Optimizations.Twist
