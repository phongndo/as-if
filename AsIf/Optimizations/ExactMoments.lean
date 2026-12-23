/-!
# Exact sums of floats and of their squares, in integer columns

A finite binary64 number is `m * 2^k` in units of `2^-1074`, with `m < 2^53`; a 64-bit
integer is one with `k = 1074`. With `k = 32 * b + s` the three 32-bit digits of `m * 2^s`
are added to columns `b`, `b+1`, `b+2`, and the six digit sums of the square to columns
`2b` to `2b+5`. This file proves that the columns hold the exact sums, that carries
between columns keep them, and that no 64-bit column overflows in `2^29` terms.
-/

namespace AsIf.Optimizations.ExactMoments

/-- The base of the columns. -/
def B : Nat := 2 ^ 32

theorem B_eq : B = 4294967296 := rfl

theorem B_pos : 0 < B := by decide

/-- The integer that a list of columns stands for, lowest first. -/
def value : List Nat → Nat
  | [] => 0
  | c :: cs => c + B * value cs

/-- Add `ds` to the columns from `b` on. -/
def add : Nat → List Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, [], c :: cs => c :: cs
  | 0, d :: ds, c :: cs => (c + d) :: add 0 ds cs
  | b + 1, ds, c :: cs => c :: add b ds cs

theorem length_add (b : Nat) (ds cs : List Nat) : (add b ds cs).length = cs.length := by
  induction cs generalizing b ds with
  | nil => simp [add]
  | cons c cs ih => cases b <;> cases ds <;> simp [add, ih]

theorem value_add {b : Nat} {ds cs : List Nat} (h : b + ds.length ≤ cs.length) :
    value (add b ds cs) = value cs + B ^ b * value ds := by
  induction cs generalizing b ds with
  | nil =>
    have hb : b = 0 := by simp at h; omega
    have hd : ds = [] := by simp at h; exact h.2
    subst hb hd; simp [add, value]
  | cons c cs ih =>
    cases b with
    | zero =>
      cases ds with
      | nil => simp [add, value]
      | cons d ds =>
        have := ih (b := 0) (ds := ds) (by simp at h ⊢; omega)
        simp only [add, value, this, Nat.pow_zero, Nat.one_mul, Nat.mul_add]; omega
    | succ b =>
      have := ih (b := b) (ds := ds) (by simp at h ⊢; omega)
      simp only [add, value, this, Nat.mul_add, Nat.pow_succ]
      rw [Nat.mul_comm (B ^ b) B, Nat.mul_assoc]; omega

/-- One pass of carries. The last column keeps what it has. -/
def carry : List Nat → List Nat
  | [] => []
  | [c] => [c]
  | c :: d :: cs => c % B :: carry ((d + c / B) :: cs)
termination_by l => l.length

theorem length_carry (cs : List Nat) : (carry cs).length = cs.length := by
  induction cs using carry.induct with
  | case1 => simp [carry]
  | case2 => simp [carry]
  | case3 c d cs ih => rw [carry]; simp only [List.length_cons] at ih ⊢; omega

theorem value_carry (cs : List Nat) : value (carry cs) = value cs := by
  induction cs using carry.induct with
  | case1 => simp [carry]
  | case2 => simp [carry]
  | case3 c d cs ih =>
    rw [carry]; simp only [value] at ih ⊢; rw [ih]
    have := Nat.mod_add_div c B
    simp only [Nat.mul_add]; omega

/-- If the value has room, every column is below `2^32` after a pass. -/
theorem carry_lt (cs : List Nat) (h : value cs < B ^ cs.length) : ∀ c ∈ carry cs, c < B := by
  induction cs using carry.induct with
  | case1 => simp [carry]
  | case2 c => simpa [carry, value] using h
  | case3 c d cs ih =>
    rw [carry]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ B_pos
    · refine ih ?_ x hx
      have e := Nat.mod_add_div c B
      simp only [value, List.length_cons, Nat.pow_succ, Nat.mul_add] at h ⊢
      rw [Nat.mul_comm _ B] at h
      refine Nat.lt_of_mul_lt_mul_left (a := B) ?_
      simp only [Nat.mul_add]; omega

/-! ## The digits of one term -/

/-- The three digits as the C code computes them. -/
def digits (m s : Nat) : List Nat :=
  let low := m % B * 2 ^ s
  let high := m / B * 2 ^ s + low / B
  [low % B, high % B, high / B]

theorem value_digits (m s : Nat) : value (digits m s) = m * 2 ^ s := by
  simp only [digits, value, Nat.mul_zero, Nat.add_zero]
  generalize hl : m % B * 2 ^ s = low
  have a := Nat.mod_add_div low B
  have b := Nat.mod_add_div (m / B * 2 ^ s + low / B) B
  have c : m * 2 ^ s = m % B * 2 ^ s + B * (m / B * 2 ^ s) := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
  rw [b, c, hl, Nat.mul_add]; omega

/-- The intermediate values fit in 64 bits and the digits in 32. -/
theorem digits_fit {m s : Nat} (hm : m < 2 ^ 64) (hs : s < 32) :
    m % B * 2 ^ s < 2 ^ 64 ∧ m / B * 2 ^ s + m % B * 2 ^ s / B < 2 ^ 64 ∧ ∀ d ∈ digits m s, d < B := by
  simp only [digits, B_eq]
  have p : 2 ^ s ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have a : m % 4294967296 * 2 ^ s ≤ (2 ^ 32 - 1) * 2 ^ 31 := Nat.mul_le_mul (by omega) p
  have b : m / 4294967296 * 2 ^ s ≤ (2 ^ 32 - 1) * 2 ^ 31 := Nat.mul_le_mul (by omega) p
  refine ⟨by omega, by omega, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro d (rfl | rfl | rfl) <;> omega

/-- The six digit sums of a square as the C code computes them. -/
def square (d0 d1 d2 : Nat) : List Nat :=
  let p00 := d0 * d0; let p01 := d0 * d1; let p02 := d0 * d2
  let p11 := d1 * d1; let p12 := d1 * d2; let p22 := d2 * d2
  [p00 % B, p00 / B + 2 * (p01 % B), 2 * (p01 / B) + 2 * (p02 % B) + p11 % B,
   2 * (p02 / B) + p11 / B + 2 * (p12 % B), 2 * (p12 / B) + p22 % B, p22 / B]

theorem value_square (d0 d1 d2 : Nat) :
    value (square d0 d1 d2) = value [d0, d1, d2] * value [d0, d1, d2] := by
  have e : value [d0, d1, d2] * value [d0, d1, d2] =
      d0 * d0 + B * (2 * (d0 * d1)) + B * (B * (2 * (d0 * d2) + d1 * d1)) +
        B * (B * (B * (2 * (d1 * d2)))) + B * (B * (B * (B * (d2 * d2)))) := by
    simp only [value, Nat.mul_zero, Nat.add_zero]
    grind
  rw [e]
  simp only [square, value, Nat.mul_zero, Nat.add_zero]
  have a := Nat.mod_add_div (d0 * d0) B
  have b := Nat.mod_add_div (d0 * d1) B
  have c := Nat.mod_add_div (d0 * d2) B
  have d := Nat.mod_add_div (d1 * d1) B
  have f := Nat.mod_add_div (d1 * d2) B
  have g := Nat.mod_add_div (d2 * d2) B
  generalize d0 * d0 % B = r0 at *; generalize d0 * d0 / B = q0 at *
  generalize d0 * d1 % B = r1 at *; generalize d0 * d1 / B = q1 at *
  generalize d0 * d2 % B = r2 at *; generalize d0 * d2 / B = q2 at *
  generalize d1 * d1 % B = r3 at *; generalize d1 * d1 / B = q3 at *
  generalize d1 * d2 % B = r4 at *; generalize d1 * d2 / B = q4 at *
  generalize d2 * d2 % B = r5 at *; generalize d2 * d2 / B = q5 at *
  rw [← a, ← b, ← c, ← d, ← f, ← g]
  simp only [Nat.two_mul, Nat.mul_add]; omega

theorem square_fit {d0 d1 d2 : Nat} (h0 : d0 < B) (h1 : d1 < B) (h2 : d2 < B) :
    ∀ d ∈ square d0 d1 d2, d ≤ 5 * B := by
  have k : ∀ {x y : Nat}, x < B → y < B → x * y / B < B := fun hx hy =>
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt hx hy)
  have m : ∀ x : Nat, x % B < B := fun x => Nat.mod_lt x B_pos
  have := k h0 h0; have := k h0 h1; have := k h0 h2; have := k h1 h1; have := k h1 h2; have := k h2 h2
  have := m (d0 * d0); have := m (d0 * d1); have := m (d0 * d2)
  have := m (d1 * d1); have := m (d1 * d2); have := m (d2 * d2)
  simp only [square, List.mem_cons, List.not_mem_nil, or_false]
  rintro d (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega

/-! ## All terms -/

/-- One step of the loop: a term `m * 2^k`, and whether a pass of carries follows. -/
def step (squares : Bool) (cs : List Nat) (t : Nat × Nat × Bool) : List Nat :=
  let ds := digits t.1 (t.2.1 % 32)
  let cs := match squares, ds with
    | true, [d0, d1, d2] => add (2 * (t.2.1 / 32)) (square d0 d1 d2) cs
    | _, _ => add (t.2.1 / 32) ds cs
  if t.2.2 then carry cs else cs

/-- What a term adds. -/
def term (squares : Bool) (t : Nat × Nat × Bool) : Nat :=
  if squares then (t.1 * 2 ^ t.2.1) * (t.1 * 2 ^ t.2.1) else t.1 * 2 ^ t.2.1

theorem shift_eq (m k : Nat) : B ^ (k / 32) * (m * 2 ^ (k % 32)) = m * 2 ^ k := by
  have : 2 ^ k = B ^ (k / 32) * 2 ^ (k % 32) := by
    rw [show B = 2 ^ 32 from rfl, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [this, Nat.mul_left_comm]

theorem value_step {squares : Bool} {cs : List Nat} {t : Nat × Nat × Bool}
    (h : (if squares then 2 * (t.2.1 / 32) + 6 else t.2.1 / 32 + 3) ≤ cs.length) :
    (step squares cs t).length = cs.length ∧
      value (step squares cs t) = value cs + term squares t := by
  obtain ⟨m, k, c⟩ := t
  have v := value_digits m (k % 32)
  have s := shift_eq m k
  cases squares
  · simp only [Bool.false_eq_true, ite_false] at h
    have a := value_add (b := k / 32) (ds := digits m (k % 32)) (cs := cs) (by simpa [digits] using h)
    rw [v, s] at a
    cases c <;> simp [step, term, digits, length_carry, length_add, value_carry] <;> simpa [digits] using a
  · simp only [ite_true] at h
    generalize h0 : m % B * 2 ^ (k % 32) % B = d0
    generalize h1 : (m / B * 2 ^ (k % 32) + m % B * 2 ^ (k % 32) / B) % B = d1
    generalize h2 : (m / B * 2 ^ (k % 32) + m % B * 2 ^ (k % 32) / B) / B = d2
    have e : digits m (k % 32) = [d0, d1, d2] := by simp only [digits, h0, h1, h2]
    have a := value_add (b := 2 * (k / 32)) (ds := square d0 d1 d2) (cs := cs) (by simpa [square] using h)
    have two : B ^ (2 * (k / 32)) = B ^ (k / 32) * B ^ (k / 32) := by rw [Nat.two_mul, Nat.pow_add]
    rw [value_square, ← e, v, two,
      show ∀ p x : Nat, p * p * (x * x) = (p * x) * (p * x) from fun p x => by
        rw [Nat.mul_mul_mul_comm], s] at a
    cases c <;> simp [step, term, e, length_carry, length_add, value_carry] <;> simpa using a

/-- **The columns hold the exact sum**, wherever carries are made. -/
theorem exact {squares : Bool} (ts : List (Nat × Nat × Bool)) (cs : List Nat)
    (h : ∀ t ∈ ts, (if squares then 2 * (t.2.1 / 32) + 6 else t.2.1 / 32 + 3) ≤ cs.length) :
    value (ts.foldl (step squares) cs) = value cs + (ts.map (term squares)).sum := by
  induction ts generalizing cs with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨l, v⟩ := value_step (h t (by simp))
    rw [List.foldl_cons, ih _ (fun u hu => by rw [l]; exact h u (by simp [hu])), v]
    simp only [List.map_cons, List.sum_cons]; omega

/-- The sizes in the C code: exponents of floats and of 64-bit integers stay in range. -/
theorem in_range {k : Nat} (h : k ≤ 2045) : k / 32 + 3 ≤ 68 ∧ 2 * (k / 32) + 6 ≤ 136 := by omega

/-! ## No column overflows -/

theorem add_le {M D : Nat} {ds : List Nat} (hd : ∀ d ∈ ds, d ≤ D) :
    ∀ {b : Nat} {cs : List Nat}, (∀ c ∈ cs, c ≤ M) → ∀ c ∈ add b ds cs, c ≤ M + D := by
  intro b cs
  induction cs generalizing b ds with
  | nil => simp [add]
  | cons c cs ih =>
    intro hc x hx
    have c0 := hc c (by simp)
    have rest : ∀ y ∈ cs, y ≤ M := fun y hy => hc y (by simp [hy])
    cases b with
    | zero =>
      cases ds with
      | nil => exact Nat.le_trans (hc x (by simpa [add] using hx)) (Nat.le_add_right _ _)
      | cons d ds =>
        rcases List.mem_cons.mp (by simpa [add] using hx) with rfl | hx
        · have := hd d (by simp); omega
        · exact ih (fun e he => hd e (by simp [he])) rest x hx
    | succ b =>
      rcases List.mem_cons.mp (by simpa [add] using hx) with rfl | hx
      · omega
      · exact ih hd rest x hx

/-- Between two passes of carries, `2^29` terms fit: columns start below `2^32`, and a
term adds at most `5 * 2^32` to each. -/
theorem no_overflow (ds : List (Nat × List Nat)) (cs : List Nat) (n : ds.length ≤ 2 ^ 29)
    (hd : ∀ d ∈ ds, ∀ x ∈ d.2, x ≤ 5 * B) (hc : ∀ c ∈ cs, c < B) :
    ∀ c ∈ ds.foldl (fun cs d => add d.1 d.2 cs) cs, c < 2 ^ 64 := by
  have key : ∀ (ds : List (Nat × List Nat)) (cs : List Nat) (M : Nat),
      (∀ d ∈ ds, ∀ x ∈ d.2, x ≤ 5 * B) → (∀ c ∈ cs, c ≤ M) →
      ∀ c ∈ ds.foldl (fun cs d => add d.1 d.2 cs) cs, c ≤ M + ds.length * (5 * B) := by
    intro ds
    induction ds with
    | nil => intro cs M _ hc; simpa using hc
    | cons d ds ih =>
      intro cs M hd hc c h
      have := ih _ (M + 5 * B) (fun e he => hd e (by simp [he])) (add_le (hd d (by simp)) hc) c h
      simp only [List.length_cons, Nat.add_mul]; omega
  intro c h
  have := key ds cs B hd (fun c h => Nat.le_of_lt (hc c h)) c h
  have : ds.length * (5 * B) ≤ 2 ^ 29 * (5 * B) := Nat.mul_le_mul_right _ n
  simp only [B_eq] at *; omega

/-- A column of the sum can be zero although a column of the squares is not. The code
must look at both before it drops low columns. -/
example : carry (value [0] :: [0]) = [0, 0] ∧
    carry (add 0 (digits (2 ^ 31) 0) (add 0 (digits (2 ^ 31) 0) [0, 0, 0])) = [0, 1, 0] ∧
    add 0 (square (2 ^ 31) 0 0) (add 0 (square (2 ^ 31) 0 0) [0, 0, 0, 0, 0, 0]) = [0, 2 ^ 31, 0, 0, 0, 0] := by
  simp [carry, add, digits, square, value, B_eq]

end AsIf.Optimizations.ExactMoments
