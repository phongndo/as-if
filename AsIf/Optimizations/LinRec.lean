/-!
Linear recurrences over words mod `2^w`. One iteration of a loop takes the
state `s` to `A s + (B x + c)`, with constant matrices `A` and `B`, the loaded
elements `x` and an invariant `c`. Then `n` iterations are `A^n s` plus one sum
whose weights depend on neither `s` nor `x` (`block`). For a loop that stores
its one state each time, shift-and-add steps give every partial state (`scan`).
No value is excluded, because words form a commutative ring. `apart` is the
run-time test that no store of a block changes a load that moves above it.
-/

namespace AsIf.Optimizations.LinRec

/-! ### Finite sums of words -/

/-- `f 0 + ... + f (n - 1)`. -/
def total {w : Nat} : Nat → (Nat → BitVec w) → BitVec w
  | 0, _ => 0
  | n + 1, f => total n f + f n

variable {w : Nat}

theorem total_congr {n : Nat} {f g : Nat → BitVec w} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem total_zero (n : Nat) : total n (fun _ => (0 : BitVec w)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih]; exact BitVec.add_zero 0

theorem total_add (n : Nat) (f g : Nat → BitVec w) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; ac_rfl

theorem total_mul (n : Nat) (a : BitVec w) (f : Nat → BitVec w) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, BitVec.mul_add]

theorem total_swap (m n : Nat) (f : Nat → Nat → BitVec w) :
    total m (fun i => total n (f i)) = total n fun j => total m fun i => f i j := by
  induction m with
  | zero => simp only [total, total_zero]
  | succ m ih => simp only [total, ih, total_add]

theorem total_front (n : Nat) (f : Nat → BitVec w) :
    total (n + 1) f = f 0 + total n fun i => f (i + 1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    simp only [total]
    ac_rfl

theorem total_append (m n : Nat) (f : Nat → BitVec w) :
    total (m + n) f = total m f + total n fun i => f (m + i) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [← Nat.add_assoc, total, ih, total]; ac_rfl

/-- The lanes of one wide load: element `j` of iteration `t` is lane `t * u + j`. -/
theorem lanes (n : Nat) {u : Nat} (hu : 0 < u) (f : Nat → Nat → BitVec w) :
    total n (fun t => total u (f t)) = total (n * u) fun l => f (l / u) (l % u) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, Nat.succ_mul, total_append]
    congr 1
    refine total_congr fun j hj => ?_
    rw [Nat.mul_comm n u, Nat.mul_add_div hu, Nat.mul_add_mod, Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hj, Nat.add_zero]

/-! ### States and matrices. Only indices below the dimension matter. -/

abbrev Vec (w : Nat) := Nat → BitVec w
abbrev Mat (w : Nat) := Nat → Nat → BitVec w

/-- The matrix with `k` columns times a vector. -/
def apply (k : Nat) (A : Mat w) (s : Vec w) : Vec w := fun i => total k fun j => A i j * s j

def mul (k : Nat) (A B : Mat w) : Mat w := fun i j => total k fun q => A i q * B q j

def one : Mat w := fun i j => if i = j then 1 else 0

def pow (k : Nat) (A : Mat w) : Nat → Mat w
  | 0 => one
  | n + 1 => mul k A (pow k A n)

theorem select {k i : Nat} (hi : i < k) (f : Nat → BitVec w) :
    total k (fun j => (if i = j then 1 else 0) * f j) = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases h : i = k
    · subst h
      rw [total_congr (g := fun _ => 0) fun j hj => by
        rw [ite_eq_right (by omega)]; exact BitVec.zero_mul, total_zero]
      simp
    · rw [ih (by omega), ite_eq_right h]
      simp

theorem apply_one {k i : Nat} (hi : i < k) (s : Vec w) : apply k one s i = s i := select hi s

theorem one_mul {k i : Nat} (hi : i < k) (B : Mat w) (j : Nat) : mul k one B i j = B i j :=
  select hi fun q => B q j

theorem apply_mul (k m : Nat) (A B : Mat w) (s : Vec w) (i : Nat) :
    apply k A (apply m B s) i = apply m (mul k A B) s i := by
  simp only [apply, mul, ← total_mul]
  rw [total_swap]
  refine total_congr fun j _ => ?_
  rw [BitVec.mul_comm, ← total_mul]
  exact total_congr fun q _ => by ac_rfl

theorem mul_assoc (k m : Nat) (A B C : Mat w) (i j : Nat) :
    mul k A (mul m B C) i j = mul m (mul k A B) C i j :=
  apply_mul k m A B (fun q => C q j) i

/-! ### One block of iterations -/

/-- One iteration on the elements `x`, for `k` states and `u` elements. -/
def step (k u : Nat) (A B : Mat w) (c s x : Vec w) : Vec w :=
  fun i => apply k A s i + (apply u B x i + c i)

/-- The source loop after `n` iterations. Iteration `t` loads `x t`. -/
def run (k u : Nat) (A B : Mat w) (c : Vec w) (x : Nat → Vec w) (s : Vec w) : Nat → Vec w
  | 0 => s
  | n + 1 => step k u A B c (run k u A B c x s n) (x n)

/-- `n` iterations at once. The weights `A^(n-1-t) B` and `1 + A + ... + A^(n-1)`
are constants. -/
theorem block (k u : Nat) (A B : Mat w) (c : Vec w) (x : Nat → Vec w) (s : Vec w) (n : Nat)
    {i : Nat} (hi : i < k) :
    run k u A B c x s n i = apply k (pow k A n) s i +
      (total n (fun t => apply u (mul k (pow k A (n - 1 - t)) B) (x t) i) +
        apply k (fun r q => total n fun t => pow k A t r q) c i) := by
  induction n generalizing i with
  | zero =>
    have none : apply k (fun r q => total 0 fun t => pow k A t r q) c i = 0 :=
      (total_congr fun _ _ => BitVec.zero_mul).trans (total_zero k)
    rw [none, run, pow, apply_one hi, total]
    simp
  | succ n ih =>
    have old : apply k A (run k u A B c x s n) i = apply k (pow k A (n + 1)) s i +
        (total n (fun t => apply u (mul k (pow k A (n - t)) B) (x t) i) +
          apply k (fun r q => total n fun t => pow k A (t + 1) r q) c i) := by
      have e : apply k A (run k u A B c x s n) i = total k fun j => A i j * (_ + (_ + _)) :=
        total_congr fun j hj => by rw [ih hj]
      rw [e]
      simp only [BitVec.mul_add, total_add]
      congr 1
      · exact apply_mul k k A (pow k A n) s i
      congr 1
      · simp only [← total_mul]
        rw [total_swap]
        refine total_congr fun t ht => ?_
        rw [show n - t = n - 1 - t + 1 by omega, pow]
        refine (apply_mul k u A (mul k (pow k A (n - 1 - t)) B) (x t) i).trans ?_
        exact total_congr fun j _ => by rw [mul_assoc]
      · rw [show total k (fun j => A i j * apply k (fun r q => total n fun t => pow k A t r q) c j) =
          apply k A (apply k (fun r q => total n fun t => pow k A t r q) c) i from rfl, apply_mul]
        refine total_congr fun q _ => ?_
        congr 1
        simp only [mul, pow, ← total_mul]
        exact total_swap k n _
    rw [run, step, old, total, Nat.add_sub_cancel, Nat.sub_self]
    have last : apply u (mul k (pow k A 0) B) (x n) i = apply u B (x n) i :=
      total_congr fun j _ => by rw [pow, one_mul hi]
    have first : apply k (fun r q => total (n + 1) fun t => pow k A t r q) c i =
        c i + apply k (fun r q => total n fun t => pow k A (t + 1) r q) c i := by
      simp only [apply, total_front, BitVec.add_mul, total_add]
      congr 1
      exact apply_one hi c
    rw [last, first]
    ac_rfl

/-! ### A dot product in narrower words -/

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem toNat_dot (n : Nat) (a b : Nat → BitVec w) :
    (total n fun i => a i * b i).toNat = sumNat n (fun i => (a i).toNat * (b i).toNat) % 2 ^ w := by
  induction n with
  | zero => simp [total, sumNat]
  | succ n ih => simp only [total, sumNat, BitVec.toNat_add, BitVec.toNat_mul, ih, Nat.add_mod_mod,
      Nat.mod_add_mod]

/-- If the exact sum fits `v` bits, a dot product of `v`-bit words may be extended afterwards. -/
theorem narrow {v : Nat} (hv : v ≤ w) (n : Nat) (a b : Nat → BitVec v)
    (h : sumNat n (fun i => (a i).toNat * (b i).toNat) < 2 ^ v) :
    (total n fun i => a i * b i).setWidth w =
      total n fun i => (a i).setWidth w * (b i).setWidth w := by
  have le : 2 ^ v ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hv
  have fits (x : BitVec v) : x.toNat % 2 ^ w = x.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt le)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_dot, toNat_dot]
  simp only [BitVec.toNat_setWidth, fits]
  rw [Nat.mod_eq_of_lt h]

/-! ### Every partial state of a loop with one state -/

/-- `a^n`. -/
def power (a : BitVec w) : Nat → BitVec w
  | 0 => 1
  | n + 1 => a * power a n

theorem power_add (a : BitVec w) (m n : Nat) : power a (m + n) = power a m * power a n := by
  induction m with
  | zero => simp [power]
  | succ m ih => rw [Nat.add_right_comm, power, ih, power, BitVec.mul_assoc]

/-- The state before iteration `i`. Iteration `i` adds `x i`, which holds `b * a[i] + c`. -/
def serial (a : BitVec w) (x : Nat → BitVec w) (s : BitVec w) : Nat → BitVec w
  | 0 => s
  | i + 1 => a * serial a x s i + x i

/-- Lane `i` when it has gathered the last `k` elements up to `i`. Lanes shifted in are zero. -/
def lane (a : BitVec w) (x : Nat → BitVec w) : Nat → Nat → BitVec w
  | 0, _ => 0
  | k + 1, i => if k ≤ i then lane a x k i + power a k * x (i - k) else lane a x k i

theorem join (a : BitVec w) (x : Nat → BitVec w) (m n i : Nat) :
    lane a x (m + n) i =
      lane a x m i + if m ≤ i then power a m * lane a x n (i - m) else 0 := by
  induction n with
  | zero => simp [lane]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [lane]
    by_cases hm : m ≤ i
    · simp only [ih, hm, ite_true]
      by_cases hn : m + n ≤ i
      · have hn' : n ≤ i - m := by omega
        simp only [hn, hn', ite_true, BitVec.mul_add, power_add, Nat.sub_sub, BitVec.mul_assoc,
          BitVec.add_assoc]
      · have hn' : ¬ n ≤ i - m := by omega
        simp only [hn, hn', ite_false]
    · have hn : ¬ m + n ≤ i := by omega
      simp only [ih, hm, hn, ite_false]

/-- One shift by `k` lanes, one multiplication by `a^k` and one addition double the window. -/
theorem double (a : BitVec w) (x : Nat → BitVec w) (k i : Nat) :
    lane a x (2 * k) i =
      lane a x k i + if k ≤ i then power a k * lane a x k (i - k) else 0 := by
  rw [Nat.two_mul]
  exact join a x k k i

private theorem wide (a : BitVec w) (x : Nat → BitVec w) (i d : Nat) :
    lane a x (i + 1 + d) i = lane a x (i + 1) i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, lane, ite_eq_right (by omega), ih]

/-- The word stored by iteration `i` of a block of `n`. A loop that stores
before its update stores `serial a x s i`, which is this word one lane later. -/
theorem scan (a : BitVec w) (x : Nat → BitVec w) (s : BitVec w) {n i : Nat} (hi : i < n) :
    lane a x n i + power a (i + 1) * s = serial a x s (i + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
  rw [wide]
  clear hi d
  induction i with
  | zero => simp [lane, serial, power, BitVec.add_comm]
  | succ i ih =>
    have now : lane a x 1 (i + 1) = x (i + 1) := by simp [lane, power]
    have base : power a 1 = a := by simp [power]
    rw [serial, ← ih, Nat.add_comm (i + 1) 1, join, ite_eq_left (by omega : 1 ≤ i + 1),
      Nat.add_sub_cancel, now, power_add, base, BitVec.mul_add]
    ac_rfl

/-- The state after the block comes from its last lane. -/
theorem next (a : BitVec w) (x : Nat → BitVec w) (s : BitVec w) {n : Nat} (hn : 0 < n) :
    lane a x n (n - 1) + power a n * s = serial a x s n := by
  have h := scan a x s (show n - 1 < n by omega)
  rwa [Nat.sub_add_cancel hn] at h

/-! ### Loads that move above stores -/

/-- The run-time test for `n` iterations that load `z` bytes from `p + i * z` and store
`z` bytes to `d + i * z`. The difference is taken mod `2^64`. `first` says that the
store comes before the load in the source. -/
def apart (first : Bool) (p d z n : Nat) : Prop :=
  d + (if first then z else 0) ≤ p ∨
    n * z ≤ (d + 2 ^ 64 - p) % 2 ^ 64 ∧ (first = true → p ≤ d)

/-- A block performs load `j` before store `i`. If the source has them in the
other order, they do not overlap. -/
theorem disjoint {first : Bool} {p d z n i j : Nat} (hd : d < 2 ^ 64)
    (h : apart first p d z n) (order : if first then i ≤ j else i < j) (hj : j < n) :
    d + i * z + z ≤ p + j * z ∨ p + j * z + z ≤ d + i * z := by
  have up {a b : Nat} (h : a < b) : a * z + z ≤ b * z := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right z h
  have far (le : p ≤ d) (h : n * z ≤ (d + 2 ^ 64 - p) % 2 ^ 64) : p + j * z + z ≤ d + i * z := by
    rw [show d + 2 ^ 64 - p = d - p + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    have := up hj
    omega
  cases first with
  | true =>
    simp only [ite_true] at order
    have := Nat.mul_le_mul_right z order
    rcases h with h | ⟨h, le⟩
    · simp only [ite_true] at h
      omega
    · exact Or.inr (far (le rfl) h)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at order
    have := up order
    rcases h with h | ⟨h, -⟩
    · simp only [Bool.false_eq_true, ite_false] at h
      omega
    · by_cases le : p ≤ d
      · exact Or.inr (far le h)
      · omega

namespace Witness

/-- The first version of the pass used the test for a load that comes first. With the
store first and equal addresses, the load reads what the same iteration stored. -/
theorem store_first : apart false 64 64 4 8 ∧ ¬ apart true 64 64 4 8 := by
  simp [apart]

/-- The second version lacked `p ≤ d`. Three bytes below the load, the difference
wraps and looks like a large distance, but the store overlaps the load. -/
theorem wraps : 8 * 4 ≤ (61 + 2 ^ 64 - 64) % 2 ^ 64 ∧ 64 < 61 + 4 ∧ ¬ apart true 64 61 4 8 := by
  simp [apart]

/-- Leaving out `A^n s` is wrong. -/
theorem needs_start :
    run 1 1 (fun _ _ => (31 : BitVec 8)) (fun _ _ => 1) (fun _ => 0) (fun _ _ => 0) (fun _ => 1) 1 0
      ≠ 0 := by decide

/-- Fibonacci numbers: eight steps of the checksum of SQLite's write-ahead log. -/
theorem fibonacci :
    let A : Mat 32 := fun i j => if i = 0 then 1 else if j = 0 then 1 else 2
    (pow 2 A 8 0 0, pow 2 A 8 0 1, pow 2 A 8 1 1) = (610, 987, 1597) := by decide

end Witness
end AsIf.Optimizations.LinRec
