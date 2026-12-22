/-!
Many small numbers in one large one. Lane `i` of `pack w f n` holds `f i` in
`w` bits. The kernel evaluates `Nat` sums, products by a constant and bitwise
operations with big-integer arithmetic, so one operation acts on thousands of
lanes. `clear` tests that no lane has a small residue modulo a power of two.
A cubic polynomial in the lane number is a combination of four fixed numbers.
-/

namespace AsIf.Packed

def pack (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack w f n + f n * 2^(w*n)

variable {w n t m : Nat} {f g : Nat → Nat}

theorem pack_congr (h : ∀ i < n, f i = g i) : pack w f n = pack w g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, ih fun i hi => h i (by omega), h n (by omega)]

theorem pack_add : pack w (fun i => f i + g i) n = pack w f n + pack w g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, Nat.add_mul]; omega

theorem pack_mul (a : Nat) : pack w (fun i => a * f i) n = a * pack w f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, Nat.mul_add, Nat.mul_assoc]

theorem pack_const (a : Nat) : pack w (fun _ => a) n = a * pack w (fun _ => 1) n := by
  simpa using pack_mul (w := w) (n := n) (f := fun _ => 1) a

theorem pack_append (k : Nat) :
    pack w f (n+k) = pack w f n + 2^(w*n) * pack w (fun i => f (n+i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, pack, ih, pack, Nat.mul_add w n k, Nat.pow_add, Nat.mul_add,
      Nat.add_assoc]
    congr 2
    ac_rfl

theorem pack_lt (h : ∀ i < n, f i < 2^w) : pack w f n < 2^(w*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have lo := ih fun i hi => h i (by omega)
    have hi := Nat.mul_le_mul_right (2^(w*n)) (show f n + 1 ≤ 2^w from h n (by omega))
    rw [pack, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(w*n))]
    rw [Nat.add_mul, Nat.one_mul] at hi
    omega

theorem testBit_pack (h : ∀ i < n, f i < 2^w) {b : Nat} (hb : b < w) (i : Nat) :
    (pack w f n).testBit (w*i + b) = (decide (i < n) && (f i).testBit b) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have lo := pack_lt (n := n) fun i hi => h i (by omega)
    rw [pack, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ lo]
    rcases Nat.lt_trichotomy i n with lt | rfl | gt
    · have := Nat.mul_le_mul_left w (show i+1 ≤ n from lt)
      rw [Nat.mul_succ] at this
      rw [ite_eq_left (by omega), ih fun i hi => h i (by omega)]
      simp [lt, Nat.lt_succ_of_lt lt]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      simp
    · have := Nat.mul_le_mul_left w (show n+1 ≤ i from gt)
      rw [Nat.mul_succ] at this
      rw [ite_eq_right (by omega), Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (h n (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [show ¬ i < n+1 by omega]

theorem pack_and (hw : 0 < w) (hf : ∀ i < n, f i < 2^w) (hg : ∀ i < n, g i < 2^w) :
    pack w f n &&& pack w g n = pack w (fun i => f i &&& g i) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hb := Nat.mod_lt j hw
  rw [← Nat.div_add_mod j w, Nat.testBit_and, testBit_pack hf hb, testBit_pack hg hb,
    testBit_pack (fun i hi => Nat.and_lt_two_pow _ (hg i hi)) hb, Nat.testBit_and]
  cases decide (j/w < n) <;> simp

theorem pack_inj (hf : ∀ i < n, f i < 2^w) (hg : ∀ i < n, g i < 2^w)
    (h : pack w f n = pack w g n) {i : Nat} (hi : i < n) : f i = g i := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · have := congrArg (·.testBit (w*i + b)) h
    simpa [testBit_pack hf hb, testBit_pack hg hb, hi] using this
  · have big := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt hb)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf i hi) big),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hg i hi) big)]

/-- Every lane of `p` is at least `m` modulo `2^t`. `one` has 1 in each lane. -/
def clear (t m one p : Nat) : Bool :=
  Nat.beq ((p &&& (2^t-1)*one) + (2^t-m)*one &&& 2^t*one) (2^t*one)

theorem clear_sound (hw : t+1 ≤ w) (hm : m ≤ 2^t) (hf : ∀ i < n, f i < 2^w)
    (h : clear t m (pack w (fun _ => 1) n) (pack w f n)) {i : Nat} (hi : i < n) :
    m ≤ f i % 2^t := by
  have pos : 0 < 2^t := Nat.pow_pos (by decide)
  have wide : 2^(t+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  rw [Nat.pow_succ] at wide
  have h := Nat.eq_of_beq_eq_true h
  rw [← pack_const, ← pack_const, ← pack_const,
    pack_and (by omega) hf (fun _ _ => by omega), ← pack_add,
    pack_and (by omega) (fun i _ => ?_) (fun _ _ => by omega)] at h
  · have eq := pack_inj (fun i _ => ?_) (fun _ _ => by omega) h hi
    · simp only [Nat.and_two_pow_sub_one_eq_mod] at eq
      apply Nat.le_of_not_gt
      intro lt
      have small : f i % 2^t + (2^t - m) < 2^t := by omega
      have := congrArg (·.testBit t) eq
      simp [Nat.testBit_lt_two_pow small] at this
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  · simp only [Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt (f i) pos
    omega

/-- The packed powers 1, i, i² and i³ of the lane number. -/
structure Moments where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat

def Moments.Of (w n : Nat) (s : Moments) : Prop :=
  s.s0 = pack w (fun _ => 1) n ∧ s.s1 = pack w (fun i => i) n ∧
  s.s2 = pack w (fun i => i*i) n ∧ s.s3 = pack w (fun i => i*i*i) n

/-- Twice as many lanes, by the binomial formula for the upper half. -/
def Moments.double (w n : Nat) (s : Moments) : Moments :=
  let b := 2^(w*n)
  ⟨s.s0 + b*s.s0, s.s1 + b*(s.s1 + n*s.s0), s.s2 + b*(s.s2 + 2*n*s.s1 + n*n*s.s0),
    s.s3 + b*(s.s3 + 3*n*s.s2 + 3*(n*n)*s.s1 + n*n*n*s.s0)⟩

theorem Moments.Of.double {s : Moments} (h : s.Of w n) : (s.double w n).Of w (2*n) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Moments.Of, Moments.double, h0, h1, h2, h3, Nat.two_mul n, pack_append,
    ← pack_mul, ← pack_add]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> congr 1 <;> funext i <;> grind

def moments (w : Nat) : Nat → Moments
  | 0 => ⟨1, 0, 0, 0⟩
  | k+1 => (moments w k).double w (2^k)

theorem moments_of (w k : Nat) : (moments w k).Of w (2^k) := by
  induction k with
  | zero => simp [moments, Moments.Of, pack]
  | succ k ih =>
    have := ih.double
    rwa [← Nat.pow_succ'] at this

/-- One bit set in each listed lane, scaled by `c`. -/
def marks (w c : Nat) : List Nat → Nat
  | [] => 0
  | e :: l => c * 2^(w*e) + marks w c l

theorem marks_eq (c : Nat) {l : List Nat} (h : ∀ e ∈ l, e < n) :
    marks w c l = pack w (fun i => c * l.count i) n := by
  have single {e : Nat} (he : e < n) : pack w (fun i => if e = i then 1 else 0) n = 2^(w*e) := by
    clear h
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pack]
      by_cases eq : e = n
      · subst eq
        rw [pack_congr (g := fun _ => 0) fun i hi => by simp [Nat.ne_of_gt hi], pack_const]
        simp
      · rw [ih (by omega)]
        simp [eq]
  induction l with
  | nil => simp [marks, pack_const 0]
  | cons e l ih =>
    rw [marks, ih fun e he => h e (by simp [he]), ← single (h e (by simp)), ← pack_mul,
      ← pack_add]
    apply pack_congr
    intro i _
    simp only [List.count_cons, beq_iff_eq]
    split <;> simp [Nat.mul_add, Nat.add_comm]

/-- A cubic whose coefficients of `i(N-i)` and `i³` are nonnegative. A concave
quadratic term becomes nonnegative in this form. -/
def cubic (a0 a1 a2 a3 n i : Nat) : Nat := a0 + a1*i + a2*(i*(n-i)) + a3*(i*i*i)

def packed (s : Moments) (a0 a1 a2 a3 n : Nat) : Nat :=
  a0*s.s0 + a1*s.s1 + a2*(n*s.s1 - s.s2) + a3*s.s3

theorem packed_eq {s : Moments} (h : s.Of w n) (a0 a1 a2 a3 : Nat) :
    packed s a0 a1 a2 a3 n = pack w (cubic a0 a1 a2 a3 n) n := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have split : pack w (fun i => i*(n-i)) n = n*s.s1 - s.s2 := by
    apply Nat.eq_sub_of_add_eq
    rw [h1, h2, ← pack_mul, ← pack_add]
    apply pack_congr
    intro i hi
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hi), Nat.mul_comm]
  rw [packed, ← split, h0, h1, h3, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_mul,
    ← pack_add, ← pack_add, ← pack_add]
  apply pack_congr
  intro i _
  rw [cubic, Nat.mul_one]

theorem cubic_le (a0 a1 a2 a3 : Nat) {i : Nat} (hi : i < n) :
    cubic a0 a1 a2 a3 n i ≤ a0 + a1*n + a2*(n*n) + a3*(n*n*n) := by
  have h1 : i ≤ n := Nat.le_of_lt hi
  have h2 := Nat.mul_le_mul h1 h1
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (Nat.sub_le n i))))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1))

/-- No lane outside `l` has a small residue modulo `2^(t+1)`. A listed lane is
moved by half the modulus, so its true residue is not checked. -/
def apart (s : Moments) (w t m a0 a1 a2 a3 n : Nat) (l : List Nat) : Bool :=
  Nat.blt (a0 + a1*n + a2*(n*n) + a3*(n*n*n) + 2^t*l.length) (2^w) &&
  l.all (Nat.blt · n) && Nat.ble (t+2) w && Nat.ble m (2^(t+1)) &&
  clear (t+1) m s.s0 (packed s a0 a1 a2 a3 n + marks w (2^t) l)

theorem apart_sound {s : Moments} (hs : s.Of w n) {a0 a1 a2 a3 : Nat} {l : List Nat}
    (h : apart s w t m a0 a1 a2 a3 n l) {i : Nat} (hi : i < n) (hl : i ∉ l) :
    m ≤ cubic a0 a1 a2 a3 n i % 2^(t+1) := by
  simp only [apart, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨size, inside⟩, wide⟩, hm⟩, h⟩ := h
  rw [packed_eq hs, marks_eq _ inside, ← pack_add, hs.1] at h
  have := clear_sound wide hm (fun j hj => ?_) h hi
  · simpa [List.count_eq_zero.mpr hl] using this
  · have := cubic_le a0 a1 a2 a3 hj
    have := Nat.mul_le_mul_left (2^t) (List.count_le_length (a := j) (l := l))
    omega

/-- Reduce `x` to a literal first, so that the kernel evaluates it once. -/
def force (x : Nat) (f : Nat → Bool) : Bool := Nat.rec (f 0) (fun n _ => f (n+1)) x

theorem force_eq (x : Nat) (f : Nat → Bool) : force x f = f x := by cases x <;> rfl

end AsIf.Packed
