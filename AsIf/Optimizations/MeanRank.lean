import AsIf.Optimizations.SquareMean
import AsIf.Float.EFT

/-!
Replacing one division by a rounded reciprocal and a multiply.
Ranks are the unsigned magnitude words. The bounds count subnormals
and transitions between binades. Exact arithmetic is in units of
the least positive subnormal.
-/

namespace AsIf.Optimizations.MeanRank
open Grid Format IEEE754

variable {f : Format} {a b j k d x y : Nat}

private theorem steps (f : Format) (j k : Nat) :
    value f.n j + k * spacing f.n j ≤ value f.n (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := EFT.spacing_mono (n := f.n) (Nat.le_add_right j k)
    rw [← Nat.add_assoc, step f.nt (j + k), Nat.succ_mul]
    omega

/-- If the exact value moves by less than k forward spacings of
the rounded starting point, at most k rounding cuts can be crossed.
The strict inequality accounts for two even endpoints of ties. -/
theorem rank {z : Nat} (hd : 0 < d) (hj : round f d x = j)
    (h : z < x + k * (d * spacing f.n j)) :
    round f d z ≤ j + k := by
  apply Nat.le_of_not_gt
  intro bad
  have lt := Nat.lt_of_lt_of_le bad (round_correct f hd z).1
  have lo := ((round_correct f hd z).2 (j+k) lt).mp bad
  have hi := mt ((round_correct f hd x).2 j (by omega)).mpr (by omega)
  have h₁ := Nat.mul_le_mul_left d (steps f j k)
  have h₂ := Nat.mul_le_mul_left d (steps f (j+1) k)
  have h₃ := Nat.mul_le_mul_left k (Nat.mul_le_mul_left d
    (EFT.spacing_mono (n := f.n) (Nat.le_add_right j 1)))
  rw [Nat.mul_add, Nat.mul_left_comm d k] at h₁
  rw [Nat.mul_add, Nat.mul_left_comm d k, show j+1+k = j+k+1 by omega] at h₂
  unfold Above at lo hi
  omega

private theorem ceiling (hd : 0 < d) (hj : round f d x = j) (hj' : j < f.inf) :
    x < 2 * f.n * (d * spacing f.n j) := by
  have hi := mt ((round_correct f hd x).2 j hj').mpr (by omega)
  unfold Above at hi
  rw [step f.nt, Nat.mul_add] at hi
  have h := Nat.mul_le_mul_right (d * spacing f.n j) (Division.mant_lt f.nt j)
  rw [Nat.succ_mul, Nat.mul_left_comm (Dyadic.mant _ _) d] at h
  change d * value f.n j + _ ≤ _ at h
  have := Nat.mul_pos hd (spacing_pos f.n j)
  omega

/-- One input step changes the rounded quotient by at most two steps.
A normal input is at least n spacings, while the upper rounding cut
of the output is strictly below twice that many output spacings.
For subnormal inputs division by a positive integer cannot enlarge
the absolute spacing. -/
theorem single (f : Format) (hd : 0 < d) (a : Nat) :
    round f d (value f.n (a+1)) ≤ round f d (value f.n a) + 2 := by
  by_cases fin : round f d (value f.n a) < f.inf
  · apply rank hd rfl
    rw [step f.nt]
    apply Nat.add_lt_add_left
    rcases Nat.lt_or_ge a f.n with tiny | normal
    · have h := Nat.mul_pos hd (spacing_pos f.n (round f d (value f.n a)))
      rw [spacing, Nat.div_eq_of_lt tiny]
      simp only [Nat.zero_sub, Nat.pow_zero]
      omega
    · have lo : f.n * spacing f.n a ≤ value f.n a :=
        Nat.mul_le_mul_right _ (Division.normal f.nt normal)
      have hi := ceiling hd rfl fin
      rw [Nat.mul_comm 2 f.n, Nat.mul_assoc] at hi
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt lo hi)
  · have := (round_correct f hd (value f.n (a+1))).1
    omega

theorem divide (f : Format) (hd : 0 < d) (h : a ≤ b+k) :
    round f d (value f.n a) ≤ round f d (value f.n b) + 2*k := by
  apply Nat.le_trans (round_mono f hd hd (Nat.mul_le_mul_left d (monotone f.nt h)))
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.mul_succ]
    have := single f hd (b+k)
    omega

private theorem factor (f : Format) (hd : 0 < d) (he : 0 < a) (x : Nat) :
    round f (a*d) (a*x) = round f d x := by
  apply Nat.le_antisymm
  · apply round_mono f (Nat.mul_pos he hd) hd
    simp [Nat.mul_comm, Nat.mul_left_comm]
  · apply round_mono f hd (Nat.mul_pos he hd)
    simp [Nat.mul_comm, Nat.mul_left_comm]

/-- Relative perturbation compared to the smaller exact value.
At a binade change use the spacing on the smaller rounded result. -/
theorem relative (hd : 0 < d) (h : 2*f.n * y ≤ (2*f.n+1)*x) :
    round f d y ≤ round f d x + 1 := by
  by_cases fin : round f d x < f.inf
  · apply rank hd rfl
    rw [Nat.one_mul]
    apply Nat.lt_of_mul_lt_mul_left (a := 2*f.n)
    rw [Nat.mul_add]
    rw [Nat.succ_mul (2*f.n) x] at h
    exact Nat.lt_of_le_of_lt h (Nat.add_lt_add_left (ceiling hd rfl fin) _)
  · have := (round_correct f hd y).1
    omega

/-- Exact scale factor "1/d" in least-subnormal units, rounded once. -/
def recip (f : Format) (d : Nat) := round f d (2^f.q)

private theorem normal_value (n : Nat) (hn : 0 < n) : value n n = n := by
  simp [value, spacing, Nat.div_self hn]

theorem recip_normal (hd : 0 < d) (normal : d*f.n ≤ 2^f.q) :
    f.n ≤ recip f d ∧ recip f d < f.inf := by
  have bot := normal_value f.n f.nt
  have bound := f.oneFinite
  have nf : f.n ≤ f.inf - 1 := by
    apply Nat.le_of_not_gt
    intro bad
    have := increasing f.nt bad
    have lo : f.n ≤ d * f.n := Nat.le_mul_of_pos_left _ hd
    omega
  have dh : 2^f.q ≤ d * value f.n (f.inf-1) :=
    Nat.le_trans bound (Nat.le_mul_of_pos_left _ hd)
  have hi := round_mono f hd hd (Nat.mul_le_mul_left d dh)
  rw [round_exact f hd (Nat.sub_le ..)] at hi
  have dh' : d * value f.n f.n ≤ 2^f.q := by rwa [bot]
  have lo := round_mono f hd hd (Nat.mul_le_mul_left d dh')
  rw [round_exact f hd (Nat.le_trans nf (Nat.sub_le ..))] at lo
  unfold recip
  have := f.pos
  omega

/-- Express relative error symmetrically. In the downward direction
the rounded reciprocal is the smaller operand. In the upward direction
use the spacing *below* the rounded result. This saves a step at a
power of two. -/
theorem reciprocal_error (hd : 0 < d) (normal : d*f.n ≤ 2^f.q) :
    let r := recip f d
    let u := 2^f.q
    2*f.n*u ≤ (2*f.n+1)*(d*value f.n r) ∧
    2*f.n*(d*value f.n r) ≤ (2*f.n+1)*u := by
  obtain ⟨rn,rf⟩ := recip_normal hd normal
  let r := recip f d
  let u := 2^f.q
  have lt : r < f.inf := rf
  have bot : f.n ≤ r := rn
  constructor
  · have h := EFT.round_error f hd u rf
    change 2 * distance (d * value f.n r) u ≤ d * spacing f.n r at h
    have a : f.n * spacing f.n r ≤ value f.n r :=
      Nat.mul_le_mul_right _ (Division.normal f.nt rn)
    have b := Nat.le_trans (Nat.mul_le_mul_left f.n h)
      (by rw [Nat.mul_left_comm f.n d]; exact Nat.mul_le_mul_left d a :
        f.n * (d * spacing f.n r) ≤ d * value f.n r)
    rw [Nat.mul_left_comm f.n 2, ← Nat.mul_assoc] at b
    change 2*f.n*u ≤ (2*f.n+1)*(d*value f.n r)
    rw [Nat.succ_mul (2*f.n)]
    apply Nat.le_trans (Nat.mul_le_mul_left (2*f.n)
      (show u ≤ distance (d * value f.n r) u + d * value f.n r by
        unfold distance; omega))
    rw [Nat.mul_add]
    omega
  · change 2*f.n*(d*value f.n r) ≤ (2*f.n+1)*u
    rw [Nat.succ_mul (2*f.n)]
    by_cases le : d * value f.n r ≤ u
    · exact Nat.le_trans (Nat.mul_le_mul_left (2*f.n) le) (Nat.le_add_right ..)
    have gap : f.n < r := by
      by_cases e : r = f.n
      · rw [e, normal_value _ f.nt] at le
        exact False.elim (le normal)
      omega
    have pr := f.nt
    have eq : r-1+1 = r := by omega
    have lo := ((round_correct f hd u).2 (r-1) (by omega)).mp
      (show r-1 < r by omega)
    rw [eq] at lo
    unfold Above at lo
    have st := step f.nt (r-1)
    rw [eq] at st
    have e : 2 * (d * value f.n r - u) ≤ d * spacing f.n (r-1) := by
      rw [st, Nat.mul_add] at lo ⊢
      omega
    have a : f.n * spacing f.n (r-1) ≤ value f.n (r-1) :=
      Nat.mul_le_mul_right _ (Division.normal f.nt (by omega))
    have b := Nat.mul_le_mul_left f.n e
    rw [Nat.mul_left_comm f.n 2, ← Nat.mul_assoc, Nat.mul_left_comm f.n d] at b
    have c := Nat.le_trans b (Nat.mul_le_mul_left d a)
    rw [Nat.mul_sub] at c
    omega

/-- Multiplication by the rounded reciprocal, with finite input a. -/
def times (f : Format) (d a : Nat) :=
  round f (2^f.q) (value f.n a * value f.n (recip f d))

theorem substitute {a : Nat} (hd : 0 < d) (normal : d*f.n ≤ 2^f.q) :
    times f d a ≤ round f d (value f.n a) + 1 ∧
    round f d (value f.n a) ≤ times f d a + 1 := by
  obtain ⟨lo,hi⟩ := reciprocal_error hd normal
  have hu : 0 < 2^f.q := Nat.pow_pos (by decide)
  let x := value f.n a
  let r := value f.n (recip f d)
  let u := 2^f.q
  change 2*f.n*u ≤ (2*f.n+1)*(d*r) at lo
  change 2*f.n*(d*r) ≤ (2*f.n+1)*u at hi
  have step : round f (u*d) (d*(x*r)) = times f d a := by
    rw [Nat.mul_comm u, factor f hu hd]
    rfl
  unfold times at step
  unfold times
  change round f u (x*r) ≤ round f d x + 1 ∧ round f d x ≤ round f u (x*r) + 1
  rw [← step, ← factor f hd hu x]
  constructor
  · apply relative (Nat.mul_pos hu hd)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left x hi
  · apply relative (Nat.mul_pos hu hd)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left x lo

theorem bound (hd : 0 < d) (normal : d*f.n ≤ 2^f.q)
    (hab : a ≤ b+k) (hba : b ≤ a+k) :
    times f d b ≤ round f d (value f.n a) + (2*k+1) ∧
    round f d (value f.n a) ≤ times f d b + (2*k+1) := by
  have h := divide f hd hab
  have h' := divide f hd hba
  obtain ⟨l,r⟩ := substitute (a := b) hd normal
  omega

open OrderedMean

private theorem large (h : d ≤ 2^53) : d * binary64.n ≤ 2^binary64.q :=
  Nat.le_trans (Nat.mul_le_mul_right _ h) (by decide +kernel)

theorem by_count (ha : a < binary64.inf) (hd : 0 < d) (hmax : d ≤ 2^53) :
    fdiv binary64 .rn 0 a (count d) = round binary64 d (value binary64.n a) := by
  obtain ⟨pos,fin,eq⟩ := count_exact hd hmax
  rcases Nat.eq_zero_or_pos a with rfl|hp
  · have h := Nat.lt_trans fin binary64.room
    have z := round_exact binary64 hd (Nat.zero_le binary64.inf)
    rw [show value binary64.n 0 = 0 by simp [value], Nat.mul_zero] at z
    simp [fdiv, Nat.mod_eq_of_lt h, Nat.not_le.mpr h,
      Nat.not_lt.mpr (Nat.le_of_lt fin), Nat.ne_of_lt fin, Nat.ne_of_gt pos,
      value, Format.pack, z, Nat.ne_of_lt binary64.pos,
      Nat.ne_of_gt (Nat.lt_trans binary64.pos binary64.room)]
  rw [fdiv_nonneg_rn _ _ ha fin hp pos, eq, Nat.mul_comm d, Nat.mul_comm (value _ a)]
  exact factor binary64 hd (Nat.pow_pos (by decide)) _

def multiply (d b : Nat) : Nat :=
  fmul binary64 .rn 0 b (fdiv binary64 .rn 0 0x3ff0000000000000 (count d))

theorem mul_eq (hb : b < binary64.inf) (hd : 0 < d) (hmax : d ≤ 2^53) :
    multiply d b = times binary64 d b := by
  rw [multiply, by_count (by decide +kernel) hd hmax,
    show value binary64.n 0x3ff0000000000000 = 2^binary64.q by decide +kernel]
  exact fmul_nonneg_rn _ _ hb (recip_normal hd (large hmax)).2

theorem words (ha : a < binary64.inf) (hb : b < binary64.inf)
    (hd : 0 < d) (hmax : d ≤ 2^53) (hab : a ≤ b+k) (hba : b ≤ a+k) :
    multiply d b ≤ fdiv binary64 .rn 0 a (count d) + (2*k+1) ∧
    fdiv binary64 .rn 0 a (count d) ≤ multiply d b + (2*k+1) := by
  rw [mul_eq hb hd hmax, by_count ha hd hmax]
  exact bound hd (large hmax) hab hba

/-- The speculative path uses a rounded reciprocal of the row length
which can be shared by all rows. Both endpoint operations are plain
casts from binary64 to binary32, with no division on the row path.
Replay for a large sum, an infinity or an ambiguous cast. -/
def speculate (xs : List Nat) (t : Nat) : Nat :=
  let d := xs.length
  let r := 2*(d-1)+1
  let p := multiply d t
  let lo := f64ToF32Mode .rn (p - r)
  let hi := f64ToF32Mode .rn (min (p + r) binary64.inf)
  if t + (d-1) < binary64.inf ∧ lo = hi then lo else SquareMean.reference xs

theorem endpoint_fits (hd : 0 < d) (hmax : d ≤ 2^53) (ht : b < binary64.inf) :
    multiply d b + (2*(d-1)+1) < 2^64 := by
  rw [mul_eq ht hd hmax, times]
  have hi : round binary64 (2^binary64.q)
      (value binary64.n b * value binary64.n (recip binary64 d)) ≤
      0x7ff0000000000000 := (round_correct _ (Nat.pow_pos (by decide)) _).1
  omega

theorem correct {xs ys : List Nat} {t : Nat}
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf)
    (hn : 0 < xs.length) (limit : xs.length ≤ 2^53)
    (perm : (xs.map SquareMean.term).Perm ys)
    (tree : OrderDistance.Sum binary64 ys t) :
    speculate xs t = SquareMean.reference xs := by
  have serial := OrderDistance.serial (f := binary64) (xs := xs.map SquareMean.term) (by
    intro w hw
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hw
    exact SquareMean.term_bound (input x mem))
  obtain ⟨le,ge⟩ := OrderDistance.distance serial tree perm
  rw [List.length_map] at le ge
  unfold speculate
  dsimp only
  split
  · rename_i pass
    obtain ⟨finite,eq⟩ := pass
    have hf := Nat.lt_of_le_of_lt le finite
    obtain ⟨low,high⟩ := words hf (Nat.lt_of_le_of_lt (Nat.le_add_right ..) finite)
      hn limit le ge
    have hq : fdiv binary64 .rn 0 ((xs.map SquareMean.term).foldl
        (fadd binary64 .rn 0) 0) (count xs.length) ≤ binary64.inf := by
      rw [by_count hf hn limit]
      exact (round_correct _ hn _).1
    apply Nat.le_antisymm
    · exact (narrow_order (Nat.sub_le_iff_le_add.mpr low) hq).1
    · rw [eq]
      exact (narrow_order (Nat.le_min.mpr ⟨high,hq⟩) (Nat.min_le_right ..)).1
  · rfl

set_option exponentiation.threshold 3072 in
/-- Sharpness for the division problem on arbitrary word pairs, with
d = 2^18 + 1. The inputs differ by 0, 1 or 65535 steps. In each case
the rounded outputs differ by 2k+1 steps. The examples leave open whether they
arise from two reductions of the same squares. -/
theorem sharp :
    let a := 0x3ff00003ffff0000
    let d := 262145
    let q := fdiv binary64 .rn 0 a (count d)
    q = 0x3ecffffffffe0000 ∧
    multiply d a = q+1 ∧
    multiply d (a+1) = q+3 ∧
    multiply d (a+65535) = q+131071 := by
  decide +kernel

end AsIf.Optimizations.MeanRank
