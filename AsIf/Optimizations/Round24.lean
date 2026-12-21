import AsIf.Optimizations.RootCubic

/-!
Round signed dyadic numerators to 24 significant bits, nearest with
ties to even. The denominator is unchanged. Exponents are unbounded,
so this model has neither underflow nor overflow. Zero has no sign.
This is an arithmetic model for exact products and fused sums before
rounding. Relating it to a particular instruction requires checking
the exponent range, exceptional values and instruction semantics.
-/

namespace AsIf.Round24

/-- Nearest integer to n/d for positive d. An exact tie increments
precisely when the truncated quotient is odd. -/
def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if d < 2*r ∨ (d = 2*r ∧ q % 2 = 1) then q+1 else q

/-- For n > 0 this drops max(0, bit length of n − 24) low bits. -/
def shift (n : Nat) : Nat := n.log2 - 23

def mag (n : Nat) : Nat :=
  let d := 2^shift n
  nearest n d * d

/-- Round the magnitude and restore the sign. -/
def rn (v : Int) : Int :=
  if v < 0 then -↑(mag v.natAbs) else ↑(mag v.natAbs)

private theorem half_step (n d : Nat) (hd : 0 < d) :
    2 * ((nearest n d * d : Nat) - (n : Int)).natAbs ≤ d := by
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at h
  have := Nat.mod_lt n hd
  unfold nearest
  dsimp only
  split
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · omega

private theorem lower {n : Nat} (hs : 0 < shift n) : 2^23 * 2^shift n ≤ n := by
  unfold shift at *
  have nz : n ≠ 0 := by intro z; rw [z, Nat.log2_zero] at hs; omega
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  exact Nat.log2_self_le nz

private theorem upper (n : Nat) : n < 2^24 * 2^shift n := by
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))

private theorem mag_error (n : Nat) : ((mag n : Int) - n).natAbs * 2^24 ≤ n := by
  have h : 2 * ((mag n : Int) - n).natAbs ≤ 2^shift n :=
    half_step _ _ (Nat.pow_pos (by decide))
  by_cases hs : shift n = 0
  · rw [hs, Nat.pow_zero] at h
    omega
  have := lower (n := n) (by omega)
  omega

/-- Integer relative error bound for both signs, including zero. -/
theorem error (v : Int) : (rn v - v).natAbs * 2^24 ≤ v.natAbs := by
  have e : (rn v - v).natAbs = ((mag v.natAbs : Int) - v.natAbs).natAbs := by
    unfold rn
    split <;> omega
  rw [e]
  exact mag_error _

private theorem delta (n : Nat) :
    RootError.relative n (mag n) := by
  unfold RootError.relative RootError.U
  by_cases zero : n = 0
  · subst n
    exact ⟨0, by decide +kernel⟩
  have pos := Rat.natCast_pos.mpr (show 0 < n by omega)
  have h := mag_error n
  generalize mag n = m at *
  have scale (a b : Nat) (le : a ≤ b + ((m : Int) - n).natAbs) :
      (a : Rat)*2^24 ≤ (b : Rat)*2^24 + n := by
    have u := Nat.mul_le_mul_right (2^24) le
    rw [Nat.add_mul] at u
    have s := Rat.natCast_le_natCast.mpr (Nat.le_trans u (Nat.add_le_add_left h _))
    simpa only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using s
  have lo := scale n m (by omega)
  have hi := scale m n (by omega)
  let δ := ((m : Rat) - n) / n
  have eq : δ*n = (m : Rat) - n := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  exact ⟨δ, Rat.le_of_mul_le_mul_right (by grind) pos,
    Rat.le_of_mul_le_mul_right (by grind) pos, by grind⟩

/-- Divide both signed numerators by the same positive scale.
Positivity makes the scale meaningful. The same relative error
witness works after multiplication by any common factor. -/
theorem relative (v : Int) {D : Rat} (_hD : 0 < D) :
    RootError.relative ((v : Rat)/D) ((rn v : Rat)/D) := by
  obtain ⟨δ, lo, hi, eq⟩ := delta v.natAbs
  refine ⟨δ, lo, hi, ?_⟩
  suffices h : (rn v : Rat) = v * (1 + δ) by rw [Rat.div_def, Rat.div_def, h]; grind
  unfold rn
  split
  · rw [Rat.intCast_neg, Rat.intCast_natCast, eq,
      show (v : Rat) = -(v.natAbs : Rat) by
        rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; congr 1; omega,
      Rat.neg_mul]
  · rw [Rat.intCast_natCast, eq, ← Rat.intCast_natCast, Int.natAbs_of_nonneg (by omega)]

/-- Which side of a fixed-grid midpoint wins, with either tie parity. -/
theorem nearest_cut (n i : Nat) {d : Nat} (hd : 0 < d) :
    i < nearest n d ↔ (2*i+1)*d < 2*n ∨ ((2*i+1)*d = 2*n ∧ i%2 = 1) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  unfold nearest
  dsimp only
  rcases Nat.lt_trichotomy (n/d) i with lo | eq | hi
  · have := (Nat.div_lt_iff_lt_mul hd).mp lo
    split <;> omega
  · have h := Nat.div_add_mod n d
    rw [eq, Nat.mul_comm d] at h
    split <;> omega
  · have h := (Nat.le_div_iff_mul_le hd).mp (show i+1 ≤ n/d from hi)
    rw [Nat.add_mul, Nat.one_mul] at h
    split <;> omega

private theorem nearest_mono {n m d : Nat} (hd : 0 < d) (h : n ≤ m) :
    nearest n d ≤ nearest m d := by
  have lo := nearest_cut n (nearest m d) hd
  have hi := nearest_cut m (nearest m d) hd
  omega

private theorem nearest_exact (i : Nat) {d : Nat} (hd : 0 < d) :
    nearest (i*d) d = i := by
  simp [nearest, Nat.mul_div_cancel _ hd, Nat.ne_of_gt hd]

private theorem nearest_scale (n : Nat) {d a : Nat} (hd : 0 < d) (ha : 0 < a) :
    nearest (n*a) (d*a) = nearest n d := by
  have cut (i : Nat) : i < nearest (n*a) (d*a) ↔ i < nearest n d := by
    rw [nearest_cut _ _ (Nat.mul_pos hd ha), nearest_cut _ _ hd,
      ← Nat.mul_assoc, ← Nat.mul_assoc 2 n, Nat.mul_lt_mul_right ha]
    have eq : (2*i+1)*d*a = 2*n*a ↔ (2*i+1)*d = 2*n :=
      ⟨Nat.eq_of_mul_eq_mul_right ha, fun e => congrArg (· * a) e⟩
    rw [eq]
  have := cut (nearest (n*a) (d*a))
  have := cut (nearest n d)
  omega

private theorem sig_bound (n : Nat) : nearest n (2^shift n) ≤ 2^24 := by
  have hd : 0 < 2^shift n := Nat.pow_pos (by decide)
  have h := nearest_mono hd (Nat.le_of_lt (upper n))
  rwa [nearest_exact _ hd] at h

private theorem mag_repr (n : Nat) : ∃ j k : Nat, j < 2^24 ∧ mag n = j*2^k := by
  rcases Nat.lt_or_eq_of_le (sig_bound n) with lt | eq
  · exact ⟨_, shift n, lt, rfl⟩
  · refine ⟨2^23, shift n + 1, by decide, ?_⟩
    unfold mag
    dsimp only
    rw [eq, Nat.pow_succ]
    omega

private theorem mag_mono {n m : Nat} (h : n ≤ m) : mag n ≤ mag m := by
  by_cases eq : shift n = shift m
  · unfold mag
    dsimp only
    rw [eq]
    exact Nat.mul_le_mul_right _ (nearest_mono (Nat.pow_pos (by decide)) h)
  have lt : shift n < shift m := by
    unfold shift at *
    by_cases z : n = 0
    · subst n
      rw [Nat.log2_zero] at eq ⊢
      omega
    have := (Nat.le_log2 (show m ≠ 0 by omega)).mpr (Nat.le_trans (Nat.log2_self_le z) h)
    omega
  have hd : 0 < 2^shift m := Nat.pow_pos (by decide)
  have low := nearest_mono hd (lower (n := m) (by omega))
  rw [nearest_exact _ hd] at low
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) (show shift n+1 ≤ shift m from lt)
  rw [Nat.pow_succ] at scale
  exact Nat.le_trans (Nat.mul_le_mul_right _ (sig_bound n))
    (Nat.le_trans (by omega : 2^24 * 2^shift n ≤ 2^23 * 2^shift m)
      (Nat.mul_le_mul_right _ low))

/-- Rounding preserves order across zeros and changes of binade. -/
theorem mono {v w : Int} (h : v ≤ w) : rn v ≤ rn w := by
  unfold rn
  split <;> split
  · have := mag_mono (show w.natAbs ≤ v.natAbs by omega)
    omega
  · omega
  · omega
  · have := mag_mono (show v.natAbs ≤ w.natAbs by omega)
    omega

private theorem mag_exact {n k : Nat} (h : n < 2^24 * 2^k) (dvd : 2^k ∣ n) :
    mag n = n := by
  have le : shift n ≤ k := by
    unfold shift
    by_cases z : n = 0
    · rw [z, Nat.log2_zero]; omega
    rw [← Nat.pow_add] at h
    have := (Nat.log2_lt z).mpr h
    omega
  obtain ⟨i, hi⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 le) dvd
  rw [Nat.mul_comm] at hi
  unfold mag
  dsimp only
  rw [show nearest n (2^shift n) = i by
    conv => lhs; arg 1; rw [hi]
    exact nearest_exact i (Nat.pow_pos (by decide)), ← hi]

private theorem mag_scale (n k : Nat) : mag (n * 2^k) = mag n * 2^k := by
  by_cases small : n < 2^24
  · rw [mag_exact (k := k) (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide)))
        (Nat.dvd_mul_left _ _),
      mag_exact (k := 0) (by simpa using small) (by simp)]
  have nz : n ≠ 0 := by omega
  have ge := (Nat.le_log2 nz).mpr (show 2^24 ≤ n by omega)
  have hs : shift (n*2^k) = shift n + k := by
    have l : (n*2^k).log2 = n.log2+k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
          Nat.log2_two_mul (Nat.mul_ne_zero nz (Nat.ne_of_gt (Nat.pow_pos (by decide)))),
          ih, Nat.add_assoc]
    unfold shift
    rw [l]
    omega
  unfold mag
  dsimp only
  rw [hs, Nat.pow_add, nearest_scale _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
    Nat.mul_assoc]

/-- The same dyadic expressed with a finer numerator unit rounds to
the same value. The output numerator scales with that unit. -/
theorem scale (v : Int) (k : Nat) : rn (v * 2^k) = rn v * 2^k := by
  have pos : (0 : Int) < 2^k := Int.pow_pos (by decide)
  have neg : v * 2^k < 0 ↔ v < 0 := by
    rw [← Int.mul_lt_mul_right pos (b := v) (c := 0), Int.zero_mul]
  unfold rn
  simp only [neg]
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl,
    mag_scale, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl]
  split <;> simp [Int.neg_mul]

/-- After removing k trailing zeros, at most 24 bits remain. -/
theorem exact_multiple {v : Int} {k : Nat}
    (h : v.natAbs < 2^24 * 2^k) (dvd : 2^k ∣ v.natAbs) : rn v = v := by
  unfold rn
  rw [mag_exact h dvd]
  split <;> omega

/-- A significand of at most 24 bits is exact. -/
theorem exact_small {v : Int} (h : v.natAbs < 2^24) : rn v = v :=
  exact_multiple (k := 0) (by simpa using h) (by simp)

/-- Every result has a signed significand of at most 24 bits.
The carry into the next binade is included. -/
theorem repr (v : Int) : ∃ a : Int, ∃ k : Nat, a.natAbs < 2^24 ∧ rn v = a*2^k := by
  obtain ⟨j, k, lim, eq⟩ := mag_repr v.natAbs
  unfold rn
  rw [eq, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl]
  split
  · exact ⟨-↑j, k, by simpa using lim, (Int.neg_mul _ _).symm⟩
  · exact ⟨↑j, k, lim, rfl⟩

theorem idempotent (v : Int) : rn (rn v) = rn v := by
  obtain ⟨a, k, h, eq⟩ := repr v
  rw [eq, scale, exact_small h]

/-- The residual of a product of two 24-bit signed significands
fits back in 24 bits, even when the high part rounded upward. -/
theorem low_significands {a b : Int} (ha : a.natAbs < 2^24) (hb : b.natAbs < 2^24) :
    rn (a*b - rn (a*b)) = a*b - rn (a*b) := by
  have lim : (a*b).natAbs < 2^24 * 2^24 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_lt_mul'' ha hb
  have h := Nat.lt_of_le_of_lt (error (a*b)) lim
  rw [Nat.mul_lt_mul_right (by decide : 0 < 2^24)] at h
  apply exact_small
  rw [← Int.natAbs_neg, Int.neg_sub]
  exact h

/-- A fused product minus its rounded high part gives the exact low
part for any pair of rounded inputs, at any exponent. -/
theorem low_product (a b : Int) :
    let p := rn a * rn b
    rn (p - rn p) = p - rn p := by
  obtain ⟨x, k, hx, ex⟩ := repr a
  obtain ⟨y, l, hy, ey⟩ := repr b
  have eq : rn a * rn b = x*y * 2^(k+l) := by
    rw [ex, ey, Int.pow_add]
    grind
  dsimp only
  rw [eq, scale (x*y), ← Int.sub_mul, scale, low_significands hx hy]

theorem low_product_of_exact {a b : Int} (ha : rn a = a) (hb : rn b = b) :
    rn (a*b - rn (a*b)) = a*b - rn (a*b) := by
  simpa only [ha, hb] using low_product a b

private theorem nearest_distance (n j : Nat) {d : Nat} (hd : 0 < d) :
    ((n : Int) - ↑(nearest n d * d)).natAbs ≤ ((n : Int) - ↑(j*d)).natAbs := by
  have h := half_step n d hd
  rcases Nat.lt_trichotomy (nearest n d) j with lo | eq | hi
  · have := Nat.mul_le_mul_right d (show nearest n d+1 ≤ j from lo)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · rw [eq]
    exact Nat.le_refl _
  · have := Nat.mul_le_mul_right d (show j+1 ≤ nearest n d from hi)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

private theorem mag_closest (n j k : Nat) (hj : j ≤ 2^24) :
    ((n : Int) - ↑(mag n)).natAbs ≤ ((n : Int) - ↑(j*2^k)).natAbs := by
  have hd : 0 < 2^shift n := Nat.pow_pos (by decide)
  by_cases le : shift n ≤ k
  · obtain ⟨i, hi⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (Nat.dvd_mul_left _ j)
    rw [hi, Nat.mul_comm _ i]
    exact nearest_distance n i hd
  · have step := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ shift n by omega)
    rw [Nat.pow_succ] at step
    have small := Nat.mul_le_mul_right (2^k) hj
    have bound := lower (n := n) (by omega)
    have h : ((n : Int) - ↑(mag n)).natAbs ≤ ((n : Int) - ↑(2^23 * 2^shift n : Nat)).natAbs :=
      nearest_distance n _ hd
    omega

/-- The rounded result is at least as close as every signed candidate
on every binade, including powers of two at either endpoint. -/
theorem closest (v : Int) {a : Int} (ha : a.natAbs ≤ 2^24) (k : Nat) :
    (v - rn v).natAbs ≤ (v - a*2^k).natAbs := by
  have h := mag_closest v.natAbs a.natAbs k ha
  rw [show a.natAbs * 2^k = (a * 2^k).natAbs by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl] at h
  unfold rn
  split <;> omega

private theorem lattice (v : Int) (k : Nat)
    (h : (((2^24-1)*2^k : Nat) : Int) < 2 * rn v) :
    ∃ j : Nat, rn v = ↑(j * 2^k) := by
  obtain ⟨a, s, lim, eq⟩ := repr v
  have rep : (rn v).natAbs = a.natAbs * 2^s := by
    rw [eq, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have le : k ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have bad := Nat.mul_le_mul (show a.natAbs ≤ 2^24-1 by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1 ≤ k from lt))
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← rep] at bad
    omega
  obtain ⟨j, hj⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (Nat.dvd_mul_left _ a.natAbs)
  refine ⟨j, ?_⟩
  rw [Nat.mul_comm, ← hj, ← rep, Int.natAbs_of_nonneg (by omega)]

private theorem units (j k : Nat) :
    (j : Rat) * RootError.U * 2^(24+k) = ((j*2^k : Nat) : Rat) := by
  have hd : (2 : Rat)^(24+k) = 2^24 * 2^k := by
    have := congrArg (fun n : Nat => (n : Rat)) (Nat.pow_add 2 24 k)
    simpa only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using this
  simp only [hd, RootError.U, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  grind

/-- The two rounding hypotheses used by the cubic reciprocal-root
filter, with denominator 2^(24+k). Above the predecessor of 1/2 the
output is a multiple of 2⁻²⁴. All reduced candidates are at least
as far away as the selected output. -/
theorem nearestReduced (v : Int) (k : Nat) :
    RootError.nearestReduced ((v : Rat)/2^(24+k)) ((rn v : Rat)/2^(24+k)) := by
  let D := (2 : Rat)^(24+k)
  have hd : 0 < D := Rat.pow_pos (by decide)
  constructor
  · intro h
    rw [Rat.lt_div_iff hd] at h
    have lim : (((2^24-1)*2^k : Nat) : Int) < 2 * rn v := by
      rw [← Rat.intCast_lt_intCast]
      simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_ofNat]
      rw [← units]
      unfold RootError.U at *
      rw [show ((2^24-1 : Nat) : Rat) = 16777215 by decide +kernel]
      grind
    obtain ⟨j, eq⟩ := lattice v k lim
    refine ⟨j, ?_⟩
    rw [eq, Rat.intCast_natCast, ← units, Rat.mul_div_cancel (Rat.ne_of_gt hd)]
  · intro j _ hj
    have h := closest v (a := ↑j) hj k
    have sq := Int.mul_self_le_mul_self (Int.natCast_nonneg _) (Int.ofNat_le.mpr h)
    rw [Int.natAbs_mul_self', Int.natAbs_mul_self'] at sq
    have cast := Rat.intCast_le_intCast.mpr sq
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat,
      Rat.intCast_natCast] at cast
    apply Rat.le_of_mul_le_mul_right _ (show 0 < D^2 from Rat.pow_pos hd)
    have dist (a b : Rat) : (a-b)^2 * D^2 = (a*D - b*D)^2 := by grind
    rw [dist, dist, Rat.div_mul_cancel (Rat.ne_of_gt hd),
      Rat.div_mul_cancel (Rat.ne_of_gt hd), units]
    simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    grind

private theorem point {j : Nat} (hj : j ≤ 2^24) (k : Nat) : mag (j*2^k) = j*2^k := by
  rw [mag_scale]
  rcases Nat.lt_or_eq_of_le hj with lt | eq
  · rw [mag_exact (k := 0) (by simpa using lt) (by simp)]
  · rw [eq, show mag (2^24) = 2^24 by decide +kernel]

private theorem mag_cut (n k : Nat) {j : Nat} (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    (j*2^k < mag n ↔ (2*j+1)*2^k < 2*n ∨ ((2*j+1)*2^k = 2*n ∧ j%2 = 1)) ∧
    (mag n ≤ j*2^k ∨ (j+1)*2^k ≤ mag n) := by
  have hd : 0 < 2^k := Nat.pow_pos (by decide)
  have mid : (2*j+1)*2^k = 2*(j*2^k) + 2^k := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have next : (j+1)*2^k = j*2^k + 2^k := by rw [Nat.add_mul, Nat.one_mul]
  by_cases low : n ≤ j*2^k
  · have h := mag_mono low
    rw [point (Nat.le_of_lt hj')] at h
    omega
  by_cases high : (j+1)*2^k ≤ n
  · have h := mag_mono high
    rw [point (j := j+1) hj'] at h
    omega
  have sh : shift n = k := by
    have lo := Nat.mul_le_mul_right (2^k) hj
    have hi := Nat.mul_le_mul_right (2^k) (show j+1 ≤ 2^24 from hj')
    have log : n.log2 = 23+k := by
      rw [Nat.log2_eq_iff (by omega), show 23+k+1 = 24+k by omega,
        Nat.pow_add, Nat.pow_add]
      omega
    unfold shift
    omega
  unfold mag
  dsimp only
  rw [sh, Nat.mul_lt_mul_right hd]
  refine ⟨nearest_cut n j hd, ?_⟩
  rcases Nat.lt_or_ge j (nearest n (2^k)) with h | h
  · exact Or.inr (Nat.mul_le_mul_right _ h)
  · exact Or.inl (Nat.mul_le_mul_right _ h)

/-- The midpoint between consecutive significands j and j+1 in units
of 2^k. This covers every signed input, even outside the binade. A tie
goes to the upper endpoint precisely when j is odd. -/
theorem midpoint_cut (v : Int) (k : Nat) {j : Nat} (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    (↑(j*2^k) < rn v ↔ ↑((2*j+1)*2^k) < 2*v ∨ (↑((2*j+1)*2^k) = 2*v ∧ j%2 = 1)) ∧
    (rn v ≤ ↑(j*2^k) ∨ ↑((j+1)*2^k) ≤ rn v) := by
  have := mag_cut v.natAbs k hj hj'
  unfold rn
  split <;> omega

/-- The endpoint j = 2²⁴ is exact as the first point in the next binade. -/
theorem exact_point {j : Nat} (hj : j ≤ 2^24) (k : Nat) : rn ↑(j*2^k) = ↑(j*2^k) := by
  simp only [rn, Int.natAbs_natCast, Int.not_lt.mpr (Int.natCast_nonneg _), ↓reduceIte,
    point hj]

/-- For an input in the closed interval between two adjacent grid
points, this determines the exact rounded numerator. -/
theorem interval (v : Int) (k : Nat) {j : Nat} (hj : 2^23 ≤ j) (hj' : j < 2^24)
    (lo : ↑(j*2^k) ≤ v) (hi : v ≤ ↑((j+1)*2^k)) :
    rn v = if ↑((2*j+1)*2^k) < 2*v ∨ (↑((2*j+1)*2^k) = 2*v ∧ j%2 = 1)
           then ↑((j+1)*2^k) else ↑(j*2^k) := by
  have l := mono lo
  have u := mono hi
  rw [exact_point (Nat.le_of_lt hj')] at l
  rw [exact_point (j := j+1) hj'] at u
  have := midpoint_cut v k hj hj'
  split <;> omega

/-- The rational version of the same midpoint cut, in the units of
`RootError.separating_midpoint`. This includes the inward midpoints
at 1/2 and 1 and both parities of an exact tie. -/
theorem midpoint_rat (v : Int) (k : Nat) {j : Nat} (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    let p := (v : Rat)/2^(24+k)
    let m := ((2*j+1 : Nat) : Rat)/2^25
    (j : Rat)*RootError.U < (rn v : Rat)/2^(24+k) ↔ m < p ∨ (m = p ∧ j%2 = 1) := by
  intro p m
  let D := (2 : Rat)^(24+k)
  have hd : 0 < D := Rat.pow_pos (by decide)
  have hp : p*D = v := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have hm : m*D*2 = (((2*j+1)*2^k : Nat) : Rat) := by
    rw [← units]
    unfold m D RootError.U
    grind
  rw [Rat.lt_div_iff hd, units, ← Rat.intCast_natCast, Rat.intCast_lt_intCast,
    (midpoint_cut v k hj hj').1, ← Rat.intCast_lt_intCast, ← Rat.intCast_inj]
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_ofNat, ← hm, ← hp]
  have lt := Rat.mul_lt_mul_right (a := m) (b := p) hd
  have gt := Rat.mul_lt_mul_right (a := p) (b := m) hd
  grind

end AsIf.Round24
