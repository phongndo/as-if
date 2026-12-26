import AsIfReal.WindowSlack

/-!
Lifting two equal product windows to equal integer quotients. The
discarded high parts initially supply two independent period counts.
Bounding the low parts forces the counts into the same ratio as the
multipliers. A Bézout identity then gives a single shift of the input.
-/

namespace AsIfReal.WindowSlack

/-- Recover the unknown low product modulo a whole window period. The
given remainder may be evaluated in advance for a fixed reference. -/
theorem window_gap {Q R c d m r : ℤ}
    (same : window Q R c m = window Q R d m)
    (rem : m*d % Q = r) (hQ : 0 < Q) :
    ∃ p : ℤ, 0 ≤ r + m*(c-d) - Q*R*p ∧ r + m*(c-d) - Q*R*p < Q := by
  let p := (m*c / Q) / R - (m*d / Q) / R
  have eq : r + m*(c-d) - Q*R*p = m*c % Q := by
    unfold window at same
    rw [Int.emod_def, Int.emod_def] at same
    have scaled := congrArg (fun z : ℤ => Q*z) same
    dsimp only [p]
    linarith only [scaled, rem, Int.emod_add_mul_ediv (m*c) Q,
      Int.emod_add_mul_ediv (m*d) Q]
  refine ⟨p, ?_⟩
  rw [eq]
  exact ⟨Int.emod_nonneg _ hQ.ne', Int.emod_lt_of_pos _ hQ⟩

/-- Two positive coprime multipliers with sum at most the window modulus
determine a common lift. Neither input has to be in a canonical period. -/
theorem lift_pair {m n Q R c d u v : ℤ}
    (hm : 0 < m) (hn : 0 < n) (hQ : 0 < Q) (hR : 0 < R)
    (width : m+n ≤ R) (bezout : u*m + v*n = 1)
    (a : window Q R c m = window Q R d m)
    (b : window Q R c n = window Q R d n) :
    ∃ t : ℤ, m*(c-Q*R*t)/Q = m*d/Q ∧ n*(c-Q*R*t)/Q = n*d/Q := by
  obtain ⟨p, lp, up⟩ := window_gap a rfl hQ
  obtain ⟨q, lq, uq⟩ := window_gap b rfl hQ
  have residual (k z : ℤ) (lo : 0 ≤ k*d % Q + k*(c-d) - Q*R*z)
      (hi : k*d % Q + k*(c-d) - Q*R*z < Q) :
      -Q < k*(c-d) - Q*R*z ∧ k*(c-d) - Q*R*z < Q := by
    constructor <;> linarith only [lo, hi, Int.emod_nonneg (k*d) hQ.ne',
      Int.emod_lt_of_pos (k*d) hQ]
  have pm := residual m p lp up
  have qn := residual n q lq uq
  -- The cross difference is strictly between -Q*R and Q*R even when
  -- the width bound is attained. It is a multiple of that same period.
  have span := mul_le_mul_of_nonneg_left width hQ.le
  have pos := mul_pos hQ hR
  have aligned : n*p = m*q := by
    have left : -1 < n*p - m*q := by
      apply (mul_lt_mul_iff_right₀ pos).mp
      linarith only [span, mul_lt_mul_of_pos_left pm.2 hn, mul_lt_mul_of_pos_left qn.1 hm]
    have right : n*p - m*q < 1 := by
      apply (mul_lt_mul_iff_right₀ pos).mp
      linarith only [span, mul_lt_mul_of_pos_left pm.1 hn, mul_lt_mul_of_pos_left qn.2 hm]
    omega
  let t := u*p + v*q
  have mt : m*t = p := by
    dsimp only [t]
    linarith only [congrArg (· * p) bezout, congrArg (v * ·) aligned]
  have nt : n*t = q := by
    dsimp only [t]
    linarith only [congrArg (· * q) bezout, congrArg (u * ·) aligned]
  have restore (k z : ℤ) (eq : k*t = z) (lo : 0 ≤ k*d % Q + k*(c-d) - Q*R*z)
      (hi : k*d % Q + k*(c-d) - Q*R*z < Q) : k*(c-Q*R*t)/Q = k*d/Q := by
    rw [← eq] at lo hi
    rw [Int.ediv_eq_iff_of_pos hQ]
    constructor <;> linarith only [lo, hi, Int.emod_add_mul_ediv (k*d) Q]
  exact ⟨t, restore m p mt lp up, restore n q nt lq uq⟩

/-- In the canonical range one can use the original, unshifted inputs. -/
theorem canonical_pair {m n Q R c d u v : ℤ}
    (hm : 0 < m) (hn : 0 < n) (hQ : 0 < Q) (hR : 0 < R)
    (width : m+n ≤ R) (bezout : u*m + v*n = 1)
    (hc : 0 ≤ c ∧ c < Q*R) (hd : 0 ≤ d ∧ d < Q*R)
    (a : window Q R c m = window Q R d m)
    (b : window Q R c n = window Q R d n) :
    m*c/Q = m*d/Q ∧ n*c/Q = n*d/Q := by
  obtain ⟨t, left, right⟩ := lift_pair hm hn hQ hR width bezout a b
  have threshold (x r : ℤ) : m*r ≤ m*x / Q ↔ Q*r ≤ x := by
    rw [Int.le_ediv_iff_mul_le hQ, mul_assoc, mul_comm r Q, mul_le_mul_iff_right₀ hm]
  have agree (r : ℤ) : Q*r ≤ d ↔ Q*r ≤ c-Q*R*t := by
    rw [← threshold d r, ← threshold (c-Q*R*t) r, left]
  have lo : 0 ≤ c-Q*R*t := by simpa using (agree 0).mp (by simpa using hd.1)
  have hi : c-Q*R*t < Q*R := lt_of_not_ge fun h => (not_le.mpr hd.2) ((agree R).mpr h)
  have eq : c-Q*R*t = c := by
    calc
      c-Q*R*t = (c-Q*R*t) % (Q*R) := (Int.emod_eq_of_lt lo hi).symm
      _ = c % (Q*R) := by rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
      _ = c := Int.emod_eq_of_lt hc.1 hc.2
  rw [eq] at left right
  exact ⟨left,right⟩

/-- Overlap supplies the discarded low bits. An invertible multiplier
then suffices for recovery of the entire next window. -/
theorem from_overlap {m Q R c d u v : ℤ}
    (hc : 0 ≤ c ∧ c < Q*R) (hd : 0 ≤ d ∧ d < Q*R)
    (bezout : u*m + v*(Q*R) = 1) (low : c % Q = d % Q)
    (a : window Q R c m = window Q R d m) : c = d := by
  have rem : m*c % Q = m*d % Q := by
    rw [Int.mul_emod, Int.mul_emod m d, low]
  unfold window at a
  rw [Int.emod_def, Int.emod_def] at a
  let k := m*c/Q/R - m*d/Q/R
  have diff : m*(c-d) = Q*R*k := by
    dsimp only [k]
    linarith only [congrArg (Q*·) a, rem, Int.emod_add_mul_ediv (m*c) Q,
      Int.emod_add_mul_ediv (m*d) Q]
  have shift : c = d + Q*R*(u*k + v*(c-d)) := by
    linarith only [congrArg (· * (c-d)) bezout, congrArg (u * ·) diff]
  calc
    c = c % (Q*R) := (Int.emod_eq_of_lt hc.1 hc.2).symm
    _ = d % (Q*R) := by rw [shift, Int.add_mul_emod_self_left]
    _ = d := Int.emod_eq_of_lt hd.1 hd.2

end AsIfReal.WindowSlack
