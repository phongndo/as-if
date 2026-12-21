import AsIf.Float.Unary32

/-!
The binary32 reciprocal evaluated with three unsigned 32-bit divisions.
Subnormal outputs are rounded at their final scale. At the upper end the
grid point just beyond the finite range denotes infinity.
-/
namespace AsIf.Grid

theorem round_cell (f : Format) {d k z : Nat} (hd : 0 < d) (hk : k < f.inf)
    (lo : d * value f.n k ≤ z) (hi : z < d * value f.n (k+1)) :
    round f d z = k +
      if d * value f.n k + d * value f.n (k+1) < 2*z ∨
        (d * value f.n k + d * value f.n (k+1) = 2*z ∧ k % 2 = 1) then 1 else 0 := by
  have a := round_mono f hd hd (Nat.mul_le_mul_left d lo)
  have b := round_mono f hd hd (Nat.mul_le_mul_left d (Nat.le_of_lt hi))
  rw [round_exact f hd (Nat.le_of_lt hk)] at a
  rw [round_exact f hd (Nat.succ_le_of_lt hk)] at b
  have := (round_correct f hd z).2 k hk
  unfold Above at this
  split <;> omega

theorem round_saturate (f : Format) {d z : Nat} (hd : 0 < d)
    (lo : d * value f.n f.inf ≤ z) : round f d z = f.inf := by
  have a := round_mono f hd hd (Nat.mul_le_mul_left d lo)
  rw [round_exact f hd (Nat.le_refl f.inf)] at a
  exact Nat.le_antisymm (round_correct f hd z).1 a

end AsIf.Grid

namespace AsIf.Unary32
set_option exponentiation.threshold 512
open Grid Format Radix
local notation "H" => (0x800000 : Nat)

def scale (e : Nat) : Nat := e-284
def exponent (e : Nat) : Nat := 284-e
def dividend (e : Nat) : Nat := 2^(47-scale e)

def recipDigits (p : Parts) : QR :=
  div16 (2^(31-scale p.e)) p.m

def recipCore (p : Parts) : Nat :=
  if p.e < 31 then inf
  else
    let t := recipDigits p
    exponent p.e * H + t.q + if p.m < 2*t.r then 1 else 0

theorem recipDigits_eq {p : Parts} (hm : H ≤ p.m) (he : p.e ≤ 286) :
    recipDigits p = ⟨dividend p.e/p.m, dividend p.e%p.m⟩ := by
  rw [recipDigits, div16_eq _ _ (by omega), ← Nat.pow_add, dividend,
    show 31-scale p.e+16 = 47-scale p.e by unfold scale; omega]

/-- The odd factor of a power of two cannot decrease the other factor. -/
private theorem odd_factor {a : Nat} (odd : a%2 = 1) (k b : Nat) (eq : a*b = 2^k) :
    2^k ≤ b := by
  induction k generalizing b with
  | zero =>
    have h : b ≠ 0 := by intro h; rw [h, Nat.mul_zero] at eq; contradiction
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at eq ⊢
    have parity : b % 2 = 0 := by
      have t := congrArg (· % 2) eq
      rw [Nat.mul_mod a, odd, Nat.one_mul, Nat.mod_mod] at t
      omega
    have half : a*(b/2) = 2^k := by
      apply Nat.mul_right_cancel (by decide : 0 < 2)
      rw [Nat.mul_assoc, show b/2*2 = b by omega, eq]
    have := ih _ half
    omega

/-- Halfway would make an odd multiple of m equal a larger power of two. -/
theorem recip_no_tie {m e : Nat} (hm : m < 2*H) (he : e ≤ 286) :
    m ≠ 2*(dividend e%m) := by
  intro bad
  have eq : (2*(dividend e/m)+1)*m = 2^(47-scale e+1) := by
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (_/m) m]
    have := Nat.div_add_mod (dividend e) m
    unfold dividend at *
    omega
  have bound := odd_factor (by omega) _ _ eq
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 24 ≤ 47-scale e+1 by unfold scale; omega)
  omega

/-- Relate the actual integer division to IEEE's numerator in units of
2⁻¹⁴⁹. When e > 284 the grid spacing for the answer is one. -/
theorem recip_scale {x : Nat} (p : Parts) (he : p.e ≤ 286)
    (eq : value H x * 2^33 = p.m * 2^p.e) :
    (value H x * 2^(exponent p.e)) * dividend p.e = p.m * 2^298 := by
  apply Nat.mul_right_cancel (by decide : 0 < 2^33)
  rw [dividend, Nat.mul_assoc (value H x), Nat.mul_right_comm (value H x) _ (2^33), eq,
    Nat.mul_assoc p.m, Nat.mul_assoc p.m, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  rw [show p.e + (exponent p.e + (47 - scale p.e)) = 298+33 by unfold exponent scale; omega]

private theorem overflow {x : Nat} (p : Parts) (hi : p.m < 2*H) (e : p.e < 31)
    (eq : value H x * 2^33 = p.m * 2^p.e) :
    value H x * value H inf ≤ 2^298 := by
  have := Nat.mul_le_mul (Nat.le_of_lt hi)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show p.e ≤ 30 by omega))
  rw [show value H inf = 2^277 by decide]
  omega

/-- Change units from `n/m` integer significands to `z/d` grid units.
Both adjacent cell comparisons are strict with respect to the midpoint. -/
private theorem quotient_cell {d j m n z : Nat} (hd : 0 < d) (hm : 0 < m)
    (eq : d * 2^j * n = m * z) (bound : j*H+n/m < inf)
    (lo : j = 0 ∨ H ≤ n/m) (hi : n/m < 2*H) (nt : m ≠ 2*(n%m)) :
    round binary32 d z = j*H+n/m + if m < 2*(n%m) then 1 else 0 := by
  let t := d * 2^j
  let k := j*H+n/m
  let a := d * value H k
  let b := d * value H (k+1)
  have ht : 0 < t := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have ⟨v, w⟩ := endpoints (j := j) lo hi
  have av : a = t * (n/m) := by
    unfold a k t
    rw [v, Nat.mul_comm (n/m), Nat.mul_assoc]
  have bv : b = a + t := by
    unfold b k
    rw [av, w, Nat.mul_comm (n/m+1), ← Nat.mul_assoc, Nat.mul_succ]
  have parts : m*z = m*a + t*(n%m) := by
    rw [av, Nat.mul_left_comm m t, ← Nat.mul_add, Nat.div_add_mod]
    exact eq.symm
  have gt := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hm) ht
  have mb : m*b = m*a + t*m := by rw [bv, Nat.mul_add, Nat.mul_comm m t]
  have lower : a ≤ z := Nat.le_of_mul_le_mul_left (by omega : m*a ≤ m*z) hm
  have upper : z < b := Nat.lt_of_mul_lt_mul_left (by omega : m*z < m*b)
  have side : a+b < 2*z ∧ m < 2*(n%m) ∨ 2*z < a+b ∧ 2*(n%m) < m := by
    rcases Nat.lt_or_gt_of_ne nt with up | down
    · have h := Nat.mul_lt_mul_of_pos_left up ht
      rw [Nat.mul_left_comm t 2] at h
      exact Or.inl ⟨Nat.lt_of_mul_lt_mul_left (a := m)
        (by rw [Nat.mul_add, Nat.mul_left_comm m 2]; omega), up⟩
    · have h := Nat.mul_lt_mul_of_pos_left down ht
      rw [Nat.mul_left_comm t 2] at h
      exact Or.inr ⟨Nat.lt_of_mul_lt_mul_left (a := m)
        (by rw [Nat.mul_add, Nat.mul_left_comm m 2]; omega), down⟩
  rw [round_cell binary32 (k := k) hd bound lower upper]
  change k + (if a+b < 2*z ∨ a+b = 2*z ∧ k%2 = 1 then 1 else 0) = k + _
  split <;> split <;> omega

private theorem quotient_edge {d j m n z : Nat} (hd : 0 < d) (hm : H ≤ m) (hn : n ≤ 2^47)
    (eq : d * 2^j * n = m * z) (hj : j ≤ 253) (high : 2*H ≤ n/m) :
    round binary32 d z = j*H+n/m + if m < 2*(n%m) then 1 else 0 := by
  have mp : 0 < m := by omega
  have q : n/m = 2*H := by
    have : n/m < 2*H+1 := (Nat.div_lt_iff_lt_mul mp).mpr (by omega)
    omega
  have nr := Nat.div_add_mod n m
  rw [q] at nr
  have r : n%m = 0 := by omega
  have prod : n = m*(2*H) := by omega
  have goal : z = d * value H (j*H+2*H) := by
    apply Nat.mul_left_cancel mp
    rw [← eq, prod, upper_edge]
    ac_rfl
  rw [q, r, Nat.mul_zero, ite_eq_right (Nat.not_lt_zero _), Nat.add_zero, goal]
  exact round_exact binary32 hd (show j*H+2*H ≤ inf by unfold inf; omega)

theorem recipCore_correct {x : Nat} (pos : 0 < x) (fin : x < inf) :
    recipCore (normalize x) = round binary32 (value H x) (2^298) := by
  have hd : 0 < value H x :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (increasing (by decide : 0 < H) pos)
  obtain ⟨lo, hi, _, he, eq⟩ := normalize_spec pos fin
  generalize normalize x = p at *
  rw [recipCore]
  split
  · rename_i low
    exact (round_saturate binary32 hd (overflow _ hi low eq)).symm
  · rename_i enough
    rw [recipDigits_eq lo he]
    have hm : 0 < p.m := by omega
    have scaled := recip_scale p he eq
    have base : exponent p.e ≤ 253 := by unfold exponent; omega
    have size : dividend p.e ≤ 2^47 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..)
    have h : exponent p.e = 0 ∨ H ≤ dividend p.e / p.m := by
      by_cases sub : 284 ≤ p.e
      · left; unfold exponent; omega
      · right
        rw [dividend, show scale p.e = 0 by unfold scale; omega]
        apply (Nat.le_div_iff_mul_le hm).mpr
        omega
    symm
    by_cases small : dividend p.e / p.m < 2*H
    · exact quotient_cell hd hm scaled (by unfold inf; omega) h small (recip_no_tie hi he)
    · exact quotient_edge hd lo size scaled base (Nat.le_of_not_gt small)

/-- Exchange signed zeros and infinities. Quiet all NaNs to `0x7fc00000`.
For every other input attach its sign to the rounded magnitude. -/
def recipBits (u : Nat) : Nat :=
  let x := u%sign
  if inf < x then nan
  else binary32.pack (decide (sign ≤ u))
    (if x = 0 then inf else if x = inf then 0 else recipCore (normalize x))

theorem recip_correct (u : BitVec 32) :
    recipBits u.toNat = IEEE754.fdiv binary32 .rn nan one u.toNat := by
  generalize u.toNat = a
  have oneFin : one < binary32.inf := by decide
  have onePos : 0 < one := by decide
  have oneMag : one % binary32.sign = one := by decide
  have oneSign : decide (binary32.sign ≤ one) = false := by decide
  have scaleOne : value binary32.n one * 2^binary32.q = 2^298 := by decide
  simp only [IEEE754.fdiv, oneMag, oneSign, Bool.false_xor, Nat.not_lt.mpr
    (Nat.le_of_lt oneFin), Nat.ne_of_lt oneFin, Nat.ne_of_gt onePos,
    false_or, false_and, ite_false, IEEE754.roundMag, scaleOne]
  change recipBits a = if inf < a%sign then nan
    else if a%sign = 0 then binary32.pack (decide (sign ≤ a)) inf
    else if a%sign = inf then binary32.pack (decide (sign ≤ a)) 0
    else binary32.pack (decide (sign ≤ a)) (round binary32 (value H (a%sign)) (2^298))
  unfold recipBits
  dsimp only
  split
  · rfl
  rename_i fin
  by_cases z : a%sign = 0
  · simp [z]
  by_cases top : a%sign = inf
  · simp [top, inf]
  rw [ite_eq_right z, ite_eq_right z, ite_eq_right top, ite_eq_right top,
    recipCore_correct (by omega) (by omega)]

end AsIf.Unary32
