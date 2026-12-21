import AsIf.Float.Nearest

/-!
For a fixed numerator, consider successive nearest-even divisions by
positive grid values. If the second result is below the starting word,
the third cannot exceed the first.
-/

namespace AsIf.Optimizations.ReciprocalCycle
open Grid

private theorem mant_parity {n : Nat} (even_n : n % 2 = 0) (i : Nat) :
    Dyadic.mant n i % 2 = i % 2 := by
  have hd := Nat.dvd_of_mod_eq_zero even_n
  unfold Dyadic.mant
  split
  · rw [Nat.zero_add, Nat.mod_mod_of_dvd _ hd]
  · rw [Nat.add_mod, even_n, Nat.zero_add, Nat.mod_mod, Nat.mod_mod_of_dvd _ hd]

/-- Let `k` be the product of the two values and `r` the product of
their spacings. The three midpoint tests force the significands `a`
and `b` to be equal or consecutive. Each case forces two incompatible
tie decisions. -/
private theorem incompatible {a b r k l y z C : Nat} (hr : 0 < r) (hy : 0 < y)
    (pa : a % 2 = z % 2) (pb : b % 2 = y % 2)
    (first : Above l (k + b*r) (y-1) C)
    (second : ¬ Above k (k + b*r) z C)
    (third : Above k (k + a*r) y C)
    (gap : k + b*r ≤ l + (a*r + r)) : False := by
  unfold Above at *
  have ab : a ≤ b := Nat.le_of_mul_le_mul_right (by omega) hr
  have ba : b ≤ a + 1 := Nat.le_of_mul_le_mul_right (by rw [Nat.succ_mul]; omega) hr
  rcases Nat.eq_or_lt_of_le ab with rfl | lt
  · omega
  · have eq : b = a + 1 := by omega
    rw [eq, Nat.succ_mul] at first second gap
    omega

/-- The upper bound for three successive nearest-even divisions on an
even-width grid. The numerator may be any natural number. -/
theorem upper (f : Format) (even_n : f.n % 2 = 0) {x y z C : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (fy : y < f.inf) (fz : z < f.inf) (zx : z < x)
    (xy : round f (value f.n x) C = y) (yz : round f (value f.n y) C = z) :
    round f (value f.n z) C ≤ y := by
  apply Nat.le_of_not_gt
  intro gt
  have near : y ≤ round f (value f.n (z+1)) C := by
    rw [← xy]
    exact round_mono _ (Division.positive f.nt hx) (Division.positive f.nt (Nat.succ_pos z))
      (Nat.mul_le_mul_right _ (monotone f.nt zx))
  have first := ((round_correct f (Division.positive f.nt (Nat.succ_pos z)) C).2
    (y-1) (by omega)).mp (Nat.lt_of_lt_of_le (Nat.sub_lt hy (by decide)) near)
  have second := (not_congr ((round_correct f (Division.positive f.nt hy) C).2 z fz)).mp
    (by rw [yz]; exact Nat.lt_irrefl z)
  have third := ((round_correct f (Division.positive f.nt hz) C).2 y fy).mp gt
  -- The lower spacing can shrink at a binade boundary.
  have prev : value f.n y ≤ value f.n (y-1) + spacing f.n y := by
    have h := step f.nt (y-1)
    rw [Nat.sub_add_cancel hy] at h
    rw [h]
    apply Nat.add_le_add_left
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le y 1)) 1)
  let r := spacing f.n z * spacing f.n y
  have a : value f.n z * spacing f.n y = Dyadic.mant f.n z * r := Nat.mul_assoc ..
  have b : value f.n y * spacing f.n z = Dyadic.mant f.n y * r := by
    change Dyadic.mant f.n y * spacing f.n y * spacing f.n z = _
    rw [Nat.mul_assoc, Nat.mul_comm (spacing f.n y)]
  have next : value f.n (z+1) * value f.n y =
      value f.n z * value f.n y + Dyadic.mant f.n y * r := by
    rw [step f.nt, Nat.add_mul, Nat.mul_comm (spacing f.n z), b]
  have width : value f.n (z+1) * spacing f.n y = Dyadic.mant f.n z * r + r := by
    rw [step f.nt, Nat.add_mul, a]
  have gap := Nat.mul_le_mul_left (value f.n (z+1)) prev
  rw [Nat.mul_add, width, next] at gap
  rw [Nat.sub_add_cancel hy, next] at first
  rw [step f.nt, Nat.mul_add, Nat.mul_comm (value f.n y) (value f.n z), b] at second
  rw [step f.nt, Nat.mul_add, a] at third
  exact incompatible (Nat.mul_pos (spacing_pos _ _) (spacing_pos _ _)) hy
    (mant_parity even_n z) (mant_parity even_n y) first second third gap

end AsIf.Optimizations.ReciprocalCycle
