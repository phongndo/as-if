import AsIf.Optimizations.IoU

/-!
Fuse the subtraction in the denominator with the exact half-threshold
test. The critical lemma is about the *predecessor* of twice an input.
If a difference below that point rounds at a tie, twice the input has
odd significand, so the lower point owns the tie.
-/

namespace AsIf.NMS.IoU
open Grid Fused Division AsIf.Dyadic

variable {f : Format} {p bias i j s : Nat}

/-- At twice a grid point the spacing either remains one (including
the subnormal to normal transition), or exactly doubles. -/
theorem twice_grid (f : Format) (i : Nat) :
    ∃ j, value f.n j = 2*value f.n i ∧
      (spacing f.n j = 1 ∨
        (spacing f.n j = 2*spacing f.n i ∧ mant f.n j = mant f.n i)) := by
  by_cases small : i < f.n
  · have v := encoding (n := f.n) (m := 2*i) (e := 0) f.nt (by omega) (.inl rfl)
    have e : value f.n i = i := by
      simp [value, spacing, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at v
    exact ⟨2*i, by rw [e]; exact v.1, .inl v.2⟩
  · have h := Nat.le_of_not_gt small
    have ⟨v, d⟩ := encoding (e := shift f.n i + 1) f.nt (mant_lt f.nt i) (.inr (normal f.nt h))
    let j := f.n*(shift f.n i + 1) + mant f.n i
    have eq : value f.n j = 2*value f.n i := by
      rw [v, Nat.pow_succ', Nat.mul_left_comm, ← fields]
    have space : spacing f.n j = 2*spacing f.n i := by
      rw [d, Nat.pow_succ']; rfl
    have fields' : mant f.n j * spacing f.n j = mant f.n i * spacing f.n j := by
      change value f.n j = _
      rw [eq, space, Nat.mul_left_comm (mant f.n i) 2]; rfl
    exact ⟨j, eq, .inr ⟨space, Nat.eq_of_mul_eq_mul_right (spacing_pos ..) fields'⟩⟩

private theorem multiple (f : Format) (le : j ≤ s) :
    ∃ u, value f.n s = u * spacing f.n j := by
  have dvd : spacing f.n j ∣ value f.n s := by
    rw [fields]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right
      (Nat.div_le_div_right le) 1)) _
  obtain ⟨u, hu⟩ := dvd
  exact ⟨u, hu.trans (Nat.mul_comm ..)⟩

/-- For S ≥ 2I with S < 3I, a real gap of at least half the
spacing at 2I is forced. Equality entails an odd low bit at 2I. -/
theorem triple_gap (h : Format.Binary f p bias)
    (digits : spacing f.n j = 1 ∨
      (spacing f.n j = 2*spacing f.n i ∧ mant f.n j = mant f.n i))
    (lo : j ≤ s) (hi : value f.n s < 3*value f.n i) :
    spacing f.n j ≤ 2*(3*value f.n i - value f.n s) ∧
    (spacing f.n j = 2*(3*value f.n i - value f.n s) → j%2 = 1) := by
  rcases digits with one | ⟨space, mantissa⟩
  · omega
  obtain ⟨u, hu⟩ := multiple f lo
  have vi : value f.n i = mant f.n i * spacing f.n i := rfl
  rw [space, ← Nat.mul_assoc] at hu
  have bound : u * 2 < 3*mant f.n i := by
    rw [hu, vi, ← Nat.mul_assoc] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  have gap := Nat.mul_le_mul_right (spacing f.n i) (show u*2+1 ≤ 3*mant f.n i from bound)
  rw [Nat.succ_mul, Nat.mul_assoc 3, ← hu, ← vi] at gap
  constructor
  · omega
  intro eq
  have pin : u*2+1 = 3*mant f.n i := by
    apply Nat.eq_of_mul_eq_mul_right (spacing_pos f.n i)
    rw [Nat.succ_mul, Nat.mul_assoc 3, ← hu, ← vi]
    omega
  rw [← h.parity, mantissa]
  omega

theorem difference_half (h : Format.Binary f p bias) (hs : s < f.inf)
    (lo : 2*value f.n i ≤ value f.n s) :
    value f.n (round f 1 (value f.n s - value f.n i)) < 2*value f.n i ↔
      value f.n s < 3*value f.n i := by
  obtain ⟨j, twice, digits⟩ := twice_grid f i
  have js : j ≤ s := (le_value f.nt).mp (by omega)
  rw [← twice, ← Nat.not_le, le_value f.nt, Nat.not_le]
  constructor
  · intro lt
    apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_le.mpr lt (round_ge (by omega) (by omega))
  intro hi
  have pos : 0 < j := by
    have : value f.n 0 = 0 := by simp [value]
    exact Nat.pos_of_ne_zero (by intro e; rw [e] at twice; omega)
  have ⟨gap, tie⟩ := triple_gap h digits js hi
  have space : spacing f.n (j-1) ≤ spacing f.n j := Nat.pow_le_pow_right
    (by decide) (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le j 1)) 1)
  have prev := step f.nt (j-1)
  have cut := (round_correct f (by decide : 0 < 1) (value f.n s - value f.n i)).2
    (j-1) (by omega)
  rw [Nat.sub_add_cancel pos] at prev
  rw [Nat.sub_add_cancel pos, Nat.one_mul, Nat.one_mul, Above] at cut
  omega

variable {nan three c r : Nat}

def fused (f : Format) (nan three i s : Nat) :=
  gt f (fma f .nearest nan (read f three) (read f i) (read f s).neg) 0

theorem sign (f : Format) (v : Int) (z : Bool) (nan : Nat) :
    gt f (write f .nearest nan ((Exact.finite v z).scale f.q)) 0 = decide (0 < v) := by
  rw [Sum.write_scaled, gt_pack f _ (round_correct f (by decide) _).1 (Nat.zero_le _)]
  have := Format.Binary.to_zero f (by decide : 0 < 1) v.natAbs
  apply Bool.eq_iff_iff.mpr
  simp [negative]
  omega

/-- An exact integral linear form in grid units cannot round to zero
from a positive value. Overflow in the FMA itself is harmless. -/
theorem fused_lt (coef : Residual.Coefficient f 3 three)
    (hi : i < f.inf) (hs : s < f.inf) (nan : Nat) :
    fused f nan three i s = decide (value f.n s < 3*value f.n i) := by
  rw [fused, fma, read_pos coef.finite, read_pos hi, read_pos hs, coef.exact,
    Exact.neg, Exact.scale, Exact.mul, Exact.add]
  have factor :
      ↑(3 * 2^f.q : Nat) * (↑(value f.n i) : Int) + -↑(value f.n s) * ↑(2^f.q : Nat) =
        (↑(3*value f.n i) - ↑(value f.n s)) * ↑(2^f.q : Nat) := by
    rw [Int.sub_mul, Int.sub_eq_add_neg, Int.neg_mul, ← Int.natCast_mul,
      ← Int.natCast_mul, Nat.mul_right_comm 3, ← Int.natCast_mul]
  rw [factor]
  generalize (negative _ _ && negative _ _) = z
  change gt f (write f .nearest nan
    ((Exact.finite (↑(3*value f.n i) - ↑(value f.n s)) z).scale f.q)) 0 = _
  rw [sign]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; omega

private theorem sub_lt (hi : i ≤ s) (hs : s < f.inf) (nan : Nat) :
    sub f nan s i < f.inf := by
  rw [sub_pos hs hi]
  apply Nat.lt_of_le_of_lt _ hs
  apply Nat.le_trans _ (Nat.le_of_eq (round_exact f (by decide : 0 < 1) (Nat.le_of_lt hs)))
  exact round_mono f (by decide) (by decide) (by simp)

/-- One FMA and a zero comparison in place of a rounded subtraction,
division and half comparison. The sum of areas may be +∞. -/
theorem half_fused (layout : Format.Binary f p bias) (power : Power f 1 c r)
    (coef : Residual.Coefficient f 3 three) (hn : f.inf < nan % f.sign)
    (hi : i < f.inf) (sum : s = f.inf ∨ (s < f.inf ∧ 2*value f.n i ≤ value f.n s)) :
    fused f nan three i s = gt f (divide f nan i (sub f nan s i)) c := by
  have ref (y : Nat) (hy : y ≤ f.inf) := Division.source power.normal power.finite hn
    false false (Nat.lt_trans hi f.room) (Nat.lt_of_le_of_lt hy f.room)
  simp only [Format.pack, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Nat.le_of_lt hi,
    Nat.ne_of_lt hi, true_and, false_or] at ref
  rcases sum with inf|⟨hs, lo⟩
  · rw [inf, sub_inf hi, ref _ (Nat.le_refl _), fused, fma, read_pos coef.finite,
      read_pos hi, read_inf, Exact.neg, Exact.scale, Exact.mul, Exact.add, write,
      Bool.not_false, gt_pack f true (Nat.le_refl _) (Nat.zero_le _)] <;> simp
  have le := (le_value f.nt (i := i) (j := s)).mp (by omega)
  have lt := sub_lt le hs nan
  rw [fused_lt coef hi hs, ref _ (Nat.le_of_lt lt)]
  simp only [lt, true_and]
  simp only [power_gt power, Nat.pow_one, Nat.mul_comm (value f.n i),
    sub_pos hs le, difference_half layout hs lo]

theorem correlated (hn : f.inf < nan % f.sign) {a b : Box f}
    (ha : area nan a < f.inf) (hb : area nan b < f.inf) :
    inter nan a b < f.inf ∧ (total nan a b = f.inf ∨
      (total nan a b < f.inf ∧ 2*value f.n (inter nan a b) ≤ value f.n (total nan a b))) := by
  have le := (bounds hn ha hb).1
  refine ⟨by omega, ?_⟩
  rcases sum_bound ha hb nan with eq|⟨lt, lo⟩
  · exact .inl eq
  · exact .inr ⟨lt, Nat.le_trans (Nat.mul_le_mul_left 2 (monotone f.nt le)) lo⟩

theorem half (layout : Format.Binary f p bias) (power : Power f 1 c r)
    (coef : Residual.Coefficient f 3 three) (hn : f.inf < nan % f.sign) {a b : Box f}
    (ha : area nan a < f.inf) (hb : area nan b < f.inf) :
    fused f nan three (inter nan a b) (total nan a b) =
      gt f (divide f nan (inter nan a b) (denominator nan a b)) c := by
  have h := correlated hn ha hb
  exact half_fused layout power coef hn h.1 h.2

theorem half32 (hn : Format.binary32.inf < nan % Format.binary32.sign)
    {a b : Box .binary32} (ha : area nan a < 0x7f800000) (hb : area nan b < 0x7f800000) :
    fused .binary32 nan 0x40400000 (inter nan a b) (total nan a b) =
      gt .binary32 (divide .binary32 nan (inter nan a b) (denominator nan a b)) 0x3f000000 :=
  half Format.Binary.single (r := 0x40000000) (by constructor <;> decide)
    (by constructor <;> decide) hn ha hb

set_option exponentiation.threshold 4096 in
theorem half64 (hn : Format.binary64.inf < nan % Format.binary64.sign)
    {a b : Box .binary64} (ha : area nan a < 0x7ff0000000000000)
    (hb : area nan b < 0x7ff0000000000000) :
    fused .binary64 nan 0x4008000000000000 (inter nan a b) (total nan a b) =
      gt .binary64 (divide .binary64 nan (inter nan a b) (denominator nan a b))
        0x3fe0000000000000 :=
  half Format.Binary.double (r := 0x4000000000000000) (by constructor <;> decide)
    (by constructor <;> decide) hn ha hb

/-- A rounded multiply by three can erase a strict decision. -/
theorem rounded_three :
    sub .binary32 0x7fc00000 0x40400004 0x3f800003 = 0x40000002 ∧
    gt .binary32 (divide .binary32 0x7fc00000 0x3f800003 0x40000002) 0x3f000000 = true ∧
    fused .binary32 0x7fc00000 0x40400000 0x3f800003 0x40400004 = true ∧
    mul .binary32 0x7fc00000 0x40400000 0x3f800003 = 0x40400004 := by decide +kernel

end AsIf.NMS.IoU
