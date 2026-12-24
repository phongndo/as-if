import AsIf.Math64.HypotRoot
import AsIf.Math64.Source.Hypot

/-!
`as_if_hypot_cr` is the exact `hypot` of binary64 for every pair of words. A comparison of squares
accepts the guess, or a search bit by bit replaces it. Nothing is assumed about the guess, so
nothing is said about binary64 arithmetic here.
-/

namespace AsIf.Math64.Hypot
open Grid Format Fused EFT Parts Widen
open AsIf.Dyadic (mant shift)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! The integers of the comparison -/

theorem twice {n : W64} (h : n.toNat < 2^53) : (2#64 * n).toNat = 2 * n.toNat := by
  rw [BitVec.toNat_mul, show (2#64).toNat = 2 from rfl]
  omega

theorem square_lt {n : Nat} (h : n < 2^53) : 2*n * (2*n) < 2^108 := by
  have := Nat.mul_lt_mul_of_lt_of_lt (show 2*n < 2^54 by omega) (show 2*n < 2^54 by omega)
  rwa [show 2^54 * 2^54 = 2^108 from rfl] at this

/-- **`asif_m64_hypot_sum`** gives `4*m^2 + 4*n^2/4^d` as an integer and the bits below it. -/
theorem sum_parts {m n d : W64} (hm : m.toNat < 2^53) (hn : n.toNat < 2^53) (hd : d.toNat ≤ 26) :
    let t := asif_m64_hypot_sum m n d
    t.p.toNat = 2*m.toNat * (2*m.toNat) + 2*n.toNat * (2*n.toNat) / 2^(2*d.toNat) ∧
      t.rest.toNat = 2*n.toNat * (2*n.toNat) % 2^(2*d.toNat) ∧ t.g.toNat = t.p.toNat / 2^108 := by
  have sm := square_lt hm
  have sn := square_lt hn
  have ed : (2#64 * d).toNat = 2 * d.toNat := twice (by omega)
  have low : (BitVec.setWidth 128 (2#64 * n) * BitVec.setWidth 128 (2#64 * n)).toNat =
      2*n.toNat * (2*n.toNat) := by rw [mul_wide, twice hn]
  have high : (BitVec.setWidth 128 (2#64 * m) * BitVec.setWidth 128 (2#64 * m)).toNat =
      2*m.toNat * (2*m.toNat) := by rw [mul_wide, twice hm]
  have le := Nat.div_le_self (2*n.toNat * (2*n.toNat)) (2^(2*d.toNat))
  have p : (BitVec.setWidth 128 (2#64 * m) * BitVec.setWidth 128 (2#64 * m) +
      (BitVec.setWidth 128 (2#64 * n) * BitVec.setWidth 128 (2#64 * n)) >>>
        (2#64 * d).toNat).toNat =
      2*m.toNat * (2*m.toNat) + 2*n.toNat * (2*n.toNat) / 2^(2*d.toNat) := by
    rw [BitVec.toNat_add, high, BitVec.toNat_ushiftRight, low, ed, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  unfold asif_m64_hypot_sum
  dsimp only
  refine ⟨p, ?_, ?_⟩
  · have mask : ((1#64 <<< (2#64 * d).toNat) - 1#64).toNat = 2^(2*d.toNat) - 1 := by
      have a : 2^(2*d.toNat) ≤ 2^52 := Nat.pow_le_pow_right (by decide) (by omega)
      have b := Nat.two_pow_pos (2*d.toNat)
      rw [ed, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (1#64).toNat = 1 from rfl, Nat.one_mul]
      omega
    rw [and_low _ mask, BitVec.toNat_setWidth, low]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, p, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)

/-- What `asif_m64_hypot_above` compares. -/
theorem above_iff {t : Sradicand} {y : W64} (hg : t.g.toNat ≤ 1) (y0 : 0 < y.toNat)
    (y1 : y.toNat ≤ 2^54) : (asif_m64_hypot_above t y != 0) = true ↔
      (((2*y.toNat-1)*2^t.g.toNat)^2 < t.p.toNat ∨ (((2*y.toNat-1)*2^t.g.toNat)^2 = t.p.toNat ∧
        (t.rest.toNat ≠ 0 ∨ y.toNat % 2 = 0))) := by
  have r : ((2#64 * y - 1#64) <<< t.g.toNat).toNat = (2*y.toNat-1)*2^t.g.toNat := by
    have a : (2#64 * y - 1#64).toNat = 2*y.toNat-1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_mul, show (2#64).toNat = 2 from rfl,
        show (1#64).toNat = 1 from rfl]
      omega
    have p : 2^t.g.toNat ≤ 2^1 := Nat.pow_le_pow_right (by decide) hg
    have := Nat.mul_le_mul_left (2*y.toNat-1) p
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, a]
    exact Nat.mod_eq_of_lt (by omega)
  unfold asif_m64_hypot_above
  dsimp only
  generalize (2#64 * y - 1#64) <<< t.g.toNat = w at r
  have s : (BitVec.setWidth 128 w * BitVec.setWidth 128 w).toNat =
      ((2*y.toNat-1)*2^t.g.toNat)^2 := by rw [mul_wide, r, Nat.pow_two]
  generalize BitVec.setWidth 128 w * BitVec.setWidth 128 w = v at s
  have rest : (t.rest != 0#64) = true ↔ t.rest.toNat ≠ 0 := by
    rw [bne_iff_ne, ne_eq, ← BitVec.toNat_inj]
    rfl
  have even : (y &&& 1#64 == 0#64) = true ↔ y.toNat % 2 = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
    change y.toNat &&& 1 = 0 ↔ _
    rw [Nat.and_one_is_mod]
  rw [bit_ne, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, rest, even, beq_iff_eq,
    ← BitVec.toNat_inj, BitVec.ult_eq_decide, decide_eq_true_eq, s]

/-- `t` stands for the sum `S` of the squares. -/
structure Radicand (t : Sradicand) (S K : Nat) : Prop where
  cut : ∀ y : W64, 0 < y.toNat → y.toNat ≤ 2^54 →
    ((asif_m64_hypot_above t y != 0) = true ↔ Above S K y.toNat)
  first : Above S K 1
  last : ¬ Above S K (2^54)

theorem search_right {t : Sradicand} {S K : Nat} (h : Radicand t S K) :
    Right S K (asif_m64_hypot_search t).toNat := by
  generalize e : asif_m64_hypot_search t = y
  unfold asif_m64_hypot_search at e
  dsimp only at e
  generalize l : loop _ 54 _ = r at e
  subst e
  exact search_eq (p := fun y => asif_m64_hypot_above t y != 0) (P := Above S K)
    (fun _ _ _ => rfl) h.cut l rfl rfl h.first h.last

/-- A guess that passes the test. -/
theorem guess_right {t : Sradicand} {S K : Nat} {y : W64} (h : Radicand t S K)
    (a : BitVec.ult y 0x40000000000000#64 = true) (b : (asif_m64_hypot_above t y != 0) = true)
    (c : (asif_m64_hypot_above t (y + 1#64) != 0) = false) : Right S K y.toNat := by
  rw [BitVec.ult, decide_eq_true_iff, show (0x40000000000000#64).toNat = 2^54 from rfl] at a
  have next : (y + 1#64).toNat = y.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
    omega
  have n := mt (h.cut (y + 1#64) (by omega) (by omega)).mpr (by rw [c]; decide)
  rw [next] at n
  have y0 : 0 < y.toNat := by
    refine Nat.pos_of_ne_zero fun z => n ?_
    rw [z]
    exact h.first
  exact ⟨y0, a, (h.cut y y0 (by omega)).mp b, n⟩

/-- Both properties of the root that its code needs, and the meaning of the comparison. -/
theorem radicand {m n d : W64} {i j S : Nat} (m0 : 0 < m.toNat) (hm : m.toNat < 2^53)
    (hn : n.toNat < 2^53) (hd : d.toNat ≤ 26) (hi : i = j + d.toNat)
    (norm : i = 0 ∨ 2^52 ≤ m.toNat) (le : n.toNat ≤ m.toNat * 2^d.toNat)
    (hS : S = (m.toNat * 2^i)^2 + (n.toNat * 2^j)^2) :
    let t := asif_m64_hypot_sum m n d
    let K := i + t.g.toNat
    t.g.toNat ≤ 1 ∧ Radicand t S K ∧ 4*S < (2^54*2^K)^2 ∧ (K = 0 ∨ (2^53*2^K)^2 ≤ 4*S) := by
  obtain ⟨ep, er, eg⟩ := sum_parts hm hn hd
  dsimp only at ep er eg ⊢
  generalize asif_m64_hypot_sum m n d = t at ep er eg ⊢
  have hQ := Nat.two_pow_pos (2*d.toNat)
  have hX : 0 < (2^j)^2 := Nat.pow_pos (Nat.two_pow_pos j)
  have hr : t.rest.toNat < 2^(2*d.toNat) := by rw [er]; exact Nat.mod_lt _ hQ
  have dm := Nat.div_add_mod (2*n.toNat * (2*n.toNat)) (2^(2*d.toNat))
  have sQ : 2^(2*d.toNat) = 2^d.toNat * 2^d.toNat := by rw [← Nat.pow_add]; congr 1; omega
  -- The bounds of the integer part.
  have sm := square_lt hm
  have quot : 2*n.toNat * (2*n.toNat) / 2^(2*d.toNat) ≤ 2*m.toNat * (2*m.toNat) := by
    apply Nat.div_le_of_le_mul
    have a : 2*n.toNat ≤ 2*m.toNat * 2^d.toNat := by rw [Nat.mul_assoc]; omega
    calc _ ≤ 2*m.toNat * 2^d.toNat * (2*m.toNat * 2^d.toNat) := Nat.mul_le_mul a a
      _ = 2^(2*d.toNat) * (2*m.toNat * (2*m.toNat)) := by rw [sQ]; ac_rfl
  have four : 4 ≤ 2*m.toNat * (2*m.toNat) :=
    Nat.mul_le_mul (show 2 ≤ 2*m.toNat by omega) (show 2 ≤ 2*m.toNat by omega)
  have full : 2^52 ≤ m.toNat → 2^106 ≤ 2*m.toNat * (2*m.toNat) := fun h => by
    have := Nat.mul_le_mul (show 2^53 ≤ 2*m.toNat by omega) (show 2^53 ≤ 2*m.toNat by omega)
    rwa [show 2^53 * 2^53 = 2^106 from rfl] at this
  have part : 2*m.toNat * (2*m.toNat) ≤ t.p.toNat := by rw [ep]; exact Nat.le_add_right _ _
  have hg : t.g.toNat ≤ 1 := by omega
  -- The sum in units of `2^(2j)`.
  have sum : 4*S = (t.p.toNat * 2^(2*d.toNat) + t.rest.toNat) * (2^j)^2 := by
    have : t.p.toNat * 2^(2*d.toNat) + t.rest.toNat =
        2*m.toNat * (2*m.toNat) * 2^(2*d.toNat) + 2*n.toNat * (2*n.toNat) := by
      rw [ep, er, Nat.add_mul, Nat.add_assoc, Nat.mul_comm (_ / _), dm]
    rw [this, hS, hi, Nat.add_mul, Nat.mul_add, sQ, Nat.pow_add, Nat.pow_two, Nat.pow_two,
      Nat.pow_two, show 4 = 2*2 from rfl]
    congr 1 <;> ac_rfl
  have unit (w : Nat) : (w * 2^(i + t.g.toNat))^2 =
      (w * 2^t.g.toNat)^2 * (2^(2*d.toNat) * (2^j)^2) := by
    rw [hi, Nat.pow_add, Nat.pow_add, sQ, Nat.pow_two, Nat.pow_two, Nat.pow_two]
    ac_rfl
  have side (s : Nat) := compare (s := s) (p := t.p.toNat) hr hX
  have cut (y : Nat) : Above S (i + t.g.toNat) y ↔ (((2*y-1)*2^t.g.toNat)^2 < t.p.toNat ∨
      (((2*y-1)*2^t.g.toNat)^2 = t.p.toNat ∧ (t.rest.toNat ≠ 0 ∨ y % 2 = 0))) := by
    unfold Above
    rw [unit, sum, (side _).1, (side _).2]
    omega
  have small : t.g.toNat = 0 ∧ t.p.toNat < 2^108 ∨
      t.g.toNat = 1 ∧ 2^108 ≤ t.p.toNat ∧ t.p.toNat < 2^109 := by omega
  have up : 4*S < (2^54*2^(i + t.g.toNat))^2 := by
    have := side ((2^54*2^t.g.toNat)^2)
    rw [unit, sum]
    have big : t.p.toNat < (2^54*2^t.g.toNat)^2 := by
      rcases small with ⟨g, b⟩ | ⟨g, _, b⟩ <;> rw [g]
      · exact b
      · exact Nat.lt_trans b (by decide)
    omega
  refine ⟨hg, ⟨fun y y0 y1 => (above_iff hg y0 y1).trans (cut y.toNat).symm, ?_, ?_⟩, up, ?_⟩
  · rw [cut]
    left
    rcases small with ⟨g, b⟩ | ⟨g, a, b⟩ <;> rw [g]
    · change 1 < _; omega
    · change 4 < _; omega
  · have : (2^54*2^(i + t.g.toNat))^2 ≤ ((2*2^54-1)*2^(i + t.g.toNat))^2 :=
      sq_le.mpr (Nat.mul_le_mul_right _ (by decide))
    unfold Above
    omega
  · by_cases K0 : i + t.g.toNat = 0
    · exact .inl K0
    right
    have := side ((2^53*2^t.g.toNat)^2)
    rw [unit, sum]
    have big : (2^53*2^t.g.toNat)^2 ≤ t.p.toNat := by
      rcases small with ⟨g, b⟩ | ⟨g, a, b⟩ <;> rw [g]
      · change 2^106 ≤ _; omega
      · exact a
    omega

/-! The result for finite operands -/

/-- The code after the special cases, with the significands and exponents as arguments. -/
def main (a b m n i j : W64) : W64 :=
  let d := i - j
  cond (BitVec.ult 26#64 d || b == 0#64) a
    (let t := asif_m64_hypot_sum m n d
    let g := asif_m64_hypot_guess m n d t.g
    let r := cond (!((BitVec.ult g 0x40000000000000#64 && asif_m64_hypot_above t g != 0) &&
      !(asif_m64_hypot_above t (g + 1#64) != 0))) (asif_m64_hypot_search t) g
    let c := ((i + t.g) <<< 52) + r
    cond (BitVec.ult c 0x7ff0000000000000#64) c 0x7ff0000000000000#64)

theorem clamp (c : W64) : (cond (BitVec.ult c 0x7ff0000000000000#64) c
    0x7ff0000000000000#64).toNat = min c.toNat D.inf := by
  rw [show BitVec.ult c 0x7ff0000000000000#64 = decide (c.toNat < 0x7ff0000000000000) from
    BitVec.ult_eq_decide .., show D.inf = 0x7ff0000000000000 from rfl]
  by_cases l : c.toNat < 0x7ff0000000000000
  · rw [decide_eq_true l, Bool.cond_true]; omega
  · rw [decide_eq_false l, Bool.cond_false]
    change 0x7ff0000000000000 = _
    omega

theorem main_eq {a b m n i j : W64} (ha : a.toNat < D.inf) (le : b.toNat ≤ a.toNat)
    (hm : m.toNat = mant D.n a.toNat) (hi : i.toNat = shift D.n a.toNat)
    (hn : n.toNat = mant D.n b.toNat) (hj : j.toNat = shift D.n b.toNat) :
    (main a b m n i j).toNat =
      AsIf.Hypot.mag D (value D.n a.toNat ^ 2 + value D.n b.toNat ^ 2) := by
  obtain ⟨m1, i1, norm⟩ := part_bounds ha
  obtain ⟨n1, -, -⟩ := part_bounds (Nat.lt_of_le_of_lt le ha)
  have order : shift D.n b.toNat ≤ shift D.n a.toNat :=
    Nat.sub_le_sub_right (Nat.div_le_div_right le) 1
  have values := monotone D.nt le
  have hd : (i - j).toNat = i.toNat - j.toNat := by rw [BitVec.toNat_sub]; omega
  have b0 : (b == 0#64) = decide (b.toNat = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  unfold main
  dsimp only
  rw [show BitVec.ult 26#64 (i - j) = decide (26 < (i - j).toNat) from BitVec.ult_eq_decide .., b0,
    ← Bool.decide_or]
  by_cases far : 26 < (i - j).toNat ∨ b.toNat = 0
  · rw [decide_eq_true far, Bool.cond_true]
    refine (mag_far ha ?_).symm
    by_cases z : b.toNat = 0
    · left; rw [z]; simp [value]
    · right
      refine ⟨by omega, ?_⟩
      have e : 2^shift D.n a.toNat = 2^27 * 2^(shift D.n a.toNat - 27) := by
        rw [← Nat.pow_add]; congr 1; omega
      have p : 2^shift D.n b.toNat ≤ 2^(shift D.n a.toNat - 27) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Dyadic.fields, e]
      have := Nat.mul_le_mul (Nat.le_of_lt n1) p
      omega
  · rw [decide_eq_false far, Bool.cond_false]
    have a0 : 0 < value D.n a.toNat := Division.positive D.nt (by omega)
    rw [Dyadic.fields, Dyadic.fields] at values
    rw [Dyadic.fields] at a0
    have split : i.toNat = j.toNat + (i - j).toNat := by omega
    have le' : n.toNat ≤ m.toNat * 2^(i - j).toNat := by
      rw [← hm, ← hn, ← hi, ← hj, split, Nat.pow_add, Nat.mul_comm (2^j.toNat), ← Nat.mul_assoc]
        at values
      exact Nat.le_of_mul_le_mul_right values (Nat.two_pow_pos _)
    obtain ⟨g1, rad, up, lo⟩ := radicand (m := m) (n := n) (d := i - j) (i := i.toNat)
      (j := j.toNat) (by rw [hm]; exact Nat.pos_of_mul_pos_right a0) (by rw [hm]; exact m1)
      (by rw [hn]; exact n1) (by omega) split (by rw [hi, hm]; exact norm) le' rfl
    generalize asif_m64_hypot_guess m n (i - j) _ = guess
    generalize asif_m64_hypot_sum m n (i - j) = t at *
    have ch := choice_eq (BitVec.ult guess 0x40000000000000#64)
      (asif_m64_hypot_above t guess != 0) (asif_m64_hypot_above t (guess + 1#64) != 0)
      (asif_m64_hypot_search t) guess
    generalize cond _ (asif_m64_hypot_search t) guess = y at ch ⊢
    have right : Right ((m.toNat * 2^i.toNat)^2 + (n.toNat * 2^j.toNat)^2)
        (i.toNat + t.g.toNat) y.toNat := by
      rcases ch with e | ⟨e, a, b, c⟩
      · rw [e]; exact search_right rad
      · rw [e]; exact guess_right rad a b c
    have y1 := right.2.1
    have code : (((i + t.g) <<< 52) + y).toNat = (i.toNat + t.g.toNat)*2^52 + y.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
      omega
    rw [clamp, code, mag_code up lo right, Dyadic.fields, Dyadic.fields, hm, hn, hi, hj]

theorem finite_eq {x y : W64} (hx : Float64.finite x) (hy : Float64.finite y) :
    (as_if_hypot_cr x y).toNat = AsIf.Hypot.mag D
      (value D.n (x.toNat % D.sign) ^ 2 + value D.n (y.toNat % D.sign) ^ 2) := by
  have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have ey : (y &&& 0x7fffffffffffffff#64).toNat = y.toNat % D.sign := mag_eq y
  have hx : x.toNat % D.sign < D.inf := hx
  have hy : y.toNat % D.sign < D.inf := hy
  rw [← ex] at hx ⊢
  rw [← ey] at hy ⊢
  unfold as_if_hypot_cr
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u at *
  generalize y &&& 0x7fffffffffffffff#64 = v at *
  -- The larger magnitude comes first.
  obtain ⟨a, b, ea, eb, ha, le, sum⟩ : ∃ a b : W64, cond (BitVec.ult u v) v u = a ∧
      cond (BitVec.ult u v) u v = b ∧ a.toNat < D.inf ∧ b.toNat ≤ a.toNat ∧
      value D.n u.toNat ^ 2 + value D.n v.toNat ^ 2 =
        value D.n a.toNat ^ 2 + value D.n b.toNat ^ 2 := by
    rw [show BitVec.ult u v = decide (u.toNat < v.toNat) from BitVec.ult_eq_decide ..]
    by_cases c : u.toNat < v.toNat
    · rw [decide_eq_true c]
      exact ⟨v, u, rfl, rfl, hy, Nat.le_of_lt c, Nat.add_comm _ _⟩
    · rw [decide_eq_false c]
      exact ⟨u, v, rfl, rfl, hx, Nat.le_of_not_lt c, rfl⟩
  rw [ea, eb, sum]
  have below : BitVec.ule 0x7ff0000000000000#64 a = false := by
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
    exact Nat.not_le.mpr ha
  obtain ⟨m, i, em, vm, vi⟩ := parts a
  obtain ⟨n, j, en, vn, vj⟩ := parts b
  rw [below, Bool.cond_false, em, en]
  exact main_eq ha le vm vi vn vj

/-! Infinities and NaNs -/

theorem add_nan64 {x y : W64} (h : D.inf < x.toNat % D.sign ∨ D.inf < y.toNat % D.sign) :
    dadd x y = 0x7ff8000000000000#64 := by
  have big {z : W64} (h : D.inf < z.toNat % D.sign) : read D z.toNat = .nan := by
    unfold Fused.read
    dsimp only
    rw [ite_eq_left h]
  have e : (read D x.toNat).add .nearest (read D y.toNat) = .nan := by
    rcases h with h | h <;> rw [big h]
    · rfl
    · cases read D x.toNat <;> rfl
  change BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
    (((read D x.toNat).add .nearest (read D y.toNat)).scale D.q)) = _
  rw [e]
  rfl

theorem special_eq {x y : W64} (h : ¬ (Float64.finite x ∧ Float64.finite y)) :
    as_if_hypot_cr x y = if x.toNat % D.sign = D.inf ∨ y.toNat % D.sign = D.inf then
      0x7ff0000000000000#64 else 0x7ff8000000000000#64 := by
  have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have ey : (y &&& 0x7fffffffffffffff#64).toNat = y.toNat % D.sign := mag_eq y
  have h : ¬ (x.toNat % D.sign < D.inf ∧ y.toNat % D.sign < D.inf) := h
  have nan := add_nan64 (x := x) (y := y)
  rw [← ex, ← ey] at h nan ⊢
  unfold as_if_hypot_cr
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u at *
  generalize y &&& 0x7fffffffffffffff#64 = v at *
  have eq (w : W64) : (w == 0x7ff0000000000000#64) = decide (w.toNat = D.inf) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  have top (w : W64) : BitVec.ule 0x7ff0000000000000#64 w = decide (D.inf ≤ w.toNat) :=
    BitVec.ule_eq_decide ..
  rw [show BitVec.ult u v = decide (u.toNat < v.toNat) from BitVec.ult_eq_decide ..]
  by_cases c : u.toNat < v.toNat
  · rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, top, decide_eq_true (by omega),
      Bool.cond_true, eq, eq, ← Bool.decide_or]
    by_cases i : u.toNat = D.inf ∨ v.toNat = D.inf
    · rw [ite_eq_left i, decide_eq_true i.symm]; rfl
    · rw [ite_eq_right i, decide_eq_false (fun j => i j.symm)]; exact nan (by omega)
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, top, decide_eq_true (by omega),
      Bool.cond_true, eq, eq, ← Bool.decide_or]
    by_cases i : u.toNat = D.inf ∨ v.toNat = D.inf
    · rw [ite_eq_left i, decide_eq_true i]; rfl
    · rw [ite_eq_right i, decide_eq_false i]; exact nan (by omega)

/-- **Every pair of words**: the C function is the exact `Hypot.hypot` of binary64. An infinity
gives infinity also next to a NaN, and any other NaN gives `0x7ff8000000000000`. -/
theorem eq_hypot (x y : W64) : as_if_hypot_cr x y =
    BitVec.ofNat 64 (AsIf.Hypot.hypot D 0x7ff8000000000000 x.toNat y.toNat) := by
  unfold AsIf.Hypot.hypot
  dsimp only
  by_cases h : Float64.finite x ∧ Float64.finite y
  · have hx : x.toNat % D.sign < D.inf := h.1
    have hy : y.toNat % D.sign < D.inf := h.2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ← finite_eq h.1 h.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · have h' : ¬ (x.toNat % D.sign < D.inf ∧ y.toNat % D.sign < D.inf) := h
    rw [special_eq h]
    by_cases i : x.toNat % D.sign = D.inf ∨ y.toNat % D.sign = D.inf
    · rw [ite_eq_left i, ite_eq_left i]
      rfl
    · rw [ite_eq_right i, ite_eq_right i, ite_eq_left (by omega)]

end AsIf.Math64.Hypot
