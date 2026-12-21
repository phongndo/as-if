import AsIf.Optimizations.OnlineSoftmax
import AsIf.Float.Binary

/-!
One rounded downscale, including the subnormal seam. The exponent-only
map OnlineSoftmax.scaleDown is exact while the result remains normal.
Outside that range the significand must be rounded once.
-/

namespace AsIf.ScaleRNE
open Grid AsIf.Dyadic IEEE754 OnlineSoftmax

/-- Round m/(2b) to nearest, ties to even. This is the unsigned add then
shift used by the implementation when b is a power of two. -/
def biased (m b : Nat) := (m + (b-1) + (m / (2*b)) % 2) / (2*b)

theorem flat (f : Format) {i : Nat} (hi : i ≤ f.n + 1) :
    value f.n i = i := by
  have := f.precision
  by_cases h : i < f.n
  · simp [value, spacing, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  have eq : i = f.n * 1 + (i - f.n) := by omega
  rw [eq, value, spacing, Nat.mul_add_div f.nt, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show i - f.n < f.n by omega), Nat.div_eq_of_lt (by omega)]
  simp

theorem biased_cut (m b i : Nat) (hb : 0 < b) :
    i < biased m b ↔ Above (2*b*i) (2*b*(i+1)) i m := by
  have hp : 0 < 2*b := by omega
  unfold biased Above
  change (i+1 ≤ _ / (2*b)) ↔ _
  rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm (i+1), Nat.mul_succ]
  by_cases h : m / (2*b) = i
  · omega
  have l := (Nat.div_lt_iff_lt_mul hp (x := m) (y := i))
  have r : i+1 ≤ m / (2*b) ↔ (i+1)*(2*b) ≤ m := Nat.le_div_iff_mul_le hp
  rw [Nat.mul_comm (i+1), Nat.mul_succ] at r
  rw [Nat.mul_comm i] at l
  omega

/-- For a significand below 2n at least one bit is shifted out, so the
result lies in the first n+1 codes, where the grid has unit spacing. -/
theorem round_small (f : Format) (hf : f.n < f.inf)
    {m b : Nat} (hm : m < 2*f.n) (hb : 0 < b) :
    round f (2*b) m = biased m b := by
  have hp : 0 < 2*b := by omega
  have le : biased m b ≤ f.n := by
    apply Nat.le_of_not_gt
    change ¬ f.n < biased m b
    rw [biased_cut _ _ _ hb, Above, Nat.mul_succ]
    have l := Nat.mul_le_mul_right f.n (show 2 ≤ 2*b by omega)
    omega
  apply round_eq_of_bracket f hp (Nat.lt_of_le_of_lt le hf)
  · rw [flat f (i := biased m b - 1) (by omega), flat f (i := biased m b) (by omega)]
    by_cases h : biased m b = 0
    · exact Or.inl h
    have hc := (biased_cut m b (biased m b - 1) hb).mp (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hc
    exact Or.inr hc
  · rw [flat f (i := biased m b) (by omega), flat f (i := biased m b + 1) (by omega),
        ← biased_cut _ _ _ hb]
    omega

/-- Magnitude calculation on the exponent E, precision p+1, and raw
magnitude a. k = s - max(E-1,0) is the shift of the integer significand. -/
def down (f : Format) (p a s : Nat) : Nat :=
  if s = 0 then a
  else if s < a / f.n then a - s*f.n
  else
    let k := s - (a / f.n - 1)
    if p + 1 < k then 0
    else biased (mant f.n a) (2^(k-1))

/-- Single-rounding correctness including zero, a carry back to normal,
and all shifts beyond the precision. The code never needs a large shift. -/
theorem down_eq_round {f : Format} {p a s : Nat} (digits : f.n = 2^p)
    (hf : f.n < f.inf) (ha : a < f.inf) :
    down f p a s = round f (2^s) (value f.n a) := by
  unfold down
  split
  next h =>
    subst s
    have t := round_exact f (d := 1) (by decide) (Nat.le_of_lt ha)
    simpa using t.symm
  next hs =>
    split
    next h =>
      have hn : f.n + s*f.n ≤ a := by
        have := (Nat.le_div_iff_mul_le f.nt).mp (show s+1 ≤ a/f.n by omega)
        rw [Nat.succ_mul] at this
        omega
      rw [← value_sub_mul_n f.nt hn, Nat.mul_comm _ (2^s)]
      exact (round_exact f (Nat.pow_pos (by decide)) (by omega)).symm
    next h =>
      let t := a / f.n - 1
      let k := s - t
      have eq : s = k + t := by unfold k t; omega
      have hk : 0 < k := by unfold k t; omega
      have hm : mant f.n a < 2*f.n := by
        have := Nat.mod_lt a f.nt
        unfold mant
        split <;> omega
      have cancel : round f (2^s) (value f.n a) = round f (2^k) (mant f.n a) := by
        rw [eq, Nat.pow_add]
        exact roundMag_mul_cancel f .rn false (z := mant f.n a) (s := t)
      rw [cancel]
      dsimp only
      split
      next hlarge =>
        symm
        apply (Format.Binary.to_zero f (Nat.pow_pos (by decide)) _).mpr
        have l : 2^(p+2) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by unfold k t; omega)
        rw [Nat.pow_add, ← digits] at l
        omega
      next =>
        have he : 2^k = 2*2^(k-1) := by
          conv => lhs; rw [← Nat.sub_add_cancel hk]
          rw [Nat.pow_succ']
        rw [he, round_small f hf hm (Nat.pow_pos (by decide))]

private abbrev f := Format.binary32

/-- Magnitude and sign computed separately, including the sign of zero. -/
def word (a s : Nat) := f.pack (decide (f.sign ≤ a)) (down f 23 (a % f.sign) s)

/-- Equivalence to the IEEE model for any finite binary32 x and any
binary32 exponent operand representing a nonpositive integer (including
negative zero). The NaN policy is immaterial. No bound on s is needed. -/
theorem scalef_eq (nan : Nat) {a b s : Nat}
    (hword : a < 2*f.sign) (ha : a % f.sign < f.inf)
    (hneg : f.sign ≤ b) (hb : b % f.sign < f.inf)
    (he : value f.n (b % f.sign) = s * 2^f.q) :
    scalef f .rn nan a b = word a s := by
  have hd : 0 < 2^f.q := Nat.pow_pos (by decide)
  have hr : down f 23 (a % f.sign) s = round f (2^s) (value f.n (a % f.sign)) :=
    down_eq_round (by decide) (by decide) ha
  unfold scalef word
  simp only [Nat.not_lt.mpr (Nat.le_of_lt ha), Nat.not_lt.mpr (Nat.le_of_lt hb),
    Nat.ne_of_lt ha, Nat.ne_of_lt hb, or_self, ↓reduceIte, decide_eq_true hneg, he,
    Nat.mul_div_cancel _ hd, Nat.mul_mod_left, false_and]
  by_cases hz : a % f.sign = 0
  · have hrz : down f 23 (a % f.sign) s = 0 := by
      rw [hr, hz, (Format.Binary.to_zero f (Nat.pow_pos (by decide)) _)]
      simp [value]
    rw [ite_eq_left hz, hrz]
    have hid := scaleDown_zero f hword
    unfold scaleDown at hid
    simpa only [hz, Nat.zero_mul, Nat.sub_zero] using hid.symm
  rw [ite_eq_right hz]
  rw [show Int.neg (s : Int) = -(s : Int) from rfl]
  have hhi : ¬ (2*(f.q : Int)+64 < -(s : Int)) := by omega
  rw [ite_eq_right hhi]
  by_cases hlo : -(s : Int) < -(2 * (f.q : Int) + 64)
  · have hs : 362 < s := by change -(s : Int) < -(2 * (149 : Int) + 64) at hlo; omega
    have hbin : a % f.sign / f.n < 255 := (Nat.div_lt_iff_lt_mul f.nt).mpr ha
    have hzero : down f 23 (a % f.sign) s = 0 := by
      unfold down
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ite_eq_left (by omega)
    rw [ite_eq_left hlo, hzero]
    congr 1
    apply (Format.Binary.to_zero f (Nat.pow_pos (by decide)) _).mpr
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 2*f.q+64 by omega)
  simp only [hlo, ↓reduceIte, hr]
  cases s with
  | zero => simp [roundMag]
  | succ s =>
    have hneg' : ¬ 0 ≤ -((s+1 : Nat) : Int) := by omega
    rw [ite_eq_right hneg']
    simp only [Int.natAbs_neg, Int.natAbs_natCast, roundMag]


/-- Move d of the l+d exponent steps from a weight p to a reciprocal r.
The guard requires normal shifted factors. No normality assumption on
the rounded *product* is necessary. -/
theorem move_to_reciprocal (g : Format) (nan : Nat) {p r l d : Nat}
    (hp : p < g.inf) (hr : r < g.inf)
    (wp : g.n + (l+d)*g.n ≤ p) (wr : g.n + d*g.n ≤ r) :
    fmul g .rn nan (p - (l+d)*g.n) r =
    fmul g .rn nan (p - l*g.n) (r - d*g.n) := by
  rw [Nat.add_mul] at wp ⊢
  rw [← Nat.sub_sub]
  have w : g.n + d*g.n ≤ p - l*g.n := by omega
  rw [fmul_nonneg_rn g _ (by omega) hr, fmul_nonneg_rn g _ (by omega) (by omega)]
  congr 1
  calc
    _ = value g.n (p-l*g.n-d*g.n) * (value g.n (r-d*g.n) * 2^d) := by
      rw [value_sub_mul_n g.nt wr]
    _ = _ := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm, value_sub_mul_n g.nt w]

/-- Below the normal range on either side, moving that factor can
change even a normal output. All four results are rounded in the model. -/
theorem unsafe_transfer :
    let scalar := fun p r s => fmul f .rn 0x7fc00000 (down f 23 p s) r
    let moved := fun p r s => fmul f .rn 0x7fc00000 p (down f 23 r s)
    scalar 0x3fb4e849 0x3d7aee4d 122 = 0x00b1533e ∧
    moved  0x3fb4e849 0x3d7aee4d 122 = 0x00b1533d ∧
    scalar 0x3f72acd1 0x3d800000 126 = 0x00079566 ∧
    moved  0x3f72acd1 0x3d800000 126 = 0x00079567 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [fmul_nonneg_rn f _ (by decide) (by decide)]
    apply round_eq_of_bracket <;> (try unfold Above) <;> decide

end AsIf.ScaleRNE
