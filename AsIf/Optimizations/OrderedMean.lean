import AsIf.Float.Nearest

/-!
A nonnegative binary64 sum divided by a positive finite binary64 divisor,
then narrowed to binary32. Each operation rounds to nearest, ties to even.
Only the final binary32 word is observed. Distances between sum words are
differences of unsigned encodings, including +0 and +∞.
-/

namespace AsIf.Optimizations.OrderedMean
open Format Grid IEEE754

def mean (den a : Nat) : Nat :=
  f64ToF32Mode .rn (fdiv .binary64 .rn 0 a den)

/-- Both division and narrowing preserve the endpoints and round a fixed
positive scaling on the interior. A finite argument may overflow to +∞. -/
private theorem scaled_order (f g : Format) (op : Nat → Nat) (c : Nat)
    {d : Nat} (hd : 0 < d) (zero : op 0 = 0) (inf : op f.inf = g.inf)
    (finite : ∀ {x}, 0 < x → x < f.inf → op x = round g d (value f.n x * c))
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ f.inf) :
    op a ≤ op b ∧ op b ≤ g.inf := by
  have bound {x : Nat} (hx : x ≤ f.inf) : op x ≤ g.inf := by
    rcases Nat.eq_or_lt_of_le hx with rfl | hx
    · exact Nat.le_of_eq inf
    rcases Nat.eq_zero_or_pos x with rfl | hp
    · rw [zero]
      exact Nat.zero_le _
    rw [finite hp hx]
    exact (round_correct g hd _).1
  refine ⟨?_, bound hb⟩
  rcases Nat.eq_or_lt_of_le hb with rfl | hb
  · rw [inf]
    exact bound hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero]
    exact Nat.zero_le _
  rw [finite ha (Nat.lt_of_le_of_lt hab hb), finite (Nat.lt_of_lt_of_le ha hab) hb]
  exact round_mono g hd hd (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (monotone f.nt hab)))

private theorem div_order (f : Format) {den a b : Nat}
    (hd : 0 < den) (hd' : den < f.inf) (hab : a ≤ b) (hb : b ≤ f.inf) :
    fdiv f .rn 0 a den ≤ fdiv f .rn 0 b den ∧ fdiv f .rn 0 b den ≤ f.inf := by
  have hs := Nat.lt_trans hd' f.room
  apply scaled_order f f (fun x => fdiv f .rn 0 x den) (2 ^ f.q)
    (Division.positive f.nt hd) _ _ _ hab hb
  · simp [fdiv, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs, Nat.not_lt.mpr (Nat.le_of_lt hd'),
      Nat.ne_of_gt hd, Nat.ne_of_lt f.pos, Nat.ne_of_gt (Nat.lt_trans f.pos f.room), Format.pack]
  · simp [fdiv, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt f.room, Nat.not_le.mpr hs,
      Nat.not_le.mpr f.room, Nat.not_lt.mpr (Nat.le_of_lt hd'), Nat.ne_of_lt hd',
      Nat.ne_of_gt hd, Format.pack]
  · exact fun hp hf => fdiv_nonneg_rn f 0 hf hd' hp hd

private theorem narrow_order {a b : Nat} (hab : a ≤ b) (hb : b ≤ binary64.inf) :
    f64ToF32Mode .rn a ≤ f64ToF32Mode .rn b ∧ f64ToF32Mode .rn b ≤ binary32.inf := by
  apply scaled_order binary64 binary32 (f64ToF32Mode .rn) 1
    (Nat.pow_pos (n := binary64.q - binary32.q) (by decide : 0 < 2)) _ _ _ hab hb
  · simp [f64ToF32Mode, Nat.ne_of_lt binary64.pos, Nat.not_le.mpr
      (Nat.lt_trans binary64.pos binary64.room), Format.pack]
  · simp [f64ToF32Mode, Nat.mod_eq_of_lt binary64.room, Nat.not_le.mpr binary64.room,
      Format.pack]
  · intro x hp hf
    have hs := Nat.lt_trans hf binary64.room
    simp [f64ToF32Mode, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs,
      Nat.not_lt.mpr (Nat.le_of_lt hf), Nat.ne_of_lt hf, Nat.ne_of_gt hp, Format.pack, roundMag]

theorem mean_mono {den a b : Nat} (hd : 0 < den) (hd' : den < binary64.inf)
    (hab : a ≤ b) (hb : b ≤ binary64.inf) : mean den a ≤ mean den b := by
  have ⟨le, bound⟩ := div_order binary64 hd hd' hab hb
  exact (narrow_order le bound).1

theorem mean_bound {den a : Nat} (hd : 0 < den) (hd' : den < binary64.inf)
    (ha : a ≤ binary64.inf) : mean den a ≤ binary32.inf := by
  have ⟨le, bound⟩ := div_order binary64 hd hd' (Nat.le_refl _) ha
  exact (narrow_order le bound).2

/-- Equal outputs at the saturated endpoints certify the output of every
admissible serial sum. Natural subtraction clamps the lower endpoint at +0. -/
theorem endpoint {den s t d : Nat} (hd : 0 < den) (hd' : den < binary64.inf)
    (hs : s ≤ binary64.inf) (hst : s ≤ t + d) (hts : t ≤ s + d)
    (heq : mean den (t - d) = mean den (min (t + d) binary64.inf)) :
    mean den s = mean den (t - d) := by
  apply Nat.le_antisymm
  · rw [heq]
    exact mean_mono hd hd' (Nat.le_min.mpr ⟨hst, hs⟩) (Nat.min_le_right ..)
  · exact mean_mono hd hd' (Nat.sub_le_iff_le_add.mpr hts) hs

/-- Under the same certificate the speculative mean can be returned directly. -/
theorem agree {den s t d : Nat} (hd : 0 < den) (hd' : den < binary64.inf)
    (hs : s ≤ binary64.inf) (ht : t ≤ binary64.inf) (hst : s ≤ t + d) (hts : t ≤ s + d)
    (heq : mean den (t - d) = mean den (min (t + d) binary64.inf)) :
    mean den s = mean den t :=
  (endpoint hd hd' hs hst hts heq).trans
    (endpoint hd hd' ht (Nat.le_add_right t d) (Nat.le_add_right t d) heq).symm

/-- Convert a natural count to binary64 by rounding in units of the
least subnormal. The source is an unbounded integer. -/
def count (n : Nat) : Nat := round binary64 1 (n * 2 ^ binary64.q)

/-- Normalize into a 53-bit significand. At the inclusive upper bound,
the leading bit alone occupies the significand. -/
private theorem normalize_count {n : Nat} (hn : 0 < n) (hmax : n ≤ 2^53) :
    ∃ e m : Nat, e ≤ 53 ∧ 2^52 ≤ m ∧ m < 2 * 2^52 ∧ m * 2^e = n * 2^52 := by
  rcases Nat.eq_or_lt_of_le hmax with rfl | hlt
  · exact ⟨53, 2^52, by decide, by decide, by decide, Nat.mul_comm ..⟩
  have nz := Nat.ne_of_gt hn
  have he := (Nat.log2_lt nz).mpr hlt
  let r := 52 - n.log2
  have hr : n.log2 + r = 52 := Nat.add_sub_of_le (by omega)
  refine ⟨n.log2, n * 2^r, Nat.le_of_lt he, ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right (2^r) (Nat.log2_self_le nz)
    rwa [← Nat.pow_add, hr] at h
  · have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n))
      (Nat.pow_pos (n := r) (by decide : 0 < 2))
    rw [← Nat.pow_add, show n.log2 + 1 + r = 53 by omega] at h
    exact h
  · rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm r, hr]

set_option exponentiation.threshold 2048 in
/-- Every nonempty count through 2^53 is a valid divisor and converts
exactly, with the decoded value stated in binary64 subnormal units. -/
theorem count_exact {n : Nat} (hn : 0 < n) (hmax : n ≤ 2^53) :
    0 < count n ∧ count n < binary64.inf ∧ value binary64.n (count n) = n * 2 ^ binary64.q := by
  obtain ⟨e, m, he, lo, hi, eq⟩ := normalize_count hn hmax
  -- A normalized significand in units of 2⁻⁵² needs a shift of 1074 − 52
  -- to express its value in binary64 subnormal units.
  let x := 2^52 * (e + 1022) + m
  have hx : 0 < x ∧ x < binary64.inf := by
    change 0 < x ∧ x < 0x7ff0000000000000
    unfold x
    omega
  have hv : value binary64.n x = n * 2 ^ binary64.q := by
    unfold x
    rw [show binary64.q = 52 + 1022 by rfl, show binary64.n = 2^52 by rfl,
      (Dyadic.encoding (e := e + 1022) (by decide) hi (Or.inr lo)).1, Nat.pow_add,
      ← Nat.mul_assoc, eq, Nat.mul_assoc, ← Nat.pow_add]
  have hc : count n = x := by
    have h := round_exact binary64 (by decide : 0 < 1) (Nat.le_of_lt hx.2)
    rwa [Nat.one_mul, hv] at h
  rw [hc]
  exact ⟨hx.1, hx.2, hv⟩

end AsIf.Optimizations.OrderedMean
