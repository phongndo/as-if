import AsIf.Float.Hypot
import AsIf.Float.EFT

/-!
Exact elimination of `hypot(x, y)` and `hypot3(x, y, z)` in IEEE-754
ordered comparisons (`<`, `<=`, `>`, `>=`) on any binary `Format`.

1. **Bounding-box collapse**: for any finite positive `r`, `hypot(x, y) < r`
   holds iff `|x| < r ∧ |y| < r ∧ ¬ AboveSq f.n (X² + Y²) (r - 1)`.
   This simultaneously handles NaNs, ±Infs (including `hypot(±∞, NaN) = +∞`),
   negative signs, signed zeros, and out-of-range inputs with zero extra branches.
2. **2-FMA fast-path soundness**: for `|x| < r, |y| < r` in the non-overflowing
   range, `t = FMA(x, x, -cut_h)` and `d = FMA(y, y, t)` satisfy a sharp integer
   error bound against `4 * (X² + Y²) - midpoint4 f.n k`. Whenever `|d|` lies
   outside the tiny error band, the sign of `d` is provably exact.
3. **3D generalization**: exact bounding-box collapse and 3-FMA fast-path bound
   for `hypot3(x, y, z) < r`.
4. **Exact Sterbenz resolution for binary32 via binary64**: for any binary32
   inputs `|y| ≤ |x| < r`, `x²`, `y²`, and `m²` are all exact in binary64, and
   whenever `2 * x² ≥ m²`, `m² - x²` is exact in binary64 by Sterbenz's Lemma.
-/

namespace AsIf.HypotCompare
open Grid Format Fused Hypot EFT

/-- Ordered floating-point comparisons, shared from `AsIf.Ordered`. -/
abbrev ordLt := Ordered.ordLt
abbrev ordLe := Ordered.ordLe
abbrev ordGt := Ordered.ordGt
abbrev ordGe := Ordered.ordGe

theorem word_pos_finite (f : Format) {r : Nat} (hr : r < f.inf) :
    Ordered.word f r = Ordered.zero f + r := by
  have := Ordered.word_pack f false (Nat.le_of_lt hr)
  simpa [Format.pack, Ordered.signed] using this

/-! ### 1. Bounding-Box Collapse Theorems -/

/-- Exact bounding-box collapse for `hypot(x, y) < r` with finite positive `r`.
Covers ALL bit patterns `x, y` including ±∞, NaNs, signed zeros, and subnormals. -/
theorem hypot_lt_iff {f : Format} {nan r : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (x y : Nat) :
    ordLt f (hypot f nan x y) r = true ↔
      x % f.sign < r ∧ y % f.sign < r ∧
        ¬ AboveSq f.n (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) (r - 1) := by
  simp only [ordLt, Ordered.ordLt, decide_eq_true_eq, word_hypot hn, word_pos_finite f hr]
  generalize x % f.sign = a
  generalize y % f.sign = b
  have hzero : 0 < Ordered.zero f := by unfold Ordered.zero; omega
  have htop : Ordered.top f = Ordered.zero f + f.inf := by
    unfold Ordered.top Ordered.zero; omega
  split
  · constructor <;> (intro h; omega)
  split
  · constructor <;> (intro h; omega)
  · rename_i hnotinf hnotnan
    have ha_fin : a < f.inf := by omega
    have hb_fin : b < f.inf := by omega
    have ⟨_, ck⟩ := mag_correct f (value f.n a ^ 2 + value f.n b ^ 2)
    have hlt_iff : mag f (value f.n a ^ 2 + value f.n b ^ 2) < r ↔
        ¬ AboveSq f.n (value f.n a ^ 2 + value f.n b ^ 2) (r - 1) := by
      have h := ck (r - 1) (by omega)
      exact ⟨fun hm ha => by have := h.mpr ha; omega,
        fun hna => Nat.lt_of_not_ge fun hge => hna (h.mp (by omega))⟩
    constructor
    · intro ⟨_, hlt⟩
      have hm_lt : mag f (value f.n a ^ 2 + value f.n b ^ 2) < r := by omega
      have ha_le : a ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2) :=
        mag_ge_of_sq_le f (Nat.le_of_lt ha_fin) (Nat.le_add_right _ _)
      have hb_le : b ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2) :=
        mag_ge_of_sq_le f (Nat.le_of_lt hb_fin) (Nat.le_add_left _ _)
      exact ⟨by omega, by omega, hlt_iff.mp hm_lt⟩
    · intro ⟨_, _, hna⟩
      have hm_lt : mag f (value f.n a ^ 2 + value f.n b ^ 2) < r := hlt_iff.mpr hna
      omega

/-- Exact bounding-box collapse for `hypot(x, y) ≤ r` with finite nonnegative `r`. -/
theorem hypot_le_iff {f : Format} {nan r : Nat}
    (hn : f.inf < nan % f.sign) (hr : r < f.inf) (x y : Nat) :
    ordLe f (hypot f nan x y) r = true ↔
      x % f.sign ≤ r ∧ y % f.sign ≤ r ∧
        ¬ AboveSq f.n (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) r := by
  simp only [ordLe, Ordered.ordLe, decide_eq_true_eq, word_hypot hn, word_pos_finite f hr]
  generalize x % f.sign = a
  generalize y % f.sign = b
  have hzero : 0 < Ordered.zero f := by unfold Ordered.zero; omega
  have htop : Ordered.top f = Ordered.zero f + f.inf := by
    unfold Ordered.top Ordered.zero; omega
  split
  · constructor <;> (intro h; omega)
  split
  · constructor <;> (intro h; omega)
  · rename_i hnotinf hnotnan
    have ha_fin : a < f.inf := by omega
    have hb_fin : b < f.inf := by omega
    have ⟨_, ck⟩ := mag_correct f (value f.n a ^ 2 + value f.n b ^ 2)
    have hle_iff : mag f (value f.n a ^ 2 + value f.n b ^ 2) ≤ r ↔
        ¬ AboveSq f.n (value f.n a ^ 2 + value f.n b ^ 2) r := by
      have h := ck r hr
      exact ⟨fun hm ha => by have := h.mpr ha; omega,
        fun hna => Nat.le_of_not_gt fun hgt => hna (h.mp hgt)⟩
    constructor
    · intro ⟨_, hle⟩
      have hm_le : mag f (value f.n a ^ 2 + value f.n b ^ 2) ≤ r := by omega
      have ha_le : a ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2) :=
        mag_ge_of_sq_le f (Nat.le_of_lt ha_fin) (Nat.le_add_right _ _)
      have hb_le : b ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2) :=
        mag_ge_of_sq_le f (Nat.le_of_lt hb_fin) (Nat.le_add_left _ _)
      exact ⟨by omega, by omega, hle_iff.mp hm_le⟩
    · intro ⟨_, _, hna⟩
      have hm_le : mag f (value f.n a ^ 2 + value f.n b ^ 2) ≤ r := hle_iff.mpr hna
      omega

/-- Exact characterization of `hypot(x, y) > r` for finite nonnegative `r`.
Note that `hypot(±∞, NaN) = +∞ > r` is TRUE, whereas `hypot(NaN, finite) > r` is FALSE. -/
theorem hypot_gt_iff {f : Format} {nan r : Nat}
    (hn : f.inf < nan % f.sign) (hr : r < f.inf) (x y : Nat) :
    ordGt f (hypot f nan x y) r = true ↔
      (x % f.sign = f.inf ∨ y % f.sign = f.inf) ∨
      (x % f.sign < f.inf ∧ y % f.sign < f.inf ∧
        (r < x % f.sign ∨ r < y % f.sign ∨
          AboveSq f.n (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) r)) := by
  simp only [ordGt, Ordered.ordGt, Ordered.ordLt, decide_eq_true_eq, word_hypot hn, word_pos_finite f hr]
  generalize x % f.sign = a
  generalize y % f.sign = b
  have hzero : 0 < Ordered.zero f := by unfold Ordered.zero; omega
  have htop : Ordered.top f = Ordered.zero f + f.inf := by
    unfold Ordered.top Ordered.zero; omega
  split
  · rename_i hinf
    exact ⟨fun _ => Or.inl hinf, fun _ => ⟨by omega, by omega⟩⟩
  split
  · rename_i hnotinf hnan
    constructor
    · intro h; omega
    · intro h
      rcases h with h1 | ⟨h2, h3, _⟩ <;> omega
  · rename_i hnotinf hnotnan
    have ha_fin : a < f.inf := by omega
    have hb_fin : b < f.inf := by omega
    have ⟨_, ck⟩ := mag_correct f (value f.n a ^ 2 + value f.n b ^ 2)
    have hgt_iff : r < mag f (value f.n a ^ 2 + value f.n b ^ 2) ↔
        AboveSq f.n (value f.n a ^ 2 + value f.n b ^ 2) r := ck r hr
    constructor
    · intro ⟨_, hlt⟩
      exact Or.inr ⟨ha_fin, hb_fin, Or.inr (Or.inr (hgt_iff.mp (by omega)))⟩
    · intro h
      rcases h with h1 | ⟨_, _, h2⟩
      · omega
      · refine ⟨by omega, ?_⟩
        have hm_gt : r < mag f (value f.n a ^ 2 + value f.n b ^ 2) := by
          rcases h2 with ha_gt | hb_gt | habove
          · have := mag_ge_of_sq_le f (Nat.le_of_lt ha_fin) (Nat.le_add_right (value f.n a ^ 2) (value f.n b ^ 2))
            omega
          · have := mag_ge_of_sq_le f (Nat.le_of_lt hb_fin) (Nat.le_add_left (value f.n b ^ 2) (value f.n a ^ 2))
            omega
          · exact hgt_iff.mpr habove
        omega

/-- Exact characterization of `hypot(x, y) ≥ r` for finite positive `r`. -/
theorem hypot_ge_iff {f : Format} {nan r : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (x y : Nat) :
    ordGe f (hypot f nan x y) r = true ↔
      (x % f.sign = f.inf ∨ y % f.sign = f.inf) ∨
      (x % f.sign < f.inf ∧ y % f.sign < f.inf ∧
        (r ≤ x % f.sign ∨ r ≤ y % f.sign ∨
          AboveSq f.n (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) (r - 1))) := by
  simp only [ordGe, Ordered.ordGe, Ordered.ordLe, decide_eq_true_eq, word_hypot hn, word_pos_finite f hr]
  generalize x % f.sign = a
  generalize y % f.sign = b
  have hzero : 0 < Ordered.zero f := by unfold Ordered.zero; omega
  have htop : Ordered.top f = Ordered.zero f + f.inf := by
    unfold Ordered.top Ordered.zero; omega
  split
  · rename_i hinf
    exact ⟨fun _ => Or.inl hinf, fun _ => ⟨by omega, by omega⟩⟩
  split
  · rename_i hnotinf hnan
    constructor
    · intro h; omega
    · intro h
      rcases h with h1 | ⟨h2, h3, _⟩ <;> omega
  · rename_i hnotinf hnotnan
    have ha_fin : a < f.inf := by omega
    have hb_fin : b < f.inf := by omega
    have ⟨_, ck⟩ := mag_correct f (value f.n a ^ 2 + value f.n b ^ 2)
    have hge_iff : r ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2) ↔
        AboveSq f.n (value f.n a ^ 2 + value f.n b ^ 2) (r - 1) := by
      have h := ck (r - 1) (by omega)
      exact ⟨fun hm => h.mp (by omega), fun hm => by have := h.mpr hm; omega⟩
    constructor
    · intro ⟨_, hle⟩
      exact Or.inr ⟨ha_fin, hb_fin, Or.inr (Or.inr (hge_iff.mp (by omega)))⟩
    · intro h
      rcases h with h1 | ⟨_, _, h2⟩
      · omega
      · refine ⟨by omega, ?_⟩
        have hm_ge : r ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2) := by
          rcases h2 with ha_ge | hb_ge | habove
          · have := mag_ge_of_sq_le f (Nat.le_of_lt ha_fin) (Nat.le_add_right (value f.n a ^ 2) (value f.n b ^ 2))
            omega
          · have := mag_ge_of_sq_le f (Nat.le_of_lt hb_fin) (Nat.le_add_left (value f.n b ^ 2) (value f.n a ^ 2))
            omega
          · exact hge_iff.mpr habove
        omega

/-- Exact 3D bounding-box collapse for `hypot3(x, y, z) < r`. -/
theorem hypot3_lt_iff {f : Format} {nan r : Nat}
    (hn : f.inf < nan % f.sign) (hr0 : 0 < r) (hr : r < f.inf) (x y z : Nat) :
    ordLt f (hypot3 f nan x y z) r = true ↔
      x % f.sign < r ∧ y % f.sign < r ∧ z % f.sign < r ∧
        ¬ AboveSq f.n (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2 +
            value f.n (z % f.sign) ^ 2) (r - 1) := by
  simp only [ordLt, Ordered.ordLt, decide_eq_true_eq, word_hypot3 hn, word_pos_finite f hr]
  generalize x % f.sign = a
  generalize y % f.sign = b
  generalize z % f.sign = c
  have hzero : 0 < Ordered.zero f := by unfold Ordered.zero; omega
  have htop : Ordered.top f = Ordered.zero f + f.inf := by
    unfold Ordered.top Ordered.zero; omega
  split
  · constructor <;> (intro h; omega)
  split
  · constructor <;> (intro h; omega)
  · rename_i hnotinf hnotnan
    have ha_fin : a < f.inf := by omega
    have hb_fin : b < f.inf := by omega
    have hc_fin : c < f.inf := by omega
    have ⟨_, ck⟩ := mag_correct f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2)
    have hlt_iff : mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) < r ↔
        ¬ AboveSq f.n (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) (r - 1) := by
      have h := ck (r - 1) (by omega)
      exact ⟨fun hm ha => by have := h.mpr ha; omega,
        fun hna => Nat.lt_of_not_ge fun hge => hna (h.mp (by omega))⟩
    constructor
    · intro ⟨_, hlt⟩
      have hm_lt : mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) < r := by omega
      have ha_le : a ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) :=
        mag_ge_of_sq_le f (Nat.le_of_lt ha_fin) (by omega)
      have hb_le : b ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) :=
        mag_ge_of_sq_le f (Nat.le_of_lt hb_fin) (by omega)
      have hc_le : c ≤ mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) :=
        mag_ge_of_sq_le f (Nat.le_of_lt hc_fin) (by omega)
      exact ⟨by omega, by omega, by omega, hlt_iff.mp hm_lt⟩
    · intro ⟨_, _, _, hna⟩
      have hm_lt : mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) < r := hlt_iff.mpr hna
      omega

/-! ### 2. 2-FMA Fast-Path Soundness Theorem -/

private theorem signedVal_sq (f : Format) (w : Nat) :
    signedVal f w * signedVal f w = ↑(value f.n (w % f.sign) ^ 2) := by
  unfold signedVal
  split
  · rw [Int.neg_mul_neg, ← Int.natCast_mul, Nat.pow_two]
  · rw [← Int.natCast_mul, Nat.pow_two]

/-- Exact integer error bound of the 2-FMA residual:
given finite `x, y`, a positive cut approximation `cut < f.inf` with
`|4 * 2^q * value(cut) - midpoint4(k)| ≤ δ_c`, and finite FMA outputs
`t = FMA(x, x, -cut)` and `d = FMA(y, y, t)`, the distance between
`4 * 2^q * signedVal(d)` and `4 * (X² + Y²) - midpoint4(k)` is at most
`δ_c + 2 * 2^q * (spacing(|t|) + spacing(|d|))`. -/
theorem fma2_residual_error {f : Format} {nan x y cut k δc : Nat}
    (hn : nan < 2 * f.sign)
    (hx : x < 2 * f.sign) (hy : y < 2 * f.sign)
    (hfx : x % f.sign < f.inf) (hfy : y % f.sign < f.inf) (hfc : cut < f.inf)
    (hcut : Int.natAbs (↑(4 * 2 ^ f.q * value f.n cut) - ↑(midpoint4 f.n k)) ≤ δc)
    (ht_fin : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign < f.inf)
    (hd_fin : Fused.fma f .nearest nan (read f y) (read f y)
        (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign < f.inf) :
    let t := Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut))
    let d := Fused.fma f .nearest nan (read f y) (read f y) (read f t)
    Int.natAbs (↑(4 * 2 ^ f.q : Nat) * signedVal f d -
        (↑(4 * (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) : Nat) - ↑(midpoint4 f.n k))) ≤
      δc + 2 * 2 ^ f.q * (spacing f.n (t % f.sign) + spacing f.n (d % f.sign)) := by
  dsimp only
  have hcut_room : cut < f.sign := Nat.lt_trans hfc f.room
  have hnc_lt : f.pack true cut < 2 * f.sign := by
    have := f.room; simp only [Format.pack, ↓reduceIte]; omega
  have hnc_fin : f.pack true cut % f.sign < f.inf := by
    rw [(Format.packed true hcut_room).1]; exact hfc
  have ht_lt : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) < 2 * f.sign :=
    Fused.write_bound hn .nearest _
  have h1 := fma_nearest_error f hx hx hnc_lt hfx hfx hnc_fin ht_fin
  have h2 := fma_nearest_error f hy hy ht_lt hfy hfy ht_fin hd_fin
  dsimp only at h1 h2
  have hnc_val : signedVal f (f.pack true cut) = -↑(value f.n cut) := by
    rw [signedVal_pack f true hcut_room]; rfl
  rw [signedVal_sq f x, hnc_val] at h1
  rw [signedVal_sq f y] at h2
  generalize Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) = t at h1 h2 ⊢
  generalize Fused.fma f .nearest nan (read f y) (read f y) (read f t) = d at h2 ⊢
  have hmul : (↑(4 * 2 ^ f.q : Nat) : Int) * signedVal f d -
      (↑(4 * (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) : Nat) - ↑(midpoint4 f.n k)) =
      4 * (↑(2 ^ f.q : Nat) * signedVal f d - (↑(value f.n (y % f.sign) ^ 2) + signedVal f t * ↑(2 ^ f.q : Nat))) +
      4 * (↑(2 ^ f.q : Nat) * signedVal f t - (↑(value f.n (x % f.sign) ^ 2) + (-↑(value f.n cut)) * ↑(2 ^ f.q : Nat))) -
      (↑(4 * 2 ^ f.q * value f.n cut) - ↑(midpoint4 f.n k)) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.neg_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have hc1 : (4 : Int) * (signedVal f t * ↑(2 ^ f.q : Nat)) = (4 : Int) * (↑(2 ^ f.q : Nat) * signedVal f t) := by
      rw [Int.mul_comm (signedVal f t)]
    have hc2 : (4 : Int) * (↑(value f.n cut) * ↑(2 ^ f.q : Nat)) = (4 : Int) * (↑(2 ^ f.q : Nat) * ↑(value f.n cut)) := by
      rw [Int.mul_comm (↑(value f.n cut))]
    omega
  rw [hmul, Nat.mul_add, Nat.mul_assoc 2, Nat.mul_assoc 2]
  generalize ↑(2 ^ f.q : Nat) * signedVal f d - (↑(value f.n (y % f.sign) ^ 2) + signedVal f t * ↑(2 ^ f.q : Nat)) = e2 at h2 ⊢
  generalize ↑(2 ^ f.q : Nat) * signedVal f t - (↑(value f.n (x % f.sign) ^ 2) + (-↑(value f.n cut)) * ↑(2 ^ f.q : Nat)) = e1 at h1 ⊢
  generalize (↑(4 * 2 ^ f.q * value f.n cut) : Int) - ↑(midpoint4 f.n k) = ec at hcut ⊢
  omega

/-- Fast-path decision soundness for `hypot(x, y) < r` (and `≤ r`):
whenever the 2-FMA output `d` lies outside the proved error band
`4 * 2^q * |d| > δc + 2 * 2^q * (spacing(|t|) + spacing(|d|))`,
its sign bit (`d ≥ f.sign`) EXACTLY determines `¬ AboveSq f.n (X² + Y²) k`. -/
theorem fma2_fast_path_decides {f : Format} {nan x y cut k δc : Nat}
    (hn : nan < 2 * f.sign)
    (hx : x < 2 * f.sign) (hy : y < 2 * f.sign)
    (hfx : x % f.sign < f.inf) (hfy : y % f.sign < f.inf) (hfc : cut < f.inf)
    (hcut : Int.natAbs (↑(4 * 2 ^ f.q * value f.n cut) - ↑(midpoint4 f.n k)) ≤ δc)
    (ht_fin : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign < f.inf)
    (hd_fin : Fused.fma f .nearest nan (read f y) (read f y)
        (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign < f.inf)
    (hclear : δc + 2 * 2 ^ f.q * (spacing f.n (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign) +
        spacing f.n (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign)) <
      4 * 2 ^ f.q * value f.n (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign)) :
    let t := Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut))
    let d := Fused.fma f .nearest nan (read f y) (read f y) (read f t)
    (¬ AboveSq f.n (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) k) ↔ f.sign ≤ d := by
  dsimp only
  have herr := fma2_residual_error hn hx hy hfx hfy hfc hcut ht_fin hd_fin
  dsimp only at herr
  generalize Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) = t at herr hclear ⊢
  generalize Fused.fma f .nearest nan (read f y) (read f y) (read f t) = d at herr hclear ⊢
  unfold signedVal at herr
  by_cases hneg : f.sign ≤ d
  · simp only [hneg, ↓reduceIte] at herr
    have hlt : 4 * (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) < midpoint4 f.n k := by
      have : (↑(4 * 2 ^ f.q : Nat) : Int) * -↑(value f.n (d % f.sign)) =
          -↑(4 * 2 ^ f.q * value f.n (d % f.sign)) := by
        rw [Int.mul_neg, ← Int.natCast_mul]
      rw [this] at herr
      omega
    exact ⟨fun _ => hneg, fun _ => by unfold AboveSq; omega⟩
  · simp only [hneg, ↓reduceIte] at herr
    have hgt : midpoint4 f.n k < 4 * (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2) := by
      have : (↑(4 * 2 ^ f.q : Nat) : Int) * ↑(value f.n (d % f.sign)) =
          ↑(4 * 2 ^ f.q * value f.n (d % f.sign)) := by
        rw [← Int.natCast_mul]
      rw [this] at herr
      omega
    exact ⟨fun hna => absurd (Or.inl hgt) hna, fun h => absurd h hneg⟩

/-! ### 3. 3D 3-FMA Fast-Path Soundness Theorem -/

/-- Exact integer error bound of the 3-FMA residual for `hypot3(x, y, z) < r`:
`t1 = FMA(x, x, -cut)`, `t2 = FMA(y, y, t1)`, `d = FMA(z, z, t2)`. -/
theorem fma3_residual_error {f : Format} {nan x y z cut k δc : Nat}
    (hn : nan < 2 * f.sign)
    (hx : x < 2 * f.sign) (hy : y < 2 * f.sign) (hz : z < 2 * f.sign)
    (hfx : x % f.sign < f.inf) (hfy : y % f.sign < f.inf) (hfz : z % f.sign < f.inf)
    (hfc : cut < f.inf)
    (hcut : Int.natAbs (↑(4 * 2 ^ f.q * value f.n cut) - ↑(midpoint4 f.n k)) ≤ δc)
    (ht1_fin : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign < f.inf)
    (ht2_fin : Fused.fma f .nearest nan (read f y) (read f y)
        (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign < f.inf)
    (hd_fin : Fused.fma f .nearest nan (read f z) (read f z)
        (read f (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))))) % f.sign < f.inf) :
    let t1 := Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut))
    let t2 := Fused.fma f .nearest nan (read f y) (read f y) (read f t1)
    let d := Fused.fma f .nearest nan (read f z) (read f z) (read f t2)
    Int.natAbs (↑(4 * 2 ^ f.q : Nat) * signedVal f d -
        (↑(4 * (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2 +
            value f.n (z % f.sign) ^ 2) : Nat) - ↑(midpoint4 f.n k))) ≤
      δc + 2 * 2 ^ f.q * (spacing f.n (t1 % f.sign) + spacing f.n (t2 % f.sign) +
        spacing f.n (d % f.sign)) := by
  dsimp only
  have hcut_room : cut < f.sign := Nat.lt_trans hfc f.room
  have hnc_lt : f.pack true cut < 2 * f.sign := by
    have := f.room; simp only [Format.pack, ↓reduceIte]; omega
  have hnc_fin : f.pack true cut % f.sign < f.inf := by
    rw [(Format.packed true hcut_room).1]; exact hfc
  have ht1_lt : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) < 2 * f.sign :=
    Fused.write_bound hn .nearest _
  have ht2_lt : Fused.fma f .nearest nan (read f y) (read f y)
      (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) < 2 * f.sign :=
    Fused.write_bound hn .nearest _
  have h1 := fma_nearest_error f hx hx hnc_lt hfx hfx hnc_fin ht1_fin
  have h2 := fma_nearest_error f hy hy ht1_lt hfy hfy ht1_fin ht2_fin
  have h3 := fma_nearest_error f hz hz ht2_lt hfz hfz ht2_fin hd_fin
  dsimp only at h1 h2 h3
  have hnc_val : signedVal f (f.pack true cut) = -↑(value f.n cut) := by
    rw [signedVal_pack f true hcut_room]; rfl
  rw [signedVal_sq f x, hnc_val] at h1
  rw [signedVal_sq f y] at h2
  rw [signedVal_sq f z] at h3
  generalize Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) = t1 at h1 h2 h3 ⊢
  generalize Fused.fma f .nearest nan (read f y) (read f y) (read f t1) = t2 at h2 h3 ⊢
  generalize Fused.fma f .nearest nan (read f z) (read f z) (read f t2) = d at h3 ⊢
  have hmul : (↑(4 * 2 ^ f.q : Nat) : Int) * signedVal f d -
      (↑(4 * (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2 +
          value f.n (z % f.sign) ^ 2) : Nat) - ↑(midpoint4 f.n k)) =
      4 * (↑(2 ^ f.q : Nat) * signedVal f d - (↑(value f.n (z % f.sign) ^ 2) + signedVal f t2 * ↑(2 ^ f.q : Nat))) +
      4 * (↑(2 ^ f.q : Nat) * signedVal f t2 - (↑(value f.n (y % f.sign) ^ 2) + signedVal f t1 * ↑(2 ^ f.q : Nat))) +
      4 * (↑(2 ^ f.q : Nat) * signedVal f t1 - (↑(value f.n (x % f.sign) ^ 2) + (-↑(value f.n cut)) * ↑(2 ^ f.q : Nat))) -
      (↑(4 * 2 ^ f.q * value f.n cut) - ↑(midpoint4 f.n k)) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.neg_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have hc1 : (4 : Int) * (signedVal f t1 * ↑(2 ^ f.q : Nat)) = (4 : Int) * (↑(2 ^ f.q : Nat) * signedVal f t1) := by
      rw [Int.mul_comm (signedVal f t1)]
    have hc2 : (4 : Int) * (signedVal f t2 * ↑(2 ^ f.q : Nat)) = (4 : Int) * (↑(2 ^ f.q : Nat) * signedVal f t2) := by
      rw [Int.mul_comm (signedVal f t2)]
    have hc3 : (4 : Int) * (↑(value f.n cut) * ↑(2 ^ f.q : Nat)) = (4 : Int) * (↑(2 ^ f.q : Nat) * ↑(value f.n cut)) := by
      rw [Int.mul_comm (↑(value f.n cut))]
    omega
  rw [hmul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc 2]
  generalize ↑(2 ^ f.q : Nat) * signedVal f d - (↑(value f.n (z % f.sign) ^ 2) + signedVal f t2 * ↑(2 ^ f.q : Nat)) = e3 at h3 ⊢
  generalize ↑(2 ^ f.q : Nat) * signedVal f t2 - (↑(value f.n (y % f.sign) ^ 2) + signedVal f t1 * ↑(2 ^ f.q : Nat)) = e2 at h2 ⊢
  generalize ↑(2 ^ f.q : Nat) * signedVal f t1 - (↑(value f.n (x % f.sign) ^ 2) + (-↑(value f.n cut)) * ↑(2 ^ f.q : Nat)) = e1 at h1 ⊢
  generalize (↑(4 * 2 ^ f.q * value f.n cut) : Int) - ↑(midpoint4 f.n k) = ec at hcut ⊢
  omega

/-! ### 4. Exact Binary64 Sterbenz Resolution for Binary32 -/

/-- Exact resolution of `AboveSq` for binary32 inputs `b ≤ a < r` using ONLY
exact binary64 squares and one Sterbenz subtraction `m² - x²`:
- If `2 * X² < m²`, then `X² + Y² ≤ 2 * X² < m²`, so `¬ AboveSq`.
- If `m² ≤ 2 * X²`, then since `X ≤ value(r - 1) < m`, we have `m² / 2 ≤ X² < m²`,
  so `m² - X²` is exact in binary64 by Sterbenz's Lemma whenever `X²` and `m²`
  are exact in binary64! -/
theorem sterbenz_split {n a b r : Nat} (hn : 0 < n) (hba : b ≤ a) (har : a < r) :
    let X := value n a
    let Y := value n b
    let M4 := midpoint4 n (r - 1)
    4 * (X ^ 2) < M4 ∧
    (8 * (X ^ 2) < M4 → ¬ AboveSq n (X ^ 2 + Y ^ 2) (r - 1)) ∧
    (M4 ≤ 8 * (X ^ 2) → M4 ≤ 2 * (4 * (X ^ 2)) ∧ 4 * (X ^ 2) ≤ 2 * M4) := by
  dsimp only
  have hXle : value n a ≤ value n (r - 1) := by
    rcases Nat.eq_or_lt_of_le (show a ≤ r - 1 by omega) with eq | lt
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (increasing hn lt)
  have hYle : value n b ≤ value n a := by
    rcases Nat.eq_or_lt_of_le hba with eq | lt
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (increasing hn lt)
  have hinc : value n (r - 1) < value n r := increasing hn (by omega)
  have h2X : 2 * value n a < value n (r - 1) + value n r := by omega
  have hX4 : 4 * (value n a ^ 2) < midpoint4 n (r - 1) := by
    unfold midpoint4
    rw [Nat.sub_add_cancel (by omega)]
    have hsq := Nat.mul_lt_mul_of_lt_of_lt h2X h2X
    have hlhs : 2 * value n a * (2 * value n a) = 4 * (value n a ^ 2) := by
      rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (value n a) 2, ← Nat.mul_assoc]
    simpa [Nat.pow_two, hlhs] using hsq
  have hYsq : value n b ^ 2 ≤ value n a ^ 2 := by
    simpa [Nat.pow_two] using Nat.mul_le_mul hYle hYle
  refine ⟨hX4, ?_, ?_⟩
  · intro hsmall
    unfold AboveSq
    omega
  · intro hbig
    omega

/-! ### 5. Uniform Single-Constant Guard & Automatic Finiteness -/

/-- Monotonicity of `value` with respect to `≤`. -/
private theorem value_le {n i j : Nat} (hn : 0 < n) (h : i ≤ j) : value n i ≤ value n j := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (increasing hn lt)

/-- Automatic finiteness and uniform `x, y`-independent error band `eps` for
the 2-FMA fast path, given any cut approximation `cut ≤ cap` whose distance to
the exact squared midpoint is at most `2 * 2^q * spacing(cut)` (satisfied by
both `cut = round(...)` and `cut = r²`). Every pair `(x, y)` inside `|x| < r ∧ |y| < r`
yields finite `t, d` and an exact decision whenever `eps < |d|`. -/
theorem fma2_uniform_guard_of_bound {f : Format} {nan r cut cap dcap eps : Nat}
    (hn_nan : f.inf < nan % f.sign) (hn_lt : nan < 2 * f.sign)
    (hr0 : 0 < r) (hr : r < f.inf)
    (hcut_err : Int.natAbs (↑(4 * 2 ^ f.q * value f.n cut) - ↑(midpoint4 f.n (r - 1))) ≤
      2 * 2 ^ f.q * spacing f.n cut)
    (hcut_le : cut ≤ cap) (hcap : cap < f.inf) (hdcap : dcap < f.inf)
    (hx_bound : value f.n (r - 1) ^ 2 ≤ 2 ^ f.q * value f.n cap)
    (hd_bound : value f.n (r - 1) ^ 2 + 2 ^ f.q * value f.n cap ≤ 2 ^ f.q * value f.n dcap)
    (heps_bound : 2 * spacing f.n cap + spacing f.n dcap ≤ 2 * value f.n eps)
    {x y : Nat} (hx : x < 2 * f.sign) (hy : y < 2 * f.sign)
    (hxr : x % f.sign < r) (hyr : y % f.sign < r) :
    let t := Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut))
    let d := Fused.fma f .nearest nan (read f y) (read f y) (read f t)
    t % f.sign ≤ cap ∧ d % f.sign ≤ dcap ∧
    (eps < d % f.sign → (ordLt f (hypot f nan x y) r = true ↔ f.sign ≤ d)) := by
  dsimp only
  have hposq : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  have hfc : cut < f.inf := Nat.lt_of_le_of_lt hcut_le hcap
  have hfx : x % f.sign < f.inf := Nat.lt_trans hxr hr
  have hfy : y % f.sign < f.inf := Nat.lt_trans hyr hr
  have hcut_room : cut < f.sign := Nat.lt_trans hfc f.room
  have hnc_lt : f.pack true cut < 2 * f.sign := by
    have := f.room; simp only [Format.pack, ↓reduceIte]; omega
  have hnc_fin : f.pack true cut % f.sign < f.inf := by
    rw [(Format.packed true hcut_room).1]; exact hfc
  -- Bound X² and Y²
  have hXle : value f.n (x % f.sign) ≤ value f.n (r - 1) := value_le f.nt (by omega)
  have hYle : value f.n (y % f.sign) ≤ value f.n (r - 1) := value_le f.nt (by omega)
  have hX2 : value f.n (x % f.sign) ^ 2 ≤ value f.n (r - 1) ^ 2 := by
    simpa [Nat.pow_two] using Nat.mul_le_mul hXle hXle
  have hY2 : value f.n (y % f.sign) ^ 2 ≤ value f.n (r - 1) ^ 2 := by
    simpa [Nat.pow_two] using Nat.mul_le_mul hYle hYle
  -- Bound |t| ≤ cap
  have ht_le : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign ≤ cap := by
    rw [read_finite_eq hx hfx, read_finite_eq hnc_lt hnc_fin]
    have hsqx : signedVal f x * signedVal f x = ↑(value f.n (x % f.sign) ^ 2) := signedVal_sq f x
    have hncv : signedVal f (f.pack true cut) = -↑(value f.n cut) := by
      rw [signedVal_pack f true hcut_room]; rfl
    simp only [Fused.fma, Exact.mul, Exact.scale, Exact.add, Fused.write, Fused.magnitude, hsqx, hncv]
    have hm_lt : round f (2 ^ f.q)
        ((↑(value f.n (x % f.sign) ^ 2) + -↑(value f.n cut) * ↑(2 ^ f.q : Nat) : Int)).natAbs < f.sign :=
      Nat.lt_of_le_of_lt (round_correct f hposq _).1 f.room
    rw [(Format.packed _ hm_lt).1]
    have hcut_val : value f.n cut ≤ value f.n cap := value_le f.nt hcut_le
    have habs : ((↑(value f.n (x % f.sign) ^ 2) + -↑(value f.n cut) * ↑(2 ^ f.q : Nat) : Int)).natAbs ≤
        2 ^ f.q * value f.n cap := by
      have : -↑(value f.n cut) * (↑(2 ^ f.q : Nat) : Int) = -↑(2 ^ f.q * value f.n cut) := by
        rw [Int.neg_mul, Int.mul_comm, ← Int.natCast_mul]
      rw [this]
      have h1 : 2 ^ f.q * value f.n cut ≤ 2 ^ f.q * value f.n cap := Nat.mul_le_mul_left _ hcut_val
      omega
    have hmono := round_mono f hposq hposq (Nat.mul_le_mul_left (2 ^ f.q) habs)
    rwa [round_exact f hposq (Nat.le_of_lt hcap)] at hmono
  have ht_fin : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign < f.inf :=
    Nat.lt_of_le_of_lt ht_le hcap
  have ht_lt : Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) < 2 * f.sign :=
    Fused.write_bound hn_lt .nearest _
  -- Bound |d| ≤ dcap
  have hd_le : Fused.fma f .nearest nan (read f y) (read f y)
      (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign ≤ dcap := by
    rw [read_finite_eq hy hfy, read_finite_eq ht_lt ht_fin]
    have hsqy : signedVal f y * signedVal f y = ↑(value f.n (y % f.sign) ^ 2) := signedVal_sq f y
    generalize Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) = t at ht_le ⊢
    simp only [Fused.fma, Exact.mul, Exact.scale, Exact.add, Fused.write, Fused.magnitude, hsqy]
    have hm_lt : round f (2 ^ f.q)
        ((↑(value f.n (y % f.sign) ^ 2) + signedVal f t * ↑(2 ^ f.q : Nat) : Int)).natAbs < f.sign :=
      Nat.lt_of_le_of_lt (round_correct f hposq _).1 f.room
    rw [(Format.packed _ hm_lt).1]
    have ht_abs : (signedVal f t).natAbs ≤ value f.n cap := by
      unfold signedVal
      split <;> simpa using value_le f.nt ht_le
    have habs : ((↑(value f.n (y % f.sign) ^ 2) + signedVal f t * ↑(2 ^ f.q : Nat) : Int)).natAbs ≤
        2 ^ f.q * value f.n dcap := by
      have hmul : (signedVal f t * ↑(2 ^ f.q : Nat)).natAbs ≤ 2 ^ f.q * value f.n cap := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ ht_abs
      omega
    have hmono := round_mono f hposq hposq (Nat.mul_le_mul_left (2 ^ f.q) habs)
    rwa [round_exact f hposq (Nat.le_of_lt hdcap)] at hmono
  have hd_fin : Fused.fma f .nearest nan (read f y) (read f y)
      (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign < f.inf :=
    Nat.lt_of_le_of_lt hd_le hdcap
  refine ⟨ht_le, hd_le, fun heps => ?_⟩
  rw [hypot_lt_iff hn_nan hr0 hr x y]
  have hsp_cut : spacing f.n cut ≤ spacing f.n cap := spacing_mono hcut_le
  have hsp_t : spacing f.n (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign) ≤
      spacing f.n cap := spacing_mono ht_le
  have hsp_d : spacing f.n (Fused.fma f .nearest nan (read f y) (read f y)
      (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign) ≤
      spacing f.n dcap := spacing_mono hd_le
  have hval_gt : value f.n eps < value f.n (Fused.fma f .nearest nan (read f y) (read f y)
      (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign) :=
    increasing f.nt heps
  have hclear : 2 * 2 ^ f.q * spacing f.n cut +
      2 * 2 ^ f.q * (spacing f.n (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign) +
        spacing f.n (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign)) <
      4 * 2 ^ f.q * value f.n (Fused.fma f .nearest nan (read f y) (read f y)
        (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign) := by
    have hsum : spacing f.n cut +
        (spacing f.n (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)) % f.sign) +
        spacing f.n (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign)) <
        2 * value f.n (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign) := by
      omega
    have hmul := Nat.mul_lt_mul_of_pos_left hsum (show 0 < 2 * 2 ^ f.q by omega)
    rw [Nat.mul_add] at hmul
    have hrhs : 2 * 2 ^ f.q * (2 * value f.n (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign)) =
        4 * 2 ^ f.q * value f.n (Fused.fma f .nearest nan (read f y) (read f y)
          (read f (Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut)))) % f.sign) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * 2 ^ f.q) 2, ← Nat.mul_assoc]
    rwa [hrhs] at hmul
  have hdec := fma2_fast_path_decides hn_lt hx hy hfx hfy hfc hcut_err ht_fin hd_fin hclear
  dsimp only at hdec
  exact ⟨fun ⟨_, _, hna⟩ => hdec.mp hna, fun hneg => ⟨hxr, hyr, hdec.mpr hneg⟩⟩

/-- Specialization of `fma2_uniform_guard_of_bound` to the exact rounded cut
`cut = round f (4 * 2^q) (midpoint4 f.n (r - 1))`. -/
theorem fma2_uniform_guard {f : Format} {nan r cut cap dcap eps : Nat}
    (hn_nan : f.inf < nan % f.sign) (hn_lt : nan < 2 * f.sign)
    (hr0 : 0 < r) (hr : r < f.inf)
    (hcut_eq : cut = round f (4 * 2 ^ f.q) (midpoint4 f.n (r - 1)))
    (hcut_le : cut ≤ cap) (hcap : cap < f.inf) (hdcap : dcap < f.inf)
    (hx_bound : value f.n (r - 1) ^ 2 ≤ 2 ^ f.q * value f.n cap)
    (hd_bound : value f.n (r - 1) ^ 2 + 2 ^ f.q * value f.n cap ≤ 2 ^ f.q * value f.n dcap)
    (heps_bound : 2 * spacing f.n cap + spacing f.n dcap ≤ 2 * value f.n eps)
    {x y : Nat} (hx : x < 2 * f.sign) (hy : y < 2 * f.sign)
    (hxr : x % f.sign < r) (hyr : y % f.sign < r) :
    let t := Fused.fma f .nearest nan (read f x) (read f x) (read f (f.pack true cut))
    let d := Fused.fma f .nearest nan (read f y) (read f y) (read f t)
    t % f.sign ≤ cap ∧ d % f.sign ≤ dcap ∧
    (eps < d % f.sign → (ordLt f (hypot f nan x y) r = true ↔ f.sign ≤ d)) := by
  have hposq : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  have hpos4q : 0 < 4 * 2 ^ f.q := by omega
  have hfc : cut < f.inf := Nat.lt_of_le_of_lt hcut_le hcap
  have hcut_err : Int.natAbs (↑(4 * 2 ^ f.q * value f.n cut) - ↑(midpoint4 f.n (r - 1))) ≤
      2 * 2 ^ f.q * spacing f.n cut := by
    have hrerr := round_error f hpos4q (midpoint4 f.n (r - 1)) (hcut_eq ▸ hfc)
    rw [← hcut_eq] at hrerr
    have h42 : 4 * 2 ^ f.q * spacing f.n cut = 2 * (2 * 2 ^ f.q * spacing f.n cut) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 2 = 4 from rfl]
    rw [h42] at hrerr
    unfold distance at hrerr
    omega
  exact fma2_uniform_guard_of_bound hn_nan hn_lt hr0 hr hcut_err hcut_le hcap hdcap
    hx_bound hd_bound heps_bound hx hy hxr hyr

end AsIf.HypotCompare
