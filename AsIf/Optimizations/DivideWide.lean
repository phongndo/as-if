import AsIf.Optimizations.Divide
import AsIf.Optimizations.OddFMA

/-!
A variable quotient compared with any positive, finite, normal threshold.
Multiply the absolute divisor by the upper rounding midpoint in a wider
format. The threshold is a constant, so the compiler supplies the midpoint
as an exactly checked word. Both inputs widen exactly. The product needs
at most 2p+1 significant bits and cannot overflow or underflow the chosen
wide format. There is no need to divide, or to materialize the quotient.
-/

namespace AsIf.Division
open Grid Ordered AsIf.Dyadic

variable {f g : Format} {c k : Nat}

structure Widening (f g : Format) extends Odd.Extension f g where
  pad : Nat
  exponent : g.q = f.q + f.q + 1 + pad
  digits : 2*f.n * (4*f.n) ≤ 2*g.n
  product : value f.n f.inf * (2 * value f.n f.inf) * 2^pad ≤ value g.n g.inf

def half : Widening .binary16 .binary32 :=
  ⟨Odd.half, 100, by decide, by decide, by decide⟩

set_option exponentiation.threshold 4096 in
def single : Widening .binary32 .binary64 :=
  ⟨⟨925, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    775, by decide, by decide, by decide⟩

set_option exponentiation.threshold 4096 in
def bfloat : Widening .bfloat16 .binary64 :=
  ⟨⟨941, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    807, by decide, by decide, by decide⟩

structure Boundary (h : Widening f g) (c k : Nat) : Prop where
  normal : f.n ≤ c
  finite : c < f.inf
  wide : k < g.inf
  midpoint : 2 * value g.n k = 2^h.gap * (value f.n c + value f.n (c+1))

theorem boundary_exists (h : Widening f g) (hc : f.n ≤ c) (hf : c < f.inf) :
    ∃ k, Boundary h c k := by
  obtain ⟨k, hk, _, eq⟩ := Odd.midpoint h.toExtension hf
  exact ⟨k, hc, hf, by have := g.endpoint; omega, eq⟩

theorem Boundary.pos {h : Widening f g} (b : Boundary h c k) :
    0 < value g.n k := by
  have pos := Nat.mul_pos (Nat.pow_pos (n := h.gap) (by decide : 0 < 2))
    (Nat.lt_of_lt_of_le (positive f.nt (Nat.lt_of_lt_of_le f.nt b.normal))
      (Nat.le_add_right _ (value f.n (c+1))))
  rw [← b.midpoint] at pos
  omega

def product (h : Widening f g) (c y : Nat) :=
  value f.n y * (value f.n c + value f.n (c+1)) * 2^h.pad

theorem product_repr (h : Widening f g) {y : Nat} (hc : c < f.inf) (hy : y < f.inf) :
    ∃ j, j < g.inf ∧ value g.n j = product h c y := by
  have hc' := increasing f.nt hc
  have next := monotone f.nt (show c+1 ≤ f.inf from hc)
  have p : 0 < value f.n f.inf := positive f.nt f.pos
  have upper : product h c y < value g.n g.inf := by
    unfold product
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_lt_of_le (increasing f.nt hy) (by omega) (by omega))
      (Nat.pow_pos (by decide : 0 < 2))) h.product
  have bits : mant f.n y * (2 * mant f.n c + 1) < 2*g.n := by
    have := mant_lt f.nt c
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (mant_lt f.nt y) (by omega) (by omega)) h.digits
  have eq : product h c y = mant f.n y * (2 * mant f.n c + 1) *
      2^(shift f.n y + shift f.n c + h.pad) := by
    rw [product, midpoint, fields, Nat.pow_add, Nat.pow_add,
      show spacing f.n c = 2^shift f.n c from rfl]
    ac_rfl
  obtain ⟨j, hj⟩ := repr g.nt (shift f.n y + shift f.n c + h.pad) bits
  rw [← eq] at hj
  exact ⟨j, Nat.lt_of_not_ge (fun le => (Nat.not_lt.mpr (monotone g.nt le))
    (by rw [hj]; exact upper)), hj⟩

theorem wide_pack (h : Widening f g) {x : Nat} (hx : x < f.inf) (s : Bool) (nan : Nat) :
    ∃ i, i < g.inf ∧ value g.n i = 2^h.gap * value f.n x ∧
      Odd.widen h.toExtension nan (f.pack s x) = g.pack s i := by
  obtain ⟨i, b, v⟩ := Odd.point h.toExtension hx
  refine ⟨i, by have := g.endpoint; omega, v, ?_⟩
  have ⟨a, t⟩ := Format.packed s (Nat.lt_trans hx f.room)
  have eq : round g 1 (2^h.gap * value f.n x) = i := by
    simpa [v] using round_exact g (by decide : 0 < 1) (Nat.le_trans b (Nat.sub_le _ _))
  simp [Odd.widen, a, t, Nat.not_lt.mpr (Nat.le_of_lt hx), Nat.ne_of_lt hx, eq]

theorem wide_inf (h : Widening f g) (s : Bool) (nan : Nat) :
    Odd.widen h.toExtension nan (f.pack s f.inf) = g.pack s g.inf := by
  simp [Odd.widen, (Format.packed s f.room).1, (Format.packed s f.room).2]

theorem wide_nan (h : Widening f g) {x : Nat} (hx : x < f.sign) (hn : f.inf < x)
    (s : Bool) (nan : Nat) : Odd.widen h.toExtension nan (f.pack s x) = nan := by
  simp [Odd.widen, (Format.packed s hx).1, hn]

variable {h : Widening f g}

/-- Check the actual rounded multiplication at the wide exponent bounds,
including the zero divisor and the maximum finite threshold. -/
theorem wide_mul (b : Boundary h c k) {y : Nat} (hy : y < f.inf) (n₁ n₂ : Nat) :
    ∃ j, j < g.inf ∧ value g.n j = product h c y ∧
      mul g n₂ (Odd.widen h.toExtension n₁ y) k = j := by
  obtain ⟨i, hi, vi, ei⟩ := wide_pack h hy false n₁
  obtain ⟨j, hj, vj⟩ := product_repr h b.finite hy
  have pow : h.gap + h.gap = 1 + g.q + h.pad := by
    have := h.units
    have := h.exponent
    omega
  have eq : value g.n i * value g.n k = 2^g.q * value g.n j := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [Nat.mul_left_comm 2, vi, b.midpoint, Nat.mul_mul_mul_comm, ← Nat.pow_add,
      pow, Nat.pow_add, Nat.pow_add, Nat.pow_one, vj, product]
    ac_rfl
  refine ⟨j, hj, vj, ?_⟩
  change mul g n₂ (Odd.widen h.toExtension n₁ (f.pack false y)) k = _
  rw [ei, mul_pack false hi b.wide, eq,
    round_exact g (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_of_lt hj)]
  rfl

theorem product_lt (h : Widening f g) (c y x : Nat) :
    product h c y < 2^h.gap * value f.n x ↔ above f c x y := by
  have exp : h.gap = 1 + f.q + h.pad := by have := h.units; have := h.exponent; omega
  have eq : 2^h.gap * value f.n x = 2 * (value f.n x * 2^f.q) * 2^h.pad := by
    rw [exp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    ac_rfl
  rw [product, eq, Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < 2))]
  rfl

theorem wide_valid (b : Boundary h c k) {x y n₁ n₂ n₃ : Nat} (s : Bool)
    (hx : x < f.sign) (hy : y < f.sign)
    (h₁ : g.inf < n₁ % g.sign) (h₂ : g.inf < n₂ % g.sign) (h₃ : g.inf < n₃ % g.sign) :
    gt g (Odd.widen h.toExtension n₁ (f.pack s x))
      (mul g n₃ (Odd.widen h.toExtension n₂ y) k) =
      decide (x ≤ f.inf ∧ y < f.inf ∧ s = false ∧ (x = f.inf ∨ above f c x y)) := by
  by_cases big : f.inf < x
  · simp [gt, wide_nan h hx big, word_nan h₁, Nat.not_le.mpr big]
  by_cases bigY : f.inf < y
  · have e : mul g n₃ (Odd.widen h.toExtension n₂ y) k = n₃ := by
      change mul g n₃ (Odd.widen h.toExtension n₂ (f.pack false y)) k = _
      rw [wide_nan h hy bigY, mul, Fused.read, ite_eq_left h₂]
      cases Fused.read g k <;> rfl
    simp [gt, e, word_nan h₃, Nat.not_lt.mpr (Nat.le_of_lt bigY)]
  by_cases infY : y = f.inf
  · subst y
    have e : mul g n₃ (Odd.widen h.toExtension n₂ f.inf) k = g.pack false g.inf := by
      change mul g n₃ (Odd.widen h.toExtension n₂ (f.pack false f.inf)) k = _
      rw [wide_inf, mul_inf false b.wide b.pos]
    have top : word g (g.pack false g.inf) = Ordered.top g := by
      rw [word_pack g false (Nat.le_refl _)]
      simp [signed, zero, Ordered.top]; omega
    simp [gt, e, top, Nat.not_lt.mpr (word_bound g _)]
  have lt : y < f.inf := by omega
  obtain ⟨j, hj, vj, ej⟩ := wide_mul b lt n₂ n₃
  rw [ej]
  by_cases infX : x = f.inf
  · rw [infX, wide_inf, gt_pack g s (Nat.le_refl _) (Nat.le_of_lt hj)]
    simp [hj, lt]
  obtain ⟨i, hi, vi, ei⟩ := wide_pack h (show x < f.inf by omega) s n₁
  have cmp : j < i ↔ above f c x y := by
    rw [← Nat.not_le, ← le_value g.nt, Nat.not_le, vi, vj, product_lt]
  rw [ei, gt_pack g s (Nat.le_of_lt hi) (Nat.le_of_lt hj)]
  simp [Nat.le_of_not_gt big, lt, infX, cmp]

def wideLane (h : Widening f g) (k n₁ n₂ n₃ : Nat) (x y : BitVec (w+1)) :=
  gt g (Odd.widen h.toExtension n₁ (transfer x y).toNat)
    (mul g n₃ (Odd.widen h.toExtension n₂ (absolute y).toNat) k)

theorem wide_correct (hs : f.sign = 2^w) (b : Boundary h c k)
    {nan n₁ n₂ n₃ : Nat} (hn : f.inf < nan % f.sign)
    (h₁ : g.inf < n₁ % g.sign) (h₂ : g.inf < n₂ % g.sign) (h₃ : g.inf < n₃ % g.sign)
    (x y : BitVec (w+1)) :
    wideLane h k n₁ n₂ n₃ x y = gt f (divide f nan x.toNat y.toNat) c := by
  have cap : 2^(w+1) = 2*f.sign := by rw [Nat.pow_succ', hs]
  obtain ⟨s, u, hu, hx⟩ := Format.words (f := f) (cap ▸ x.isLt)
  obtain ⟨t, v, hv, hy⟩ := Format.words (f := f) (cap ▸ y.isLt)
  have ⟨a, d⟩ := transfer_eq hs x y hu hv hx hy
  rw [wideLane, a, d, wide_valid b _ hu hv h₁ h₂ h₃, hx, hy, source b.normal b.finite hn _ _ hu hv]

/-- Replacing division by ordinary multiplication can give a false
positive on the all-normal "0.3f" boundary. -/
theorem naive_product :
    divide .binary32 0x7fc00000 0x3eaaab47 0x3f8e3965 = 0x3e99999a ∧
    mul .binary32 0x7fc00000 0x3f8e3965 0x3e99999a = 0x3eaaab46 := by decide +kernel

/-- Even for 0.5, multiplying the denominator by the threshold can
round a subnormal up. Doubling the numerator preserves the comparison. -/
theorem wrong_direction :
    gt .binary32 (divide .binary32 0x7fc00000 2 3) 0x3f000000 = true ∧
    gt .binary32 2 (mul .binary32 0x7fc00000 3 0x3f000000) = false ∧
    powerLane .binary32 1 0x40000000 0x7fc00000 (2#32) (3#32) = true := by decide +kernel

/-- The normal-threshold restriction matters. At 1.5 subnormal units
the lower code is odd, and the quotient rounds up on a tie. -/
theorem subnormal_tie :
    divide .binary32 0x7fc00000 3 0x40000000 = 2 ∧
    ¬above .binary32 1 3 0x40000000 := by decide +kernel

end AsIf.Division
