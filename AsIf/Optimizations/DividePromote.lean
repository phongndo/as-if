import AsIf.Optimizations.DivideWide

/-!
Runtime thresholds for a quotient widened *after* rounding, as in
`double(float(x / y)) > threshold`. For a positive normal narrow
binade, discard the low wide fraction bits to find the lower neighbor.
Set the top discarded bit to obtain the exact upper midpoint. Rounding
the threshold to nearest instead can change the answer.
-/

namespace AsIf.Division.Promote
open Grid Ordered

variable {f g : Format} {h : Widening f g} {s d c u : Nat}

/-- `s` extra fraction bits and an increase `d` in exponent bias. -/
structure Layout (h : Widening f g) (s d : Nat) : Prop where
  digits : g.n = 2^s * f.n
  units : h.gap = s + d
  extra : 0 < s
  limit : (f.inf + f.n*d) <<< s ≤ g.inf

theorem float_double : Layout single 29 896 := by constructor <;> decide
theorem half_float : Layout half 13 112 := by constructor <;> decide
theorem bfloat_double : Layout bfloat 45 896 := by constructor <;> decide

def expand (f : Format) (s d c : Nat) := (c + f.n*d) <<< s
def cut (f : Format) (s d u : Nat) := (u >>> s) - f.n*d
def mid (s u : Nat) := ((u >>> s) <<< s) + 2^(s-1)

def Range (f : Format) (s d u : Nat) :=
  expand f s d f.n ≤ u ∧ u < expand f s d f.inf

private theorem rebias (hc : f.n ≤ c) (d : Nat) :
    value f.n (c+f.n*d) = 2^d * value f.n c ∧
    spacing f.n (c+f.n*d) = 2^d * spacing f.n c := by
  have pos := Nat.div_pos hc f.nt
  have eq : spacing f.n (c+f.n*d) = 2^d * spacing f.n c := by
    rw [spacing, Nat.add_mul_div_left _ _ f.nt, spacing, ← Nat.pow_add]
    congr 1; omega
  refine ⟨?_, eq⟩
  rw [value, value, eq, Nat.add_mul_div_left _ _ f.nt, Nat.add_mul_mod_self_left,
    ite_eq_right (by omega : c/f.n+d ≠ 0), ite_eq_right (Nat.ne_of_gt pos)]
  ac_rfl

theorem expanded (l : Layout h s d) (hc : f.n ≤ c) :
    value g.n (expand f s d c) = 2^h.gap * value f.n c := by
  rw [expand, Nat.shiftLeft_eq, Nat.mul_comm, l.digits, refine_value,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right, Nat.zero_mul,
    Nat.add_zero, (rebias hc d).1, l.units, Nat.pow_add, Nat.mul_assoc]

theorem between (hu : Range f s d u) :
    f.n ≤ cut f s d u ∧ cut f s d u < f.inf ∧
    expand f s d (cut f s d u) ≤ u ∧ u < expand f s d (cut f s d u + 1) ∧
    mid s u = expand f s d (cut f s d u) + 2^(s-1) := by
  simp only [Range, expand, cut, mid, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
    ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at hu ⊢
  have eq : u / 2^s - f.n*d + f.n*d = u / 2^s := by omega
  rw [eq]
  omega

theorem boundary (l : Layout h s d) (hc : f.n ≤ c) (hf : c < f.inf) :
    Boundary h c (expand f s d c + 2^(s-1)) := by
  have two : 2 * 2^(s-1) = 2^s := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel l.extra]
  have lt : 2^(s-1) < 2^s := by have := Nat.two_pow_pos (s-1); omega
  have next : expand f s d (c+1) = expand f s d c + 2^s := by
    rw [expand, expand, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_right_comm c 1,
      Nat.add_mul, Nat.one_mul]
  have fits : expand f s d (c+1) ≤ g.inf := by
    apply Nat.le_trans _ l.limit
    rw [expand, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hf _)
  refine ⟨hc, hf, by omega, ?_⟩
  have eq : value g.n (expand f s d c + 2^(s-1)) =
      value g.n (expand f s d c) + 2^(s-1) * (2^d * spacing f.n c) := by
    rw [expand, Nat.shiftLeft_eq, Nat.mul_comm (c+f.n*d), l.digits,
      refine_value, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lt,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, refine_value,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right,
      Nat.zero_mul, Nat.add_zero, (rebias hc d).2]
  rw [eq, expanded l hc, step f.nt c, Nat.mul_add (2^h.gap), Nat.mul_add (2^h.gap),
    Nat.mul_add 2, ← Nat.mul_assoc 2 (2^(s-1)), two, ← Nat.mul_assoc (2^s),
    ← Nat.pow_add, ← l.units]
  omega

/-- A rounded narrow word, then widened and compared with the wider
threshold, has exactly the predicate obtained by flooring the threshold.
The statement includes both zero signs, both infinities and arbitrary
NaN payloads in the narrow input and in the widening operation. -/
theorem floor_gt (l : Layout h s d) (hu : Range f s d u) {nan q : Nat}
    (hn : g.inf < nan % g.sign) (hq : q < 2*f.sign) :
    gt g (Odd.widen h.toExtension nan q) u = gt f q (cut f s d u) := by
  have ⟨normal, finite, lo, hi, _⟩ := between hu
  have small := Nat.lt_of_lt_of_le hu.2 l.limit
  obtain ⟨sign, i, hi', rfl⟩ := Format.words hq
  rcases Nat.lt_trichotomy i f.inf with lt|eq|big
  · obtain ⟨j, hj, val, ext⟩ := wide_pack h lt sign nan
    have cmp : u < j ↔ cut f s d u < i := by
      have inc : ∀ {x}, f.n ≤ x → (expand f s d x ≤ j ↔ x ≤ i) := by
        intro x hx
        rw [← le_value g.nt, expanded l hx, val,
          Nat.mul_le_mul_left_iff (Nat.two_pow_pos _), le_value f.nt]
      have rev : j ≤ expand f s d (cut f s d u) ↔ i ≤ cut f s d u := by
        rw [← le_value g.nt, expanded l normal, val,
          Nat.mul_le_mul_left_iff (Nat.two_pow_pos _), le_value f.nt]
      exact ⟨fun lt => Nat.lt_of_not_ge (fun le => Nat.not_lt.mpr
        (Nat.le_trans (rev.mpr le) lo) lt), fun lt => Nat.lt_of_lt_of_le hi
          ((inc (Nat.le_trans normal (Nat.le_succ _))).mpr lt)⟩
    rw [ext, gt_pack g _ (Nat.le_of_lt hj) (Nat.le_of_lt small),
      gt_pack f _ (Nat.le_of_lt lt) (Nat.le_of_lt finite)]
    simp only [cmp]
  · subst i
    rw [wide_inf, gt_pack g _ (Nat.le_refl _) (Nat.le_of_lt small),
      gt_pack f _ (Nat.le_refl _) (Nat.le_of_lt finite)]
    simp [small, finite]
  · rw [wide_nan h hi' big]
    simp [gt, word_nan hn, word_nan (by rw [(Format.packed sign hi').1]; exact big :
      f.inf < f.pack sign i % f.sign)]

theorem divide_bound {nan : Nat} (hn : nan < 2*f.sign) (x y : Nat) :
    divide f nan x y < 2*f.sign := by
  have bound (i : Nat) (hi : i ≤ f.inf) (sign : Bool) : f.pack sign i < 2*f.sign := by
    have := f.room
    cases sign <;> simp [Format.pack] <;> omega
  simp only [divide]
  split
  · exact hn
  split
  · exact bound _ (Nat.le_refl _) _
  split
  · exact bound _ (Nat.zero_le _) _
  exact bound _ (round_correct f (positive f.nt (by omega)) _).1 _

theorem correct (hs : f.sign = 2^w) (l : Layout h s d) (hu : Range f s d u)
    {n₀ n₁ n₂ n₃ n₄ : Nat} (h₀ : f.inf < n₀ % f.sign) (b₀ : n₀ < 2*f.sign)
    (h₁ : g.inf < n₁ % g.sign) (h₂ : g.inf < n₂ % g.sign)
    (h₃ : g.inf < n₃ % g.sign) (h₄ : g.inf < n₄ % g.sign) (x y : BitVec (w+1)) :
    wideLane h (mid s u) n₁ n₂ n₃ x y =
      gt g (Odd.widen h.toExtension n₄ (divide f n₀ x.toNat y.toNat)) u := by
  have ⟨normal, finite, _, _, edge⟩ := between hu
  rw [edge, wide_correct hs (boundary l normal finite) h₀ h₁ h₂ h₃,
    floor_gt l hu h₄ (divide_bound b₀ ..)]

/-! Binary32 inputs and a binary64 threshold, with wrapping operations.
The supported thresholds include the whole top narrow binade and stop
at the virtual successor. No floating-point conversion of `u` is needed. -/

abbrev F := Format.binary32
abbrev G := Format.binary64
abbrev Word := BitVec 32
abbrev Wide := BitVec 64

def accept (u : Wide) :=
  decide (0x3810000000000000#64 ≤ u ∧ u < 0x47f0000000000000#64)

def floor32 (u : Wide) : Word :=
  ((u >>> 29) - 0x1c0000000#64).setWidth 32

def middle64 (u : Wide) : Wide :=
  ((u >>> 29) <<< 29) + 0x10000000#64

def midpoint64 (c : Word) : Wide :=
  ((c.setWidth 64 + 0x1c0000000#64) <<< 29) + 0x10000000#64

theorem accepted (u : Wide) : accept u = true ↔ Range F 29 896 u.toNat := by
  rw [accept, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def]; rfl

theorem cut_eq (u : Wide) (ok : accept u = true) :
    (floor32 u).toNat = cut F 29 896 u.toNat ∧
    (middle64 u).toNat = mid 29 u.toNat := by
  rw [accept, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at ok
  have le : 0x1c0000000#64 ≤ (u >>> 29) := by
    rw [BitVec.le_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change 0x3810000000000000 ≤ u.toNat ∧ u.toNat < 0x47f0000000000000 at ok
    change 0x1c0000000 ≤ u.toNat / 2^29
    omega
  change 0x3810000000000000 ≤ u.toNat ∧ u.toNat < 0x47f0000000000000 at ok
  constructor
  · rw [floor32, BitVec.toNat_setWidth, BitVec.toNat_sub_of_le le, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, cut, Nat.shiftRight_eq_div_pow]
    change (u.toNat / 2^29 - 0x1c0000000) % 2^32 = u.toNat / 2^29 - 0x1c0000000
    exact Nat.mod_eq_of_lt (by omega)
  · rw [middle64, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, mid,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [show (0x10000000#64).toNat = 2^28 by decide, show 29-1 = 28 by decide]
    rw [Nat.mod_eq_of_lt (by omega : (u.toNat / 2^29 * 2^29) < 2^64),
      Nat.mod_eq_of_lt (by omega)]

theorem midpoint32 (c : Word) (hc : F.n ≤ c.toNat) (hf : c.toNat < F.inf) :
    Boundary single c.toNat (midpoint64 c).toNat := by
  have eq : (midpoint64 c).toNat = expand F 29 896 c.toNat + 2^28 := by
    rw [midpoint64, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add,
      BitVec.toNat_setWidth, Nat.shiftLeft_eq, expand, Nat.shiftLeft_eq]
    rw [show (0x10000000#64).toNat = 2^28 by decide,
      show (0x1c0000000#64).toNat = 0x1c0000000 by decide,
      show F.n*896 = 0x1c0000000 by decide]
    have := c.isLt
    repeat rw [Nat.mod_eq_of_lt (by omega)]
  rw [eq]
  exact boundary float_double hc hf

def source (n₀ n₄ : Nat) (x y : Word) (u : Wide) :=
  gt G (Odd.widen single.toExtension n₄ (divide F n₀ x.toNat y.toNat)) u.toNat

def filter (n₀ n₁ n₂ n₃ n₄ : Nat) (x y : Word) (u : Wide) :=
  if accept u then wideLane single (middle64 u).toNat n₁ n₂ n₃ x y
  else source n₀ n₄ x y u

theorem binary32 {n₀ n₁ n₂ n₃ n₄ : Nat} (h₀ : F.inf < n₀ % F.sign) (b₀ : n₀ < 2*F.sign)
    (h₁ : G.inf < n₁ % G.sign) (h₂ : G.inf < n₂ % G.sign)
    (h₃ : G.inf < n₃ % G.sign) (h₄ : G.inf < n₄ % G.sign) (x y : Word) (u : Wide) :
    filter n₀ n₁ n₂ n₃ n₄ x y u = source n₀ n₄ x y u := by
  unfold filter
  split
  · rename_i ok
    rw [(cut_eq _ ok).2]
    exact correct (by decide) float_double ((accepted u).mp ok) h₀ b₀ h₁ h₂ h₃ h₄ x y
  · rfl

/-- A runtime comparison with the floor word is also valid. This lets
a dispatcher use the short power-of-two path for a whole interval of
binary64 thresholds, including exactly 0.5 and its next neighbor. -/
theorem floor32_gt {n₀ n₄ : Nat} (b₀ : n₀ < 2*F.sign) (h₄ : G.inf < n₄ % G.sign)
    (x y : Word) (u : Wide) (ok : accept u = true) :
    gt F (divide F n₀ x.toNat y.toNat) (floor32 u).toNat = source n₀ n₄ x y u := by
  rw [(cut_eq _ ok).1, source, floor_gt float_double ((accepted u).mp ok) h₄ (divide_bound b₀ ..)]

theorem half_interval {n₀ n₁ n₄ : Nat} (h₀ : F.inf < n₀ % F.sign) (b₀ : n₀ < 2*F.sign)
    (h₁ : F.inf < n₁ % F.sign) (h₄ : G.inf < n₄ % G.sign)
    (x y : Word) (u : Wide) (lo : 0x3fe0000000000000#64 ≤ u) (hi : u < 0x3fe0000020000000#64) :
    powerLane F 1 0x40000000 n₁ x y = source n₀ n₄ x y u := by
  rw [BitVec.le_def] at lo
  rw [BitVec.lt_def] at hi
  change 0x3fe0000000000000 ≤ u.toNat at lo
  change u.toNat < 0x3fe0000020000000 at hi
  have ok : accept u = true := by
    rw [accept, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def]
    change 0x3810000000000000 ≤ u.toNat ∧ u.toNat < 0x47f0000000000000
    omega
  have eq : (floor32 u).toNat = 0x3f000000 := by
    rw [(cut_eq u ok).1, cut, Nat.shiftRight_eq_div_pow]
    change u.toNat / 2^29 - 0x1c0000000 = 0x3f000000
    omega
  have power : Power F 1 0x3f000000 0x40000000 := by constructor <;> decide
  rw [← floor32_gt b₀ h₄ x y u ok, eq]
  exact power_correct (by decide) power h₀ h₁ x y

set_option exponentiation.threshold 4096 in
/-- With a double 0.3 threshold a binary32 3/10 passes the strict
comparison. Rounding the threshold to nearest binary32 gives equality. -/
theorem three_tenths :
    floor32 0x3fd3333333333333 = 0x3e999999 ∧
    middle64 0x3fd3333333333333 = 0x3fd3333330000000 ∧
    source 0x7fc00000 0x7ff8000000000000 0x40400000 0x41200000 0x3fd3333333333333 = true ∧
    Odd.shrink single.toExtension 0x7fc00000 0x3fd3333333333333 = 0x3e99999a ∧
    gt F (divide F 0x7fc00000 0x40400000 0x41200000) 0x3e99999a = false := by decide +kernel

end AsIf.Division.Promote
