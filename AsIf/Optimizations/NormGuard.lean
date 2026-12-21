import AsIf.Float.Hypot
import AsIf.Float.EFT

/-!
Strict guards for a chain of nearest-even FMAs starting at a negated
squared cutoff. The last FMA only has to preserve order. Earlier FMAs
need a local rounding bound near the decision boundary, even when a
square far from the boundary sends the accumulator to positive infinity.

For the least subnormal u, count squares in units of u²/4. The squared
midpoint is then the integer `midpoint4`. A grid point has scale 4/u and
one half of its upward spacing is an integer in these units. The observable
outputs are ordered comparisons. Rounding is nearest-even with gradual
underflow. The model excludes traps, exception flags and errno.
-/

namespace AsIf.NormGuard

open Grid Format Ordered Hypot

def scale (f : Format) : Nat := 4 * 2^f.q

def cut (f : Format) (B : Nat) : Nat := round f (scale f) B

def center (f : Format) (c : Nat) : Nat := scale f * value f.n c

def half (f : Format) (c : Nat) : Nat := 2 * 2^f.q * spacing f.n c

def square (f : Format) (x : Nat) : Nat := 4 * value f.n (x % f.sign) ^ 2

/-- A signed numerator in units of u²/4 rounds to this ordered key. -/
def keyOf (f : Format) (v : Int) : Nat := rounded f (scale f) v

/-- At the infinity key use the grid's virtual successor. Adding any
nonnegative square and rounding again leaves that key unchanged. -/
private def units (f : Format) (k : Nat) : Int := ↑(scale f) * integer f k

variable {f : Format} {c B k S e : Nat}

private theorem pos (f : Format) : 0 < scale f :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

private theorem twice (f : Format) (c : Nat) : 2 * half f c = scale f * spacing f.n c := by
  unfold half scale
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]

theorem cut_error (hc : cut f B < f.inf) :
    distance (center f (cut f B)) B ≤ half f (cut f B) := by
  have h := EFT.round_error f (pos f) B hc
  rw [← twice] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

private theorem key_mono (f : Format) {a b : Int} (h : a ≤ b) :
    keyOf f a ≤ keyOf f b := rounded_mono f (pos f) h

private theorem units_mono (f : Format) {i j : Nat} (h : i ≤ j) :
    units f i ≤ units f j :=
  Int.mul_le_mul_of_nonneg_left (integer_mono f h) (Int.natCast_nonneg _)

private theorem units_start (hc : c < f.inf) :
    units f (signed f true c) = -↑(center f c) := by
  rw [units, integer_signed f true (Nat.le_of_lt hc), ite_eq_left rfl, Int.mul_neg,
    ← Int.natCast_mul, center]

private theorem key_neg (f : Format) (v : Nat) :
    keyOf f (-↑v) = signed f true (round f (scale f) v) := by
  simp only [keyOf, rounded, Int.natAbs_neg, Int.natAbs_natCast]
  by_cases h : v = 0
  · have hz : round f (scale f) 0 = 0 := by
      simpa [value] using round_exact f (pos f) (Nat.zero_le f.inf)
    simp [h, hz, signed]
  · rw [decide_eq_true (by omega : -(↑v : Int) < 0)]

private theorem key_start (hc : c < f.inf) :
    keyOf f (-↑(center f c)) = signed f true c := by
  rw [key_neg, center, round_exact f (pos f) (Nat.le_of_lt hc)]

/-- Expand a zero cutoff to the first subnormal for the local error bound.
Both have the same spacing. -/
private theorem cap (f : Format) (c : Nat) :
    max (center f c) (2 * half f c) ≤ center f (max c 1) ∧
    half f (max c 1) = half f c := by
  have hs : spacing f.n (max c 1) = spacing f.n c := by
    by_cases h : 1 ≤ c
    · rw [Nat.max_eq_left h]
    · simp [show c = 0 by omega, spacing, Nat.div_eq_of_lt f.precision]
  have hm : 1 ≤ (if max c 1 / f.n = 0 then 0 else f.n) + max c 1 % f.n := by
    split
    · rename_i h
      have := Nat.div_add_mod (max c 1) f.n
      rw [h, Nat.mul_zero] at this
      omega
    · have := f.nt
      omega
  have hsp : spacing f.n c ≤ value f.n (max c 1) := by
    rw [← hs, value]
    exact Nat.le_mul_of_pos_left _ hm
  rw [twice]
  exact ⟨Nat.max_le.mpr ⟨Nat.mul_le_mul_left _ (monotone f.nt (Nat.le_max_left ..)),
    Nat.mul_le_mul_left _ hsp⟩, by rw [half, hs, half]⟩

private theorem local_error (hc : c < f.inf) {v : Int}
    (h : v.natAbs ≤ max (center f c) (2 * half f c)) :
    (units f (keyOf f v) - v).natAbs ≤ half f c := by
  have ⟨bound, eq⟩ := cap f c
  have hcap : max c 1 < f.inf := by
    have := f.last_pos
    have := f.endpoint
    omega
  have le := round_mono f (pos f) (pos f) (Nat.mul_le_mul_left _ (Nat.le_trans h bound))
  rw [center, round_exact f (pos f) (Nat.le_of_lt hcap)] at le
  have fin := Nat.lt_of_le_of_lt le hcap
  have err := EFT.round_error f (pos f) v.natAbs fin
  have hsp := Nat.mul_le_mul_left (scale f) (EFT.spacing_mono (n := f.n) le)
  rw [← twice f (max c 1), eq] at hsp
  unfold distance at err
  simp only [units, keyOf, rounded, integer_signed f _ (Nat.le_of_lt fin), decide_eq_true_eq]
  split
  · rw [Int.mul_neg, ← Int.natCast_mul]
    omega
  · rw [← Int.natCast_mul]
    omega

/-! ### The prefix invariant -/

/-- For the first squares with exact sum S ≤ B, bound the error of the
accumulator k relative to S − D on both sides. Above B, retain only the
lower bound at B. This allows an arbitrarily large positive running sum. -/
private structure Tracks (f : Format) (c B S e k : Nat) : Prop where
  floor : signed f true c ≤ k
  lower : ↑(min S B) - (↑(center f c) : Int) - ↑e ≤ units f k
  upper : S ≤ B → units f k ≤ ↑S - ↑(center f c) + ↑e

private theorem Tracks.start (hc : c < f.inf) :
    Tracks f c B 0 0 (signed f true c) := by
  constructor
  · exact Nat.le_refl _
  · rw [units_start hc]
    omega
  · rw [units_start hc]
    omega

private theorem Tracks.advance (t : Tracks f c B S e k) (hc : c < f.inf)
    (hB : B ≤ center f c + half f c)
    (len : e + half f c ≤ max (center f c) (2 * half f c)) (X : Nat) :
    Tracks f c B (S + X) (e + half f c) (keyOf f (units f k + ↑X)) := by
  have lo := units_mono f t.floor
  rw [units_start hc] at lo
  have lower := t.lower
  have upper := t.upper
  let u : Int := units f k + ↑X
  -- Clip only for the proof. The actual FMA still takes the full u.
  let w := min u (↑B - (↑(center f c) : Int) + ↑e)
  have hw : w.natAbs ≤ max (center f c) (2 * half f c) := by
    unfold w u
    omega
  have err := local_error hc hw
  constructor
  · rw [← key_start hc]
    exact key_mono f (by omega)
  · have mono := units_mono f (key_mono f (Int.min_le_left u (↑B - ↑(center f c) + ↑e)))
    have le : ↑(min (S + X) B) - (↑(center f c) : Int) - ↑e ≤ w := by
      unfold w u
      omega
    exact Int.le_trans (by omega : _ ≤ units f (keyOf f w)) mono
  · intro h
    have eq : w = u := Int.min_eq_left (by unfold u; omega)
    rw [eq] at err
    unfold u at err
    omega

/-- The two rounded endpoints enclose every result obtained exactly
on the boundary. Strict comparisons outside them certify strict order. -/
structure Guard (f : Format) (c B S e k : Nat) : Prop where
  below : k < keyOf f (↑B - ↑(center f c) - ↑e) → S < B
  above : keyOf f (↑B - ↑(center f c) + ↑e) < k → B < S

private theorem Tracks.finish (t : Tracks f c B S e k) (X : Nat) :
    Guard f c B (S + X) e (keyOf f (units f k + ↑X)) := by
  have lower := t.lower
  have upper := t.upper
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hs
    exact Nat.not_lt_of_ge (key_mono f (by omega)) h
  · intro h
    apply Nat.lt_of_not_ge
    intro hs
    exact Nat.not_lt_of_ge (key_mono f (by omega)) h

/-! ### Fused operations on interchange words -/

def addSquare (f : Format) (nan a x : Nat) : Nat :=
  Fused.fma f .nearest nan (Fused.read f x) (Fused.read f x) (Fused.read f a)

private theorem key_four (f : Format) (v : Int) :
    keyOf f (4 * v) = rounded f (2^f.q) v := by
  have hp : 0 < 2^f.q := Nat.pow_pos (by decide)
  have eq : 2^f.q * (4 * v.natAbs) = scale f * v.natAbs := by
    rw [scale, Nat.mul_left_comm, Nat.mul_assoc]
  have h := Nat.le_antisymm (round_mono f (pos f) hp (Nat.le_of_eq eq))
    (round_mono f hp (pos f) (Nat.le_of_eq eq.symm))
  have hs : decide (4 * v < 0) = decide (v < 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [keyOf, rounded, hs, Int.natAbs_mul, show (4 : Int).natAbs = 4 from rfl, h]
  rfl

private theorem top_key (f : Format) : top f = signed f false f.inf := by
  simp only [top, signed, zero, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem top_add (f : Format) (X : Nat) :
    keyOf f (units f (top f) + ↑X) = top f := by
  have fixed : keyOf f (units f (top f)) = top f := by
    rw [top_key, units, integer_signed f false (Nat.le_refl _), ite_eq_right (by decide),
      ← Int.natCast_mul, keyOf, rounded, Int.natAbs_natCast, round_exact f (pos f) (Nat.le_refl _)]
    rw [decide_eq_false (by omega : ¬((↑(scale f * value f.n f.inf) : Int) < 0))]
  have le := key_mono f (show units f (top f) ≤ units f (top f) + ↑X by omega)
  rw [fixed] at le
  exact Nat.le_antisymm (rounded_range f (pos f) _).2 le

variable {nan a x : Nat}

private theorem addSquare_word (hn : f.inf < nan % f.sign)
    (ha : a < 2 * f.sign) (hk : 1 < word f a)
    (hx : x < 2 * f.sign) (fx : x % f.sign < f.inf) :
    word f (addSquare f nan a x) = keyOf f (units f (word f a) + ↑(square f x)) := by
  rw [addSquare, Fused.fma, EFT.read_finite_eq hx fx, read_eq ha,
    ite_eq_right (by omega), ite_eq_right (by omega), word_write hn]
  by_cases ht : word f a = top f
  · rw [ite_eq_left ht, ht, top_add, top_key]
    rfl
  rw [ite_eq_right ht]
  have sq : EFT.signedVal f x * EFT.signedVal f x = ↑(value f.n (x % f.sign) ^ 2) := by
    unfold EFT.signedVal
    split <;> simp [Nat.pow_two, Int.neg_mul_neg]
  have eq : units f (word f a) + ↑(square f x) =
      4 * (↑(value f.n (x % f.sign) ^ 2) + integer f (word f a) * ↑(2^f.q : Nat)) := by
    simp only [units, scale, square, Int.natCast_mul, Int.mul_add, Int.mul_assoc]
    rw [Int.mul_comm (integer f (word f a)), Int.add_comm]
    rfl
  rw [eq, key_four]
  simp only [Fused.Exact.mul, Fused.Exact.scale, Fused.Exact.add, sq]

def Finite (f : Format) (x : Nat) : Prop :=
  x < 2 * f.sign ∧ x % f.sign < f.inf

private theorem Tracks.valid (t : Tracks f c B S e k) (hc : c < f.inf) : 1 < k := by
  have := t.floor
  simp only [signed, zero, ↓reduceIte] at this
  omega

private theorem Tracks.fold (hn : f.inf < nan % f.sign) (hw : nan < 2 * f.sign)
    (hc : c < f.inf) (hB : B ≤ center f c + half f c)
    (t : Tracks f c B S e (word f a)) (ha : a < 2 * f.sign)
    (xs : List Nat) (hxs : ∀ z ∈ xs, Finite f z)
    (len : e + xs.length * half f c ≤ max (center f c) (2 * half f c)) :
    let b := xs.foldl (addSquare f nan) a
    b < 2 * f.sign ∧
      Tracks f c B (S + (xs.map (square f)).sum) (e + xs.length * half f c) (word f b) := by
  induction xs generalizing a S e with
  | nil => simpa using And.intro ha t
  | cons x xs ih =>
    simp only [List.length_cons, Nat.succ_mul] at len
    have hx := hxs x (by simp)
    have ha' : addSquare f nan a x < 2 * f.sign := Fused.write_bound hw .nearest _
    have t' := t.advance hc hB (by omega) (square f x)
    rw [← addSquare_word hn ha (t.valid hc) hx.1 hx.2] at t'
    have h := ih t' ha' (fun z hz => hxs z (by simp [hz])) (by omega)
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_assoc, Nat.add_comm (half f c)] using h

/-- With n finite signed inputs before the last FMA, compare against
RN(B − D ± n·g/2) where D is the finite cutoff and g its upward spacing.
Assume B ≤ D + g/2 and n·g/2 ≤ max(D,g). This second condition holds
automatically for up to three squares. The last FMA incurs no extra error
in the guard because rounding is monotone. -/
theorem fma_guard (hn : f.inf < nan % f.sign) (hw : nan < 2 * f.sign)
    (hc : c < f.inf) (hB : B ≤ center f c + half f c)
    (xs : List Nat) (hxs : ∀ z ∈ xs, Finite f z) (hx : Finite f x)
    (len : xs.length * half f c ≤ max (center f c) (2 * half f c)) :
    let a := xs.foldl (addSquare f nan) (f.pack true c)
    Guard f c B ((xs.map (square f)).sum + square f x) (xs.length * half f c)
      (word f (addSquare f nan a x)) := by
  have ha : f.pack true c < 2 * f.sign := by
    have := f.room
    simp only [pack, ↓reduceIte]
    omega
  have start := Tracks.start (B := B) hc
  rw [← word_pack f true (Nat.le_of_lt hc)] at start
  obtain ⟨hb, t⟩ := start.fold hn hw hc hB ha xs hxs (by simpa using len)
  simp only [Nat.zero_add] at t
  dsimp only
  rw [addSquare_word hn hb (t.valid hc) hx.1 hx.2]
  exact t.finish _

/-- Nearest-even representation of n half-ulps at c. Rounding this
constant also covers cutoffs in the subnormal range. -/
def bound (f : Format) (c n : Nat) : Nat :=
  round f 2 (n * spacing f.n c)

private theorem bound_scaled (f : Format) (c n : Nat) :
    bound f c n = round f (scale f) (n * half f c) := by
  have eq : 2 * (n * half f c) = scale f * (n * spacing f.n c) := by
    rw [Nat.mul_left_comm, twice, Nat.mul_left_comm n]
  exact Nat.le_antisymm (round_mono f (by decide) (pos f) (Nat.le_of_eq eq.symm))
    (round_mono f (pos f) (by decide) (Nat.le_of_eq eq))

private theorem key_pos (f : Format) (v : Nat) :
    keyOf f ↑v = signed f false (round f (scale f) v) := by
  rw [keyOf, rounded, Int.natAbs_natCast, decide_eq_false (by omega : ¬((↑v : Int) < 0))]

/-- A symmetric guard is enough if the cutoff is within half an ulp
of the boundary. Increase the radius by half an ulp to cover this offset. -/
theorem Guard.symmetric {n d : Nat}
    (g : Guard f c B S (n * half f c) (word f d))
    (near : distance (center f c) B ≤ half f c) :
    let b := bound f c (n + 1)
    (ordLt f d (f.pack true b) = true → S < B) ∧
    (ordLt f b d = true → B < S) := by
  have hb : bound f c (n + 1) ≤ f.inf := (round_correct f (by decide : 0 < 2) _).1
  have hp : word f (bound f c (n + 1)) = signed f false (bound f c (n + 1)) :=
    word_pack f false hb
  unfold distance at near
  simp only [ordLt, word_pack f true hb, hp, decide_eq_true_eq]
  rw [bound_scaled, ← key_neg, ← key_pos]
  constructor
  · intro h
    apply g.below
    exact Nat.lt_of_lt_of_le h.2 (key_mono f (by rw [Nat.succ_mul]; omega))
  · intro h
    apply g.above
    exact Nat.lt_of_le_of_lt (key_mono f (by rw [Nat.succ_mul]; omega)) h.2

def fma2 (f : Format) (nan c x y : Nat) : Nat :=
  addSquare f nan (addSquare f nan (f.pack true c) x) y

def fma3 (f : Format) (nan c x y z : Nat) : Nat :=
  addSquare f nan (fma2 f nan c x y) z

variable {y z : Nat}

/-- Compare the two-FMA residual strictly against ±1 upward ulp of the
rounded cutoff. The operands may have any finite magnitudes and the
accumulator may overflow to positive infinity. -/
theorem fma2_guard (hn : f.inf < nan % f.sign) (hw : nan < 2 * f.sign)
    (hc : cut f B < f.inf) (hx : Finite f x) (hy : Finite f y) :
    let c := cut f B
    let d := fma2 f nan c x y
    let b := bound f c 2
    (ordLt f d (f.pack true b) = true → square f x + square f y < B) ∧
    (ordLt f b d = true → B < square f x + square f y) := by
  have near := cut_error hc
  have hB : B ≤ center f (cut f B) + half f (cut f B) := by
    unfold distance at near
    omega
  have g := fma_guard hn hw hc hB [x] (by simpa using hx) hy (by simp; omega)
  simpa [fma2] using g.symmetric near

/-- Compare the three-FMA residual strictly against the rounded values
of ±1.5 upward ulps of the cutoff. Equality at either endpoint goes to
the fallback. -/
theorem fma3_guard (hn : f.inf < nan % f.sign) (hw : nan < 2 * f.sign)
    (hc : cut f B < f.inf) (hx : Finite f x) (hy : Finite f y) (hz : Finite f z) :
    let c := cut f B
    let d := fma3 f nan c x y z
    let b := bound f c 3
    (ordLt f d (f.pack true b) = true → square f x + square f y + square f z < B) ∧
    (ordLt f b d = true → B < square f x + square f y + square f z) := by
  have near := cut_error hc
  have hB : B ≤ center f (cut f B) + half f (cut f B) := by
    unfold distance at near
    omega
  have g := fma_guard hn hw hc hB [x, y] (by simp [hx, hy]) hz (Nat.le_max_right ..)
  simpa [fma3, fma2] using g.symmetric near

/-! ### Binary32 constants -/

def bound2Code (c : Nat) : Nat := ((c >>> 23) - 23) <<< 23

def bound3Code (c : Nat) : Nat := bound2Code c ||| 0x400000

/-- A finite binary32 cutoff D ≥ 2⁻¹⁰³ has biased exponent at least 24.
Subtract 23 from the exponent field to get its upward ulp. Setting the
top fraction bit gives the exact 3D constant. -/
theorem bound_binary32 (lo : 0x0c000000 ≤ c) (hi : c < binary32.inf) :
    bound binary32 c 2 = bound2Code c ∧ bound binary32 c 3 = bound3Code c ∧
    value binary32.n (bound2Code c) = spacing binary32.n c ∧
    2 * value binary32.n (bound3Code c) = 3 * spacing binary32.n c := by
  let E := c / 2^23
  have he : 24 ≤ E ∧ E ≤ 254 := by
    change c < 0x7f800000 at hi
    unfold E
    omega
  have w2 : bound2Code c = 2^23 * (E - 23) := by
    unfold bound2Code
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mul_comm _ _
  have w3 : bound3Code c = 2^23 * (E - 23) + 0x400000 := by
    rw [bound3Code, w2, Nat.two_pow_add_eq_or_of_lt (by decide : 0x400000 < 2^23)]
  have marker (m : Nat) (hm : m < 2^23) :
      value binary32.n (2^23 * (E - 23) + m) = (2^23 + m) * 2^(E-24) := by
    change value (2^23) _ = _
    rw [value, spacing, Nat.mul_add_div (by decide : 0 < 2^23), Nat.div_eq_of_lt hm,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hm, ite_eq_right (by omega),
      show E - 23 - 1 = E - 24 by omega]
  have hs : spacing binary32.n c = 2^23 * 2^(E-24) := by
    change 2^(E-1) = _
    rw [← Nat.pow_add, show 23 + (E-24) = E-1 by omega]
  have h2 : value binary32.n (bound2Code c) = spacing binary32.n c := by
    rw [w2, hs]
    simpa using marker 0 (by decide)
  have h3 : 2 * value binary32.n (bound3Code c) = 3 * spacing binary32.n c := by
    rw [w3, marker _ (by decide), hs, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have fin : bound3Code c ≤ binary32.inf := by
    change bound3Code c ≤ 0x7f800000
    omega
  refine ⟨?_, ?_, h2, h3⟩
  · rw [bound, ← h2, round_exact binary32 (by decide) (by omega)]
  · rw [bound, ← h3, round_exact binary32 (by decide) fin]

set_option exponentiation.threshold 1024 in
/-- The exact value B·2⁻³⁰⁰ can also be supplied as B·2⁷⁷⁴ units
of the least binary64 subnormal. Converting that integer to binary32
rounds just once to the desired cutoff. -/
theorem narrow_binary64 (B : Nat) :
    round binary32 (2^925) (B * 2^774) = cut binary32 B := by
  have eq : scale binary32 * (B * 2^774) = 2^925 * B := by
    rw [Nat.mul_comm B, ← Nat.mul_assoc]
    rfl
  exact Nat.le_antisymm
    (round_mono binary32 (by decide) (pos binary32) (Nat.le_of_eq eq))
    (round_mono binary32 (pos binary32) (by decide) (Nat.le_of_eq eq.symm))

set_option exponentiation.threshold 1024 in
/-- The exact squared boundary is in [2⁻¹⁰², 2¹²⁵]. Its rounded
binary32 word has biased exponent between 25 and 252 inclusive. -/
theorem fast_band (lo : 2^198 ≤ B) (hi : B ≤ 2^425) :
    0x0c800000 ≤ cut binary32 B ∧ cut binary32 B ≤ 0x7e000000 := by
  have left : scale binary32 * value binary32.n 0x0c800000 ≤ B := lo
  have right : B ≤ scale binary32 * value binary32.n 0x7e000000 := hi
  have low := round_mono binary32 (pos binary32) (pos binary32) (Nat.mul_le_mul_left _ left)
  have high := round_mono binary32 (pos binary32) (pos binary32) (Nat.mul_le_mul_left _ right)
  rw [round_exact binary32 (pos binary32) (by decide)] at low high
  exact ⟨low, high⟩

/-! ### Ordered comparisons, including exceptional inputs -/

/-- The lower endpoint i and upper endpoint i+1 are adjacent. Below the
negative marker both ordered tests accept. Above the positive marker both
reject. If neither guard fires, the source comparison still needs resolving. -/
def Sound (f : Format) (i H d b : Nat) : Prop :=
  (ordLt f d (f.pack true b) = true →
    ordLe f H i = true ∧ ordLt f H (i+1) = true) ∧
  (ordLt f b d = true →
    ordLe f H i = false ∧ ordLt f H (i+1) = false)

variable {i H d b : Nat}

private theorem positive_key (f : Format) {i : Nat} (hi : i ≤ f.inf) :
    word f i = zero f + i := word_pack f false hi

private theorem sound_mag (hi : i < f.inf)
    (g : (ordLt f d (f.pack true b) = true → 4 * S < midpoint4 f.n i) ∧
         (ordLt f b d = true → midpoint4 f.n i < 4 * S)) :
    Sound f i (mag f S) d b := by
  have ⟨hm, spec⟩ := mag_correct f S
  have pos0 : 0 < zero f := Nat.succ_pos _
  constructor
  · intro h
    have lt := g.1 h
    have le : mag f S ≤ i := by
      rw [← Nat.not_lt, spec i hi]
      unfold AboveSq
      omega
    simp only [ordLe, ordLt, positive_key f hm, positive_key f (Nat.le_of_lt hi),
      positive_key f (show i+1 ≤ f.inf from hi), decide_eq_true_eq]
    omega
  · intro h
    have gt := (spec i hi).mpr (Or.inl (g.2 h))
    simp only [ordLe, ordLt, positive_key f hm, positive_key f (Nat.le_of_lt hi),
      positive_key f (show i+1 ≤ f.inf from hi), decide_eq_false_iff_not]
    omega

private theorem addSquare_special (hn : f.inf < nan % f.sign)
    (h : f.inf ≤ x % f.sign ∨ a = nan ∨ a = f.inf) :
    addSquare f nan a x = nan ∨ addSquare f nan a x = f.inf := by
  unfold addSquare Fused.fma
  by_cases hx : f.inf < x % f.sign
  · have rx : Fused.read f x = .nan := by simp [Fused.read, hx]
    rw [rx]
    exact Or.inl rfl
  by_cases he : x % f.sign = f.inf
  · have rx : Fused.read f x = .infinity (decide (f.sign ≤ x)) := by
      simp [Fused.read, he]
    rw [rx]
    cases Fused.read f a with
    | nan => left; rfl
    | infinity s => cases s <;> simp [Fused.Exact.mul, Fused.Exact.scale,
        Fused.Exact.add, Fused.write, pack]
    | finite => simp [Fused.Exact.mul, Fused.Exact.scale, Fused.Exact.add, Fused.write, pack]
  have rx : Fused.read f x = .finite (EFT.signedVal f x) (decide (f.sign ≤ x)) := by
    simp [Fused.read, hx, he, EFT.signedVal]
  rw [rx]
  rcases (show a = nan ∨ a = f.inf by omega) with h | h
  · have ra : Fused.read f a = .nan := by simp [h, Fused.read, hn]
    rw [ra]
    exact Or.inl rfl
  · have ra : Fused.read f a = .infinity false := by
      simp [h, Fused.read, Nat.mod_eq_of_lt f.room, Nat.not_le.mpr f.room]
    rw [ra]
    exact Or.inr rfl

private theorem sound_special (hn : f.inf < nan % f.sign) (hi : i < f.inf) (hb : b ≤ f.inf)
    (h : H = nan ∨ H = f.inf) (hd : d = nan ∨ d = f.inf) :
    Sound f i H d b := by
  constructor
  · rcases hd with rfl | rfl <;>
      simp only [ordLt, word_nan hn, positive_key f (Nat.le_refl f.inf), word_pack f true hb,
        signed, ↓reduceIte, decide_eq_true_eq] <;> omega
  · intro _
    rcases h with rfl | rfl <;>
      simp only [ordLe, ordLt, word_nan hn, positive_key f (Nat.le_refl f.inf),
        positive_key f (Nat.le_of_lt hi), positive_key f (show i+1 ≤ f.inf from hi),
        decide_eq_false_iff_not] <;> omega

private theorem fma2_special (hn : f.inf < nan % f.sign)
    (h : f.inf ≤ x % f.sign ∨ f.inf ≤ y % f.sign) :
    fma2 f nan c x y = nan ∨ fma2 f nan c x y = f.inf := by
  apply addSquare_special hn
  exact h.elim (fun hx => Or.inr (addSquare_special hn (Or.inl hx))) Or.inl

/-- Compare correctly rounded hypot with either endpoint of the
midpoint cell. All x and y words are allowed, including NaNs and ±∞. -/
theorem hypot_guard (hn : f.inf < nan % f.sign) (hw : nan < 2 * f.sign)
    (hi : i < f.inf) (hc : cut f (midpoint4 f.n i) < f.inf)
    (hx : x < 2 * f.sign) (hy : y < 2 * f.sign) :
    let c := cut f (midpoint4 f.n i)
    Sound f i (hypot f nan x y) (fma2 f nan c x y) (bound f c 2) := by
  dsimp only
  by_cases h : x % f.sign < f.inf ∧ y % f.sign < f.inf
  · simp only [hypot, Nat.ne_of_lt h.1, Nat.ne_of_lt h.2, or_self, ↓reduceIte,
      Nat.not_lt.mpr (Nat.le_of_lt h.1), Nat.not_lt.mpr (Nat.le_of_lt h.2)]
    apply sound_mag hi
    simpa only [square, Nat.mul_add] using fma2_guard hn hw hc ⟨hx, h.1⟩ ⟨hy, h.2⟩
  · apply sound_special hn hi (round_correct f (by decide : 0 < 2) _).1 _
      (fma2_special hn (by omega))
    unfold hypot
    dsimp only
    split
    · exact Or.inr rfl
    rw [ite_eq_left (by omega)]
    exact Or.inl rfl

/-- Three-dimensional ordered comparison with no restrictions on the
input words. A NaN residual triggers neither strict guard. A positive
infinity residual rejects, including overflow from finite inputs. -/
theorem hypot3_guard (hn : f.inf < nan % f.sign) (hw : nan < 2 * f.sign)
    (hi : i < f.inf) (hc : cut f (midpoint4 f.n i) < f.inf)
    (hx : x < 2 * f.sign) (hy : y < 2 * f.sign) (hz : z < 2 * f.sign) :
    let c := cut f (midpoint4 f.n i)
    Sound f i (hypot3 f nan x y z) (fma3 f nan c x y z) (bound f c 3) := by
  dsimp only
  by_cases h : x % f.sign < f.inf ∧ y % f.sign < f.inf ∧ z % f.sign < f.inf
  · simp only [hypot3, Nat.ne_of_lt h.1, Nat.ne_of_lt h.2.1, Nat.ne_of_lt h.2.2, or_self,
      ↓reduceIte, Nat.not_lt.mpr (Nat.le_of_lt h.1), Nat.not_lt.mpr (Nat.le_of_lt h.2.1),
      Nat.not_lt.mpr (Nat.le_of_lt h.2.2)]
    apply sound_mag hi
    simpa only [square, Nat.mul_add] using
      fma3_guard hn hw hc ⟨hx, h.1⟩ ⟨hy, h.2.1⟩ ⟨hz, h.2.2⟩
  · apply sound_special hn hi (round_correct f (by decide : 0 < 2) _).1
    · unfold hypot3
      dsimp only
      split
      · exact Or.inr rfl
      rw [ite_eq_left (by omega)]
      exact Or.inl rfl
    · apply addSquare_special hn
      by_cases hz' : f.inf ≤ z % f.sign
      · exact Or.inl hz'
      exact Or.inr (fma2_special hn (by omega))

set_option exponentiation.threshold 2048 in
/-- Binary32 implementation from an exact binary64 squared midpoint p
in [2⁻¹⁰², 2¹²⁵]. Narrow p once, form the guard by integer shifts and
OR, and run nearest-even binary32 FMAs on arbitrary words. -/
theorem binary32_guard {p : Nat} (hn : binary32.inf < nan % binary32.sign)
    (hw : nan < 2 * binary32.sign) (hi : i < binary32.inf)
    (hp : value binary64.n p = midpoint4 binary32.n i * 2^774)
    (lo : 2^972 ≤ value binary64.n p) (up : value binary64.n p ≤ 2^1199)
    (hx : x < 2 * binary32.sign) (hy : y < 2 * binary32.sign) (hz : z < 2 * binary32.sign) :
    let f := binary32
    let c := round f (2^925) (value binary64.n p)
    Sound f i (hypot f nan x y) (fma2 f nan c x y) (bound2Code c) ∧
    Sound f i (hypot3 f nan x y z) (fma3 f nan c x y z) (bound3Code c) := by
  rw [hp] at lo up
  have pos774 : 0 < 2^774 := Nat.pow_pos (by decide)
  have ⟨l, u⟩ := fast_band
    (Nat.le_of_mul_le_mul_right (show 2^198 * 2^774 ≤ midpoint4 binary32.n i * 2^774 from lo) pos774)
    (Nat.le_of_mul_le_mul_right (show midpoint4 binary32.n i * 2^774 ≤ 2^425 * 2^774 from up) pos774)
  have hc := Nat.lt_of_le_of_lt u (by decide : 0x7e000000 < binary32.inf)
  have ⟨b₂, b₃, _⟩ := bound_binary32 (by omega) hc
  dsimp only
  rw [hp, narrow_binary64, ← b₂, ← b₃]
  exact ⟨hypot_guard hn hw hi hc hx hy, hypot3_guard hn hw hi hc hx hy hz⟩

end AsIf.NormGuard
