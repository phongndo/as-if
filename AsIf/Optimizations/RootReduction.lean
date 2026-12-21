import AsIf.Float.Unary32

/-!
Direct binary32 reciprocal square root on positive finite inputs.
A word contributes its exact magnitude in units of 2⁻¹⁴⁹. For the
midpoint between words i and i+1, multiply the square of the sum of
their magnitudes by the input magnitude. Comparing this product to
2^(3·149+2) locates 1/√x relative to the midpoint.

The reduction theorem assumes only that the reduced computation passes
the two strict midpoint tests. It concerns result words in nearest-even
mode with gradual underflow. It does not model rounded Newton steps,
residuals, special inputs, exception flags, or machine instructions.
-/

namespace AsIf.RootReduction
open Grid Format IEEE754

local notation "N" => (0x800000 : Nat)
local notation "V" => value N
local notation "half32" => (0x3f000000 : Nat)
local notation "one32" => (0x3f800000 : Nat)
local notation "four32" => (0x40800000 : Nat)

set_option exponentiation.threshold 512

def target : Nat := 2 ^ (3 * binary32.q + 2)

def side (x i : Nat) : Nat := V x * midpoint4 N i

/-- Both actual neighboring grid points are used, including on a
power-of-two boundary where the lower spacing may be smaller. -/
def Correct (x y : Nat) : Prop :=
  N ≤ y ∧ y < binary32.inf ∧ side x (y-1) < target ∧ target < side x y

private theorem value_mono {i j : Nat} (h : i ≤ j) : V i ≤ V j := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (increasing (by decide) lt)

private theorem side_mono {x z i j : Nat} (hx : x ≤ z) (hi : i ≤ j) :
    side x i ≤ side z j :=
  Nat.mul_le_mul (value_mono hx) (Nat.pow_le_pow_left
    (Nat.add_le_add (value_mono hi) (value_mono (Nat.succ_le_succ hi))) _)

/-- The midpoint has an odd factor greater than one whenever i is
nonzero. The first midpoint is below the answer for any finite x. -/
theorem no_tie {x : Nat} (fin : x < binary32.inf) (i : Nat) : side x i ≠ target := by
  by_cases z : i = 0
  · subst i
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (side_mono (Nat.le_of_lt fin) (Nat.le_refl 0))
      (by decide))
  let a := 2 * Dyadic.mant N i + 1
  have odd : a.Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, show a = 1 + 2 * Dyadic.mant N i by omega,
      Nat.gcd_add_mul_left_left, Nat.gcd_one_left]
  have big : 1 < a := by
    unfold a Dyadic.mant
    split <;> omega
  intro eq
  have dvd : a ∣ 1 * 2 ^ (3 * binary32.q + 2) := by
    rw [Nat.one_mul, ← show side x i = 2 ^ (3 * binary32.q + 2) from eq]
    change a ∣ value binary32.n x * (value binary32.n i + value binary32.n (i+1))^2
    rw [Division.midpoint, Nat.pow_two]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right ..) _) _
  have := Nat.le_of_dvd (by decide : 0 < 1) ((odd.pow_right _).dvd_of_dvd_mul_right dvd)
  omega

/-- Independent reference using a binary search of the true grid. -/
def direct (x : Nat) : Nat :=
  bisect (fun i => decide (side x i < target)) 0 binary32.inf

theorem direct_correct {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    Correct x (direct x) := by
  have init : Initial (fun i => decide (side x i < target)) := by
    intro i j lt
    simp only [decide_eq_true_eq]
    exact Nat.lt_of_le_of_lt (side_mono (Nat.le_refl x) (Nat.le_of_lt lt))
  have ⟨_, _, edge⟩ := bisect_correct init 0 binary32.inf (Nat.zero_le _)
  have cut (i) (hi : i < binary32.inf) : i < direct x ↔ side x i < target :=
    (edge i (Nat.zero_le _) hi).trans decide_eq_true_iff
  have lo : N < direct x := (cut N (by decide)).mpr
    (Nat.lt_of_le_of_lt (side_mono (Nat.le_of_lt fin) (Nat.le_refl N)) (by decide))
  have hi : direct x < binary32.inf := by
    have h : target < side x binary32.last := Nat.lt_of_lt_of_le (by decide)
      (side_mono (show 1 ≤ x by omega) (Nat.le_refl binary32.last))
    have := (not_congr (cut binary32.last (by decide))).mpr (Nat.not_lt.mpr (Nat.le_of_lt h))
    unfold Format.last at this
    omega
  refine ⟨Nat.le_of_lt lo, hi, (cut _ (by omega)).mp (by omega), ?_⟩
  have := (not_congr (cut (direct x) hi)).mp (Nat.lt_irrefl _)
  have := no_tie fin (direct x)
  omega

/-- Strict midpoint tests imply the cut at every index and determine
the answer uniquely. -/
theorem Correct.cut {x y : Nat} (h : Correct x y) (i : Nat) :
    i < y ↔ side x i < target := by
  constructor
  · intro lt
    exact Nat.lt_of_le_of_lt (side_mono (Nat.le_refl x) (by omega : i ≤ y-1)) h.2.2.1
  · intro lt
    apply Nat.lt_of_not_ge
    intro le
    exact Nat.lt_irrefl target (Nat.lt_trans (Nat.lt_of_lt_of_le h.2.2.2
      (side_mono (Nat.le_refl x) le)) lt)

theorem correct_iff {x y : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    Correct x y ↔ y = direct x := by
  have h := direct_correct pos fin
  constructor
  · intro ok
    have same (i) := (ok.cut i).trans (h.cut i).symm
    have := same y
    have := same (direct x)
    omega
  · rintro rfl
    exact h

theorem reduced_range {a y : Nat} (lo : one32 ≤ a) (hi : a < four32)
    (low : side a (y-1) < target) (high : target < side a y) :
    half32 ≤ y ∧ y ≤ one32 := by
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have h : side a y < target := Nat.lt_of_le_of_lt
      (side_mono (Nat.le_of_lt hi) (show y ≤ half32-1 by omega)) (by decide)
    exact Nat.lt_asymm h high
  · apply Nat.le_of_not_gt
    intro gt
    have h : target < side a (y-1) := Nat.lt_of_lt_of_le (by decide)
      (side_mono lo (show one32 ≤ y-1 by omega))
    exact Nat.lt_asymm h low

/-- The scalar path multiplies a positive subnormal by 2^24.
The modeled binary32 multiplication returns an exact normal word. -/
theorem lift_exact {x : Nat} (pos : 0 < x) (tiny : x < N) (nan : Nat) :
    let u := fmul binary32 .rn nan x 0x4b800000
    N ≤ u ∧ u < binary32.inf ∧ V u = V x * 2^24 := by
  have fin : x < binary32.inf := by change x < 0x7f800000; omega
  let p := Unary32.normalize x
  obtain ⟨lo, hi, elo, _, eq⟩ := Unary32.normalize_spec pos fin
  change N ≤ p.m at lo
  change p.m < 2*N at hi
  change 10 ≤ p.e at elo
  have ehi : p.e ≤ 33 := by
    simp [p, Unary32.normalize, Nat.div_eq_of_lt tiny]
  let j := (p.e-9)*N + p.m
  have bounds : N ≤ j ∧ j < binary32.inf := by
    change N ≤ j ∧ j < 0x7f800000
    unfold j
    omega
  have val : V j = V x * 2^24 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2^9)
    rw [(Unary32.cell (j := p.e-9) (Or.inr lo) hi).1,
      Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 9 ≤ p.e),
      Nat.mul_assoc, ← Nat.pow_add]
    exact eq.symm
  have mul : fmul binary32 .rn nan x 0x4b800000 = j := by
    rw [fmul_nonneg_rn binary32 nan fin (by decide)]
    change round binary32 _ (V x * V 0x4b800000) = j
    rw [show V 0x4b800000 = 2^24 * 2^binary32.q by decide,
      ← Nat.mul_assoc, ← val, Nat.mul_comm]
    exact round_exact _ (Nat.pow_pos (by decide)) (Nat.le_of_lt bounds.2)
  rw [mul]
  exact ⟨bounds.1, bounds.2, val⟩

def normalize (x : Nat) : Nat :=
  if x < N then fmul binary32 .rn 0x7fc00000 x 0x4b800000 else x

/-- Number of factors of four introduced by normalization. -/
def lift (x : Nat) : Nat := if x < N then 12 else 0

theorem normalize_spec {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    N ≤ normalize x ∧ normalize x < binary32.inf ∧
    V (normalize x) = V x * 2^(2*lift x) := by
  unfold normalize lift
  by_cases tiny : x < N
  · rw [ite_eq_left tiny, ite_eq_left tiny]
    exact lift_exact pos tiny _
  · simp [tiny, fin, Nat.le_of_not_gt tiny]

/-- Unbiased exponent after accounting for the optional lift. Euclidean
division by two agrees with a signed arithmetic right shift here. -/
def exponent (x : Nat) : Int := ↑(normalize x / N) - 127 - 2 * (lift x : Int)

def scale (x : Nat) : Int := exponent x / 2

def reduce (x : Nat) : Nat :=
  (127 + (exponent x - 2 * scale x).toNat) * N + normalize x % N

def restore (x y : Nat) : Nat :=
  (↑(y / N) - scale x).toNat * N + y % N

theorem scale_scalar (x : Nat) :
    scale x = if exponent x ≥ 0 then exponent x / 2 else -((-exponent x + 1) / 2) := by
  unfold scale
  split <;> omega

theorem scale_bounds {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    -75 ≤ scale x ∧ scale x ≤ 63 := by
  have ⟨lo, hi, _⟩ := normalize_spec pos fin
  change normalize x < 0x7f800000 at hi
  have bound : lift x ≤ 12 := by unfold lift; split <;> omega
  unfold scale exponent
  omega

theorem reduce_bounds (x : Nat) : one32 ≤ reduce x ∧ reduce x < four32 := by
  unfold reduce scale
  omega

/-- The scalar exponent assembly is in range. The signed subtraction
is also an equality at the level of whole words. -/
theorem restore_spec {x y : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (lo : half32 ≤ y) (hi : y ≤ one32) :
    63 ≤ restore x y / N ∧ restore x y / N ≤ 202 ∧
    (restore x y : Int) = ↑y - scale x * 0x800000 := by
  have ⟨left, right⟩ := scale_bounds pos fin
  unfold restore
  omega

private theorem side_fields (x i : Nat) :
    side x i = Dyadic.mant N x * (2 * Dyadic.mant N i + 1)^2 *
      2^(x / N - 1 + (i / N - 1)*2) := by
  change value binary32.n x * (value binary32.n i + value binary32.n (i+1))^2 = _
  rw [Division.midpoint]
  change V x * ((2 * Dyadic.mant N i + 1) * spacing N i)^2 = _
  rw [Dyadic.fields, Dyadic.shift, spacing, Nat.mul_pow,
    Nat.mul_mul_mul_comm, ← Nat.pow_mul, ← Nat.pow_add]

private theorem normal_side {x i : Nat} (hx : N ≤ x) (hi : N ≤ i) :
    side x i = (N + x % N) * (2 * (N + i % N) + 1)^2 *
      2^(x / N - 1 + (i / N - 1)*2) := by
  rw [side_fields, Dyadic.mant, Dyadic.mant,
    ite_eq_right (show x / N ≠ 0 by omega), ite_eq_right (show i / N ≠ 0 by omega)]

/-- A midpoint indexed by its lower endpoint has exactly the same
scaled product after restoring the answer's exponent. This handles
the predecessor and the successor even at a binade boundary. -/
theorem side_transport {x i j : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (hi : N ≤ i) (hj : N ≤ j) (shift : (i : Int) = ↑j - scale x * 0x800000) :
    side x i = side (reduce x) j := by
  have ⟨norm, _, val⟩ := normalize_spec pos fin
  have red : N ≤ reduce x := Nat.le_trans (by decide) (reduce_bounds x).1
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := 2*lift x) (by decide : 0 < 2))
  have up : side x i * 2^(2*lift x) = side (normalize x) i := by
    rw [side, side, val, Nat.mul_right_comm]
  rw [up, normal_side norm hi, normal_side red hj,
    Nat.mul_assoc _ (2^_) (2^_), ← Nat.pow_add]
  have a : normalize x % N = reduce x % N := by unfold reduce; omega
  have b : i % N = j % N := by omega
  have e : normalize x / N - 1 + (i / N - 1)*2 =
      reduce x / N - 1 + (j / N - 1)*2 + 2*lift x := by
    unfold reduce scale exponent at *
    omega
  rw [a, b, e]

/-- Transport of both strict midpoint inequalities through the
binary32 reduction and restoration, including positive subnormals.
No range hypothesis on the reduced answer is required. -/
theorem transport {x y : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (low : side (reduce x) (y-1) < target) (high : target < side (reduce x) y) :
    Correct x (restore x y) := by
  have ⟨left, right⟩ := reduce_bounds x
  have ⟨lo, hi⟩ := reduced_range left right low high
  have ⟨emin, emax, shift⟩ := restore_spec pos fin lo hi
  refine ⟨by omega, by change _ < 0x7f800000; omega, ?_, ?_⟩
  · rw [side_transport (j := y-1) pos fin (by omega) (by omega) (by omega)]
    exact low
  · rw [side_transport pos fin (by omega) (by omega) shift]
    exact high

/-- Reference equality for direct RN32(1/√x) on the full positive
finite domain. The reduced interval has exactly 2^24 input words. -/
theorem direct_reduce {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    restore x (direct (reduce x)) = direct x := by
  have ⟨lo, hi⟩ := reduce_bounds x
  have h := direct_correct (Nat.lt_of_lt_of_le (by decide) lo)
    (Nat.lt_trans hi (by decide))
  exact (correct_iff pos fin).mp (transport pos fin h.2.2.1 h.2.2.2)

/-! ### Integer oracle in tests/kernels/rsqrt_cr.c -/

/-- Algebra of the guarded comparison in the C oracle. The explicit
bounds below justify the product widths and the shift cutoffs. -/
def compactSide (a : Nat) (s : Int) (m : Nat) (e : Int) : Int :=
  let shift := -s - 2*e
  if 75 ≤ shift then -1
  else if shift < 0 then 1
  else
    let lhs := m*m*a
    let rhs := 2^shift.toNat
    (if lhs > rhs then 1 else 0) - (if lhs < rhs then 1 else 0)

/-- The intermediate square fits unsigned 64 bits, and the final
product fits unsigned 128 bits. -/
theorem product_bounds {a m : Nat} (ha : a < 2^24) (hm : m < 2^25) :
    m*m < 2^50 ∧ m*m*a < 2^74 := by
  have sq := Nat.mul_lt_mul_of_lt_of_lt hm hm
  have prod := Nat.mul_lt_mul_of_lt_of_lt sq ha
  exact ⟨sq, prod⟩

private theorem compact_spec {a m n : Nat} {s e : Int} (ha : 0 < a) (hm : 0 < m)
    (small : m*m*a < 2^74) (shift : -s - 2*e = 449 - (n : Int)) :
    (compactSide a s m e < 0 ↔ m*m*a * 2^n < target) ∧
    (0 < compactSide a s m e ↔ target < m*m*a * 2^n) := by
  dsimp only [compactSide]
  split
  · have h : m*m*a * 2^n < target := by
      apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide)))
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by change 74+n ≤ 449; omega)
    omega
  split
  · have h : target < m*m*a * 2^n := Nat.lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by decide) (by change 449 < n; omega))
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hm hm) ha))
    omega
  have h : target = 2^(-s-2*e).toNat * 2^n := by
    rw [← Nat.pow_add, show (-s-2*e).toNat+n = 449 by omega]
    rfl
  rw [h, Nat.mul_lt_mul_right (Nat.pow_pos (by decide)),
    Nat.mul_lt_mul_right (Nat.pow_pos (by decide))]
  split <;> split <;> omega

private theorem compact_cut {x : Nat} (pos : 0 < x) (i : Nat) :
    let cmp := compactSide (Dyadic.mant N x) (↑(x/N-1) - 149)
      (2 * Dyadic.mant N i + 1) (↑(i/N-1) - 150)
    (cmp < 0 ↔ side x i < target) ∧ (0 < cmp ↔ target < side x i) := by
  have ha : 0 < Dyadic.mant N x := by unfold Dyadic.mant; split <;> omega
  have hm := Division.mant_lt (by decide : 0 < N) i
  have sq := product_bounds (Division.mant_lt (by decide : 0 < N) x)
    (by omega : 2 * Dyadic.mant N i + 1 < 2^25)
  rw [side_fields, Nat.pow_two, Nat.mul_comm (Dyadic.mant N x)]
  exact compact_spec ha (by omega) sq.2 (by omega)

/-- Positive finite input branch of the integer oracle, including
the finer lower spacing at a normal power of two above min-normal. -/
def valid (x y : Nat) : Prop :=
  N ≤ y ∧ y < binary32.inf ∧
  let a := if x < N then x else N + x % N
  let s : Int := if x < N then -149 else ↑(x/N) - 150
  let e : Int := ↑(y/N) - 150
  let b := N + y % N
  let finer : Nat := if b = N ∧ y > N then 1 else 0
  compactSide a s ((b <<< (1+finer))-1) (e-1-finer) < 0 ∧
    0 < compactSide a s (2*b+1) (e-1)

private theorem lower_fields {y : Nat} (normal : N ≤ y) :
    let b := N + y % N
    let finer : Nat := if b = N ∧ y > N then 1 else 0
    (b <<< (1+finer))-1 = 2 * Dyadic.mant N (y-1) + 1 ∧
    (↑(y/N) - 150 - 1 - finer : Int) = ↑((y-1)/N-1) - 150 := by
  dsimp only
  rw [Nat.shiftLeft_eq]
  unfold Dyadic.mant
  split <;> split <;> omega

/-- The guarded, compact integer test accepts exactly the reference
result, for arbitrary proposed y including incorrect words. -/
theorem valid_iff {x y : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    valid x y ↔ y = direct x := by
  rw [← correct_iff pos fin]
  unfold valid Correct
  by_cases normal : N ≤ y
  · have a : (if x < N then x else N + x % N) = Dyadic.mant N x := by
      unfold Dyadic.mant
      split <;> split <;> omega
    have s : (if x < N then -149 else ↑(x/N) - 150 : Int) = ↑(x/N-1) - 149 := by
      split <;> omega
    have b : 2*(N+y%N)+1 = 2 * Dyadic.mant N y + 1 := by
      unfold Dyadic.mant
      rw [ite_eq_right (show y/N ≠ 0 by omega)]
    have e : (↑(y/N) - 150 - 1 : Int) = ↑(y/N-1) - 150 := by omega
    dsimp only
    rw [a, s, (lower_fields normal).1, (lower_fields normal).2,
      b, e, (compact_cut pos (y-1)).1, (compact_cut pos y).2]
  · simp [normal]

/-- An arbitrary reduced core validated on all 2^24 words in [1,4)
gives the direct result for every positive finite input under this
normalization and exponent restoration. -/
theorem from_reduced_test (core : Nat → Nat)
    (sweep : ∀ a, one32 ≤ a → a < four32 → valid a (core a))
    {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    restore x (core (reduce x)) = direct x := by
  have ⟨lo, hi⟩ := reduce_bounds x
  have eq := (valid_iff (Nat.lt_of_lt_of_le (by decide) lo)
    (Nat.lt_trans hi (by decide))).mp (sweep _ lo hi)
  rw [eq, direct_reduce pos fin]

/-! ### Word arithmetic of a positive normal vector lane -/

def laneExponent (u : BitVec 32) := (u >>> 23) - 127

def laneReduce (u : BitVec 32) :=
  ((127 + (laneExponent u &&& 1)) <<< 23) ||| (u &&& 0x007fffff)

def laneRestore (u y : BitVec 32) :=
  y - ((laneExponent u).sshiftRight 1 <<< 23)

private theorem lane_exponent {u : BitVec 32} (normal : N ≤ u.toNat) :
    (laneExponent u).toInt = exponent u.toNat := by
  have := u.isLt
  rw [exponent, normalize, lift, ite_eq_right (Nat.not_lt.mpr normal),
    ite_eq_right (Nat.not_lt.mpr normal), BitVec.toInt_eq_toNat_cond, laneExponent,
    BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (127 : BitVec 32).toNat = 127 from rfl]
  split <;> omega

theorem lane_reduce {u : BitVec 32} (normal : N ≤ u.toNat) :
    (laneReduce u).toNat = reduce u.toNat := by
  have odd : (laneExponent u &&& 1).toNat =
      (exponent u.toNat - 2 * scale u.toNat).toNat := by
    rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 2^1-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, scale]
    have h := lane_exponent normal
    rw [BitVec.toInt_eq_toNat_cond] at h
    split at h <;> omega
  have low : (u &&& 0x007fffff).toNat = u.toNat % N :=
    Nat.and_two_pow_sub_one_eq_mod _ 23
  rw [laneReduce, BitVec.toNat_or, low, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    show (127 : BitVec 32).toNat = 127 from rfl, odd]
  have ok : ((127 + (exponent u.toNat - 2 * scale u.toNat).toNat) % 2^32) <<< 23 < 2^32 := by
    rw [Nat.shiftLeft_eq, scale]
    omega
  rw [Nat.mod_eq_of_lt ok, ← Nat.shiftLeft_add_eq_or_of_lt
    (show u.toNat % N < 2^23 from Nat.mod_lt _ (by decide)),
    Nat.shiftLeft_eq, reduce, normalize, ite_eq_right (Nat.not_lt.mpr normal), scale]
  omega

theorem lane_restore {u y : BitVec 32} (normal : N ≤ u.toNat) (fin : u.toNat < binary32.inf)
    (lo : half32 ≤ y.toNat) (hi : y.toNat ≤ one32) :
    (laneRestore u y).toNat = restore u.toNat y.toNat := by
  have k : (laneExponent u).sshiftRight 1 = BitVec.ofInt 32 (scale u.toNat) := by
    rw [← BitVec.ofInt_toInt (x := (laneExponent u).sshiftRight 1), BitVec.toInt_sshiftRight,
      lane_exponent normal, Int.shiftRight_eq_div_pow]
    rfl
  have ⟨emin, emax, shift⟩ := restore_spec (by omega) fin lo hi
  rw [laneRestore, k, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofInt]
  omega

/-- The lane's logical shift, parity mask, arithmetic right shift
and wrapping subtraction implement the proved reduction and transport.
The reduced core's two tests remain premises. -/
theorem lane_transport {u y : BitVec 32} (normal : N ≤ u.toNat)
    (fin : u.toNat < binary32.inf) (test : valid (laneReduce u).toNat y.toNat) :
    (laneRestore u y).toNat = direct u.toNat := by
  rw [lane_reduce normal] at test
  have ⟨lo, hi⟩ := reduce_bounds u.toNat
  have eq := (valid_iff (Nat.lt_of_lt_of_le (by decide) lo)
    (Nat.lt_trans hi (by decide))).mp test
  have h := (correct_iff (Nat.lt_of_lt_of_le (by decide) lo)
    (Nat.lt_trans hi (by decide))).mpr eq
  have ⟨left, right⟩ := reduced_range lo hi h.2.2.1 h.2.2.2
  rw [lane_restore normal fin left right, eq, direct_reduce (by omega) fin]

/-- Subtracting the word for one and retaining the high byte rounds
the unbiased exponent down to an even integer, in exponent-field units. -/
def fastDelta (u : BitVec 32) := (u - 0x3f800000) &&& 0xff000000

def fastReduce (u : BitVec 32) := u - fastDelta u

def fastRestore (u y : BitVec 32) := y - (fastDelta u).sshiftRight 1

theorem fast_delta {u : BitVec 32} (normal : N ≤ u.toNat) (fin : u.toNat < binary32.inf) :
    (fastDelta u).toInt = scale u.toNat * 0x1000000 := by
  change u.toNat < 0x7f800000 at fin
  rw [scale, exponent, normalize, lift, ite_eq_right (Nat.not_lt.mpr normal),
    ite_eq_right (Nat.not_lt.mpr normal), BitVec.toInt_eq_toNat_cond, fastDelta,
    show (0xff000000 : BitVec 32) = BitVec.allOnes 32 <<< 24 from rfl,
    ← BitVec.shiftLeft_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
    show (0x3f800000 : BitVec 32).toNat = one32 from rfl]
  split <;> omega

theorem fast_reduce {u : BitVec 32} (normal : N ≤ u.toNat) (fin : u.toNat < binary32.inf) :
    (fastReduce u).toNat = reduce u.toNat := by
  have delta := fast_delta normal fin
  have e : exponent u.toNat = ↑(u.toNat/N) - 127 := by
    simp [exponent, normalize, lift, Nat.not_lt.mpr normal]
  rw [BitVec.toInt_eq_toNat_cond] at delta
  rw [fastReduce, BitVec.toNat_sub, reduce, normalize, ite_eq_right (Nat.not_lt.mpr normal)]
  rw [scale, e] at delta ⊢
  split at delta <;> omega

theorem fast_restore {u : BitVec 32} (normal : N ≤ u.toNat) (fin : u.toNat < binary32.inf)
    (y : BitVec 32) : fastRestore u y = laneRestore u y := by
  have h : (fastDelta u).sshiftRight 1 = BitVec.ofInt 32 (scale u.toNat * 0x800000) := by
    rw [← BitVec.ofInt_toInt (x := (fastDelta u).sshiftRight 1), BitVec.toInt_sshiftRight,
      fast_delta normal fin, Int.shiftRight_eq_div_pow]
    congr 1
    omega
  rw [fastRestore, h, BitVec.ofInt_mul, laneRestore, BitVec.shiftLeft_eq_mul_twoPow,
    ← BitVec.ofInt_toInt (x := (laneExponent u).sshiftRight 1), BitVec.toInt_sshiftRight,
    lane_exponent normal, Int.shiftRight_eq_div_pow]
  rfl

/-- Correctness of the high-byte variant under the same reduced test. -/
theorem fast_transport {u y : BitVec 32} (normal : N ≤ u.toNat)
    (fin : u.toNat < binary32.inf) (test : valid (fastReduce u).toNat y.toNat) :
    (fastRestore u y).toNat = direct u.toNat := by
  rw [fast_restore normal fin]
  apply lane_transport normal fin
  rw [lane_reduce normal, ← fast_reduce normal fin]
  exact test

end AsIf.RootReduction
