import AsIf.Optimizations.HypotExact

/-!
Narrowing a widened square root. Every binary32 midpoint and its square
are exact finite binary64 values. Rounding the sum and taking its rounded
root are monotone maps fixing these boundaries. Only equality requires
the sign of a residual.

All quantities are nonnegative grid magnitudes. S is in squared units of
the narrower format. The grid continues one point past the finite range,
so the same statements cover gradual underflow and overflow.
-/

namespace AsIf.HypotMidpoint
open Grid Format Hypot HypotExact

/-- A binary64 encoding for a sufficiently scaled 25-bit integer has
28 trailing zero bits. The exponent can be larger than 2045 here only
if the caller supplies a point on the extended grid. -/
private theorem low_bits {M E m : Nat} (hM : M < 2^25) (hE : 28 ≤ E)
    (hv : value binary64.n m = M * 2^E) : m % 2^28 = 0 := by
  let L := m / 2^52 - 1
  let N := (if m / 2^52 = 0 then 0 else 2^52) + m % 2^52
  change N * 2^L = M * 2^E at hv
  have hLE : L + 28 ≤ E := by
    by_cases h : m / 2^52 = 0
    · simpa [L, h] using hE
    have hn : 2^52 ≤ N := by dsimp [N]; rw [ite_eq_right h]; omega
    have hlt : 2^(52+L) < 2^(25+E) := by
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn)
        (hv ▸ Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (by decide)))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have hd : 2^28 ∣ N := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide : 0 < 2) (n := L))
    rw [hv, ← Nat.pow_add]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
  have := Nat.mod_eq_zero_of_dvd hd
  dsimp [N] at this
  split at this <;> omega

/-- Every threshold, including the overflow midpoint, has this exact
binary64 representation and easily recognized alignment. -/
theorem midpoint {i : Nat} (hi : i < binary32.inf) :
    ∃ m < binary64.inf, m % 2^28 = 0 ∧
      2 * value binary64.n m =
        (value binary32.n i + value binary32.n (i+1)) * 2^f32ToF64Shift := by
  obtain ⟨M, E, hM, hE, hsum⟩ := f32_midpoint_parts hi
  have hs : 2*M+1 < 2^25 := by omega
  obtain ⟨m, hm, hv⟩ := exact_binary64 (Nat.lt_trans hs (by decide))
    (show E + 924 ≤ 2045 by omega)
  refine ⟨m, hm, low_bits hs (by omega) hv, ?_⟩
  rw [hv, hsum, Nat.mul_left_comm, Nat.mul_assoc (2*M+1) (2^E),
    ← Nat.pow_add]
  apply congrArg (fun z => (2*M+1)*z)
  rw [Nat.mul_comm, ← Nat.pow_succ]
  rfl

private theorem same_cuts {k l hi : Nat} (hk : k ≤ hi) (hl : l ≤ hi)
    (h : ∀ i, i < hi → (i < k ↔ i < l)) : k = l := by
  rcases Nat.lt_trichotomy k l with lt | eq | gt
  · exact False.elim (Nat.lt_irrefl _ ((h k (Nat.lt_of_lt_of_le lt hl)).mpr lt))
  · exact eq
  · exact False.elim (Nat.lt_irrefl _ ((h l (Nat.lt_of_lt_of_le gt hk)).mp gt))

private theorem grid_lt (f : Format) {a b : Nat} :
    value f.n a < value f.n b ↔ a < b :=
  ⟨fun lt => Nat.lt_of_not_ge fun ge =>
    Nat.not_lt_of_le (monotone f.nt ge) lt, increasing f.nt⟩

/-- The root specification and the squared-integral magnitude
specification agree on a rounded grid input. -/
theorem root_mag (f : Format) {s : Nat} (hs : s < f.inf) :
    root f.n f.q s f.last = mag f (radicand f.n f.q s) := by
  have hend := f.endpoint
  obtain ⟨hr, hroot⟩ := root_correct f.precision (show s ≤ f.last by omega)
    (show 2^f.q ≤ value f.n (f.last+1) by rw [hend]; exact f.one)
  obtain ⟨hb, hmag⟩ := mag_correct f (radicand f.n f.q s)
  apply same_cuts (Nat.le_trans hr (show f.last ≤ f.inf by omega)) hb
  intro i hi
  exact (hroot i).trans (hmag i hi).symm

/-- On squared grid units, first round the sum and then round its root.
Using mag for the second step makes monotonicity explicit. -/
def wide (f : Format) (z : Nat) :=
  mag f (radicand f.n f.q (round f (2^f.q) z))

theorem wide_mono (f : Format) {x y : Nat} (h : x ≤ y) : wide f x ≤ wide f y := by
  have hd : 0 < 2^f.q := Nat.pow_pos (by decide)
  have hxy := round_mono f hd hd (Nat.mul_le_mul_left (2^f.q) h)
  exact mag_mono f (Nat.mul_le_mul_right (2^f.q) (monotone f.nt hxy))

/-- If a point and its square fit the grid, the rounded computation
fixes this point. No global forward error estimate is required. -/
theorem wide_exact (f : Format) {m p : Nat} (hm : m ≤ f.inf) (hp : p ≤ f.inf)
    (he : value f.n m ^ 2 = value f.n p * 2^f.q) :
    wide f (value f.n m ^ 2) = m := by
  unfold wide radicand
  rw [he, Nat.mul_comm (value f.n p), round_exact f (Nat.pow_pos (by decide)) hp, ← he]
  exact mag_exact_sq f hm

/-- The direction of the first quantity relative to the second. -/
def side (x y : Nat) : Ordering :=
  if x < y then .lt else if y < x then .gt else .eq

/-- Move by one widened grid point only on an aligned word.
Both the sign and the zero case matter at a true halfway input. -/
def adjust (r : Nat) (dir : Ordering) : Nat :=
  if r % 2^28 = 0 then
    match dir with
    | .lt => r-1
    | .gt => r+1
    | .eq => r
  else r

private theorem adjust_cut (f : Format) {z m r : Nat} {dir : Ordering}
    (hr : r = wide f z) (pos : 0 < m) (aligned : m % 2^28 = 0)
    (fixed : wide f (value f.n m ^ 2) = m)
    (vote : r = m → dir = side z (value f.n m ^ 2)) (odd : Prop) :
    (m < adjust r dir ∨ (m = adjust r dir ∧ odd)) ↔
    (value f.n m ^ 2 < z ∨ (value f.n m ^ 2 = z ∧ odd)) := by
  rcases Nat.lt_trichotomy r m with lt | eq | gt
  · have hz : z < value f.n m ^ 2 := by
      apply Nat.lt_of_not_ge
      intro le
      have := wide_mono f le
      omega
    have ha : adjust r dir < m := by
      unfold adjust
      split
      · cases dir <;> simp only <;> omega
      · exact lt
    simp [Nat.not_lt_of_ge (Nat.le_of_lt ha), Nat.ne_of_gt ha, Nat.not_lt_of_ge (Nat.le_of_lt hz), Nat.ne_of_gt hz]
  · rw [vote eq, eq]
    rcases Nat.lt_trichotomy z (value f.n m ^ 2) with h | h | h
    · have hlt : m - 1 < m := Nat.sub_lt pos (by decide)
      simp [adjust, aligned, side, h, Nat.not_lt_of_ge (Nat.le_of_lt hlt), Nat.ne_of_gt hlt,
        Nat.not_lt_of_ge (Nat.le_of_lt h), Nat.ne_of_gt h]
    · simp [adjust, aligned, side, h]
    · simp [adjust, aligned, side, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · have hz : value f.n m ^ 2 < z := by
      apply Nat.lt_of_not_ge
      intro le
      have := wide_mono f le
      omega
    have ha : m < adjust r dir := by
      unfold adjust
      split
      · cases dir <;> simp only <;> omega
      · exact gt
    simp [ha, hz]

private theorem scale_cut {i S m d : Nat} (h : 0 < d)
    (hm : 4 * m^2 = midpoint4 binary32.n i * d^2) :
    (m^2 < S*d^2 ∨ (m^2 = S*d^2 ∧ i%2 = 1)) ↔ AboveSq binary32.n S i := by
  have h4 : 0 < 4 := by decide
  have ha : m^2 < S*d^2 ↔ midpoint4 binary32.n i < 4*S := by
    rw [← Nat.mul_lt_mul_left h4, hm, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_right (Nat.pow_pos h)
  have he : m^2 = S*d^2 ↔ midpoint4 binary32.n i = 4*S := by
    constructor
    · intro eq
      apply Nat.mul_right_cancel (Nat.pow_pos h (n := 2))
      rw [← hm, eq, Nat.mul_assoc]
    · intro eq
      apply Nat.mul_left_cancel h4
      rw [hm, eq, Nat.mul_assoc]
  rw [ha, he]
  rfl

/-- A residual needs to be correct only when the widened square root
lands on a binary32 midpoint. The result includes both extreme cells. -/
theorem narrow_adjusted {S r : Nat} {dir : Ordering}
    (hr : r = wide binary64 (S * (2^f32ToF64Shift)^2))
    (vote : ∀ i, i < binary32.inf →
      2 * value binary64.n r =
        (value binary32.n i + value binary32.n (i+1)) * 2^f32ToF64Shift →
      r % 2^28 = 0 → ∀ p, p < binary64.inf →
      value binary64.n r ^ 2 = value binary64.n p * 2^binary64.q →
      dir = side (S * (2^f32ToF64Shift)^2) (value binary64.n r ^ 2)) :
    round binary32 (2^f32ToF64Shift) (value binary64.n (adjust r dir)) = mag binary32 S := by
  have hd : 0 < 2^f32ToF64Shift := Nat.pow_pos (by decide)
  obtain ⟨hR, cut⟩ := round_correct binary32 hd (value binary64.n (adjust r dir))
  obtain ⟨hH, cmp⟩ := mag_correct binary32 S
  apply same_cuts hR hH
  intro i hi
  obtain ⟨m, hm, aligned, mid⟩ := midpoint hi
  obtain ⟨p, hp, sq⟩ := midpoint_square hi
  have mid4 : 4 * value binary64.n m ^ 2 =
      midpoint4 binary32.n i * (2^f32ToF64Shift)^2 := by
    have h := congrArg (fun n : Nat => n ^ 2) mid
    rw [Nat.mul_pow, Nat.mul_pow] at h
    exact h
  have exactSquare : value binary64.n m ^ 2 = value binary64.n p * 2^binary64.q :=
    Nat.mul_left_cancel (by decide : 0 < 4) (mid4.trans sq.symm)
  have pos : 0 < m := by
    have hs : 0 < value binary32.n i + value binary32.n (i+1) := by
      have := increasing binary32.nt (show i < i+1 by omega)
      omega
    have hh := Nat.mul_pos hs hd
    rw [← mid] at hh
    by_cases h : m = 0
    · simp [h, value] at hh
    · omega
  have fixed := wide_exact binary64 (Nat.le_of_lt hm) (Nat.le_of_lt hp) exactSquare
  have step := adjust_cut binary64 hr pos aligned fixed (fun e => by
    subst m
    exact vote i hi mid aligned p hp exactSquare) (i%2 = 1)
  rw [cut i hi, cmp i hi, ← scale_cut hd mid4, ← step]
  unfold Above
  rw [← Nat.mul_add, Nat.mul_comm (2^f32ToF64Shift), ← mid,
      Nat.mul_lt_mul_left (by decide : 0 < 2)]
  have heq : ∀ a b, 2 * value binary64.n a = 2 * value binary64.n b ↔ a = b := by
    intro a b
    have := grid_lt binary64 (a := a) (b := b)
    have := grid_lt binary64 (a := b) (b := a)
    omega
  rw [grid_lt, heq]

/-- No intervening rounding can take the result strictly across any
binary32 midpoint. This includes the subnormal and overflow ranges. -/
theorem narrow_off_midpoints {S r : Nat}
    (hr : r = wide binary64 (S * (2^f32ToF64Shift)^2))
    (h : ∀ i, i < binary32.inf → 2 * value binary64.n r ≠
      (value binary32.n i + value binary32.n (i+1)) * 2^f32ToF64Shift) :
    round binary32 (2^f32ToF64Shift) (value binary64.n r) = mag binary32 S := by
  have ht := narrow_adjusted (dir := .eq) hr (by intro i hi eq; exact False.elim (h i hi eq))
  have same : adjust r .eq = r := by unfold adjust; split <;> rfl
  rwa [same] at ht

/-- If the widened root is unaligned no test of its distance from a
midpoint, or of the binary32 exponent range, is needed. -/
theorem narrow_unaligned {S r : Nat}
    (hr : r = wide binary64 (S * (2^f32ToF64Shift)^2))
    (h : r % 2^28 ≠ 0) :
    round binary32 (2^f32ToF64Shift) (value binary64.n r) = mag binary32 S := by
  simpa [adjust, h] using narrow_adjusted (dir := .eq) hr (by intro _ _ _ ha; contradiction)

/-- With a ≥ b, compare a+b to p by comparing b with RN(p-a).
A negative difference necessarily makes the sum larger.
All inputs and the comparison are represented by magnitude codes. -/
def residual (f : Format) (a b p : Nat) :=
  if p < a then Ordering.gt
  else side b (round f 1 (value f.n p - value f.n a))

/-- Above twice a, the distance to 2a is at least one a-spacing.
This also covers subnormal p, where p/2 need not be representable. -/
private theorem two_gap (f : Format) {a p : Nat} (le : a ≤ p)
    (h : 2 * value f.n a < value f.n p) :
    value f.n (a+1) ≤ value f.n p - value f.n a := by
  have hd : spacing f.n a ∣ spacing f.n p := by
    unfold spacing
    exact Nat.pow_dvd_pow _ (Nat.sub_le_sub_right (Nat.div_le_div_right le) 1)
  have hpa : spacing f.n a ∣ value f.n p :=
    Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
  have haa : spacing f.n a ∣ 2 * value f.n a :=
    Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  have g : 2 * value f.n a + spacing f.n a ≤ value f.n p := by
    obtain ⟨i, hi⟩ := haa
    obtain ⟨j, hj⟩ := hpa
    rw [hi, hj] at h ⊢
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left h)
  rw [step f.nt]
  omega

/-- A single rounded subtraction and comparison resolve the exact
three-way relation of the two-term sum to a representable target. -/
theorem residual_correct (f : Format) {a b p : Nat}
    (ha : a < f.inf) (hb : b ≤ a) (hp : p < f.inf) :
    residual f a b p = side (value f.n a + value f.n b) (value f.n p) := by
  unfold residual
  split
  next h =>
    have := increasing f.nt h
    unfold side
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  next h =>
    have le := Nat.le_of_not_gt h
    have vap := monotone f.nt le
    by_cases near : value f.n p ≤ 2 * value f.n a
    · obtain ⟨d, hd, hv⟩ := hypot_sterbenz_exact f ha hp vap near
      have he := round_exact f (d := 1) (by decide) (Nat.le_of_lt hd)
      rw [Nat.one_mul, hv] at he
      rw [he]
      unfold side
      have h1 := grid_lt f (a := b) (b := d)
      have h2 := grid_lt f (a := d) (b := b)
      have lt : b < d ↔ value f.n a + value f.n b < value f.n p := by omega
      have gt : d < b ↔ value f.n p < value f.n a + value f.n b := by omega
      simp only [lt, gt]
    · have gap := two_gap f le (Nat.lt_of_not_ge near)
      have mono := round_mono f (d := 1) (e := 1) (by decide) (by decide)
        (Nat.mul_le_mul_left 1 gap)
      have exactNext := round_exact f (d := 1) (by decide) (show a+1 ≤ f.inf by omega)
      rw [Nat.one_mul] at exactNext
      rw [exactNext] at mono
      have vb := monotone f.nt hb
      unfold side
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- Operations on binary64 and binary32 magnitude words. The two exact
squares are computed separately, so both are available to the repair. -/
def square (x : Nat) :=
  round binary64 (2^binary64.q) ((value binary32.n x * 2^f32ToF64Shift)^2)

def add (a b : Nat) :=
  round binary64 1 (value binary64.n a + value binary64.n b)

def repair (a b r : Nat) :=
  let p := round binary64 (2^binary64.q) (value binary64.n r ^ 2)
  let dir := if b ≤ a then residual binary64 a b p else residual binary64 b a p
  round binary32 (2^f32ToF64Shift) (value binary64.n (adjust r dir))

def algorithm (x y : Nat) :=
  let a := square x
  let b := square y
  let r := root binary64.n binary64.q (add a b) binary64.last
  repair a b r

private theorem side_scale {d : Nat} (hd : 0 < d) (x y : Nat) :
    side (x*d) (y*d) = side x y := by
  unfold side
  simp only [Nat.mul_lt_mul_right hd]

theorem repair_correct {a b r S : Nat} (ha : a < binary64.inf) (hb : b < binary64.inf)
    (hs : (value binary64.n a + value binary64.n b) * 2^binary64.q =
      S * (2^f32ToF64Shift)^2)
    (hr : r = wide binary64 (S * (2^f32ToF64Shift)^2)) :
    repair a b r = mag binary32 S := by
  have hd : 0 < 2^binary64.q := Nat.pow_pos (by decide)
  unfold repair
  apply narrow_adjusted hr
  intro _ _ _ _ p hp he
  have hex := round_exact binary64 hd (Nat.le_of_lt hp)
  rw [he, Nat.mul_comm (value binary64.n p), hex, ← hs, Nat.mul_comm (2^binary64.q),
    side_scale hd]
  split
  next h => exact residual_correct binary64 ha h hp
  next h =>
    rw [Nat.add_comm (value binary64.n a)]
    exact residual_correct binary64 hb (by omega) hp

private theorem sum_bound {x y : Nat} (hx : x < binary32.inf) (hy : y < binary32.inf) :
    (value binary32.n x ^ 2 + value binary32.n y ^ 2) * (2^f32ToF64Shift)^2 ≤
    2^binary64.q * value binary64.n binary64.last := by
  have b (i : Nat) (hi : i < binary32.inf) :
      value binary32.n i ^ 2 ≤ value binary32.n binary32.last ^ 2 :=
    Nat.pow_le_pow_left (monotone binary32.nt (Nat.le_sub_one_of_lt hi)) _
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (b x hx) (b y hy)))
    (by decide +kernel)

/-- Every finite pair of binary32 magnitudes, with no exponent gap or
rounding-cell exclusion. The sum and root are rounded in binary64.
The final nearest-even conversion covers subnormals and overflow. -/
theorem algorithm_correct {x y : Nat} (hx : x < binary32.inf) (hy : y < binary32.inf) :
    algorithm x y = mag binary32 (value binary32.n x ^ 2 + value binary32.n y ^ 2) := by
  let D := 2^binary64.q
  let S := value binary32.n x ^ 2 + value binary32.n y ^ 2
  let Z := S * (2^f32ToF64Shift)^2
  let A := value binary64.n (square x) + value binary64.n (square y)
  have hd : 0 < D := Nat.pow_pos (by decide)
  have sq {i} (hi : i < binary32.inf) :
      square i < binary64.inf ∧
      value binary64.n (square i) * D = value binary32.n i ^ 2 * (2^f32ToF64Shift)^2 := by
    obtain ⟨p, hp, he, hv⟩ := widen_f32_sq_exact hi
    unfold square
    rw [he]
    rw [Nat.mul_pow] at hv
    exact ⟨hp, hv⟩
  obtain ⟨ha, hax⟩ := sq hx
  obtain ⟨hb, hby⟩ := sq hy
  have hs : A * D = Z := by
    dsimp only [A, Z, S]
    rw [Nat.add_mul, hax, hby, ← Nat.add_mul]
  have hadd : add (square x) (square y) = round binary64 D Z := by
    have e : D * A = 1 * Z := by rw [Nat.mul_comm, hs, Nat.one_mul]
    exact Nat.le_antisymm (round_mono binary64 (by decide) hd (Nat.le_of_eq e))
      (round_mono binary64 hd (by decide) (Nat.le_of_eq e.symm))
  have fin : round binary64 D Z < binary64.inf := by
    have hmax := sum_bound hx hy
    have hhi := round_mono binary64 hd hd (Nat.mul_le_mul_left D hmax)
    have hlast : binary64.last < binary64.inf := by decide
    rw [round_exact binary64 hd (Nat.le_of_lt hlast)] at hhi
    exact Nat.lt_of_le_of_lt hhi hlast
  apply repair_correct ha hb hs
  rw [hadd, root_mag binary64 fin]
  rfl

/-- Nonnegative result word. Ignore exception flags and canonicalize NaNs.
Both signs of infinity dominate all NaNs, including signaling NaNs. -/
def result32 (x y : BitVec 32) :=
  let a := x.toNat % 0x80000000
  let b := y.toNat % 0x80000000
  if a = 0x7f800000 ∨ b = 0x7f800000 then 0x7f800000
  else if a < 0x7f800000 ∧ b < 0x7f800000 then algorithm a b
  else 0x7fc00000

theorem result32_correct (x y : BitVec 32) :
    result32 x y = hypot binary32 0x7fc00000 x.toNat y.toNat := by
  unfold result32 hypot
  have h1 : binary32.inf = 0x7f800000 := rfl
  have h2 : binary32.sign = 0x80000000 := rfl
  simp only [h1, h2]
  split
  · rfl
  · split
    next h =>
      rw [ite_eq_right (by omega)]
      exact algorithm_correct h.1 h.2
    next h => rw [ite_eq_left (by omega)]

end AsIf.HypotMidpoint
