import AsIf.Optimizations.UpBridge
import AsIf.Optimizations.DirectIEEE

/-!
Single-lane binary32 arithmetic for a compensated reciprocal square
root with a late upward rounding. The input word and the seed word
are used directly. Normalization and exponent restoration appear only
in the proof. The output word is observable. The seed source, floating
point status flags and instruction selection are outside this model.
-/

namespace AsIf.LateIEEE

open DyadicBridge (Represents mul fma)
open EFT.Lane (F Word finite val)
open Round24 (rn)
open RootReduction
open DirectGrid (coefficient)
open DirectLate (scaled)

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N

set_option exponentiation.threshold 2048

/-- The FMA flags negate the product and the addend respectively.
0x3e900000 is 9/32. Only the mode of the product r·v varies. -/
def laneWith (mode : IEEE754.RMode) (x g : Word) : Word :=
  let s := mul x g
  let e := fma x g s false true
  let t := fma s g 0x3f800000 true false
  let r := fma e g t true false
  let v := fma 0x3e900000 t 0x3f000000 false false
  let u := BitVec.ofNat 32 (IEEE754.fmul F mode 0x7fc00000 r.toNat v.toNat)
  fma g u g false false

/-- The specified arithmetic uses roundTowardPositive on r·v. -/
def lane (x g : Word) : Word := laneWith .ru x g

/-- For positive x and g and a radius b in [0,2²⁴], squaring the
endpoints gives the exact condition |g·√x−1| ≤ b·2⁻²⁴. -/
def SeedAt (radius : Rat) (x g : Word) : Prop :=
  let a := (V x.toNat : Rat)/2^149
  let y := (V g.toNat : Rat)/2^149
  0 < g.toNat ∧ g.toNat < F.inf ∧
    (1-radius/2^24)^2 ≤ a*y*y ∧ a*y*y ≤ (1+radius/2^24)^2

/-- A positive finite estimate with |g·√x−1| ≤ (5/2)·2⁻²⁴.
No estimate instruction is assumed. -/
def Seed (x g : Word) : Prop := SeedAt (5/2) x g

theorem seed_iff (x g : Word) :
    Seed x g ↔ 0 < g.toNat ∧ g.toNat < F.inf ∧
      (2^25-5)^2*2^397 ≤ V x.toNat * V g.toNat * V g.toNat ∧
      V x.toNat * V g.toNat * V g.toNat ≤ (2^25+5)^2*2^397 := by
  unfold Seed SeedAt
  rw [← Rat.natCast_le_natCast, ← Rat.natCast_le_natCast, show 2^25-5 = 33554427 by decide]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add, Rat.natCast_ofNat]
  grind

private theorem weight {a b c d : Nat} (x : Nat) (h : a*b ≤ c*d) :
    a^2 * (x*b^2) ≤ c^2 * (x*d^2) := by
  have sq := Nat.mul_le_mul_left x (Nat.pow_le_pow_left h 2)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_left_comm x (a^2), Nat.mul_left_comm x (c^2)] at sq
  exact sq

/-- Non-vacuity for every positive finite input. The reference word
itself is a witness because both adjacent midpoint gaps are small
enough. This gives no bound on a hardware estimate. -/
theorem seed_exists {x : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf) :
    ∃ g : Word, Seed x g := by
  let y := direct x.toNat
  obtain ⟨lo, hi, left, right⟩ := direct_correct pos fin
  refine ⟨BitVec.ofNat 32 y, (seed_iff ..).mpr ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide : F.inf < 2^32))]
  have large : N * Grid.spacing N y ≤ V y := by
    unfold Grid.value
    rw [ite_eq_right (show y/N ≠ 0 by omega)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  refine ⟨by omega, hi, ?_, ?_⟩
  · have cap : (2^25-5)*(V y+V (y+1)) ≤ 2^26*V y := by
      rw [Grid.step (by decide)]
      omega
    have h := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt right)) (weight (V x.toNat) cap)
    rw [Nat.mul_comm ((2^26)^2), Nat.pow_two (V y), ← Nat.mul_assoc (V x.toNat)] at h
    exact Nat.le_of_mul_le_mul_right h (by decide : 0 < 2^52)
  · have cap : 2^26*V y ≤ (2^25+5)*(V (y-1)+V y) := by
      have step := Grid.step (by decide : 0 < N) (y-1)
      rw [Nat.sub_add_cancel (by omega)] at step
      have := EFT.spacing_mono (n := N) (show y-1 ≤ y by omega)
      omega
    change V x.toNat * (V (y-1)+V (y-1+1))^2 < target at left
    rw [Nat.sub_add_cancel (by omega)] at left
    have h := Nat.le_trans (weight (V x.toNat) cap) (Nat.mul_le_mul_left _ (Nat.le_of_lt left))
    rw [Nat.mul_comm ((2^26)^2), Nat.pow_two (V y), ← Nat.mul_assoc (V x.toNat)] at h
    exact Nat.le_of_mul_le_mul_right h (by decide : 0 < 2^52)

private theorem one : Represents 0x3f800000 (2^525) 525 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem half : Represents 0x3f000000 (2^529) 530 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem factor : Represents 0x3e900000 9 5 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- Operation-by-operation correspondence. The two residuals use
the rounded high product, while the factor uses the first residual.
A negative correction may round toward a smaller magnitude. -/
theorem graph {x g : Word} {X G : Int}
    (hx : Represents x X 175) (hg : Represents g G 175)
    (safe : DirectLate.Safe 175 X G 0) :
    Represents (lane x g) (rn (DirectLate.evaluate 175 X G).p) 1230 := by
  obtain ⟨_, s, s', e, e', t, t', r, r', v, v', _, u', z, z'⟩ := safe
  have hs := UpBridge.mul_rn hx hg s s'
  have he := UpBridge.fma_rn hx hg hs false true
    (by rw [Int.sub_eq_add_neg]; rfl) e e'
  have ht := UpBridge.fma_rn hs hg one true false
    (by rw [Int.sub_eq_add_neg, Int.add_comm]; simp [Int.neg_mul]; rfl) t t'
  have hr := UpBridge.fma_rn he hg ht true false
    (by rw [Int.sub_eq_add_neg, Int.add_comm]; simp [Int.neg_mul]; rfl) r r'
  have hv := UpBridge.fma_rn factor ht half false false
    (by rw [Int.add_comm]; rfl) v v'
  have hu := UpBridge.mul_ru hr hv (by rw [Int.mul_comm]; exact u')
  rw [Int.mul_comm (rn (_ - _))] at hu
  exact UpBridge.fma_rn hg hu (hg.widen 1055) false false
    (by rw [Int.add_comm]; rfl) z z'

/-- Express the original input on a 2⁻¹⁷⁵ grid. The lift used in
reduce is exact for subnormals and cancels in the exponent identity. -/
private theorem input_value {x : Nat} (pos : 0 < x) (fin : x < F.inf) :
    V x * 2^26 = 4 * coefficient (reduce x) * 2^(150+2*scale x).toNat := by
  obtain ⟨norm, _, eq⟩ := normalize_spec pos fin
  have red := reduce_bounds x
  have val : V x * 2^150 = V (reduce x) * 2^(150+2*scale x).toNat := by
    have bound : lift x ≤ 12 := by unfold lift; split <;> omega
    have pow : 2^150 = 2^(2*lift x) * 2^(150-2*lift x) := by
      rw [← Nat.pow_add, show 2*lift x+(150-2*lift x) = 150 by omega]
    rw [pow, ← Nat.mul_assoc, ← eq]
    unfold Grid.value Grid.spacing
    rw [ite_eq_right (show normalize x/N ≠ 0 by omega),
      ite_eq_right (show reduce x/N ≠ 0 by omega),
      Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    have frac : normalize x % N = reduce x % N := by unfold reduce; omega
    have exp : normalize x/N-1 + (150-2*lift x) =
        reduce x/N-1 + (150+2*scale x).toNat := by
      unfold reduce scale exponent
      omega
    rw [frac, exp]
  rw [DirectGrid.coefficient_value red.1 red.2, Nat.mul_right_comm (coefficient _)] at val
  rw [Nat.mul_assoc 4, Nat.mul_comm 4]
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2^124)
  rw [Nat.mul_assoc, Nat.mul_assoc _ 4]
  exact val

private theorem rescale (x y a b : Nat) :
    (x*2^a)*(y*2^b)*(y*2^b) = x*y*y * 2^(a+2*b) := by
  rw [Nat.mul_mul_mul_comm x _ y _, Nat.mul_mul_mul_comm (x*y),
    ← Nat.pow_add, ← Nat.pow_add, show a+b+b = a+2*b by omega]

/-- If the seed spacing were finer than the 2⁻²⁵ reduced grid, its
reduced magnitude would be below 1/4. Even with x just below 4 this
would contradict the lower bound on x·g². -/
private theorem seed_grid {A g a b : Nat} (limit : A < 2^25)
    (balance : a+2*b = 450)
    (lower : 2^524 ≤ (4*A*2^a)*(V g*2^26)*(V g*2^26)) :
    ∃ G : Nat, V g*2^26 = G*2^b ∧ rn ↑G = ↑G := by
  let m := (if g/N = 0 then 0 else N) + g%N
  let k := g/N-1+26
  have small : m < 2^24 := by unfold m; split <;> omega
  have eq : V g * 2^26 = m*2^k := by
    unfold Grid.value Grid.spacing m k
    rw [Nat.mul_assoc, ← Nat.pow_add]
  have space : b ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have hm : V g*2^26 ≤ 2^23 * 2^b := by
      rw [eq, ← Nat.pow_add]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have bad := Nat.le_trans lower (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right (2^a) (show 4*A ≤ 2^27 by omega)) hm) hm)
    rw [rescale, balance] at bad
    omega
  refine ⟨m*2^(k-b), ?_, Round24.exact_point (Nat.le_of_lt small) _⟩
  rw [eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel space]

private theorem nonneg {w : Word} {X : Nat} (fin : w.toNat < F.inf)
    (eq : V w.toNat * 2^26 = X) : Represents w ↑X 175 := by
  have lt := Nat.lt_trans fin F.room
  refine ⟨?_, ?_⟩
  · rw [finite, Nat.mod_eq_of_lt lt]
    exact fin
  · rw [val, EFT.signedVal, ite_eq_right (Nat.not_le.mpr lt), Nat.mod_eq_of_lt lt]
    change (↑(V w.toNat) : Int) * 2^175 = _
    omega

/-- Convert the supplied words to the common dyadic coordinates.
For x·g² ≥ 1/2 the seed belongs to the reduced grid, and the
squared product in units of 2⁻⁴⁴⁷ is exactly 2³⁷² times its reduced
integer numerator. This equality transports arbitrary seed bounds. -/
theorem coordinates {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (good : g.toNat < F.inf) (lower : 2^446 ≤ V x.toNat * V g.toNat * V g.toNat) :
    let q := scale x.toNat
    let A := coefficient (reduce x.toNat)
    ∃ G : Nat,
      Represents x (↑(4*A : Nat)*2^(150+2*q).toNat) 175 ∧
      Represents g (↑G*2^(150-q).toNat) 175 ∧ rn ↑G = ↑G ∧
      V x.toNat * V g.toNat * V g.toNat = 4*A*G*G * 2^372 := by
  intro q A
  obtain ⟨min, max⟩ := scale_bounds pos fin
  have balance : (150+2*q).toNat + 2*(150-q).toNat = 450 := by unfold q; omega
  have red := reduce_bounds x.toNat
  have limit : A < 2^25 := (DirectGrid.coefficient_valid red.1 red.2).2.1
  have xv : V x.toNat * 2^26 = 4*A*2^(150+2*q).toNat := input_value pos fin
  have l := Nat.mul_le_mul_right (2^78) lower
  have eq := rescale (V x.toNat) (V g.toNat) 26 26
  rw [show 26+2*26 = 78 by decide, xv] at eq
  rw [← eq] at l
  obtain ⟨G, gv, exactG⟩ := seed_grid limit balance l
  rw [gv, rescale, balance] at eq
  refine ⟨G, ?_, ?_, exactG, ?_⟩
  · have h := nonneg fin xv
    rw [Int.natCast_mul _ (2^_), Int.natCast_pow] at h
    exact h
  · have h := nonneg good gv
    rw [Int.natCast_mul, Int.natCast_pow] at h
    exact h
  · omega

/-- Convert both supplied words to DirectLate.scaled coordinates.
The single accuracy condition on the original lane implies the
integer lower and upper bounds required by the reduced arithmetic. -/
theorem Seed.coordinates {x g : Word} (seed : Seed x g)
    (pos : 0 < x.toNat) (fin : x.toNat < F.inf) :
    let q := scale x.toNat
    let A := coefficient (reduce x.toNat)
    ∃ G : Nat,
      Represents x (↑(4*A : Nat)*2^(150+2*q).toNat) 175 ∧
      Represents g (↑G*2^(150-q).toNat) 175 ∧ rn ↑G = ↑G ∧
      (2^25-5)^2*2^25 ≤ 4*A*G*G ∧ 4*A*G*G ≤ (2^25+5)^2*2^25 := by
  obtain ⟨_, good, lower, upper⟩ := (seed_iff ..).mp seed
  obtain ⟨G, hx, hg, exactG, eq⟩ := LateIEEE.coordinates pos fin good (by omega)
  refine ⟨G, hx, hg, exactG, ?_, ?_⟩ <;> omega

/-- Exponent restoration preserves the reduced significand, including
the endpoint 1, whose hidden bit has already moved up one binade. -/
private theorem restore_value {x k : Nat} (pos : 0 < x) (fin : x < F.inf)
    (lo : 2^23 ≤ k) (hi : k ≤ 2^24) :
    V (restore x (0x3e800000+k)) = k*2^(125-scale x).toNat := by
  obtain ⟨left, right⟩ := scale_bounds pos fin
  obtain ⟨low, _, shift⟩ := restore_spec (y := 0x3e800000+k) pos fin (by omega) (by omega)
  unfold Grid.value Grid.spacing
  rw [ite_eq_right (show restore x (0x3e800000+k)/N ≠ 0 by omega)]
  rcases Nat.lt_or_eq_of_le hi with lt | eq
  · rw [show N + restore x (0x3e800000+k)%N = k by omega,
      show restore x (0x3e800000+k)/N-1 = (125-scale x).toNat by omega]
  · rw [show N + restore x (0x3e800000+k)%N = N by omega,
      show restore x (0x3e800000+k)/N-1 = (125-scale x).toNat+1 by omega, Nat.pow_succ, eq]
    omega

theorem result {x k : Nat} {w : Word} (pos : 0 < x) (fin : x < F.inf)
    (lo : 2^23 ≤ k) (hi : k ≤ 2^24)
    (rep : Represents w ↑(k*2^(1206-scale x).toNat : Nat) 1230) :
    w.toNat = restore x (0x3e800000+k) := by
  let i := restore x (0x3e800000+k)
  have high := (scale_bounds pos fin).2
  have eq : k*2^(1206-scale x).toNat = V i * 2^1081 := by
    rw [restore_value pos fin lo hi, Nat.mul_assoc, ← Nat.pow_add,
      show (125-scale x).toNat + 1081 = (1206-scale x).toNat by omega]
  have r := rep.eq
  rw [eq, Int.natCast_mul, Int.natCast_pow] at r
  have mag : val w = ↑(V i) := by omega
  have posi : 0 < V i := by
    rw [restore_value pos fin lo hi]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  simp only [val, EFT.signedVal] at mag
  have clear : w.toNat < F.sign := by split at mag <;> omega
  rw [ite_eq_right (Nat.not_le.mpr clear), Nat.mod_eq_of_lt clear] at mag
  have e : V w.toNat = V i := Int.ofNat_inj.mp mag
  rcases Nat.lt_trichotomy w.toNat i with lt | same | gt
  · exact False.elim (Nat.ne_of_lt (Grid.increasing (by decide) lt) e)
  · exact same
  · exact False.elim (Nat.ne_of_lt (Grid.increasing (by decide) gt) e.symm)

/-- For every positive finite input, including subnormals, the only
condition on the seed word is its sign, finiteness and accuracy on
that input. The returned word is the direct nearest-even binary32
reciprocal square root obtained by independent midpoint bisection. -/
theorem positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : Seed x g) : (lane x g).toNat = direct x.toNat := by
  obtain ⟨G, hx, hg, exactG, lower, upper⟩ := seed.coordinates pos fin
  obtain ⟨low, high⟩ := scale_bounds pos fin
  have red := reduce_bounds x.toNat
  obtain ⟨start, stop, space⟩ := DirectGrid.coefficient_valid red.1 red.2
  have safe := DirectLate.scaled_range low high start stop lower upper
  have out := graph hx hg safe
  obtain ⟨k, eq, lo, hi, cuts⟩ :=
    DirectLate.scaled_correct low high start stop space exactG lower upper
  unfold scaled at eq
  rw [eq] at out
  have ok : DirectGrid.Correct (coefficient (reduce x.toNat)) ↑(2*k : Nat) := by
    refine ⟨k, lo, hi, rfl, fun j l h => ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_two]
    exact cuts j l h
  rw [result pos fin lo hi out, ← ok.restore_eq pos fin]
  have word : DirectGrid.word ↑(2*k : Nat) = 0x3e800000+k := by unfold DirectGrid.word; omega
  rw [word]

/-- Changing only the late product to nearest-even loses one ulp
even with an admissible seed. -/
theorem nearest_failure :
    let x : Word := 0x407ffffe
    let g : Word := 0x3effffff
    Seed x g ∧ direct x.toNat = 0x3f000001 ∧
      lane x g = 0x3f000001 ∧ laneWith .rn x g = 0x3f000000 := by
  unfold Seed SeedAt
  decide +kernel

/-- A radius of 2.56 instead of 2.5 already permits a seed that
produces a one-ulp error with the directed product. -/
theorem seed_failure :
    let x : Word := 0x403a18e3
    let g : Word := 0x3f16209d
    SeedAt (64/25) x g ∧ ¬Seed x g ∧ direct x.toNat = 0x3f16209e ∧
      lane x g = 0x3f16209f := by
  unfold Seed SeedAt
  decide +kernel

end AsIf.LateIEEE
