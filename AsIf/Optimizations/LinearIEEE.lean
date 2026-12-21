import AsIf.Optimizations.DirectLinear
import AsIf.Optimizations.LateIEEE

/-!
Word semantics of the Linear arm in tests/colab/direct.cu. Each FMA
rounds once to nearest with ties to even, with gradual underflow.
The seed is a supplied positive finite binary32 word. The results
concern the returned word, independent of how the seed was obtained.
They do not model instruction selection or floating-point flags.
-/

namespace AsIf.LinearIEEE

open DyadicBridge (Represents mul fma)
open EFT.Lane (F Word finite val)
open Round24 (rn)
open RootReduction
open DirectGrid (coefficient)
open DirectLinear (argument prefinal exceptions)

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N

set_option exponentiation.threshold 2048

/-- The flags negate the product and the addend respectively. The
constant word 0x27a00000 encodes the bias 0x1.4p-48. -/
def lane (x g : Word) : Word :=
  let s := mul x g
  let t := fma s g 0x3f800000 true false
  let e := fma x g s false true
  let r := fma e g t true false
  let u := fma 0x3f000000 r 0x27a00000
  fma g u g

private theorem one : Represents 0x3f800000 (2^525) 525 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem half : Represents 0x3f000000 (2^529) 530 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem bias : Represents 0x27a00000 (DirectCubic.c12*2^984) 1055 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- Scaling a reduced seed by 2⁻ᑫ scales the last exact FMA by
the same factor. Its numerator changes from units of 2⁻¹⁸⁰ to 2⁻¹²³⁰. -/
private theorem final_scale (A G : Nat) {q : Int} (high : q ≤ 63) :
    let g := (G : Int)*2^(150-q).toNat
    g*(rn (argument A G)*2^979) + g*2^1055 = prefinal A G * 2^(1050-q).toNat := by
  rw [show (1050-q).toNat = (150-q).toNat + 900 by omega, Int.pow_add]
  unfold prefinal DirectCubic.lastArg
  change _ = (G : Int)*(2^76+rn (argument A G))*2^79*_
  grind

/-- Agreement at all six roundings. The high and low product and
the two residuals coincide with those of the late correction. -/
theorem graph {x g : Word} {A G : Nat} {q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : (2^25-5)^2*2^25 ≤ 4*A*G*G) (upper : 4*A*G*G ≤ (2^25+5)^2*2^25)
    (hx : Represents x (↑(4*A : Nat)*2^(150+2*q).toNat) 175)
    (hg : Represents g (↑G*2^(150-q).toNat) 175) :
    Represents (lane x g) (rn (prefinal A G)*2^(1050-q).toNat) 1230 := by
  obtain ⟨_, s, s', e, e', t, t', r, r', _⟩ :=
    DirectLate.scaled_range low high valid.1 valid.2.1 lower upper
  have hs := UpBridge.mul_rn hx hg s s'
  have ht := UpBridge.fma_rn hs hg one true false
    (by rw [Int.sub_eq_add_neg, Int.add_comm]; simp [Int.neg_mul]; rfl) t t'
  have he := UpBridge.fma_rn hx hg hs false true
    (by rw [Int.sub_eq_add_neg]; rfl) e e'
  have hr := UpBridge.fma_rn he hg ht true false
    (by rw [Int.sub_eq_add_neg, Int.add_comm]; simp [Int.neg_mul]; rfl) r r'
  obtain ⟨u, u', z, z'⟩ := DirectLinear.tail_range low high valid exactG lower upper r'
  change Represents _ (DirectLate.scaled A G q).r 525 at hr
  rw [DirectLinear.residual_scale A G low high] at hr
  have hu := UpBridge.fma_rn half hr bias false false
    (by simp only [argument, Bool.false_eq_true, ↓reduceIte]; omega) u u'
  rw [Round24.scale] at hu
  rw [← Round24.scale]
  exact UpBridge.fma_rn hg hu (hg.widen 1055) false false (final_scale A G high) z z'

/-- Compute the two integer coordinates used by the exception table.
For a supplied word pair satisfying LateIEEE.Seed the division is exact. -/
def pair (x g : Word) : Nat × Nat :=
  (coefficient (reduce x.toNat), V g.toNat * 2^26 / 2^(150-scale x.toNat).toNat)

private theorem magnitude {w : Word} {m k : Nat} (fin : w.toNat < F.inf)
    (rep : Represents w (↑m*2^k) 175) : V w.toNat * 2^26 = m*2^k := by
  have h := rep.eq
  have lt := Nat.lt_trans fin F.room
  rw [val, EFT.signedVal, ite_eq_right (Nat.not_le.mpr lt), Nat.mod_eq_of_lt lt] at h
  change ↑(V w.toNat) * 2^175 = ↑m * (↑(2 : Nat) : Int)^k * 2^149 at h
  rw [← Int.natCast_pow, ← Int.natCast_mul] at h
  omega

private theorem pair_eq {x g : Word} {G : Nat} (seed : LateIEEE.Seed x g)
    (rep : Represents g (↑G*2^(150-scale x.toNat).toNat) 175) :
    pair x g = (coefficient (reduce x.toNat), G) := by
  rw [pair, magnitude seed.2.1 rep, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

/-- The seed's squared relative product is unchanged by reduction. -/
theorem product {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.Seed x g) :
    let (A,G) := pair x g
    (V x.toNat : Rat)/2^149*((V g.toNat : Rat)/2^149)*((V g.toNat : Rat)/2^149) =
      ((4*A*G*G : Nat) : Rat)/2^75 := by
  obtain ⟨G, hx, hg, _⟩ := seed.coordinates pos fin
  obtain ⟨low, high⟩ := scale_bounds pos fin
  let A := coefficient (reduce x.toNat)
  have eq : V x.toNat * V g.toNat * V g.toNat * 2^78 = 4*A*G*G * 2^450 := by
    have balance : (150+2*scale x.toNat).toNat + (150-scale x.toNat).toNat +
        (150-scale x.toNat).toNat = 450 := by omega
    have e : V x.toNat * V g.toNat * V g.toNat * 2^78 =
        (V x.toNat * 2^26)*(V g.toNat * 2^26)*(V g.toNat * 2^26) := by
      rw [Nat.mul_mul_mul_comm (V x.toNat), Nat.mul_mul_mul_comm (V x.toNat * _)]
    rw [e, magnitude fin hx, magnitude seed.2.1 hg,
      Nat.mul_mul_mul_comm (4*_ : Nat), Nat.mul_mul_mul_comm ((4*_ : Nat)*G),
      ← Nat.pow_add, ← Nat.pow_add, balance]
  rw [pair_eq seed hg]
  have h := Rat.natCast_inj.mpr eq
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, A] at h ⊢
  grind

private theorem restore_add {x k d : Nat} (pos : 0 < x) (fin : x < F.inf)
    (lo : 2^23 ≤ k) (hi : k ≤ 2^24)
    (ok : DirectGrid.Correct (coefficient (reduce x)) ↑(2*(k+d) : Nat)) :
    restore x (0x3e800000+k) + d = restore x (DirectGrid.word ↑(2*(k+d) : Nat)) := by
  obtain ⟨l, _, bound, same, _⟩ := ok
  have lim : k+d ≤ 2^24 := by omega
  rw [show DirectGrid.word ↑(2*(k+d) : Nat) = 0x3e800000+(k+d) by unfold DirectGrid.word; omega]
  have a := (restore_spec (y := 0x3e800000+k) pos fin (by omega) (by omega)).2.2
  have b := (restore_spec (y := 0x3e800000+(k+d)) pos fin (by omega) (by omega)).2.2
  omega

/-- Every positive finite input, including subnormals. Each exceptional
pair is exactly one positive binary32 encoding below the correct word.
Every other pair in the (5/2)·2⁻²⁴ seed interval is correctly rounded. -/
theorem classify {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.Seed x g) :
    (lane x g).toNat + (if pair x g ∈ exceptions then 1 else 0) = direct x.toNat := by
  obtain ⟨G, hx, hg, exactG, lower, upper⟩ := seed.coordinates pos fin
  obtain ⟨low, high⟩ := scale_bounds pos fin
  have red := reduce_bounds x.toNat
  have valid := DirectGrid.coefficient_valid red.1 red.2
  have out := graph low high valid exactG lower upper hx hg
  obtain ⟨k, eq, lo, hi, ok⟩ := DirectLinear.classify valid exactG lower upper
  have scaled : rn (prefinal (coefficient (reduce x.toNat)) G)*2^(1050-scale x.toNat).toNat =
      ↑(k*2^(1206-scale x.toNat).toNat : Nat) := by
    rw [eq, show (1206-scale x.toNat).toNat = 156+(1050-scale x.toNat).toNat by omega,
      Nat.pow_add, ← Nat.mul_assoc, Int.natCast_mul _ (2^(1050-scale x.toNat).toNat),
      Int.natCast_pow]
    rfl
  rw [scaled] at out
  rw [LateIEEE.result pos fin lo hi out, ← ok.restore_eq pos fin, pair_eq seed hg]
  exact restore_add pos fin lo hi ok

/-- The table is both necessary and sufficient under the stated bound. -/
theorem correct_iff {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.Seed x g) :
    (lane x g).toNat = direct x.toNat ↔ pair x g ∉ exceptions := by
  have h := classify pos fin seed
  split at h <;> grind

/-- Each exceptional reduced pair occurs on actual binary32 words.
Use one representative in [1,4) per entry, including the seed just
below 1/2. No hardware seed instruction is assumed. -/
theorem witnesses {p : Nat × Nat} (hit : p ∈ exceptions) :
    ∃ x g : Word, 0 < x.toNat ∧ x.toNat < F.inf ∧ LateIEEE.Seed x g ∧
      pair x g = p ∧ (lane x g).toNat + 1 = direct x.toNat := by
  let input (a : Nat) := BitVec.ofNat 32
    (if a < 2^24 then 0x3f000000+a else 0x3f800000+a/2)
  let estimate (b : Nat) := BitVec.ofNat 32
    (if b < 2^24 then 0x3e000000+b else 0x3e800000+b/2)
  letI seedDec (x g : Word) : Decidable (LateIEEE.Seed x g) := by
    unfold LateIEEE.Seed LateIEEE.SeedAt
    infer_instance
  have checked : exceptions.all (fun e =>
      let x := input e.1
      let g := estimate e.2
      decide (0 < x.toNat ∧ x.toNat < F.inf ∧ LateIEEE.Seed x g ∧ pair x g = e)) = true := by
    unfold input estimate seedDec
    decide +kernel
  obtain ⟨pos, fin, seed, eq⟩ := decide_eq_true_iff.mp (List.all_eq_true.mp checked _ hit)
  refine ⟨_, _, pos, fin, seed, eq, ?_⟩
  have h := classify pos fin seed
  rw [eq, ite_eq_left hit] at h
  exact h

/-- Squared product x·g² of the closest failing seed. Thus the sharp
uniform radius in units of 2⁻²⁴ is 2²⁴·(√critical−1), approximately
1.8089859328. Equality at that radius is unsafe. -/
def critical : Rat := (4*12200505*27823130*27823130)/2^75

/-- One endpoint test for each exception. The lower cutoff uses
1−(critical−1)/2, which is below 1−b whenever (1+b)² < critical. -/
private theorem apart :
    exceptions.all (fun p =>
      let y := ((4*p.1*p.2*p.2 : Nat) : Rat)/2^75
      decide (y < ((3-critical)/2)^2 ∨ critical ≤ y)) = true := by
  decide +kernel

private theorem square {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a^2 ≤ b^2 := by
  have left := Rat.mul_le_mul_of_nonneg_left h ha
  have right := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans ha h)
  grind

private theorem band {b y : Rat} (nonneg : 0 ≤ b) (safe : (1+b/2^24)^2 < critical)
    (lo : (1-b/2^24)^2 ≤ y) (hi : y ≤ (1+b/2^24)^2) :
    (1-5/2/2^24)^2 ≤ y ∧ y ≤ (1+5/2/2^24)^2 ∧ ((3-critical)/2)^2 ≤ y ∧ y < critical := by
  have sq := Rat.mul_nonneg nonneg nonneg
  have tangent : 1+2*(b/2^24) ≤ (1+b/2^24)^2 := by grind
  have mirror := Rat.le_trans (square (by decide +kernel : 0 ≤ (3-critical)/2)
    (by grind : (3-critical)/2 ≤ 1-b/2^24)) lo
  exact ⟨Rat.le_trans (by decide +kernel) mirror,
    Rat.le_trans hi (Rat.le_trans (Rat.le_of_lt safe) (by decide +kernel)),
    mirror, by grind⟩

/-- A seed bound below the sharp threshold suffices on every positive
finite input, including subnormals. -/
theorem positive_of_lt {x g : Word} {b : Rat} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (nonneg : 0 ≤ b) (safe : (1+b/2^24)^2 < critical)
    (seed : LateIEEE.SeedAt b x g) : (lane x g).toNat = direct x.toNat := by
  obtain ⟨gp, gf, lo, hi⟩ := seed
  obtain ⟨lower, upper, a, z⟩ := band nonneg safe lo hi
  have broad : LateIEEE.Seed x g := ⟨gp, gf, lower, upper⟩
  apply (correct_iff pos fin broad).mpr
  intro bad
  have test := decide_eq_true_iff.mp (List.all_eq_true.mp apart _ bad)
  rw [product pos fin broad] at a z
  exact test.elim (fun h => Rat.not_lt.mpr a h) (fun h => Rat.not_lt.mpr h z)

/-- In particular the radius 7/4 suffices. -/
theorem positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.SeedAt (7/4) x g) : (lane x g).toNat = direct x.toNat :=
  positive_of_lt pos fin (by decide +kernel) (by decide +kernel) seed

/-- A counterexample at the first forbidden squared product. -/
theorem seed_failure :
    let x : Word := 0x3fba2a39
    let g : Word := 0x3f54460d
    LateIEEE.SeedAt 2 x g ∧ pair x g = (12200505,27823130) ∧
      (V x.toNat : Rat)/2^149*((V g.toNat : Rat)/2^149)*((V g.toNat : Rat)/2^149) =
        critical ∧ direct x.toNat = 0x3f54460c ∧ lane x g = 0x3f54460b := by
  unfold LateIEEE.SeedAt
  decide +kernel

/-- Necessary and sufficient for a uniform seed guarantee. The stated
domain ensures that squaring the lower endpoint preserves its meaning. -/
theorem uniform_iff (b : Rat) (nonneg : 0 ≤ b) (limit : b ≤ 2^24) :
    (∀ x g : Word, 0 < x.toNat → x.toNat < F.inf → LateIEEE.SeedAt b x g →
      (lane x g).toNat = direct x.toNat) ↔ (1+b/2^24)^2 < critical := by
  refine ⟨fun all => ?_, fun safe _ _ pos fin => positive_of_lt pos fin nonneg safe⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, _, eq, right, wrong⟩ := seed_failure
  have cap := square (by grind : 0 ≤ 1-b/2^24) (by grind : 1-b/2^24 ≤ 1)
  have witness : LateIEEE.SeedAt b 0x3fba2a39 0x3f54460d := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [eq]; exact Rat.le_trans cap (by decide +kernel)
    · rw [eq]; grind
  have h := all _ _ (by decide) (by decide) witness
  rw [right, wrong] at h
  exact (by decide : (0x3f54460b : Word).toNat ≠ 0x3f54460c) h

end AsIf.LinearIEEE
