import AsIf.Optimizations.DirectHalley
import AsIf.Optimizations.LateIEEE

/-!
A single compensated correction for a binary32 reciprocal square root.
The lane uses two multiplications and five fused multiply-adds with
roundTiesToEven and gradual underflow. Only the returned word is
observed. Seed generation, flags and instruction selection are separate.
-/

namespace AsIf.HalleyIEEE

open DyadicBridge (Represents mul fma)
open EFT.Lane (F Word finite val)
open Round24 (rn)
open RootReduction
open DirectHalley (factor product prefinal threshold)
open DirectLate (InRange in_range in_range_scale)

local notation "V" => Grid.value (0x800000 : Nat)

set_option exponentiation.threshold 2048

/-- The flags negate the product and the addend respectively. The
factor FMA uses the first residual, before the low product is removed. -/
def laneWith (c x g : Word) : Word :=
  let s := mul x g
  let e := fma x g s false true
  let t := fma s g 0x3f800000 true false
  let r := fma e g t true false
  let v := fma c t 0x3f000000
  let u := mul g r
  fma v u g

/-- The coefficient word encodes 7/16. -/
def lane (x g : Word) : Word := laneWith 0x3ee00000 x g

private theorem one : Represents 0x3f800000 (2^525) 525 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem half : Represents 0x3f000000 (2^529) 530 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem coeff : Represents 0x3ee00000 14 5 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- For |g·r| below 2⁻¹²⁵, monotonicity bounds the rounded magnitude
by the same normal endpoint, including all gradual-underflow results. -/
private theorem tiny {a b : Word} (ha : finite a) (hb : finite b)
    (small : (val a * val b).natAbs ≤ 2^173) :
    finite (mul a b) ∧ (val (mul a b)).natAbs ≤ 2^24 := by
  rw [DyadicBridge.mul_eq]
  have hw := EFT.Lane.mul_result ha hb
  have le := Grid.round_mono F (by decide : 0 < 2^149) (by decide : 0 < 2^149)
    (Nat.mul_le_mul_left _ small)
  have edge : Grid.round F (2^149) (2^173) = 0x1000000 :=
    Grid.round_exact F (d := 2^149) (i := 0x1000000) (by decide) (by decide)
  rw [edge] at le
  have fin := hw.iff.mpr (Nat.lt_of_le_of_lt le (by decide))
  refine ⟨fin, ?_⟩
  rw [← (hw.spec fin).mag]
  change Grid.value F.n (Grid.round F (2^149) (val a * val b).natAbs) ≤ 2^24
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact Nat.le_of_lt (Grid.increasing (n := 0x800000) (by decide) lt)
  · rw [eq]
    decide +kernel

/-- In units of 2⁻⁷⁰⁰ the word product either agrees with unbounded
rounding or both rounded products are smaller than 2⁻¹²⁴ in magnitude. -/
private theorem mul_or_tiny {a b : Word} {x y : Int}
    (ha : Represents a x 175) (hb : Represents b y 525)
    (bound : (x*y).natAbs < 2^760) :
    ∃ u : Int, Represents (mul a b) u 700 ∧
      (u = rn (x*y) ∨ u.natAbs < 2^576 ∧ (rn (x*y)).natAbs < 2^576) := by
  have err := Round24.error (x*y)
  rcases Nat.lt_or_ge (x*y).natAbs (2^575) with small | big
  · have eq : val a * val b * 2^700 = x*y * 2^298 := by
      rw [show (2 : Int)^700 = 2^175 * 2^525 by decide +kernel,
        show (2 : Int)^298 = 2^149 * 2^149 by decide +kernel]
      have pair (p q r s : Int) : p*q*(r*s) = p*r*(q*s) := by
        rw [← Int.mul_assoc, Int.mul_right_comm p, Int.mul_assoc]
      rw [pair, ha.eq, hb.eq, pair]
    obtain ⟨fin, mag⟩ := tiny ha.fin hb.fin (by omega)
    refine ⟨val (mul a b)*2^551, ⟨fin, by rw [Int.mul_assoc, ← Int.pow_add]⟩,
      .inr ⟨?_, by omega⟩⟩
    omega
  · have pre : InRange (x*y) (-700) :=
      in_range (.inr big) bound (by decide) (by decide)
    have post : InRange (rn (x*y)) (-700) :=
      in_range (a := 574) (b := 761) (by omega) (by omega) (by decide) (by decide)
    exact ⟨_, UpBridge.mul_rn ha hb pre post, .inl rfl⟩

/-- At the smallest relevant seed scale two distinct precision-24
values this large are separated by at least 2¹¹⁴⁰ output units. -/
private theorem lattice {x : Int} (lo : 2^1164 ≤ rn x) :
    ∃ j : Int, rn x = j*2^1140 := by
  obtain ⟨a, k, lim, eq⟩ := Round24.repr x
  have len : 1140 ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have small := Nat.mul_le_mul (Nat.le_of_lt lim)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1139 by omega))
    have size : (rn x).natAbs = a.natAbs*2^k := by
      rw [eq, Int.natAbs_mul, Int.natAbs_pow]; rfl
    omega
  refine ⟨a*2^(k-1140), ?_⟩
  rw [eq, Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel len]

/-- A tiny product changes the last exact FMA by less than 2¹¹⁰⁷
output units. The seed is representable, so rounding returns the seed. -/
private theorem unchanged {g v u : Int} (exactG : rn g = g) (lo : 2^1165 ≤ g)
    (hv : v.natAbs < 2^531) (hu : u.natAbs < 2^576) :
    rn (v*u+g) = g := by
  have small : (v*u).natAbs < 2^531 * 2^576 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_lt_mul'' hv hu
  obtain ⟨a, k, lim, eq⟩ := Round24.repr g
  have dist := Round24.closest (v*u+g) (Nat.le_of_lt lim) k
  rw [← eq, exactG] at dist
  obtain ⟨j, hj⟩ := lattice (x := g) (by omega)
  obtain ⟨i, hi⟩ := lattice (x := v*u+g) (by omega)
  omega

private theorem final_range {p : Int} {q : Int} {k : Nat}
    (low : -75 ≤ q) (high : q ≤ 63) (lo : 2^23 ≤ k) (hi : k ≤ 2^24)
    (eq : rn p = ↑(k*2^(1206-q).toNat : Nat)) :
    InRange p (-1230) ∧ InRange (rn p) (-1230) := by
  have left := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1143 ≤ (1206-q).toNat by omega))
  have right := Nat.mul_le_mul hi (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (1206-q).toNat ≤ 1281 by omega))
  have err := Round24.error p
  exact ⟨in_range (a := 1165) (b := 1306) (by omega) (by omega) (by decide) (by decide),
    in_range (a := 1165) (b := 1306) (by omega) (by omega) (by decide) (by decide)⟩

private theorem scaled_result {A G : Nat} {q : Int} (high : q ≤ 63)
    (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : 2^76-threshold < 4*A*G*G) (upper : 4*A*G*G < threshold) :
    ∃ k : Nat, rn (prefinal A G)*2^(1050-q).toNat = ↑(k*2^(1206-q).toNat : Nat) ∧
      2^23 ≤ k ∧ k ≤ 2^24 ∧ DirectGrid.Correct A ↑(2*k : Nat) := by
  obtain ⟨k, eq, rest⟩ := DirectHalley.correct_of_lt valid exactG lower upper
  refine ⟨k, ?_, rest⟩
  rw [eq, show (1206-q).toNat = 156+(1050-q).toNat by omega, Nat.pow_add,
    ← Nat.mul_assoc, Int.natCast_mul _ (2^(1050-q).toNat), Int.natCast_pow]
  rfl

/-- The factor and compensated residual retain their reduced values.
The seed, product and final FMA scale together by 2⁻ᑫ. If gradual
underflow changes the product, both last FMAs still round to g. -/
private theorem tail {g t r : Word} {A G : Nat} {q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : 2^76-threshold < 4*A*G*G) (upper : 4*A*G*G < threshold)
    (hg : Represents g (↑G*2^(150-q).toNat) 175)
    (ht : Represents t (DirectCubic.residual ↑(4*A : Nat) ↑G * 2^450) 525)
    (hr : Represents r (DirectCubic.correction ↑(4*A : Nat) ↑G * 2^450) 525) :
    Represents (fma (fma 0x3ee00000 t 0x3f000000) (mul g r) g)
      (rn (prefinal A G)*2^(1050-q).toNat) 1230 := by
  obtain ⟨gl, fl, fh, ph⟩ := DirectHalley.limits valid exactG lower upper
  let y := (G : Int)*2^(150-q).toNat
  let c := DirectCubic.correction ↑(4*A : Nat) ↑G * 2^450
  let v := rn (factor A G)*2^450
  have ev := Round24.error (factor A G)
  have v₀ : InRange (factor A G*2^450) (-530) := by
    rw [in_range_scale]
    exact in_range (a := 78) (b := 80) (by omega) (by omega) (by decide) (by decide)
  have v₁ : InRange (rn (factor A G*2^450)) (-530) := by
    rw [Round24.scale, in_range_scale]
    exact in_range (a := 77) (b := 81) (by omega) (by omega) (by decide) (by decide)
  have hv := UpBridge.fma_rn coeff ht half false false
    (by simp only [factor, Bool.false_eq_true, ↓reduceIte]; omega) v₀ v₁
  rw [Round24.scale] at hv
  have scale : y*c = product A G * 2^(600-q).toNat := by
    rw [show (600-q).toNat = (150-q).toNat + 450 by omega, Int.pow_add]
    unfold y c product
    grind
  have size : (y*c).natAbs < 2^760 := by
    rw [scale, Int.natAbs_mul, Int.natAbs_pow]
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show (600-q).toNat ≤ 675 by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ph) le) (by decide)
  obtain ⟨u, hu, spec⟩ := mul_or_tiny hg hr size
  have final : v*rn (y*c)+y*2^1055 = prefinal A G * 2^(1050-q).toNat := by
    rw [scale, Round24.scale, show (1050-q).toNat = (150-q).toNat + 900 by omega,
      show (600-q).toNat = (150-q).toNat + 450 by omega, Int.pow_add, Int.pow_add]
    unfold v y prefinal
    grind
  have eq : rn (v*u+y*2^1055) = rn (prefinal A G)*2^(1050-q).toNat := by
    rw [← Round24.scale, ← final]
    rcases spec with same | ⟨small, small'⟩
    · rw [same]
    have ey : rn (y*2^1055) = y*2^1055 := by unfold y; rw [Round24.scale, Round24.scale, exactG]
    have ly : 2^1165 ≤ y*2^1055 := by
      have ge := Nat.mul_le_mul gl (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 87 ≤ (150-q).toNat by omega))
      have z : y = ↑(G*2^(150-q).toNat : Nat) := by rw [Int.natCast_mul, Int.natCast_pow]; rfl
      omega
    have lv : v.natAbs < 2^531 := by unfold v; omega
    exact (unchanged ey ly lv small).trans (unchanged ey ly lv small').symm
  obtain ⟨k, res, lo, hi, _⟩ := scaled_result high valid exactG lower upper
  obtain ⟨before, after⟩ := final_range low high lo hi (eq.trans res)
  rw [← eq]
  exact UpBridge.fma_rn hv hu (hg.widen 1055) false false rfl before after

/-- The shared four-operation prefix has the same scaled coordinates
as DirectLate. Agreement of the final result covers all q from −75
through 63. No extra lower bound on the product g·r is required. -/
theorem graph {x g : Word} {A G : Nat} {q : Int} (low : -75 ≤ q) (high : q ≤ 63)
    (valid : DirectGrid.Valid A) (exactG : rn ↑G = ↑G)
    (lower : 2^76-threshold < 4*A*G*G) (upper : 4*A*G*G < threshold)
    (hx : Represents x (↑(4*A : Nat)*2^(150+2*q).toNat) 175)
    (hg : Represents g (↑G*2^(150-q).toNat) 175) :
    Represents (lane x g) (rn (prefinal A G)*2^(1050-q).toNat) 1230 := by
  obtain ⟨_, s, s', e, e', t, t', r, r', _⟩ :=
    DirectLate.scaled_range_of_gap low high valid.1 valid.2.1
      (Nat.lt_of_le_of_lt (DirectHalley.gap lower upper) (by decide))
  have hs := UpBridge.mul_rn hx hg s s'
  have he := UpBridge.fma_rn hx hg hs false true
    (by rw [Int.sub_eq_add_neg]; rfl) e e'
  have ht := UpBridge.fma_rn hs hg one true false
    (by rw [Int.sub_eq_add_neg, Int.add_comm]; simp [Int.neg_mul]; rfl) t t'
  have hr := UpBridge.fma_rn he hg ht true false
    (by rw [Int.sub_eq_add_neg, Int.add_comm]; simp [Int.neg_mul]; rfl) r r'
  change Represents _ (DirectLate.scaled A G q).t 525 at ht
  change Represents _ (DirectLate.scaled A G q).r 525 at hr
  have scale := DirectLate.evaluate_scale ↑(4*A : Nat) ↑G (150+2*q).toNat (150-q).toNat 150
    (by omega)
  unfold DirectLate.scaled at ht hr
  rw [show 175 = 25+150 by decide, scale] at ht hr
  exact tail low high valid exactG lower upper hg ht hr

/-- The squared product at the first failing seed. The corresponding
relative error in units of 2⁻²⁴ is 2²⁴·(√critical−1). -/
def critical : Rat := (threshold : Rat)/2^75

/-- The sharp radius in units of 2⁻²⁴ lies strictly between
2.557827240765626 and 2.557827240765627. -/
theorem radius_bracket :
    (1 + (2557827240765626/10^15)/2^24)^2 < critical ∧
      critical < (1 + (2557827240765627/10^15)/2^24)^2 := by decide +kernel

/-- When the upper squared endpoint is below critical, the lower
endpoint exceeds 2−critical, since (1−e)² + (1+e)² ≥ 2. -/
private theorem band {x g : Word} {b : Rat} (nonneg : 0 ≤ b)
    (safe : (1+b/2^24)^2 < critical) (seed : LateIEEE.SeedAt b x g) :
    g.toNat < F.inf ∧
      (2^76-threshold)*2^372 < V x.toNat * V g.toNat * V g.toNat ∧
      V x.toNat * V g.toNat * V g.toNat < threshold*2^372 := by
  obtain ⟨_, good, lo, hi⟩ := seed
  refine ⟨good, ?_⟩
  have sq := Rat.mul_nonneg nonneg nonneg
  rw [← Rat.natCast_lt_natCast, ← Rat.natCast_lt_natCast]
  have lower : ((2^76-threshold : Nat) : Rat) = 2^76-(threshold : Rat) := by decide +kernel
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, lower]
  unfold critical at safe
  grind

/-- Every seed radius strictly below the first failing one suffices. -/
theorem positive_of_lt {x g : Word} {b : Rat} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (nonneg : 0 ≤ b) (safe : (1+b/2^24)^2 < critical)
    (seed : LateIEEE.SeedAt b x g) : (lane x g).toNat = direct x.toNat := by
  obtain ⟨good, lower, upper⟩ := band nonneg safe seed
  have large : 2^446 ≤ V x.toNat * V g.toNat * V g.toNat := by
    unfold threshold at lower
    omega
  obtain ⟨G, hx, hg, exactG, eq⟩ := LateIEEE.coordinates pos fin good large
  obtain ⟨low, high⟩ := scale_bounds pos fin
  have red := reduce_bounds x.toNat
  have valid := DirectGrid.coefficient_valid red.1 red.2
  rw [eq] at lower upper
  have l := (Nat.mul_lt_mul_right (by decide : 0 < 2^372)).mp lower
  have h := (Nat.mul_lt_mul_right (by decide : 0 < 2^372)).mp upper
  have out := graph low high valid exactG l h hx hg
  obtain ⟨k, eq, lo, hi, ok⟩ := scaled_result high valid exactG l h
  rw [eq] at out
  rw [LateIEEE.result pos fin lo hi out, ← ok.restore_eq pos fin]
  rw [show DirectGrid.word ↑(2*k : Nat) = 0x3e800000+k by unfold DirectGrid.word; omega]

/-- For every positive finite x including subnormals, and every
positive finite seed g with |g·√x−1| ≤ (5/2)·2⁻²⁴, the returned
binary32 word equals the independent nearest-even reference. -/
theorem positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.Seed x g) : (lane x g).toNat = direct x.toNat :=
  positive_of_lt (b := 5/2) pos fin (by decide +kernel) (by decide +kernel) seed

/-- Changing the coefficient to 3/8 fails even at an admissible seed. -/
theorem three_eighths_failure :
    let x : Word := 0x407ffffe
    let g : Word := 0x3effffff
    LateIEEE.Seed x g ∧ direct x.toNat = 0x3f000001 ∧
      lane x g = 0x3f000001 ∧ laneWith 0x3ec00000 x g = 0x3f000000 := by
  unfold LateIEEE.Seed LateIEEE.SeedAt
  decide +kernel

/-- Widening the seed radius from 2.5 to 2.56 permits a one-ulp
error even with the 7/16 coefficient. -/
theorem seed_failure :
    let x : Word := 0x403a18e3
    let g : Word := 0x3f1620a0
    LateIEEE.SeedAt (64/25) x g ∧ ¬LateIEEE.Seed x g ∧
      (V x.toNat : Rat)/2^149*((V g.toNat : Rat)/2^149)*((V g.toNat : Rat)/2^149) =
      critical ∧ direct x.toNat = 0x3f16209e ∧ lane x g = 0x3f16209f := by
  unfold LateIEEE.Seed LateIEEE.SeedAt
  decide +kernel

/-- Exact uniform seed criterion. The restriction on b keeps the
lower endpoint nonnegative before squaring. Equality at the critical
upper endpoint already admits the counterexample. -/
theorem uniform_iff (b : Rat) (nonneg : 0 ≤ b) (limit : b ≤ 2^24) :
    (∀ x g : Word, 0 < x.toNat → x.toNat < F.inf → LateIEEE.SeedAt b x g →
      (lane x g).toNat = direct x.toNat) ↔ (1+b/2^24)^2 < critical := by
  refine ⟨fun all => ?_, fun safe _ _ pos fin => positive_of_lt pos fin nonneg safe⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, _, eq, right, wrong⟩ := seed_failure
  have cap := Rat.mul_le_mul_of_nonneg_left (show 1-b/2^24 ≤ 1 by grind)
    (show 0 ≤ 1-b/2^24 by grind)
  have witness : LateIEEE.SeedAt b 0x403a18e3 0x3f1620a0 := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [eq]
      have : 1 < critical := by decide +kernel
      grind
    · rw [eq]
      grind
  have h := all _ _ (by decide) (by decide) witness
  rw [right, wrong] at h
  exact (by decide : (0x3f16209f : Word).toNat ≠ 0x3f16209e) h

end AsIf.HalleyIEEE
