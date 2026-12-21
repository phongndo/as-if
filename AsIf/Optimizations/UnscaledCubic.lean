import AsIf.Optimizations.LinearIEEE

/-!
The cubic reciprocal square root refinement on the original binary32
words. No exponent reduction or restoration is part of the arithmetic.
Roundings use nearest with ties to even and gradual underflow. Only
the returned word is observed. The estimate is an input, including
when the operand is subnormal.

We work directly in units of 2⁻¹⁴⁹ for words and 2⁻²⁹⁸ for exact
products and fused sums. A nonzero residual of the high product
cannot be arbitrarily small because two binary32 significands have
at most 48 product bits. This protects the separate multiplication
by the seed even at the largest input exponent.
-/

namespace AsIf.UnscaledCubic

open DyadicBridge (mul fma)
open EFT.Lane (F Word finite val)
open RootError (relative Within U)
open Round24 (rn)

local notation "V" => Grid.value (0x800000 : Nat)

set_option exponentiation.threshold 512

/-- The first five roundings in DirectIEEE.seed12. -/
def refine (x g : Word) : Word :=
  let s := mul x g
  let r := fma s g 0x3f800000 true false
  let p := fma 0x3ec00000 r 0x3f000000
  fma (mul g r) p g

theorem split (x g : Word) :
    DirectIEEE.seed12 x g = LinearIEEE.lane x (refine x g) := rfl

private def real (w : Word) : Rat := (val w : Rat)/2^149

private theorem decode {w : Word} (pos : 0 < w.toNat) (fin : w.toNat < F.inf) :
    finite w ∧ val w = ↑(V w.toNat) ∧ 1 ≤ val w ∧ val w ≤ 2^277 := by
  have lt := Nat.lt_trans fin F.room
  have lo := Grid.increasing (by decide : 0 < 0x800000) pos
  have hi := Grid.increasing (by decide : 0 < 0x800000) fin
  change 0 < V w.toNat at lo
  change V w.toNat < 2^277 at hi
  rw [finite, val, EFT.signedVal, ite_eq_right (Nat.not_le.mpr lt), Nat.mod_eq_of_lt lt]
  exact ⟨fin, rfl, Int.ofNat_le.mpr lo, Int.ofNat_le.mpr (Nat.le_of_lt hi)⟩

private theorem encode {w : Word} (fin : finite w) (pos : 0 < val w) :
    0 < w.toNat ∧ w.toNat < F.inf ∧ val w = ↑(V w.toNat) := by
  simp only [val, EFT.signedVal] at pos ⊢
  have lt : w.toNat < F.sign := by split at pos <;> omega
  unfold finite at fin
  rw [ite_eq_right (Nat.not_le.mpr lt), Nat.mod_eq_of_lt lt] at pos ⊢
  rw [Nat.mod_eq_of_lt lt] at fin
  refine ⟨Nat.pos_of_ne_zero ?_, fin, rfl⟩
  intro zero
  rw [zero] at pos
  exact (by decide : ¬ (0 : Int) < ↑(V 0)) pos

/-- The exact argument is zero or normal, and at most 2¹²⁷ in magnitude. -/
private def Safe (z : Int) : Prop := (z = 0 ∨ 2^172 ≤ z.natAbs) ∧ z.natAbs ≤ 2^425

private def Rounded (z : Int) (w : Word) : Prop := finite w ∧ val w * 2^149 = rn z

private theorem round {z : Int} {w : Word} (op : EFT.Lane.RoundedWord z w) (safe : Safe z) :
    Rounded z w :=
  DyadicBridge.rounded op safe.1 (Nat.le_trans safe.2 (by decide +kernel))

private theorem product {a b : Word} (ha : finite a) (hb : finite b)
    (safe : Safe (val a * val b)) : Rounded (val a * val b) (mul a b) := by
  rw [DyadicBridge.mul_eq]
  exact round (EFT.Lane.mul_result ha hb) safe

private theorem fused {a b c : Word} {z : Int} (ha : finite a) (hb : finite b)
    (hc : finite c) (neg : Bool)
    (eq : (if neg then -val a else val a) * val b + val c * 2^149 = z)
    (safe : Safe z) : Rounded z (fma a b c neg false) := by
  rw [DyadicBridge.fma_eq]
  apply round _ safe
  rw [← eq]
  cases neg
  · exact EFT.Lane.fused_result ha hb hc
  · have h := EFT.Lane.fused_result (EFT.Lane.finite_neg ha) hb hc
    rw [EFT.Lane.neg_val] at h
    exact h

private theorem Rounded.error {z : Int} {w : Word} (h : Rounded z w) :
    (val w*2^149-z).natAbs * 2^24 ≤ z.natAbs := by
  rw [h.2]
  exact Round24.error _

private theorem Rounded.relative {z : Int} {w : Word} {r : Rat} (h : Rounded z w)
    (eq : r = (z : Rat)/2^298) : RootError.relative r (real w) := by
  have lift := congrArg (fun v : Int => (v : Rat)) h.2
  simp only [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat] at lift
  rw [eq, show real w = (rn z : Rat)/2^298 by unfold real; grind]
  exact Round24.relative _ (by decide +kernel)

/-- The seed bound and the binary32 endpoints keep g and x·g normal
even for x equal to the smallest positive subnormal. -/
private theorem seed_range {X G : Int} (xlo : 1 ≤ X) (xhi : X ≤ 2^277) (gpos : 1 ≤ G)
    (lo : 8189^2 * 2^421 ≤ X*G*G) (hi : X*G*G ≤ 8195^2 * 2^421) :
    2^84 ≤ G ∧ G ≤ 2^225 ∧ Safe (X*G) := by
  have gl : 2^84 ≤ G := by
    apply Int.le_of_not_gt
    intro small
    have l := Int.mul_le_mul xhi (Int.le_of_lt small) (by omega) (by decide)
    have := Int.mul_le_mul l (Int.le_of_lt small) (by omega) (by decide)
    omega
  have gh : G ≤ 2^225 := by
    apply Int.le_of_not_gt
    intro big
    have l := Int.mul_le_mul xlo (Int.le_of_lt big) (by decide) (by omega)
    have := Int.mul_le_mul l (Int.le_of_lt big) (by decide) (by omega)
    omega
  have pos := Int.mul_nonneg (by omega : 0 ≤ X) (by omega : 0 ≤ G)
  have low := Int.mul_le_mul_of_nonneg_left gl pos
  have high := Int.mul_le_mul_of_nonneg_left gh pos
  exact ⟨gl, gh, .inr (by omega), by omega⟩

/-- Multiplying the high product error by G gives a bound on the
input to the residual FMA in the same units as the seed inequality. -/
private theorem residual_bound {X G S : Int} (xp : 1 ≤ X) (gp : 1 ≤ G)
    (lo : 8189^2 * 2^421 ≤ X*G*G) (hi : X*G*G ≤ 8195^2 * 2^421)
    (err : (S*2^149-X*G).natAbs * 2^24 ≤ (X*G).natAbs) :
    (2^298-S*G).natAbs ≤ 2^289 := by
  have pos := Int.mul_nonneg (by omega : 0 ≤ X) (by omega : 0 ≤ G)
  have l : X*G*(2^24-1) ≤ S*2^173 := by omega
  have h : S*2^173 ≤ X*G*(2^24+1) := by omega
  have lower := Int.mul_le_mul_of_nonneg_right l (by omega : 0 ≤ G)
  have upper := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ G)
  rw [Int.mul_right_comm (X*G), Int.mul_right_comm S] at lower upper
  omega

/-- If |a·b| is at least 1/2 then the exact product spacing is at least
2⁻⁴⁹. Both words may have either sign and each may be subnormal. -/
private theorem product_spacing {a b : Word} (ha : finite a) (hb : finite b)
    (large : 2^297 ≤ (val a * val b).natAbs) :
    (2 : Int)^249 ∣ val a * val b := by
  obtain ⟨i, _, ai⟩ := EFT.Lane.fits ha
  obtain ⟨j, _, bj⟩ := EFT.Lane.fits hb
  let k := (i/F.n-1)+(j/F.n-1)
  have em : ∃ m : Nat, m < 2^48 ∧ (val a * val b).natAbs = m*2^k := by
    rw [Int.natAbs_mul, ← ai, ← bj, Grid.value, Grid.value, Grid.spacing, Grid.spacing,
      Nat.mul_mul_mul_comm, ← Nat.pow_add]
    have limit := Nat.mul_lt_mul'' (EFT.mant_small F i) (EFT.mant_small F j)
    exact ⟨_, limit, rfl⟩
  obtain ⟨m, cap, eq⟩ := em
  have le : 249 ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have bad := Nat.mul_le_mul (Nat.le_of_lt cap)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 248 by omega))
    omega
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, eq]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 le) _

private theorem residual_safe {a b : Word} (ha : finite a) (hb : finite b)
    (small : (2^298-val a * val b).natAbs ≤ 2^289) :
    Safe (2^298-val a * val b) ∧
      (2^298-val a * val b = 0 ∨ 2^249 ≤ (2^298-val a * val b).natAbs) := by
  have dvd : (2 : Int)^249 ∣ 2^298-val a * val b :=
    Int.dvd_sub (by decide +kernel) (product_spacing ha hb (by omega))
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow] at dvd
  change 2^249 ∣ _ at dvd
  rcases Nat.eq_zero_or_pos (2^298-val a * val b).natAbs with zero | pos
  · exact ⟨⟨.inl (by omega), by omega⟩, .inl (by omega)⟩
  · have := Nat.le_of_dvd pos dvd
    exact ⟨⟨.inr (by omega), by omega⟩, .inr this⟩

/-- In word units a nonzero rounded residual is at least 2⁹⁹.
It follows that the exact g·r is zero or at least 2⁻¹¹⁵ in magnitude. -/
private theorem scaled_safe {G R : Int}
    (gl : 2^84 ≤ G) (gh : G ≤ 2^225)
    (rl : R = 0 ∨ 2^99 ≤ R.natAbs) (rh : R.natAbs ≤ 2^141) :
    Safe (G*R) := by
  have hi := Nat.mul_le_mul (show G.natAbs ≤ 2^225 by omega) rh
  rw [Safe, Int.natAbs_mul]
  refine ⟨?_, by omega⟩
  rcases rl with zero | lo
  · exact .inl (by rw [zero, Int.mul_zero])
  · have := Nat.mul_le_mul (show 2^84 ≤ G.natAbs by omega) lo
    exact .inr (by omega)

/-- The update cannot cancel the seed. Even with conservative
rounding bounds the additive correction has magnitude at most g/64. -/
private theorem update_safe {G R Q P : Int} (gl : 2^84 ≤ G) (gh : G ≤ 2^225)
    (rh : R.natAbs ≤ 2^141) (ph : P.natAbs ≤ 2^150)
    (err : (Q*2^149-G*R).natAbs * 2^24 ≤ (G*R).natAbs) :
    Safe (Q*P+G*2^149) := by
  have mag : (G*R).natAbs ≤ G.natAbs * 2^141 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ rh
  have low : Q.natAbs * 2^7 ≤ G.natAbs := by omega
  have size : (Q*P).natAbs ≤ Q.natAbs * 2^150 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ph
  exact ⟨.inr (by omega), by omega⟩

/-- Every rounding in the cubic prefix meets the normal-or-zero
condition. The two zeros are identified only when taking val. -/
private theorem roundings {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : DirectIEEE.Seed x g) :
    let s := mul x g
    let r := fma s g 0x3f800000 true false
    let p := fma 0x3ec00000 r 0x3f000000
    let q := mul g r
    Rounded (val x * val g) s ∧
    Rounded (2^298 - val s * val g) r ∧
    Rounded (3*2^146 * val r + 2^297) p ∧
    Rounded (val g * val r) q ∧
    Rounded (val q * val p + val g * 2^149) (refine x g) := by
  intro s r p q
  obtain ⟨gp, gf, lo, hi⟩ := (DirectIEEE.seed_iff ..).mp seed
  obtain ⟨fx, ex, xl, xh⟩ := decode pos fin
  obtain ⟨fg, eg, gl, _⟩ := decode gp gf
  have prod : val x * val g * val g = ↑(V g.toNat * V g.toNat * V x.toNat) := by
    rw [ex, eg, Int.natCast_mul, Int.natCast_mul, Int.mul_comm _ (↑(V x.toNat) : Int),
      Int.mul_assoc]
  have a : 8189^2 * 2^421 ≤ val x * val g * val g := by rw [prod]; exact Int.ofNat_le.mpr lo
  have b : val x * val g * val g ≤ 8195^2 * 2^421 := by rw [prod]; exact Int.ofNat_le.mpr hi
  obtain ⟨lg, hg, safe⟩ := seed_range xl xh gl a b
  have hs : Rounded (val x * val g) s := product fx fg safe
  have small := residual_bound xl gl a b hs.error
  obtain ⟨sr, gap⟩ := residual_safe hs.1 fg small
  have hr : Rounded (2^298 - val s * val g) r := fused hs.1 fg
    (by unfold finite; decide +kernel) true (by
      rw [show val 0x3f800000 = 2^149 by decide +kernel]
      simp only [↓reduceIte, Int.neg_mul]
      omega) sr
  have err := hr.error
  have rl : val r = 0 ∨ 2^99 ≤ (val r).natAbs := by omega
  have rh : (val r).natAbs ≤ 2^141 := by omega
  have hp : Rounded (3*2^146 * val r + 2^297) p :=
    fused (by unfold finite; decide +kernel) hr.1 (by unfold finite; decide +kernel)
      false (by
        rw [show val 0x3ec00000 = 3*2^146 by decide +kernel,
          show val 0x3f000000 = 2^148 by decide +kernel]
        rfl) ⟨.inr (by omega), by omega⟩
  have ph : (val p).natAbs ≤ 2^150 := by have := hp.error; omega
  have hq : Rounded (val g * val r) q := product fg hr.1 (scaled_safe lg hg rl rh)
  exact ⟨hs, hr, hp, hq,
    fused hq.1 hp.1 fg false rfl (update_safe lg hg rh ph hq.error)⟩

/-- Keep the first update's 1.01U squared error through the final
rounding. Its new contribution is at most (1+1.01U)(2+U)U. -/
private theorem rounded_bound {x n y : Rat} (h : Within (x*n*n-1) (101/100*U))
    (hy : relative n y) :
    (1-151/100/2^24)^2 ≤ x*y*y ∧ x*y*y ≤ (1+151/100/2^24)^2 := by
  obtain ⟨δ, lo, hi, rfl⟩ := hy
  have d : Within δ U := ⟨lo, hi⟩
  have prod := h.add RootError.one
  rw [Rat.sub_add_cancel] at prod
  have bound := h.add ((prod.mul (RootError.two.add d)).mul d)
  rw [show x*n*n-1 + x*n*n*(2+δ)*δ = x*(n*(1+δ))*(n*(1+δ))-1 by grind] at bound
  unfold Within U at bound
  grind

/-- After the first five roundings, the relative error is at most
1.51·2⁻²⁴ on the original input. This is inside the linear correction's
uniform radius. No hardware estimate is assumed. -/
theorem refined {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : DirectIEEE.Seed x g) :
    LateIEEE.SeedAt (151/100) x (refine x g) := by
  let s := mul x g
  let r := fma s g 0x3f800000 true false
  let p := fma 0x3ec00000 r 0x3f000000
  let q := mul g r
  obtain ⟨hs, hr, hp, hq, hy⟩ := roundings pos fin seed
  have rs : relative (real x * real g) (real s) :=
    hs.relative (by simp only [real, Rat.intCast_mul]; grind)
  have rr : relative (1-real s * real g) (real r) :=
    hr.relative (by
      simp only [real, s, Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_mul]
      grind)
  have rp : relative (1/2+3/8*real r) (real p) :=
    hp.relative (by
      simp only [real, r, s, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
      grind)
  have rq : relative (real g * real r) (real q) :=
    hq.relative (by simp only [real, r, s, Rat.intCast_mul]; grind)
  have ry : relative (real g + real q * real p) (real (refine x g)) :=
    hy.relative (by
      simp only [real, p, q, r, s, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow,
        Rat.intCast_ofNat]
      grind)
  obtain ⟨gp, gf, lo, hi⟩ := seed
  have ex : real x = (V x.toNat : Rat)/2^149 := by
    rw [real, (decode pos fin).2.1, Rat.intCast_natCast]
  have eg : real g = (V g.toNat : Rat)/2^149 := by
    rw [real, (decode gp gf).2.1, Rat.intCast_natCast]
  have a : (1-6144*U)^2 ≤ real x * real g * real g := by
    rw [ex, eg, show 6144*U = 3/8192 by decide +kernel]
    exact lo
  have b : real x * real g * real g ≤ (1+6144*U)^2 := by
    rw [ex, eg, show 6144*U = 3/8192 by decide +kernel]
    exact hi
  obtain ⟨npos, l, h⟩ := RootError.cubic_unrounded a b rs rr rp rq
  have range := rounded_bound ⟨Rat.le_of_lt l, Rat.le_of_lt h⟩ ry
  have pg : 0 < real g := by
    have nz : 0 < V g.toNat := Grid.increasing (by decide : 0 < 0x800000) gp
    have mag := Rat.natCast_pos.mpr nz
    rw [eg]
    grind
  have py := RootError.rounded_pos (npos pg) ry
  have positive : 0 < val (refine x g) := by
    rw [← Rat.intCast_lt_intCast, Rat.intCast_zero]
    unfold real at py
    grind
  obtain ⟨yp, yf, ey⟩ := encode hy.1 positive
  refine ⟨yp, yf, ?_⟩
  rw [ex, real, ey, Rat.intCast_natCast] at range
  exact range

/-- The seed interval contains a word for every positive finite input,
including all subnormals. This follows from the smaller interval in
LateIEEE and says nothing about a particular estimate instruction. -/
theorem seed_exists {x : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf) :
    ∃ g : Word, DirectIEEE.Seed x g := by
  obtain ⟨g, gp, gf, lo, hi⟩ := LateIEEE.seed_exists pos fin
  exact ⟨g, gp, gf, Rat.le_trans (by decide +kernel) lo, Rat.le_trans hi (by decide +kernel)⟩

/-- On every positive finite binary32 word, including subnormals,
the original eleven roundings with a seed within 1.5·2⁻¹² of the
target in relative error give the direct nearest-even result word. -/
theorem positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : DirectIEEE.Seed x g) :
    (DirectIEEE.seed12 x g).toNat = RootReduction.direct x.toNat := by
  rw [split]
  exact LinearIEEE.positive_of_lt pos fin (by decide +kernel) (by decide +kernel)
    (refined pos fin seed)

/-- The mixed vector path lifts only positive subnormals by 2²⁴
before estimating. The final addition adjusts their exponents by 12.
The wrapping addition is on binary32 encodings. -/
def liftedLane (x g : Word) : Word :=
  DirectIEEE.seed12 (DirectIEEE.lifted x) g +
    (if x.toNat < 0x800000 then 0x06000000 else 0)

/-- A seed guarantee on the positive normal operand sent to the
estimate instruction suffices for the entire positive finite domain.
Every normal input keeps the original word throughout. -/
theorem lifted {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : DirectIEEE.Seed (DirectIEEE.lifted x) g) :
    (liftedLane x g).toNat = RootReduction.direct x.toNat := by
  obtain ⟨norm, nfin, _⟩ := RootReduction.normalize_spec pos fin
  rw [← DirectIEEE.lifted_eq pos] at norm nfin
  have eq := positive (Nat.lt_of_lt_of_le (by decide) norm) nfin seed
  rw [DirectIEEE.lifted_eq pos] at eq
  have delta :
      (if x.toNat < 0x800000 then 0x06000000 else (0 : Word)).toNat =
        RootReduction.lift x.toNat * 0x800000 := by
    unfold RootReduction.lift
    split <;> rfl
  rw [liftedLane, BitVec.toNat_add, eq, delta, ← DirectIEEE.direct_lift pos fin]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (RootReduction.direct_correct pos fin).2.1 (by decide))

/-- Near the largest finite input the product g·r can be as small
as (1+2⁻²³)·2⁻¹¹⁰ even with an admissible estimate. -/
theorem small_product :
    let x : Word := 0x7f7ffffc
    let g : Word := 0x1f800001
    let s := mul x g
    let r := fma s g 0x3f800000 true false
    DirectIEEE.Seed x g ∧ mul g r = 0x08800001 ∧
    RootReduction.direct x.toNat = 0x1f800001 ∧ DirectIEEE.seed12 x g = 0x1f800001 := by
  unfold DirectIEEE.Seed
  decide +kernel

/-- On the least positive subnormal neither zero nor positive infinity
is a usable raw estimate. A finite admissible raw seed and a different
seed for the lifted operand both give the correct result. -/
theorem subnormal_failure :
    let x : Word := 0x00000001
    RootReduction.direct x.toNat = 0x64b504f3 ∧
    DirectIEEE.seed12 x 0 = 0 ∧ DirectIEEE.seed12 x 0x7f800000 = 0x7fc00000 ∧
    DirectIEEE.Seed x 0x64b504f3 ∧ DirectIEEE.seed12 x 0x64b504f3 = 0x64b504f3 ∧
    DirectIEEE.lifted x = 0x01000000 ∧ DirectIEEE.Seed (DirectIEEE.lifted x) 0x5eb504f3 ∧
    liftedLane x 0x5eb504f3 = 0x64b504f3 := by
  unfold DirectIEEE.Seed
  decide +kernel

end AsIf.UnscaledCubic
