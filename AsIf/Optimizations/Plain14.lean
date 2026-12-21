import AsIf.Optimizations.LinearIEEE

/-!
One Newton step followed by the compensated linear reciprocal square root.
Both stages use the original binary32 input, including subnormals. All
operations round to nearest with ties to even and gradual underflow.
The seed is supplied. The theorem concerns the returned word, without
assuming a seed instruction or observing exception flags.
-/

namespace AsIf.Plain14

open DyadicBridge (Represents mul fma)
open EFT.Lane (F Word finite val)
open RootError (U Within relative residual)
open Round24 (rn)
open RootReduction

local notation "V" => Grid.value 0x800000

set_option exponentiation.threshold 1024

/-- The first FMA negates its product. The multiplication by 1/2 is exact
on the proved domain. Neither product depends on the other. -/
def update (x g : Word) : Word :=
  let s := mul x g
  let h := mul 0x3f000000 g
  let d := fma h s 0x3f000000 true false
  fma g d g

def lane (x g : Word) : Word := LinearIEEE.lane x (update x g)

/-- Bound on |x·y²−1| after the update, given |1−x·g²| ≤ R. E and T
bound the weighted product error and the rounding of the full residual.
P bounds the squared error before the final FMA rounds. -/
def squaredBound (R : Rat) : Rat :=
  let E := (1+R)*U
  let T := (R+E)*U
  let P := RootError.envelope (1/2*R) (1/2*(T+E))
  P + (1+P)*(2+U)*U

private theorem estimate {x g s t y R : Rat}
    (seed : Within (1-x*g*g) R)
    (hs : relative (x*g) s) (ht : relative (1-s*g) t)
    (hy : relative (g+g*(t/2)) y) :
    Within (x*y*y-1) (squaredBound R) := by
  have hr := RootError.half.mul seed
  rw [show 1/2*(1-x*g*g) = residual x g by unfold residual; grind] at hr
  have hf := RootError.half.mul (RootError.product_residual seed hs ht).2
  rw [show 1/2*(t-(1-x*g*g)) = t/2-residual x g by unfold residual; grind] at hf
  have pre := RootError.step hr hf
  rw [show residual x g + (t/2-residual x g) = t/2 by grind] at pre
  let p := g+g*(t/2)
  obtain ⟨δ, lo, hi, rfl⟩ := hy
  have err : Within δ U := ⟨lo, hi⟩
  have mag := RootError.one.add pre
  rw [show 1+(x*p*p-1) = x*p*p by grind] at mag
  rw [show x*(p*(1+δ))*(p*(1+δ))-1 = (x*p*p-1)+x*p*p*(2+δ)*δ by grind]
  exact pre.add ((mag.mul (RootError.two.add err)).mul err)

/-- Coordinates at 2⁻¹⁷⁵ for both inputs. Halving g adds a fractional
bit, so the subtracting FMA has units 2⁻⁵²⁶ and the update 2⁻⁷⁰¹. -/
private def correction (X G : Int) := 2^525 - G*rn (X*G)
private def argument (X G : Int) := G*rn (correction X G) + G*2^526

private theorem numerator {X G : Int} {R : Rat}
    (seed : Within (1-(X : Rat)/2^175*((G : Rat)/2^175)*((G : Rat)/2^175)) R) :
    let y := (rn (argument X G) : Rat)/2^701
    Within ((X : Rat)/2^175*y*y-1) (squaredBound R) := by
  let s := (rn (X*G) : Rat)/2^350
  -- t is twice the rounded correction. This aligns the units with product_residual.
  let t := (rn (correction X G) : Rat)/2^525
  have hs : relative ((X : Rat)/2^175*((G : Rat)/2^175)) s := by
    rw [show (X : Rat)/2^175*((G : Rat)/2^175) = ((X*G : Int) : Rat)/2^350 by
      rw [Rat.intCast_mul]
      grind]
    exact Round24.relative _ (Rat.pow_pos (by decide))
  have ht : relative (1-s*((G : Rat)/2^175)) t := by
    rw [show 1-s*((G : Rat)/2^175) = (correction X G : Rat)/2^525 by
      simp only [s, correction, Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_mul]
      grind]
    exact Round24.relative _ (Rat.pow_pos (by decide))
  apply estimate seed hs ht
  rw [show (G : Rat)/2^175+(G : Rat)/2^175*(t/2) = (argument X G : Rat)/2^701 by
    simp only [t, argument, Rat.intCast_add, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_mul]
    grind]
  exact Round24.relative _ (Rat.pow_pos (by decide))

private theorem scaled_size {v : Int} {a b c k : Nat}
    (pos : 0 < v) (hi : v ≤ 2^c) (lo : a ≤ k) (cap : c+k ≤ b) :
    2^a ≤ v * 2^k ∧ v * 2^k ≤ 2^b := by
  have mono {i j : Nat} (h : i ≤ j) : (2 : Int)^i ≤ 2^j := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
  have nn : (0 : Int) ≤ 2^k := Int.le_of_lt (Int.pow_pos (by decide))
  constructor
  · have m := Int.mul_le_mul_of_nonneg_right (show 1 ≤ v from pos) nn
    rw [Int.one_mul] at m
    exact Int.le_trans (mono lo) m
  · have m := Int.mul_le_mul_of_nonneg_right hi nn
    rw [← Int.pow_add] at m
    exact Int.le_trans m (mono cap)

private theorem product_scale (X G : Int) (a b : Nat) :
    X*2^a*(G*2^b) = X*G*2^(a+b) := by rw [Int.pow_add]; grind

/-- The exact residual is on a grid of step 2⁻⁷⁶, even at the input
exponent extremes. The integer gap bound allows either sign or zero. -/
private theorem correction_size {X G : Int} {a b : Nat}
    (balance : a+2*b = 450) (small : G.natAbs ≤ 2^26) (prod : (X*G).natAbs ≤ 2^53)
    (gap : (2^75-X*G*G).natAbs ≤ 2^73) :
    let v := correction (X*2^a) (G*2^b)
    DirectCubic.InRange v 526 ∧ (rn v).natAbs ≤ 2^525 := by
  have err := Round24.error (X*G)
  have diff : ((X*G-rn (X*G))*G).natAbs ≤ 2^29*2^26 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) small
  have bound : (2^75-G*rn (X*G)).natAbs ≤ 2^74 := by
    rw [show 2^75-G*rn (X*G) = 2^75-X*G*G+(X*G-rn (X*G))*G by grind]
    omega
  have eq : correction (X*2^a) (G*2^b) = (2^75-G*rn (X*G))*2^450 := by
    rw [correction, product_scale, Round24.scale, product_scale,
      show b+(a+b) = 450 by omega, Int.sub_mul, ← Int.pow_add]
  dsimp only
  rw [eq, Round24.scale]
  have := Round24.error (2^75-G*rn (X*G))
  unfold DirectCubic.InRange
  simp only [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl]
  omega

private theorem half : Represents 0x3f000000 1 1 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- All four binary32 roundings in the update. The common numerator
exponents a and b come from the scale q of the original input. -/
private theorem graph {x g : Word} {X G : Int} {a b : Nat}
    (balance : a+2*b = 450) (lo : 87 ≤ b)
    (xp : 0 < X) (xl : X ≤ 2^27) (gp : 0 < G) (gl : G ≤ 2^26)
    (exactG : rn G = G) (gap : (2^75-X*G*G).natAbs ≤ 2^73)
    (hx : Represents x (X*2^a) 175) (hg : Represents g (G*2^b) 175) :
    let y := rn (argument (X*2^a) (G*2^b))
    Represents (update x g) y 701 ∧ 0 < y := by
  have pp := Int.mul_pos xp gp
  have pl : X*G ≤ 2^53 := Int.mul_le_mul xl gl (by omega) (by decide)
  have gs := scaled_size (b := 251) gp gl lo (by omega)
  have ps := scaled_size (a := 225) (b := 416) (k := a+b) pp pl (by omega) (by omega)
  have hs := hx.mul hg (by rw [product_scale]; unfold DirectCubic.InRange; omega)
  have hh := half.mul hg (by rw [Int.one_mul]; unfold DirectCubic.InRange; omega)
  rw [Int.one_mul, Round24.scale, exactG] at hh
  obtain ⟨dc, dr⟩ := correction_size balance (by omega) (by omega) gap
  have hh' : Represents 0x3f000000 (2^525) 526 := by
    have := half.widen 525
    rwa [Int.one_mul] at this
  have hd := hh.fnmadd hs hh' dc
  have size : 2^612 ≤ argument (X*2^a) (G*2^b) ∧ argument (X*2^a) (G*2^b) ≤ 2^778 := by
    unfold argument
    rw [← Int.mul_add]
    exact ⟨Int.mul_le_mul gs.1 (show 2^525 ≤ _ by omega) (by decide) (by omega),
      Int.mul_le_mul gs.2 (show _ ≤ 2^527 by omega) (by omega) (by decide)⟩
  have hy := hg.fma hd (hg.widen 526) (v := argument (X*2^a) (G*2^b)) rfl
    (by unfold DirectCubic.InRange; omega)
  have := Round24.error (argument (X*2^a) (G*2^b))
  exact ⟨hy, by omega⟩

private theorem positive_value {w : Word} {i : Int} {k : Nat}
    (rep : Represents w i k) (pos : 0 < i) :
    0 < w.toNat ∧ w.toNat < F.inf ∧ (V w.toNat : Rat)/2^149 = (i : Rat)/2^k := by
  have e := rep.eq
  have p : 0 < val w := Int.pos_of_mul_pos_left
    (by rw [e]; exact Int.mul_pos pos (by decide)) (Int.pow_pos (by decide))
  have clear : w.toNat < F.sign := by
    simp only [val, EFT.signedVal] at p
    split at p <;> omega
  have fin := rep.fin
  rw [finite, Nat.mod_eq_of_lt clear] at fin
  rw [val, EFT.signedVal, ite_eq_right (Nat.not_le.mpr clear), Nat.mod_eq_of_lt clear] at p e
  refine ⟨?_, fin, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro z
    rw [z] at p
    exact (by decide +kernel : ¬ (0 : Int) < ↑(V 0)) p
  · have r := Rat.intCast_inj.mpr e
    simp only [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat, Rat.intCast_natCast] at r
    change (V w.toNat : Rat)*2^k = (i : Rat)*2^149 at r
    have h : (V w.toNat : Rat)/2^149 * 2^k = i := by grind
    rw [← h, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]

private theorem coarse {x g : Nat} {R : Rat} (cap : R ≤ 1/4)
    (seed : Within (1-(V x : Rat)/2^149*((V g : Rat)/2^149)*((V g : Rat)/2^149)) R) :
    3*2^445 ≤ V x * V g * V g ∧ V x * V g * V g ≤ 5*2^445 := by
  rw [← Rat.natCast_le_natCast, ← Rat.natCast_le_natCast]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  unfold Within at seed
  grind

/-- Contraction test for seed radii b and c in units of 2⁻²⁴. The cap
keeps all operations in range. Bounding the squared error by the gap
at the lower endpoint suffices for both endpoints. -/
theorem improve {x g : Word} {b c : Rat}
    (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (cap : (1+b/2^24)^2 ≤ 5/4)
    (fits : squaredBound ((1+b/2^24)^2-1) ≤ 1-(1-c/2^24)^2)
    (seed : LateIEEE.SeedAt b x g) : LateIEEE.SeedAt c x (update x g) := by
  obtain ⟨_, gf, l, r⟩ := seed
  have seed' : Within
      (1-(V x.toNat : Rat)/2^149*((V g.toNat : Rat)/2^149)*((V g.toNat : Rat)/2^149))
      ((1+b/2^24)^2-1) := by
    have := Rat.mul_nonneg hb hb
    unfold Within
    grind
  obtain ⟨lower, upper⟩ := coarse (by grind) seed'
  obtain ⟨G, hx, hg, exactG, eq⟩ := LateIEEE.coordinates pos fin gf (by omega)
  let A := DirectGrid.coefficient (reduce x.toNat)
  have red := reduce_bounds x.toNat
  have valid : DirectGrid.Valid A := DirectGrid.coefficient_valid red.1 red.2
  have prod : 3*2^73 ≤ 4*A*G*G ∧ 4*A*G*G ≤ 5*2^73 := by unfold A; omega
  have gp : 0 < G := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z, Nat.mul_zero] at prod
    omega
  have gl : G ≤ 2^26 := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 valid.1)
      (Nat.le_of_lt bad)) (Nat.le_of_lt bad)
    omega
  have gap : (2^75-(↑(4*A : Nat) : Int)*G*G).natAbs ≤ 2^73 := by
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    omega
  have xp : 0 < (↑(4*A : Nat) : Int) := by have := valid.1; omega
  obtain ⟨low, high⟩ := scale_bounds pos fin
  obtain ⟨rep, yp⟩ := graph (by omega) (by omega) xp (by have := valid.2.1; omega)
    (by omega) (by omega) exactG gap hx hg
  have vx := (positive_value hx (Int.mul_pos xp (Int.pow_pos (by decide)))).2.2
  have vg := (positive_value hg (Int.mul_pos (Int.natCast_pos.mpr gp) (Int.pow_pos (by decide)))).2.2
  obtain ⟨yp', yf, vy⟩ := positive_value rep yp
  rw [vx, vg] at seed'
  have h := (numerator seed').relax fits
  refine ⟨yp', yf, ?_⟩
  rw [vx, vy]
  have := Rat.mul_nonneg hc hc
  unfold Within at h
  grind

/-- A 14-bit seed gives an updated relative error at most 1.594·2⁻²⁴. -/
theorem update_bound {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.SeedAt 1024 x g) : LateIEEE.SeedAt (797/500) x (update x g) :=
  improve pos fin (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) seed

/-- The weaker radius required by LinearIEEE.positive. -/
theorem update_seed {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.SeedAt 1024 x g) : LateIEEE.SeedAt (7/4) x (update x g) :=
  improve pos fin (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) seed

/-- Every positive finite binary32 input, including subnormals, with
a supplied positive finite seed within 2⁻¹⁴ in relative error. -/
theorem positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.SeedAt 1024 x g) : (lane x g).toNat = direct x.toNat :=
  LinearIEEE.positive pos fin (update_seed pos fin seed)

/-- A larger sufficient seed radius using the sharp cutoff of the
linear stage. No optimality is claimed for this first stage. -/
theorem positive_1857 {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : LateIEEE.SeedAt 1857 x g) : (lane x g).toNat = direct x.toNat := by
  have h : LateIEEE.SeedAt (18088/10000) x (update x g) :=
    improve pos fin (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) seed
  exact LinearIEEE.positive_of_lt pos fin (by decide +kernel) (by decide +kernel) h

end AsIf.Plain14
