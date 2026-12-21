import AsIf.Optimizations.DyadicBridge

/-!
Single-lane word semantics of asif_direct_seed12 in
kernels/x86_64/direct_root.h. Every multiply and fused operation uses
IEEE754 on binary32 words, with nearest-even rounding and gradual
underflow. Only the returned word is observable. The estimate itself
is an input subject to a relative accuracy bound on the reduced value.
This concerns the arithmetic graph, independent of instruction selection.
-/

namespace AsIf.DirectIEEE

open DyadicBridge (Represents mul fma)
open EFT.Lane (Word F finite val)
open DirectCubic
open RootReduction

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N

set_option exponentiation.threshold 512

/-- FMA flags negate the product and the addend, respectively. The bias
0x27a00000 encodes the deployed coefficient 0x1.4p-48. -/
def seed12 (a g : Word) : Word :=
  let s₀ := mul a g
  let r₀ := fma s₀ g 0x3f800000 true false
  let p := fma 0x3ec00000 r₀ 0x3f000000
  let y := fma (mul g r₀) p g
  let s := mul a y
  let e := fma a y s false true
  let t := fma s y 0x3f800000 true false
  let r := fma e y t true false
  let u := fma 0x3f000000 r 0x27a00000
  fma y u y

/-- A positive finite binary32 estimate g with |g·√a−1| ≤ 1.5·2⁻¹²,
written using exact squared bounds for reduced positive a. -/
def Seed (a g : Word) : Prop :=
  let x := (V a.toNat : Rat)/2^149
  let y := (V g.toNat : Rat)/2^149
  0 < g.toNat ∧ g.toNat < F.inf ∧
    ((1 : Rat)-3/8192)^2 ≤ x*y*y ∧ x*y*y ≤ ((1 : Rat)+3/8192)^2

/-- Clearing the three denominators and the squared error bound leaves
a factor 2^(3·149−2·13) on the endpoints. -/
theorem seed_iff (a g : Word) :
    Seed a g ↔ 0 < g.toNat ∧ g.toNat < F.inf ∧
      8189^2 * 2^421 ≤ V g.toNat * V g.toNat * V a.toNat ∧
      V g.toNat * V g.toNat * V a.toNat ≤ 8195^2 * 2^421 := by
  unfold Seed
  rw [← Rat.natCast_le_natCast, ← Rat.natCast_le_natCast]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  grind

private theorem nonneg {a : Word} {v : Int} {k : Nat} (hi : a.toNat < F.inf)
    (e : (↑(V a.toNat) : Int) * 2^k = v * 2^149) :
    Represents a v k := by
  have lt := Nat.lt_trans hi F.room
  refine ⟨?_, ?_⟩
  · unfold finite
    rw [Nat.mod_eq_of_lt lt]
    exact hi
  · unfold val EFT.signedVal
    rw [ite_eq_right (Nat.not_le.mpr lt), Nat.mod_eq_of_lt lt]
    exact e

private theorem input {a : Word} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x40800000) :
    Represents a ↑(4*DirectGrid.coefficient a.toNat) 25 := by
  apply nonneg (Nat.lt_trans hi (by decide))
  rw [DirectGrid.coefficient_value lo hi]
  omega

/-- The bound itself puts g at or above 1/4, so its binary32 encoding
provides an integral coordinate G in units of 2⁻²⁵. -/
theorem Seed.coordinate {a g : Word} (seed : Seed a g)
    (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x40800000) :
    ∃ G : Nat, Represents g ↑G 25 ∧ DirectGrid.Seed (DirectGrid.coefficient a.toNat) G 6144 := by
  obtain ⟨_, fin, lower, upper⟩ := (seed_iff ..).mp seed
  have bound : 0x3e800000 ≤ g.toNat := by
    apply Nat.le_of_not_gt
    intro small
    have l := Grid.increasing (by decide : 0 < N) small
    have r := Grid.increasing (by decide : 0 < N) hi
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt l) (Nat.le_of_lt l))
      (Nat.le_of_lt r)
    exact Nat.not_le_of_gt (by decide +kernel :
      V 0x3e800000 * V 0x3e800000 * V 0x40800000 < 8189^2 * 2^421) (Nat.le_trans lower bad)
  have dvd : 2^124 ∣ V g.toNat := by
    unfold Grid.value Grid.spacing
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  obtain ⟨G, eg⟩ := dvd
  rw [Nat.mul_comm] at eg
  have ea : V a.toNat = 4*DirectGrid.coefficient a.toNat * 2^124 := by
    rw [DirectGrid.coefficient_value lo hi]
    omega
  have form : V g.toNat * V g.toNat * V a.toNat =
      G*G*(4*DirectGrid.coefficient a.toNat) * 2^372 := by
    rw [eg, ea, Nat.mul_mul_mul_comm G _ G _, Nat.mul_mul_mul_comm (G*G)]
  refine ⟨G, nonneg fin ?_, ?_⟩
  · rw [eg]
    omega
  · rw [form] at lower upper
    unfold DirectGrid.Seed
    omega

private theorem one : Represents 0x3f800000 (2^75) 75 := by
  exact ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem half : Represents 0x3f000000 1 1 := by
  exact ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem factor : Represents 0x3ec00000 3 3 := by
  exact ⟨by unfold finite; decide +kernel, by decide +kernel⟩

private theorem bias : Represents 0x27a00000 c12 71 := by
  exact ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- Agreement at all eleven roundings, including the separately rounded
low product. The two changes of dyadic units use the exact equalities
from the arithmetic specification. -/
theorem graph {a g : Word} {A G : Nat} (valid : DirectGrid.Valid A)
    (seed : DirectGrid.Seed A G 6144)
    (ha : Represents a ↑(4*A) 25) (hg : Represents g ↑G 25) :
    Represents (seed12 a g) (run ↑(4*A) G c12) 25 := by
  obtain ⟨_, _, _, ns₀, nr₀, np, nq, ny, ns, ne, nt, nr, nu, nz⟩ :=
    ranges valid seed c12_spec.1 c12_spec.2.1
  obtain ⟨_, first_eq, _, last_eq⟩ := specification valid seed c12_spec.1 c12_spec.2.1
  have hs₀ := ha.mul hg ns₀.1
  have hr₀ := hs₀.fnmadd hg one nr₀.1
  have hp := factor.fma hr₀ (half.widen 77) (by rw [Int.one_mul, Int.add_comm]; rfl) np.1
  have hq := hg.mul hr₀ nq.1
  have hy := (hq.fma hp (hg.widen 153) (by rw [Int.add_comm]; rfl) ny.1).narrow
    (k := 25) (l := 153) first_eq
  have hs := ha.mul hy ns.1
  have he := ha.fmsub hy hs ne.1
  have ht := hs.fnmadd hy one nt.1
  have hr := he.fnmadd hy ht nr.1
  have hu := half.fma hr (bias.widen 5) (by rw [Int.one_mul]; rfl) nu.1
  have hz := hy.fma hu (hy.widen 76) (by rw [lastArg, Int.mul_add, Int.add_comm]; rfl) nz.1
  exact hz.narrow (k := 25) (l := 76) last_eq

/-- The final value lies in [1/2,1]. Its positive nonzero coordinate
determines every bit, even if some intermediate zeros had a sign. -/
private theorem result {w : Word} {A : Nat} {Z : Int}
    (rep : Represents w Z 25) (ok : DirectGrid.Correct A Z) :
    w.toNat = DirectGrid.word Z := by
  obtain ⟨k, lo, hi, rfl, _⟩ := ok
  have eq := rep.eq
  have pos : 0 < val w := by omega
  have enc : DirectGrid.word ↑(2*k) = 0x3e800000+k := by unfold DirectGrid.word; omega
  have mag : val w = ↑(V (0x3e800000+k)) := by
    rw [DirectGrid.word_value lo hi]
    omega
  simp only [val, EFT.signedVal] at pos mag
  have lt : w.toNat < F.sign := by split at pos <;> omega
  rw [ite_eq_right (Nat.not_le.mpr lt), Nat.mod_eq_of_lt lt] at mag
  have eqv : V w.toNat = V (0x3e800000+k) := Int.ofNat_inj.mp mag
  rw [enc]
  rcases Nat.lt_trichotomy w.toNat (0x3e800000+k) with l | e | r
  · exact False.elim (Nat.ne_of_lt (Grid.increasing (by decide) l) eqv)
  · exact e
  · exact False.elim (Nat.ne_of_lt (Grid.increasing (by decide) r) eqv.symm)

/-- The word returned by the reduced IEEE graph agrees with the
independent midpoint bisection for one rounding of 1/√a. -/
theorem reduced {a g : Word} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x40800000)
    (seed : Seed a g) : (seed12 a g).toNat = direct a.toNat := by
  obtain ⟨G, hg, bound⟩ := seed.coordinate lo hi
  have valid := DirectGrid.coefficient_valid lo hi
  have ok := correct12 valid bound
  exact (result (graph valid bound (input lo hi) hg) ok).trans (ok.word_eq lo hi)

/-- High-byte reduction and wrapping restoration on a positive normal
lane, with the estimate bound applied to the reduced word. -/
def normalLane (x g : Word) : Word :=
  fastRestore x (seed12 (fastReduce x) g)

theorem normal {x g : Word} (norm : N ≤ x.toNat) (fin : x.toNat < F.inf)
    (seed : Seed (fastReduce x) g) : (normalLane x g).toNat = direct x.toNat := by
  have b := reduce_bounds x.toNat
  rw [← fast_reduce norm fin] at b
  apply fast_transport norm fin
  rw [valid_iff (by omega) (Nat.lt_trans b.2 (by decide))]
  exact reduced b.1 b.2 seed

/-- In mixed vectors the selected operand is scaled only for positive
subnormal lanes. An unselected multiplication's flags are unobservable. -/
def lifted (x : Word) : Word := if x.toNat < N then mul x 0x4b800000 else x

/-- The positive finite path of asif_direct8, including the final
wrapping addition of 12 exponent units for a subnormal input. -/
def positiveLane (x g : Word) : Word :=
  let z := normalLane (lifted x) g
  z + (if x.toNat < N then 0x06000000 else 0)

/-- Multiplying a positive subnormal by 2²⁴ gives exactly the
normalized word used by the reduction proof. -/
theorem lifted_eq {x : Word} (pos : 0 < x.toNat) :
    (lifted x).toNat = normalize x.toNat := by
  unfold lifted normalize
  split
  · rename_i tiny
    rw [mul, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (lift_exact pos tiny 0x7fc00000).2.1 (by decide))
  · rfl

private theorem normalize_reduce {x : Nat} (pos : 0 < x) (fin : x < F.inf) :
    reduce (normalize x) = reduce x ∧
    scale (normalize x) = scale x + ↑(lift x) := by
  have h := (normalize_spec pos fin).1
  have e : exponent (normalize x) = exponent x + 2 * ↑(lift x) := by
    have no_lift : lift (normalize x) = 0 := ite_eq_right (Nat.not_lt.mpr h)
    have id : normalize (normalize x) = normalize x := ite_eq_right (Nat.not_lt.mpr h)
    rw [exponent, no_lift, id, exponent]
    omega
  have sc : scale (normalize x) = scale x + ↑(lift x) := by
    rw [scale, e, scale]
    omega
  refine ⟨?_, sc⟩
  rw [reduce, reduce, e, sc, show normalize (normalize x) = normalize x from
    ite_eq_right (Nat.not_lt.mpr h)]
  omega

/-- The correctly rounded reciprocal root of a positive subnormal
is obtained from the lifted result by adding 12 exponent units. -/
theorem direct_lift {x : Nat} (pos : 0 < x) (fin : x < F.inf) :
    direct x = direct (normalize x) + lift x * N := by
  obtain ⟨norm, nfin, _⟩ := normalize_spec pos fin
  have npos : 0 < normalize x := by omega
  obtain ⟨lo, hi⟩ := reduce_bounds x
  have ok := direct_correct (Nat.lt_of_lt_of_le (by decide) lo) (Nat.lt_trans hi (by decide))
  obtain ⟨l, h⟩ := reduced_range lo hi ok.2.2.1 ok.2.2.2
  obtain ⟨red, sc⟩ := normalize_reduce pos fin
  have h₁ := (restore_spec pos fin l h).2.2
  have h₂ := (restore_spec npos nfin l h).2.2
  rw [← direct_reduce pos fin, ← direct_reduce npos nfin, red]
  omega

/-- All positive finite binary32 words, including subnormals. The only
hypothesis on the estimate is its accuracy on the actual reduced lane.
The output is the full direct reciprocal-square-root result word. -/
theorem positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : Seed (fastReduce (lifted x)) g) :
    (positiveLane x g).toNat = direct x.toNat := by
  obtain ⟨norm, nfin, _⟩ := normalize_spec pos fin
  rw [← lifted_eq pos] at norm nfin
  have eq := normal norm nfin seed
  rw [lifted_eq pos] at eq
  have bound : direct x.toNat < 0x7f800000 := (direct_correct pos fin).2.1
  have delta : (if x.toNat < N then 0x06000000 else (0 : Word)).toNat = lift x.toNat * N := by
    unfold lift
    split <;> rfl
  rw [positiveLane, BitVec.toNat_add, eq, delta, ← direct_lift pos fin]
  exact Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide))

end AsIf.DirectIEEE
