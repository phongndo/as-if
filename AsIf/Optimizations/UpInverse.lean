import AsIf.Float.Reciprocal32
import AsIf.Optimizations.ScaleRNE

/-!
A one-sided guard for the last Newton update for a reciprocal.
Normalize the input to 2m/M in [1,2) and the estimate to G/M, with
M = 2^p. The signed product error has numerator A - M² with
A = 2mG. If -M < A - M² ≤ 2m, then exact correction followed by
one rounding gives the nearest-even integer significand in units
of 1/M. The upper slack may exceed the usual symmetric bound.
-/
namespace AsIf.UpInverse

open Grid ScaleRNE

private theorem biased_iff (z i : Nat) {b : Nat} (hb : 0 < b) :
    i < biased z b ↔ (2*i+1)*b < z ∨ ((2*i+1)*b = z ∧ i % 2 = 1) := by
  rw [ScaleRNE.biased_cut _ _ _ hb, Above, Nat.mul_succ,
    Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm i]
  omega

/-- The upward case with error at least M cannot be right next
to a midpoint below the true reciprocal. The separation between
the two grid points is an odd multiple of m, at least 3m. -/
private theorem gap {M m G i : Nat} (hm : m < M) (large : M*M + M ≤ 2*G*m)
    (hi : 2*G*m ≤ M*M + 2*m) (below : (2*i+1)*m < M*M) :
    (2*i+1)*m + m ≤ M*M := by
  have l : 2*i+2 < 2*G := by
    apply Nat.lt_of_not_ge
    intro h
    have z := Nat.mul_le_mul_right m (show 2*G ≤ 2*i+1+1 by omega)
    rw [Nat.succ_mul (2*i+1)] at z
    omega
  have z := Nat.mul_le_mul_right m (show 2*i+1+3 ≤ 2*G by omega)
  rw [Nat.add_mul (2*i+1)] at z
  omega

/-- Allow slightly larger undershoots away from the exceptional
significand. Near the lower threshold a gap of one unit is possible
only at m=M−1. -/
def Lower (M m G : Nat) : Prop :=
  M*M < 2*G*m + M ∨
    (4*(M*M) ≤ 4*(2*G*m)+5*M ∧ M ≤ 2*m ∧ m+1 ≠ M)

private theorem low_gap {M m G i : Nat} (hm : m < M)
    (lo : Lower M m G) (large : 2*G*m + M ≤ M*M)
    (below : (2*i+1)*m < M*M) :
    (2*i+1)*m + 2 ≤ M*M := by
  unfold Lower at lo
  apply Nat.le_of_not_lt
  intro near
  have inc : 2*G+1 < 2*i+1 := by
    apply Nat.lt_of_not_ge
    intro h
    have z := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul (2*G)] at z
    omega
  have z := Nat.mul_le_mul_right m (show 2*G+3 ≤ 2*i+1 by omega)
  rw [Nat.add_mul (2*G)] at z
  omega

private theorem retained {M m G i : Nat} (h : 4 ≤ m) (hm : m < M)
    (lo : Lower M m G) (hi : 2*G*m ≤ M*M + 2*m)
    (below : (2*i+1)*m < M*M) :
    (2*i+1)*m*(M*M) + distance (2*G*m) (M*M) * distance (2*G*m) (M*M)
      < M*M*(M*M) := by
  let d := distance (2*G*m) (M*M)
  by_cases small : d < M
  · have e := Nat.mul_self_lt_mul_self small
    have t := Nat.mul_le_mul_right (M*M) (show (2*i+1)*m+1 ≤ M*M by omega)
    rw [Nat.succ_mul] at t
    unfold d at e
    omega
  by_cases under : 2*G*m + M ≤ M*M
  · have spare := low_gap hm lo under below
    have dbl := Nat.mul_self_le_mul_self (show 4*d ≤ 5*M by
      unfold Lower at lo; unfold d distance; omega)
    rw [show 4*d*(4*d) = 16*(d*d) by grind,
      show 5*M*(5*M) = 25*(M*M) by grind] at dbl
    have t := Nat.mul_le_mul_right (M*M) spare
    rw [Nat.add_mul] at t
    have pos := Nat.mul_pos (show 0 < M by omega) (show 0 < M by omega)
    unfold d at dbl
    omega
  have large : M*M + M ≤ 2*G*m := by unfold d distance at small; omega
  have spare := gap hm large hi below
  have e := Nat.mul_self_lt_mul_self (show d < 2*M by unfold d distance; omega)
  rw [show 2*M*(2*M) = 4*(M*M) by grind] at e
  have t := Nat.mul_le_mul_right (M*M) (show (2*i+1)*m+4 ≤ M*M by omega)
  rw [Nat.add_mul] at t
  unfold d at e
  omega

/-- Written in terms of the normalized exact correction
G*(2 - 2mG/M²). The corrected significand before rounding is
(M⁴ - (A-M²)²)/(2mM²). -/
theorem final_update {M m G p : Nat} (exact : M = 2^p) (h : 4 ≤ m) (hm : m < M)
    (lo : Lower M m G) (hi : 2*G*m ≤ M*M + 2*m) :
    let d := distance (2*G*m) (M*M)
    biased (M*M*(M*M) - d*d) (m*(M*M)) = biased (M*M) m := by
  intro d
  have mp : 0 < m := by omega
  have sq : 0 < M*M := Nat.mul_pos (by omega) (by omega)
  suffices cuts : ∀ i, i < biased (M*M*(M*M) - d*d) (m*(M*M)) ↔
      i < biased (M*M) m by
    have a := cuts (biased (M*M) m)
    have b := cuts (biased (M*M*(M*M) - d*d) (m*(M*M)))
    omega
  intro i
  rw [biased_iff _ _ (Nat.mul_pos mp sq), biased_iff _ _ mp, ← Nat.mul_assoc _ m]
  rcases Nat.lt_trichotomy ((2*i+1)*m) (M*M) with lt|eq|gt
  · have := retained h hm lo hi lt
    unfold d
    omega
  · have odd := Unary32.odd_factor (a := 2*i+1) (by omega) (p+p) m
      (by rw [eq, exact, Nat.pow_add])
    rw [Nat.pow_add, ← exact] at odd
    have z := Nat.mul_le_mul_right M (show 1 ≤ M by omega)
    omega
  · have := Nat.mul_lt_mul_of_pos_right gt sq
    omega

/-- At the excluded lower endpoint the last FMA can tie and round
down while the exact quotient rounds up. Binary32, x just below 2. -/
theorem lower_endpoint :
    let M := 2^24
    let m := M-1
    let G := M/2
    let d := distance (2*G*m) (M*M)
    d = M ∧ biased (M*M*(M*M)-d*d) (m*(M*M)) = G ∧ biased (M*M) m = G+1 := by
  decide

/-!
Normalize a binary32 seed as t/(2M). It can be immediately below
1/2. For t ≥ M the grid forces t to be even. The seed product and
its exact first residual are multiples of 1/S where S = M².
-/
local notation "U" => (16777216 : Int)
local notation "S" => (281474976710656 : Int)
local notation "M" => (16777216 : Nat)

/-- Nearest-even at precision 24. Discard the bits below bit
length minus 24, on magnitudes in units of 2^(-48). -/
def round24 (n : Nat) : Nat :=
  if n < M then n else
    let b := 2^(n.log2 - 24)
    2*b * biased n b

private theorem residual_bound (n : Nat) :
    distance (round24 n) n * M ≤ n := by
  unfold round24
  split
  · simp [distance]
  rename_i h
  have ge : 24 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  let b := 2^(n.log2-24)
  have bp : 0 < b := Nat.pow_pos (by decide)
  have lim : b*M ≤ n := by
    change 2^(n.log2-24) * 2^24 ≤ n
    rw [← Nat.pow_add, Nat.sub_add_cancel ge]
    exact Nat.log2_self_le (by omega)
  apply Nat.le_trans _ lim
  apply Nat.mul_le_mul_right
  have r := biased_iff n (biased n b) bp
  have l := biased_iff n (biased n b - 1) bp
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_assoc] at r
  have prev : (2*(biased n b-1)+1)*b + 2*b = 2*b*biased n b + b ∨ biased n b = 0 := by
    by_cases zero : biased n b = 0
    · exact Or.inr zero
    left
    rw [← Nat.add_mul, show 2*(biased n b-1)+1+2 = 2*biased n b+1 by omega]
    grind
  change distance (2*b*biased n b) n ≤ b
  unfold distance
  rw [Nat.mul_comm (biased n b)] at r
  have z : biased n b = 0 → 2*b*biased n b = 0 := fun he => by rw [he, Nat.mul_zero]
  omega

def residual (e : Int) : Int :=
  if e < 0 then round24 e.natAbs else -↑(round24 e.natAbs)

private theorem residual_error (e : Int) :
    (residual e+e).natAbs * M ≤ e.natAbs := by
  have b := residual_bound e.natAbs
  have eq : (residual e+e).natAbs = distance (round24 e.natAbs) e.natAbs := by
    unfold residual distance
    split <;> omega
  rwa [eq]

private theorem residual_term (e : Int) (h : e.natAbs ≤ 4097*M) :
    let a : Int := e.natAbs
    let err := (S+e)*(S+residual e) - S*S
    (-(a*a+2*U*a) ≤ err ∧ err ≤ S) := by
  intro a err
  have r := residual_error e
  have pos : 0 ≤ S+e := by omega
  have l := Int.mul_le_mul_of_nonneg_left
    (show -a ≤ U*(residual e+e) by unfold a; omega) pos
  have u := Int.mul_le_mul_of_nonneg_left
    (show U*(residual e+e) ≤ a by unfold a; omega) pos
  have t := Int.mul_le_mul_of_nonneg_right (show S+e ≤ 2*S by omega)
    (show 0 ≤ a by unfold a; omega)
  rw [Int.mul_neg] at l
  have sq : e*e = a*a := by
    rcases Int.natAbs_eq e with s|s
    · exact congrArg (fun x => x*x) s
    · have b : e = -a := s
      rw [b, Int.neg_mul_neg]
  have high : 0 ≤ a*a - 2*U*a + S := by
    have z := Int.sq_nonneg (a-U)
    rwa [show (a-U)^2 = a*a - 2*U*a + S by grind] at z
  have eq : (S+e)*(U*(residual e+e)) = U*(err + a*a) := by
    unfold err; rw [← sq]; grind
  omega

/-- The seed t/(2M) must respect at least the spacing from 1/2 to 1
when t ≥ M. The two bounds on the product error in units 1/M²
include the closed relative error bound 2^-12. -/
def Seed (m t : Nat) : Prop :=
  (M ≤ t → t % 2 = 0) ∧ 4096-4097*U < (m:Int)*t-S ∧ (m:Int)*t-S < 4097*U-4098

/-- The exceptional denominator 2−2/M has a special lower bound.
The last permissible seed below 1/2 needs the actual rounded
residual. A generic absolute error estimate would lose it. -/
private theorem first_lower {m t : Nat} (seed : Seed m t) (special : m+1 = M) :
    let e := (m:Int)*t-S
    (S-U)*S < (S+e)*(S+residual e) := by
  intro e
  have hm : m = 16777215 := by omega
  subst m
  unfold Seed at seed
  unfold e
  rw [show ((16777215 : Nat) : Int) = 16777215 by rfl]
  by_cases last : t = 16773121
  · subst t
    decide
  have bound : ((16777215:Int)*t-S).natAbs ≤ 4095*M := by omega
  have err := residual_term _ (show ((16777215:Int)*t-S).natAbs ≤ 4097*M by omega)
  have low := Int.mul_self_le_mul_self
    (show 0 ≤ (↑((16777215:Int)*t-S).natAbs : Int) by omega)
    (show (↑((16777215:Int)*t-S).natAbs : Int) ≤ 4095*U by omega)
  omega

def initial (m t : Nat) : Int := t * (S + residual (m*t-S))

/-- Round the first iterate toward +∞ in units 1/M. -/
def up (m t : Nat) : Nat := ((initial m t + (2*S-1))/(2*S)).toNat

private theorem upward {m t : Nat} (seed : Seed m t) :
    initial m t ≤ 2*S*up m t ∧ 2*S*up m t < initial m t + 2*S := by
  have b := seed.2
  have a := residual_error ((m:Int)*t-S)
  have h : 0 ≤ initial m t :=
    Int.mul_nonneg (by omega) (by omega)
  unfold up
  omega

theorem asymmetric {m t : Nat} (h : 2^23 ≤ m) (hm : m < M) (seed : Seed m t) :
    Lower M m (up m t) ∧ 2*up m t*m ≤ M*M + 2*m := by
  have b := seed.2
  have term := residual_term _ (show ((m:Int)*t-S).natAbs ≤ 4097*M by omega)
  have low := Int.mul_self_le_mul_self
    (show 0 ≤ (↑((m:Int)*t-S).natAbs : Int) by omega)
    (show (↑((m:Int)*t-S).natAbs : Int) ≤ 4097*U by omega)
  have pos : (0:Int) < m := by omega
  have lo := Int.mul_le_mul_of_nonneg_left (upward seed).1 (Int.le_of_lt pos)
  have hi := Int.mul_lt_mul_of_pos_left (upward seed).2 pos
  have eq : (m:Int)*initial m t =
      (S+(m*t-S))*(S+residual (m*t-S)) := by
    unfold initial
    rw [← Int.mul_assoc, show S+(m*t-S) = m*t by omega]
  have lift : (m:Int)*(2*S*up m t) = 2*S*↑(up m t*m) := by
    rw [Int.natCast_mul]; grind
  rw [lift, Int.mul_add, eq] at hi
  rw [lift, eq] at lo
  unfold Lower
  rw [Nat.mul_assoc]
  by_cases last : m + 1 = M
  · have := first_lower seed last
    omega
  omega

def corrected (m G : Nat) : Nat :=
  let d := distance (2*G*m) (M*M)
  biased (M*M*(M*M) - d*d) (m*(M*M))

theorem reciprocal32 {m t : Nat} (h : 2^23 ≤ m) (hm : m < M) (seed : Seed m t) :
    corrected m (up m t) = biased (M*M) m := by
  have b := asymmetric h hm seed
  exact final_update (p := 24) rfl (by omega) hm b.1 b.2

private theorem biased_mul {z b k : Nat} (hb : 0 < b) (hk : 0 < k) :
    biased (z*k) (b*k) = biased z b := by
  have cut (i : Nat) : i < biased (z*k) (b*k) ↔ i < biased z b := by
    rw [biased_iff _ _ (Nat.mul_pos hb hk), biased_iff _ _ hb, ← Nat.mul_assoc,
      Nat.mul_lt_mul_right hk]
    have eq : (2*i+1)*b*k = z*k ↔ (2*i+1)*b = z :=
      ⟨fun h => Nat.eq_of_mul_eq_mul_right hk h, fun h => congrArg (· * k) h⟩
    rw [eq]
  have l := cut (biased z b)
  have r := cut (biased (z*k) (b*k))
  omega

private theorem exact_multiple {n : Nat} (lim : n < 2^37) (div : 2^13 ∣ n) :
    round24 n = n := by
  unfold round24
  split
  · rfl
  rename_i h
  have lt := (Nat.log2_lt (by omega)).mpr lim
  let b := 2^(n.log2-24)
  have bp : 0 < b := Nat.pow_pos (by decide)
  have dvd : 2*b ∣ n := by
    apply Nat.dvd_trans _ div
    rw [Nat.mul_comm, show b*2 = 2^(n.log2-24+1) by rw [Nat.pow_succ]]
    exact Nat.pow_dvd_pow _ (by omega)
  obtain ⟨q, hq⟩ := dvd
  change 2*b*biased n b = n
  rw [hq, show 2*b*q = (2*q)*b by grind]
  have hz := biased_mul (z := 2*q) (b := 1) (by decide) bp
  rw [Nat.one_mul] at hz
  rw [hz, show biased (2*q) 1 = q by unfold biased; omega]
  grind

private theorem power {t : Nat} (seed : Seed 8388608 t) :
    up 8388608 t ≤ M := by
  have bound := seed.2
  let e : Int := 8388608*t-S
  have lim : e.natAbs < 2^37 := by unfold e; omega
  have div : 2^13 ∣ e.natAbs := by unfold e; omega
  have exact : residual e = -e := by
    unfold residual
    rw [exact_multiple lim div]
    split <;> omega
  have pos := Int.sq_nonneg e
  have a : (S+e)*(S+residual e) ≤ S*S := by
    rw [exact, show (S+e)*(S+-e) = S*S-e^2 by grind]
    omega
  have b : (S+e)*(S+residual e) = 8388608*initial 8388608 t := by
    unfold initial e
    rw [← Int.mul_assoc, show S+(8388608*(t:Int)-S) = 8388608*t by omega]
    rfl
  rw [b] at a
  have := upward seed
  omega

/-- No use of a fictitious binade in the upward FMA. -/
theorem normalized {m t : Nat} (h : 2^23 ≤ m) (hm : m < M) (seed : Seed m t) :
    M/2 < up m t ∧ up m t ≤ M := by
  have ⟨lo,hi⟩ := asymmetric h hm seed
  unfold Lower at lo
  constructor
  · apply Nat.lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_right m (show 2*up m t ≤ M by omega)
    omega
  · by_cases p : m = 8388608
    · subst m
      exact power seed
    apply Nat.le_of_not_lt
    intro bad
    have := Nat.mul_le_mul_right m (show 2*M+2 ≤ 2*up m t by omega)
    omega

private theorem even_exact {n : Nat} (small : n < 2*M) (even : n%2 = 0) :
    round24 n = n := by
  unfold round24
  split
  · rfl
  rename_i h
  have lt := (Nat.log2_lt (n := n) (k := 25) (by omega)).mpr (by omega)
  rw [show n.log2-24 = 0 by omega, Nat.pow_zero]
  dsimp [biased]
  omega

/-- The signed second residual is computed exactly, even when
the product is more than one unit away in the scale 1/M. -/
theorem second_exact {m t : Nat} (h : 2^23 ≤ m) (hm : m < M) (seed : Seed m t) :
    residual (2*(up m t:Int)*m-S) = S-2*(up m t:Int)*m := by
  have ⟨lo, hi⟩ := asymmetric h hm seed
  unfold Lower at lo
  rw [Nat.mul_assoc] at lo hi
  rw [Int.mul_assoc, ← Int.natCast_mul]
  let e : Int := 2*↑(up m t*m)-S
  have r := even_exact (n := e.natAbs) (by unfold e; omega) (by unfold e; omega)
  unfold residual
  unfold e at r
  rw [r]
  split <;> omega

/-- Four operations after the seed. The first pair produces
`up m t`. The last pair rounds 1−xg, then g + g*(rounded residual).
As throughout, the common power of two in x and reciprocal power in
g are factored out. -/
def algorithm (m t : Nat) : Nat :=
  let G := up m t
  let d := residual (2*(G:Int)*m-S)
  biased (G*(S+d).toNat) (M*M/2)

private theorem difference_sq {A z : Nat} (h : A ≤ 2*z) :
    A*(2*z-A) + distance A z*distance A z = z*z := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub h, Int.natCast_mul,
    Int.natCast_mul, Int.natCast_mul]
  unfold distance
  rcases Nat.le_total A z with l|r
  · rw [Nat.sub_eq_zero_of_le l, Nat.zero_add, Int.ofNat_sub l]
    grind
  · rw [Nat.sub_eq_zero_of_le r, Nat.add_zero, Int.ofNat_sub r]
    grind

/-- Clear the denominator in the last FMA and bound its input to
the nearest-even grid. The pre-round value lies in (1/2,1]. -/
theorem last_input {m t : Nat} (h : 2^23 ≤ m) (hm : m < M) (seed : Seed m t) :
    let G := up m t
    let d := residual (2*(G:Int)*m-S)
    let a := distance (2*G*m) (M*M)
    G*(S+d).toNat * (2*m) = M*M*(M*M) - a*a ∧
    M*M*(M/2) < G*(S+d).toNat ∧ G*(S+d).toNat ≤ M*M*M := by
  intro G d a
  have ⟨lo,hi⟩ := asymmetric h hm seed
  unfold Lower at lo
  have exact := second_exact h hm seed
  have e : (S+d).toNat = 2*(M*M) - 2*G*m := by
    unfold d G
    rw [exact, Int.mul_assoc, ← Int.natCast_mul, Nat.mul_assoc]
    omega
  have small : a < 2*M := by unfold a G distance; omega
  have bound := Nat.mul_self_lt_mul_self small
  have sq : G*(S+d).toNat * (2*m) + a*a = M*M*(M*M) := by
    rw [e, show G*(2*(M*M)-2*G*m)*(2*m) = 2*G*m*(2*(M*M)-2*G*m) by grind]
    generalize eq : 2*G*m = A
    have u : A ≤ 2*(M*M) := by unfold G at eq; omega
    have val : a = distance A (M*M) := by rw [← eq]
    rw [val]
    exact difference_sq u
  have le := Nat.mul_le_mul_left (G*(S+d).toNat) (show M ≤ 2*m by omega)
  have ge := Nat.mul_le_mul_left (G*(S+d).toNat) (show 2*m ≤ 2*M-2 by omega)
  omega

/-- Normalized correctly rounded reciprocal. This is a proof about
binary significands, including the computed first and second
residuals. It requires a seed satisfying `Seed`. It does not specify
a hardware estimate instruction, memory, or exceptional dispatch. -/
theorem correct {m t : Nat} (h : 2^23 ≤ m) (hm : m < M) (seed : Seed m t) :
    algorithm m t = biased (M*M) m := by
  have e := last_input h hm seed
  rw [← reciprocal32 h hm seed]
  unfold algorithm corrected
  dsimp only
  rw [← biased_mul (k := 2*m) (by decide) (by omega), e.1,
    show M*M/2*(2*m) = m*(M*M) by omega]

/-- The two failing seeds lie outside the domain of `normalized`.
The upward input is above the actual predecessor of 1/2, whose
distance is only half a step on the grid used by `up`. The second
FMA lands exactly at the midpoint above 1/2. -/
def FailsAt (t : Nat) (e : Int) : Prop :=
  let m := M-1
  let G := up m t
  (m:Int)*t-S = e ∧
    (U-1)*S < initial m t ∧ initial m t < U*S ∧ G = M/2 ∧
    2*G*(S+residual (2*(G:Int)*m-S)).toNat = (M+1)*(M*M) ∧
    algorithm m t = M/2 ∧ biased (M*M) m = M/2+1

/-- Sharp on both sides at denominator 3fffffff. The two binary32
seed words are 3efff000 and 3f000801 in that order. -/
theorem sharp :
    FailsAt (M-4096) (4096-4097*U) ∧ FailsAt (M+4098) (4097*U-4098) := by
  unfold FailsAt
  decide

end AsIf.UpInverse
