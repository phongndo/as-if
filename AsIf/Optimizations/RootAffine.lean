import AsIf.Optimizations.RootCuts
import AsIf.Optimizations.RootReduction

/-!
A three-point obstruction to a common affine correction in the
compensated binary32 reciprocal-root update. The input and seed are
supplied as binary32 words. The seed need only satisfy a strict
1.809·2⁻²⁴ relative error bound. The two seeds at the same input are
separate tests of that contract.

All multiplies and FMAs below are IEEE754 word operations with gradual
underflow. The three indicated residual modes can vary independently
at each point. The low product and last FMA use nearest-even, while
the concavity result fixes one correction mode. For an affine FMA
with binary32 coefficients, even that mode can vary at each point.
Only the result word is tested. The counterexample concerns the given
seed contract and graph. It makes no claim about which estimates a
particular instruction returns, exception flags or timing.
-/

namespace AsIf.RootAffine

open IEEE754
open Fused (Exact read)
open Ordered (word)
open RootReduction (direct)

structure Sample where
  x : Nat
  g : Nat
  q : Nat

def A : Sample := ⟨0x3fba2a39, 0x3f54460d, 0x3f54460c⟩
def B : Sample := ⟨0x403a18e3, 0x3f16209e, 0x3f16209e⟩
def C : Sample := ⟨0x3fba2a39, 0x3f54460a, 0x3f54460c⟩

/-- Coordinates in units of 2⁻²⁵. Clearing denominators in
(1 ± 1809/(1000·2²⁴))² against x·g² leaves 2^(75−48) at each
endpoint. The target is the independent full-grid bisection. -/
def Valid (w : Sample) (X G Q : Nat) : Prop :=
  0x3f800000 ≤ w.x ∧ w.x < 0x40800000 ∧ 0 < G ∧
  read F w.x = .finite ↑(X*2^124 : Nat) false ∧
  read F w.g = .finite ↑(G*2^124 : Nat) false ∧
  read F w.q = .finite ↑(Q*2^124 : Nat) false ∧
  (1000*2^24-1809)^2 * 2^27 < 1000^2*X*G*G ∧
  1000^2*X*G*G < (1000*2^24+1809)^2 * 2^27 ∧
  w.q = direct w.x

theorem witnesses :
    Valid A 48802020 27823130 27823128 ∧
    Valid B 97568536 19677500 19677500 ∧
    Valid C 48802020 27823124 27823128 := by
  unfold Valid
  decide +kernel

private theorem Valid.finite {w : Sample} {X G Q : Nat} (ok : Valid w X G Q) :
    read F w.g = .finite ↑(G*2^124 : Nat) false ∧
    0 < (↑(G*2^124 : Nat) : Int) ∧ direct w.x < F.inf := by
  obtain ⟨lo, hi, pos, _, seed, _⟩ := ok
  have hx : 0 < w.x := Nat.lt_of_lt_of_le (by decide) lo
  have fx : w.x < F.inf := Nat.lt_trans hi (by decide)
  exact ⟨seed, Int.ofNat_lt.mpr (Nat.mul_pos pos (by decide)),
    (RootReduction.direct_correct hx fx).2.1⟩

structure Modes where
  s : RMode
  t : RMode
  r : RMode

/-- The two Boolean FMA flags negate the product and addend, respectively. -/
def residual (x g : Nat) (p : Modes) : Nat :=
  let s := fmul F p.s nan x g
  let e := fma F .rn nan x g s false true
  let t := fma F p.t nan s g 0x3f800000 true false
  fma F p.r nan e g t true false

/-- The word graph with a single fused affine correction. -/
def run (x g a b : Nat) (p : Modes) (m : RMode) : Nat :=
  let u := fma F m nan a (residual x g p) b
  fma F .rn nan g u g

private def number : Exact → Int
  | .finite v _ => v
  | _ => 0

/-- Signed 2⁻¹⁴⁹ coordinate for finite words. -/
def coord (w : Nat) := number (read F w)

def point (w : Sample) (p : Modes) := coord (residual w.x w.g p)

private def modes : List RMode := [.rn, .rd, .ru, .rz]

private def bounds (w : Sample) (l h : Int) : Bool :=
  modes.all fun s => modes.all fun t => modes.all fun r =>
    let v := residual w.x w.g ⟨s,t,r⟩
    decide (v < 2^32 ∧ v % F.sign < F.inf ∧ l*2^101 ≤ coord v ∧ coord v ≤ h*2^101)

private theorem bound {w : Sample} {l h : Int} (ok : bounds w l h) (p : Modes) :
    l*2^101 ≤ point w p ∧ point w p ≤ h*2^101 := by
  have mem (m : RMode) : m ∈ modes := by cases m <;> decide
  have s := List.all_eq_true.mp ok _ (mem p.s)
  have t := List.all_eq_true.mp s _ (mem p.t)
  exact (decide_eq_true_iff.mp (List.all_eq_true.mp t _ (mem p.r))).2.2

/-- All 64 mode triples are checked independently on each word pair.
One unit of 2⁻⁴⁸ equals 2¹⁰¹ units of the signed coordinate. -/
theorem residual_bounds (a b c : Modes) :
    (-60699508)*2^101 ≤ point A a ∧ point A a ≤ (-60699496)*2^101 ∧
    28608812*2^101 ≤ point B b ∧ point B b ≤ 28608814*2^101 ∧
    60699496*2^101 ≤ point C c ∧ point C c ≤ 60699500*2^101 := by
  obtain ⟨al, ah⟩ := bound (w := A) (l := -60699508) (h := -60699496) (by decide +kernel) a
  obtain ⟨bl, bh⟩ := bound (w := B) (l := 28608812) (h := 28608814) (by decide +kernel) b
  obtain ⟨cl, ch⟩ := bound (w := C) (l := 60699496) (h := 60699500) (by decide +kernel) c
  exact ⟨al, ah, bl, bh, cl, ch⟩

/-- Pre-rounding correction boundaries in units of 2⁻⁴⁹. -/
structure Cuts where
  left : Int
  middle : Int
  right : Int

def cuts : RMode → Cuts
  | .rn => ⟨-60699494, 28608815, 60699506⟩
  | .ru => ⟨-60699496, 28608814, 60699504⟩
  | .rd => ⟨-60699492, 28608816, 60699508⟩
  | .rz => ⟨-60699496, 28608816, 60699508⟩

/-- A point passes only when the last FMA returns the exact oracle word.
The sign of an exact zero in the correction may be chosen freely. -/
def Pass (w : Sample) (m : RMode) (v : Int) : Prop :=
  ∃ z, finish w.g m v z = direct w.x

/-- Check one product-grid step beyond each boundary, then exclude
the entire wrong side by monotonicity, including overflowing values. -/
theorem necessary {ma mb mc : RMode} {u v w : Int} (ha : Pass A ma u) (hb : Pass B mb v)
    (hc : Pass C mc w) :
    (cuts ma).left * 2^249 ≤ u ∧ v ≤ (cuts mb).middle * 2^249 ∧
    (cuts mc).right * 2^249 ≤ w := by
  have check (m : RMode) :
      word F (finish A.g m ((cuts m).left * 2^249 - 1) false) < word F (direct A.x) ∧
      word F (direct B.x) < word F (finish B.g m ((cuts m).middle * 2^249 + 1) false) ∧
      word F (finish C.g m ((cuts m).right * 2^249 - 1) false) < word F (direct C.x) := by
    cases m <;> decide +kernel
  obtain ⟨ga, pa, _⟩ := witnesses.1.finite
  obtain ⟨gb, pb, _⟩ := witnesses.2.1.finite
  obtain ⟨gc, pc, _⟩ := witnesses.2.2.finite
  obtain ⟨za, ea⟩ := ha
  obtain ⟨zb, eb⟩ := hb
  obtain ⟨zc, ec⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · apply Int.le_of_not_gt
    intro h
    have bad := (check ma).1
    rw [← ea] at bad
    exact Nat.not_le.mpr bad (finish_mono ga pa ma za false (by omega))
  · apply Int.le_of_not_gt
    intro h
    have bad := (check mb).2.1
    rw [← eb] at bad
    exact Nat.not_le.mpr bad (finish_mono gb pb mb false zb (by omega))
  · apply Int.le_of_not_gt
    intro h
    have bad := (check mc).2.2
    rw [← ec] at bad
    exact Nat.not_le.mpr bad (finish_mono gc pc mc zc false (by omega))

/-- At ordered abscissas x < y < z, the middle value is at least as
high as the chord through the outside two. No division is needed. -/
def ConcaveAt (x y z u v w : Int) : Prop :=
  (u-v)*(z-y) + (w-v)*(y-x) ≤ 0

/-- The pre-rounding values can be arbitrary integers in product units.
The chord condition alone prevents simultaneous correctness. -/
theorem no_concave (a b c : Modes) (m : RMode) {u v w : Int}
    (chord : ConcaveAt (point A a) (point B b) (point C c) u v w) :
    ¬ (Pass A m u ∧ Pass B m v ∧ Pass C m w) := by
  rintro ⟨ha, hb, hc⟩
  obtain ⟨al, ah, bl, bh, cl, ch⟩ := residual_bounds a b c
  obtain ⟨l, h, r⟩ := necessary ha hb hc
  have left := Int.mul_le_mul_of_nonneg_right
    (show ((cuts m).left - (cuts m).middle)*2^249 ≤ u-v by omega)
    (show 0 ≤ point C c - point B b by omega)
  have right := Int.mul_le_mul_of_nonneg_right
    (show ((cuts m).right - (cuts m).middle)*2^249 ≤ w-v by omega)
    (show 0 ≤ point B b - point A a by omega)
  have bad := Int.le_trans (Int.add_le_add left right) chord
  cases m <;> simp only [cuts] at bad <;> omega

private theorem pre_value {a r b : Exact} {m : RMode} {v : Int} {z : Bool}
    (h : addExact m (a.mul r) (b.scale F.q) = .finite v z) :
    v = number a * number r + number b * 2^149 := by
  cases a <;> cases r <;> cases b <;>
    simp only [Exact.mul, Exact.scale, addExact, number, Exact.finite.injEq,
      reduceCtorEq] at h ⊢ <;> try contradiction
  all_goals try exact h.1.symm
  all_goals grind

private theorem finite_correction {g q : Nat} {G : Int} (hg : read F g = .finite G false)
    (hp : 0 < G) (bound : q < F.inf) {m : RMode} {e : Exact}
    (h : fma F .rn nan g (writeMode F m nan e) g = q) :
    ∃ v z, e = .finite v z := by
  cases e with
  | finite v z => exact ⟨v, z, rfl⟩
  | nan =>
    rw [fma, writeMode] at h
    simp only [Bool.false_eq_true, ↓reduceIte, hg, show read F nan = .nan by decide +kernel,
      Exact.mul, Exact.scale, addExact, writeMode] at h
    exact False.elim ((Nat.not_lt.mpr (by decide : F.inf ≤ nan)) (h ▸ bound))
  | infinity s =>
    have inf : read F (F.pack s F.inf) = .infinity s := by
      rw [Fused.read_pack _ F.room, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    rw [fma, writeMode] at h
    simp only [Bool.false_eq_true, ↓reduceIte, hg, inf, Exact.mul, Int.ne_of_gt hp,
      Exact.scale, addExact, writeMode] at h
    have ge : F.inf ≤ F.pack (s ^^ Fused.negative G false) F.inf := by
      unfold Format.pack
      split <;> omega
    exact False.elim (Nat.not_le.mpr bound (h ▸ ge))

private theorem affine_pass {w : Sample} {X G Q : Nat} (valid : Valid w X G Q)
    {a b : Nat} {p : Modes} {m : RMode}
    (ok : run w.x w.g a b p m = direct w.x) :
    Pass w m (coord a * point w p + coord b * 2^149) := by
  obtain ⟨hg, hp, bound⟩ := valid.finite
  let r := residual w.x w.g p
  let pre := addExact m ((read F a).mul (read F r)) ((read F b).scale F.q)
  change fma F .rn nan w.g (writeMode F m nan pre) w.g = direct w.x at ok
  obtain ⟨v, z, eq⟩ := finite_correction hg hp bound ok
  have val : v = coord a * point w p + coord b * 2^149 := pre_value eq
  rw [eq, val] at ok
  exact ⟨z, ok⟩

/-- A common affine correction saturates the chord inequality exactly. -/
theorem affine (x y z a b : Int) :
    ConcaveAt x y z (a*x+b) (a*y+b) (a*z+b) := by
  unfold ConcaveAt
  grind

/-- No two binary32 words a and b make this graph correct on all three
witnesses. The residual modes may differ at every operation and every
witness. The one fixed correction mode m is arbitrary. Even nonfinite
coefficients are included, with the model's canonical NaN result. -/
theorem no_affine (a b : Nat) (pa pb pc : Modes) (m : RMode) :
    ¬ (run A.x A.g a b pa m = direct A.x ∧
       run B.x B.g a b pb m = direct B.x ∧
       run C.x C.g a b pc m = direct C.x) := by
  rintro ⟨ha, hb, hc⟩
  apply no_concave pa pb pc m (affine _ _ _ (coord a) (coord b * 2^149))
  exact ⟨affine_pass witnesses.1 ha, affine_pass witnesses.2.1 hb,
    affine_pass witnesses.2.2 hc⟩

/-- At B the largest upper boundary, attained for downward and
toward-zero modes, is itself excluded in all four modes. -/
private theorem middle_strict {m : RMode} {v : Int} (ok : Pass B m v) :
    v < 28608816*2^249 := by
  have bad : word F (direct B.x) < word F (finish B.g m (28608816*2^249) false) := by
    cases m <;> decide +kernel
  obtain ⟨gb, pb, _⟩ := witnesses.2.1.finite
  obtain ⟨z, eq⟩ := ok
  rw [← eq] at bad
  exact Int.lt_of_not_ge fun h => Nat.not_le.mpr bad (finish_mono gb pb m false z h)

/-- Consecutive binary32 slopes at and just above 1/2 have a gap of
2⁻²⁴. The coordinate for a nonfinite word is zero by definition. -/
private theorem slope_gap (a : Nat) :
    coord a ≤ 2^148 ∨ 2^148 + 2^125 ≤ coord a := by
  have gap (i : Nat) : Grid.value F.n i ≤ 2^148 ∨ 2^148 + 2^125 ≤ Grid.value F.n i := by
    rcases Nat.lt_or_ge i 0x3f000001 with h | h
    · exact Or.inl (Nat.le_trans (Grid.monotone F.nt (show i ≤ 0x3f000000 by omega))
        (by decide +kernel))
    · exact Or.inr (Nat.le_trans (by decide +kernel) (Grid.monotone F.nt h))
  have := gap (a % F.sign)
  unfold coord Fused.read
  dsimp only
  split
  · exact Or.inl (by decide : (0 : Int) ≤ 2^148)
  · split
    · exact Or.inl (by decide : (0 : Int) ≤ 2^148)
    · rw [number]
      split <;> omega

/-- Allow the affine FMA's rounding mode to depend on the witness.
The B–C pair forces a slope strictly above 1/2. The A–B pair forces
it strictly below the successor of 1/2. -/
theorem no_affine_variable (a b : Nat) (pa pb pc : Modes) (ma mb mc : RMode) :
    ¬ (run A.x A.g a b pa ma = direct A.x ∧
       run B.x B.g a b pb mb = direct B.x ∧
       run C.x C.g a b pc mc = direct C.x) := by
  rintro ⟨ha, hb, hc⟩
  have aok := affine_pass witnesses.1 ha
  have bok := affine_pass witnesses.2.1 hb
  have cok := affine_pass witnesses.2.2 hc
  obtain ⟨al, ah, bl, bh, cl, ch⟩ := residual_bounds pa pb pc
  obtain ⟨l, _, r⟩ := necessary aok bok cok
  have mid := middle_strict bok
  rcases slope_gap a with low | high
  · have le := Int.mul_le_mul_of_nonneg_right low (show 0 ≤ point C pc - point B pb by omega)
    rw [Int.mul_sub, Int.mul_sub] at le
    cases mc <;> simp only [cuts] at r <;> omega
  · have le := Int.mul_le_mul_of_nonneg_right high (show 0 ≤ point B pb - point A pa by omega)
    rw [Int.mul_sub, Int.mul_sub] at le
    cases ma <;> simp only [cuts] at l <;> omega

/-- Removing any one witness permits a common pair of coefficients,
even with all operations fixed to nearest-even. -/
theorem pairwise :
    let passes := fun (w : Sample) a b =>
      run w.x w.g a b ⟨.rn, .rn, .rn⟩ .rn = direct w.x
    let pair := fun x y a b => passes x a b ∧ passes y a b
    pair A B 0x3effffff 0x27a00000 ∧
    pair A C 0x3f000000 0x28500000 ∧
    pair B C 0x3f000001 0xa6800000 := by
  dsimp only
  decide +kernel

end AsIf.RootAffine
