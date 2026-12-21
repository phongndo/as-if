import AsIf.Optimizations.LinearOrbit
import AsIf.Optimizations.LinearIEEE

/-!
Qualify a fixed deterministic binary32 seed function for LinearIEEE.lane.
On the chosen domain every supplied seed must already meet LateIEEE.Seed,
the (5/2)·2⁻²⁴ relative error bound. Check the returned words against
the direct nearest-even oracle, or check just the seeds against the
exception table. Neither test establishes the seed bound itself.
No relation between seeds at distinct words is assumed.
-/

namespace AsIf.LinearProbe

open EFT.Lane (F Word)
open RootReduction (direct reduce restore scale)
open DirectGrid (coefficient)
open DirectLinear (exceptions)
open LinearIEEE (lane pair)
open LateIEEE (Seed)

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N

abbrev Device := Word → Word

def Positive (n : Nat) := 0 < n ∧ n < F.inf
def Normal (n : Nat) := N ≤ n ∧ n < F.inf

def AccurateFor (R : Word → Word → Prop) (domain : Nat → Prop) (d : Device) : Prop :=
  ∀ x : Word, domain x.toNat → R x (d x)

def Accurate (domain : Nat → Prop) (d : Device) := AccurateFor Seed domain d

def Correct (domain : Nat → Prop) (d : Device) : Prop :=
  ∀ x : Word, domain x.toNat → (lane x (d x)).toNat = direct x.toNat

/-- Executable qualification on a list of positive finite encodings. -/
def check (tests : List Nat) (d : Device) : Bool :=
  tests.all fun n =>
    let x := BitVec.ofNat 32 n
    decide ((lane x (d x)).toNat = direct n)

private theorem normal_positive {n : Nat} (h : Normal n) : Positive n :=
  ⟨Nat.lt_of_lt_of_le (by decide) h.1, h.2⟩

private theorem fits {n : Nat} (h : Positive n) : (BitVec.ofNat 32 n).toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_trans h.2 (by decide))

/-- Bounded seed contracts can narrow the nine exceptional pairs.
Here the seed predicate can depend on both words. The only required
agreement concerns the exceptional pairs. -/
structure Contract (R : Word → Word → Prop) (bad : List (Nat × Nat)) : Prop where
  accepts : ∀ {x g : Word}, Positive x.toNat → LateIEEE.SeedAt (7/4) x g → R x g
  bounds : ∀ {x g : Word}, Positive x.toNat → R x g → Seed x g
  subset : bad ⊆ exceptions
  exact : ∀ {x g : Word}, Positive x.toNat → Seed x g → pair x g ∈ exceptions →
    (R x g ↔ pair x g ∈ bad)

/-- Raw inputs whose coefficient is the projection of a retained pair. -/
def Covers (bad : List (Nat × Nat)) (domain : Nat → Prop) (tests : List Nat) : Prop :=
  ∀ n, n ∈ tests ↔ domain n ∧ coefficient (reduce n) ∈ bad.map Prod.fst

private theorem square {a b : Rat} (ha : 0 ≤ a) (le : a ≤ b) : a^2 ≤ b^2 := by
  have left := Rat.mul_le_mul_of_nonneg_left le ha
  have right := Rat.mul_le_mul_of_nonneg_right le (Rat.le_trans ha le)
  grind

theorem seed_mono {a b : Rat} (lo : 0 ≤ a) (le : a ≤ b) (hi : b ≤ 5/2)
    {x g : Word} (seed : LateIEEE.SeedAt a x g) : LateIEEE.SeedAt b x g := by
  obtain ⟨pos, fin, l, h⟩ := seed
  exact ⟨pos, fin,
    Rat.le_trans (square (by grind : 0 ≤ 1-b/2^24) (by grind : 1-b/2^24 ≤ 1-a/2^24)) l,
    Rat.le_trans h (square (by grind) (by grind))⟩

private theorem original : Contract Seed exceptions := by
  refine ⟨fun _ s => seed_mono (by decide +kernel) (by decide +kernel) (by decide +kernel) s,
    fun _ s => s, fun _ h => h, ?_⟩
  exact fun _ s hit => iff_of_true s hit

private theorem weight {a b c d : Nat} (x : Nat) (h : a*b ≤ c*d) :
    a^2 * (x*b^2) ≤ c^2 * (x*d^2) := by
  have sq := Nat.mul_le_mul_left x (Nat.pow_le_pow_left h 2)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_left_comm x (a^2), Nat.mul_left_comm x (c^2)] at sq
  exact sq

/-- An explicit correct seed function, independent of the exception table.
This is an existence witness for qualification, with no cost claim. -/
def oracle (x : Word) : Word := BitVec.ofNat 32 (direct x.toNat)

set_option exponentiation.threshold 512 in
/-- Each midpoint is within half a local step. With radius 7/4 the
cleared bounds use (2²⁶ ± 7)² and a common factor of 2^(447−52). -/
theorem oracle_seed {x : Word} (pos : Positive x.toNat) :
    LateIEEE.SeedAt (7/4) x (oracle x) := by
  let y := direct x.toNat
  obtain ⟨lo, hi, left, right⟩ := RootReduction.direct_correct pos.1 pos.2
  have fy : Positive y := ⟨by omega, hi⟩
  have large : N * Grid.spacing N y ≤ V y := by
    unfold Grid.value
    rw [ite_eq_right (show y/N ≠ 0 by omega)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have lower : (2^26-7)^2*2^395 ≤ V x.toNat * V y * V y := by
    have cap : (2^26-7)*(V y+V (y+1)) ≤ 2^27*V y := by
      rw [Grid.step (by decide)]
      omega
    have h := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt right)) (weight (V x.toNat) cap)
    rw [Nat.mul_comm ((2^27)^2), Nat.pow_two (V y), ← Nat.mul_assoc (V x.toNat)] at h
    exact Nat.le_of_mul_le_mul_right h (by decide : 0 < 2^54)
  have upper : V x.toNat * V y * V y ≤ (2^26+7)^2*2^395 := by
    have cap : 2^27*V y ≤ (2^26+7)*(V (y-1)+V y) := by
      have step := Grid.step (by decide : 0 < N) (y-1)
      rw [Nat.sub_add_cancel (by omega)] at step
      have := EFT.spacing_mono (n := N) (show y-1 ≤ y by omega)
      omega
    change V x.toNat * (V (y-1)+V (y-1+1))^2 < RootReduction.target at left
    rw [Nat.sub_add_cancel (by omega)] at left
    have h := Nat.le_trans (weight (V x.toNat) cap) (Nat.mul_le_mul_left _ (Nat.le_of_lt left))
    rw [Nat.mul_comm ((2^27)^2), Nat.pow_two (V y), ← Nat.mul_assoc (V x.toNat)] at h
    exact Nat.le_of_mul_le_mul_right h (by decide : 0 < 2^54)
  have l := Rat.natCast_le_natCast.mpr lower
  have h := Rat.natCast_le_natCast.mpr upper
  unfold LateIEEE.SeedAt oracle
  rw [fits fy]
  refine ⟨fy.1, fy.2, ?_⟩
  simp only [show 2^26-7 = 67108857 by decide, Rat.natCast_mul, Rat.natCast_pow,
    Rat.natCast_add, Rat.natCast_ofNat] at l h
  grind

/-- Project the nine exceptional input/seed pairs onto the six distinct
reduced input words. The coefficient map is injective on [1,4). -/
theorem projected (x : Nat) :
    coefficient (reduce x) ∈ exceptions.map Prod.fst ↔ reduce x ∈ representatives := by
  obtain ⟨lo, hi⟩ := RootReduction.reduce_bounds x
  simp only [exceptions, List.map_cons, List.map_nil, representatives, List.mem_cons,
    List.not_mem_nil, or_false]
  unfold coefficient
  split <;> omega

variable {R : Word → Word → Prop} {bad : List (Nat × Nat)}

private theorem checked {tests : List Nat} {d : Device} (ok : check tests d)
    (x : Word) (mem : x.toNat ∈ tests) : (lane x (d x)).toNat = direct x.toNat := by
  have h := of_decide_eq_true (List.all_eq_true.mp ok _ mem)
  simpa using h

theorem Contract.qualification (rule : Contract R bad) {domain : Nat → Prop} {tests : List Nat}
    (sub : ∀ {n}, domain n → Positive n) (cover : Covers bad domain tests)
    {d : Device} (acc : AccurateFor R domain d) : check tests d ↔ Correct domain d := by
  constructor
  · intro ok x hx
    have pos := sub hx
    have seed := rule.bounds pos (acc x hx)
    by_cases hit : pair x (d x) ∈ exceptions
    · have retained := (rule.exact pos seed hit).mp (acc x hx)
      have listed : (pair x (d x)).1 ∈ bad.map Prod.fst :=
        List.mem_map.mpr ⟨pair x (d x), retained, rfl⟩
      exact checked ok x ((cover _).mpr ⟨hx, listed⟩)
    · exact (LinearIEEE.correct_iff pos.1 pos.2 seed).mpr hit
  · intro every
    apply List.all_eq_true.mpr
    intro n mem
    have h := ((cover n).mp mem).1
    have eq := fits (sub h)
    have test := every (BitVec.ofNat 32 n) (by rwa [eq])
    rw [eq] at test
    exact decide_eq_true test

private theorem all_cover : Covers exceptions Positive probes := by
  intro n
  rw [mem_probes, Positive, and_assoc, projected]

private theorem normal_cover : Covers exceptions Normal normals := by
  intro n
  rw [mem_normals, Normal, and_assoc, projected]

/-- One test on the 767 words suffices for this fixed seed function. -/
theorem qualification {d : Device} (acc : Accurate Positive d) :
    check probes d ↔ Correct Positive d :=
  original.qualification (fun h => h) all_cover acc

/-- A normal-only contract uses just 762 probes. -/
theorem normal_qualification {d : Device} (acc : Accurate Normal d) :
    check normals d ↔ Correct Normal d :=
  original.qualification normal_positive normal_cover acc

/-- The seed words alone can be checked against the retained pairs,
without evaluating the six operations or the oracle. -/
def checkPairs (bad : List (Nat × Nat)) (tests : List Nat) (d : Device) : Bool :=
  tests.all fun n =>
    let x := BitVec.ofNat 32 n
    decide (pair x (d x) ∉ bad)

def checkSeeds (tests : List Nat) (d : Device) : Bool := checkPairs exceptions tests d

theorem Contract.checkPairs_iff (rule : Contract R bad)
    {domain : Nat → Prop} {tests : List Nat} {d : Device}
    (sub : ∀ {n}, domain n → Positive n) (valid : ∀ n ∈ tests, domain n)
    (acc : AccurateFor R domain d) : checkPairs bad tests d ↔ check tests d := by
  unfold checkPairs check
  rw [List.all_eq_true, List.all_eq_true]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro mem
  let x := BitVec.ofNat 32 n
  have eq : x.toNat = n := fits (sub (valid n mem))
  have dx : domain x.toNat := by rw [eq]; exact valid n mem
  have hx := sub dx
  have seed := rule.bounds hx (acc x dx)
  have iff := LinearIEEE.correct_iff hx.1 hx.2 seed
  have hit : pair x (d x) ∈ exceptions ↔ pair x (d x) ∈ bad :=
    ⟨fun h => (rule.exact hx seed h).mp (acc x dx), fun h => rule.subset h⟩
  rw [eq, hit] at iff
  simp only [decide_eq_true_eq]
  exact iff.symm

theorem checkSeeds_iff {domain : Nat → Prop} {tests : List Nat} {d : Device}
    (sub : ∀ {n}, domain n → Positive n) (valid : ∀ n ∈ tests, domain n)
    (acc : Accurate domain d) : checkSeeds tests d ↔ check tests d :=
  original.checkPairs_iff sub valid acc

theorem Contract.seed_qualification (rule : Contract R bad)
    {domain : Nat → Prop} {tests : List Nat} {d : Device}
    (sub : ∀ {n}, domain n → Positive n) (cover : Covers bad domain tests)
    (acc : AccurateFor R domain d) : checkPairs bad tests d ↔ Correct domain d :=
  (rule.checkPairs_iff sub (fun n h => ((cover n).mp h).1) acc).trans
    (rule.qualification sub cover acc)

theorem seed_qualification {d : Device} (acc : Accurate Positive d) :
    checkSeeds probes d ↔ Correct Positive d :=
  original.seed_qualification (fun h => h) all_cover acc

theorem normal_seed_qualification {d : Device} (acc : Accurate Normal d) :
    checkSeeds normals d ↔ Correct Normal d :=
  original.seed_qualification normal_positive normal_cover acc

/-! ### Realizing supplied seeds at every exponent -/

/-- Reduced seed G·2⁻²⁵, including the binade just below one half. -/
private def estimate (G : Nat) :=
  if G < 2^24 then 0x3e000000+G else 0x3e800000+G/2

private abbrev OnGrid (G : Nat) :=
  2^23 ≤ G ∧ G < 2^25 ∧ (2^24 ≤ G → 2 ∣ G)

private abbrev InBand (A G : Nat) :=
  let p := ((4*A*G*G : Nat) : Rat)/2^75
  ((1 : Rat)-5/2/2^24)^2 ≤ p ∧ p ≤ ((1 : Rat)+5/2/2^24)^2

private theorem restored {n G : Nat} (hx : Positive n) (grid : OnGrid G) :
    let g := BitVec.ofNat 32 (restore n (estimate G))
    Positive g.toNat ∧ V g.toNat * 2^26 = G*2^(150-scale n).toNat := by
  obtain ⟨lo, hi⟩ := RootReduction.scale_bounds hx.1 hx.2
  obtain ⟨start, stop, even⟩ := grid
  let r := restore n (estimate G)
  have bounds : N ≤ r ∧ r < 0x7f800000 := by
    unfold r restore estimate
    split <;> omega
  have valid : Positive r := ⟨by omega, bounds.2⟩
  dsimp only
  rw [fits valid]
  refine ⟨valid, ?_⟩
  unfold Grid.value Grid.spacing
  rw [ite_eq_right (show r/N ≠ 0 by omega), Nat.mul_assoc, ← Nat.pow_add]
  by_cases small : G < 2^24
  · have fields : N + r%N = G ∧ r/N-1+26 = (150-scale n).toNat := by
      unfold r restore estimate
      rw [ite_eq_left small]
      omega
    rw [fields.1, fields.2]
  · have eg := even (by omega)
    have fields : N + r%N = G/2 ∧ r/N-1+26 = (150-scale n).toNat+1 := by
      unfold r restore estimate
      rw [ite_eq_right small]
      omega
    rw [fields.1, fields.2, Nat.pow_succ, Nat.mul_comm (2^_), ← Nat.mul_assoc,
      show G/2*2 = G by omega]

private theorem input {x : Word} (hx : Positive x.toNat) :
    V x.toNat * 2^26 = 4 * coefficient (reduce x.toNat) * 2^(150+2*scale x.toNat).toNat := by
  obtain ⟨g, s⟩ := LateIEEE.seed_exists hx.1 hx.2
  obtain ⟨_, rep, _⟩ := s.coordinates hx.1 hx.2
  have h := rep.eq
  have lt := Nat.lt_trans hx.2 F.room
  rw [EFT.Lane.val, EFT.signedVal, ite_eq_right (Nat.not_le.mpr lt), Nat.mod_eq_of_lt lt] at h
  change ↑(V x.toNat) * 2^175 = ↑(4 * coefficient (reduce x.toNat) : Nat) *
    (↑(2 : Nat) : Int)^(150+2*scale x.toNat).toNat * 2^149 at h
  rw [← Int.natCast_pow, ← Int.natCast_mul] at h
  omega

set_option exponentiation.threshold 512 in
/-- The restored estimate realizes exactly the requested pair and
keeps the same squared relative product. The input may be subnormal. -/
private theorem realize {x : Word} {G : Nat} (hx : Positive x.toNat)
    (grid : OnGrid G) (band : InBand (coefficient (reduce x.toNat)) G) :
    ∃ g : Word, Seed x g ∧ pair x g = (coefficient (reduce x.toNat), G) := by
  let g := BitVec.ofNat 32 (restore x.toNat (estimate G))
  let A := coefficient (reduce x.toNat)
  obtain ⟨fg, vg⟩ := restored hx grid
  change V g.toNat * 2^26 = G * 2^(150-scale x.toNat).toNat at vg
  refine ⟨g, ⟨fg.1, fg.2, ?_⟩, ?_⟩
  · obtain ⟨lo, hi⟩ := RootReduction.scale_bounds hx.1 hx.2
    have balance : (150+2*scale x.toNat).toNat + (150-scale x.toNat).toNat +
        (150-scale x.toNat).toNat = 450 := by omega
    have eq : V x.toNat * V g.toNat * V g.toNat * 2^78 = 4*A*G*G * 2^450 := by
      have factor : V x.toNat * V g.toNat * V g.toNat * 2^78 =
          (V x.toNat * 2^26)*(V g.toNat * 2^26)*(V g.toNat * 2^26) := by
        rw [Nat.mul_mul_mul_comm (V x.toNat), Nat.mul_mul_mul_comm (V x.toNat * _)]
      rw [factor, input hx, vg, Nat.mul_mul_mul_comm (4*_ : Nat),
        Nat.mul_mul_mul_comm ((4*_ : Nat)*G), ← Nat.pow_add, ← Nat.pow_add, balance]
    have cast := Rat.natCast_inj.mpr eq
    have product :
        (V x.toNat : Rat)/2^149*((V g.toNat : Rat)/2^149)*((V g.toNat : Rat)/2^149) =
        ((4*A*G*G : Nat) : Rat)/2^75 := by
      simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at cast ⊢
      grind
    rw [product]
    exact band
  · rw [pair, vg, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

/-- Every retained exceptional pair can be realized at each applicable
input exponent. The reduced seed just below one half is included. -/
theorem Contract.failure (rule : Contract R bad) {x : Word} (hx : Positive x.toNat)
    (listed : coefficient (reduce x.toNat) ∈ bad.map Prod.fst) :
    ∃ g : Word, R x g ∧ (lane x g).toNat + 1 = direct x.toNat := by
  obtain ⟨⟨A,G⟩, retained, eq⟩ := List.mem_map.mp listed
  change A = coefficient (reduce x.toNat) at eq
  subst A
  have hit := rule.subset retained
  obtain ⟨y, t, py, fy, s, ep, _⟩ := LinearIEEE.witnesses hit
  have prod := LinearIEEE.product py fy s
  rw [ep] at prod
  have band : InBand (coefficient (reduce x.toNat)) G := by
    unfold InBand
    dsimp only at prod ⊢
    rw [← prod]
    exact s.2.2
  have grid : OnGrid G := by
    have table : exceptions.all (fun p => decide (OnGrid p.2)) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp table _ hit)
  obtain ⟨g, sg, pairg⟩ := realize hx grid band
  have fail : pair x g ∈ exceptions := by rwa [pairg]
  have miss := LinearIEEE.classify hx.1 hx.2 sg
  rw [ite_eq_left fail] at miss
  exact ⟨g, (rule.exact hx sg fail).mpr (by rwa [pairg]), miss⟩

/-- Each probe admits both a seed that misses by one and a seed that
returns the exact word. All other input words can be held fixed. -/
theorem alternatives {x : Word} (mem : x.toNat ∈ probes) :
    (∃ g : Word, Seed x g ∧ (lane x g).toNat + 1 = direct x.toNat) ∧
    (∃ g : Word, Seed x g ∧ (lane x g).toNat = direct x.toNat) := by
  obtain ⟨hx, listed⟩ := (all_cover _).mp mem
  have seed := oracle_seed hx
  exact ⟨original.failure hx listed,
    ⟨oracle x, original.accepts hx seed, LinearIEEE.positive hx.1 hx.2 seed⟩⟩

theorem Contract.patterns (rule : Contract R bad) {domain : Nat → Prop} {tests : List Nat}
    (sub : ∀ {n}, domain n → Positive n) (cover : Covers bad domain tests)
    (fails : Word → Bool) (inside : ∀ x, fails x → x.toNat ∈ tests) :
    ∃ d : Device, AccurateFor R domain d ∧ ∀ x : Word, domain x.toNat →
      (lane x (d x)).toNat + (if fails x then 1 else 0) = direct x.toNat := by
  have pick (x : Word) : ∃ g : Word, domain x.toNat →
      R x g ∧ (lane x g).toNat + (if fails x then 1 else 0) = direct x.toNat := by
    by_cases fail : fails x
    · obtain ⟨hx, listed⟩ := (cover _).mp (inside x fail)
      obtain ⟨g, seed, err⟩ := rule.failure (sub hx) listed
      exact ⟨g, fun _ => ⟨seed, by rwa [ite_eq_left fail]⟩⟩
    refine ⟨oracle x, fun h => ?_⟩
    have hx := sub h
    have seed := oracle_seed hx
    rw [ite_eq_right fail, Nat.add_zero]
    exact ⟨rule.accepts hx seed, LinearIEEE.positive hx.1 hx.2 seed⟩
  exact ⟨fun x => Classical.choose (pick x),
    fun x h => (Classical.choose_spec (pick x) h).1,
    fun x h => (Classical.choose_spec (pick x) h).2⟩

/-- Every subset of the 767 probes can be exactly the failure set of
a deterministic function obeying the seed bound everywhere. -/
theorem patterns (fails : Word → Bool) (inside : ∀ x, fails x → x.toNat ∈ probes) :
    ∃ d : Device, Accurate Positive d ∧ ∀ x : Word, Positive x.toNat →
      (lane x (d x)).toNat + (if fails x then 1 else 0) = direct x.toNat :=
  original.patterns (fun h => h) all_cover fails inside

theorem nonvacuous : ∃ d : Device, Accurate Positive d ∧ Correct Positive d := by
  obtain ⟨d, acc, eq⟩ := patterns (fun _ => false) (by simp)
  exact ⟨d, acc, fun x hx => by simpa using eq x hx⟩

/-- A single seed can cause an error at x while preserving *every*
raw seed observation on other words, even outside the domain. -/
theorem Contract.perturb (rule : Contract R bad) {domain : Nat → Prop} {d : Device} {x : Word}
    (acc : AccurateFor R domain d) (hx : Positive x.toNat)
    (listed : coefficient (reduce x.toNat) ∈ bad.map Prod.fst) :
    ∃ e : Device, AccurateFor R domain e ∧ (∀ y, y ≠ x → e y = d y) ∧
      (lane x (e x)).toNat + 1 = direct x.toNat := by
  obtain ⟨g, seed, bad⟩ := rule.failure hx listed
  let e : Device := fun y => if y = x then g else d y
  refine ⟨e, ?_, fun y ne => ite_eq_right ne, by simpa [e] using bad⟩
  intro y hy
  by_cases same : y = x
  · simpa [e, same] using seed
  · simpa [e, same] using acc y hy

theorem perturb {domain : Nat → Prop} {d : Device} {x : Word}
    (acc : Accurate domain d) (hit : x.toNat ∈ probes) :
    ∃ e : Device, Accurate domain e ∧ (∀ y, y ≠ x → e y = d y) ∧
      (lane x (e x)).toNat + 1 = direct x.toNat :=
  original.perturb acc ((all_cover _).mp hit).1 ((all_cover _).mp hit).2

/-- Dropping any one probe leaves a device that passes every other
input in the domain yet fails on the omitted word alone. -/
theorem indispensable {x : Word} (hit : x.toNat ∈ probes) :
    ∃ d : Device, Accurate Positive d ∧ ∀ y : Word, Positive y.toNat →
      (lane y (d y)).toNat + (if y = x then 1 else 0) = direct y.toNat := by
  obtain ⟨d, acc, ok⟩ := nonvacuous
  obtain ⟨e, good, same, bad⟩ := perturb acc hit
  refine ⟨e, good, ?_⟩
  intro y hy
  by_cases eq : y = x
  · simpa [eq] using bad
  · rw [same y eq, ite_eq_right eq, Nat.add_zero]
    exact ok y hy

/-- A test list qualifies all deterministic devices on a stated domain. -/
def SufficientFor (R : Word → Word → Prop) (domain : Nat → Prop) (tests : List Nat) : Prop :=
  ∀ d : Device, AccurateFor R domain d → check tests d → Correct domain d

def Sufficient (domain : Nat → Prop) (tests : List Nat) := SufficientFor Seed domain tests

theorem Contract.sufficient_iff (rule : Contract R bad) {domain : Nat → Prop}
    {suite tests : List Nat} (sub : ∀ {n}, domain n → Positive n)
    (cover : Covers bad domain suite) (valid : ∀ n ∈ tests, domain n) :
    SufficientFor R domain tests ↔ suite ⊆ tests := by
  constructor
  · intro suff n mem
    obtain ⟨hn, _⟩ := (cover n).mp mem
    let x := BitVec.ofNat 32 n
    have xn : x.toNat = n := fits (sub hn)
    have dx : domain x.toNat := by rwa [xn]
    obtain ⟨d, acc, eq⟩ := rule.patterns sub cover (fun y => decide (y = x)) (by
      intro y same
      rw [of_decide_eq_true same, xn]
      exact mem)
    apply Classical.byContradiction
    intro absent
    have ok : check tests d := by
      apply List.all_eq_true.mpr
      intro m hm
      let y := BitVec.ofNat 32 m
      have ym : y.toNat = m := fits (sub (valid m hm))
      have ne : y ≠ x := by
        intro same
        rw [same, xn] at ym
        exact absent (ym ▸ hm)
      have right := eq y (by rw [ym]; exact valid m hm)
      simp only [decide_eq_true_eq, ite_eq_right ne, Nat.add_zero, ym] at right
      exact decide_eq_true right
    have right := suff d acc ok x dx
    have wrong := eq x dx
    simp [right] at wrong
  · intro contains d acc ok
    apply (rule.qualification sub cover acc).mp
    exact List.all_eq_true.mpr fun n hn => List.all_eq_true.mp ok n (contains hn)

theorem sufficient_iff {tests : List Nat} (valid : ∀ n ∈ tests, Positive n) :
    Sufficient Positive tests ↔ probes ⊆ tests :=
  original.sufficient_iff (fun h => h) all_cover valid

theorem normal_sufficient_iff {tests : List Nat} (valid : ∀ n ∈ tests, Normal n) :
    Sufficient Normal tests ↔ normals ⊆ tests :=
  original.sufficient_iff normal_positive normal_cover valid

theorem minimum {tests : List Nat} (valid : ∀ n ∈ tests, Positive n)
    (suff : Sufficient Positive tests) : 767 ≤ tests.length := by
  obtain ⟨_, _, _, _, size, nd⟩ := counts
  rw [← size]
  exact nd.length_le_of_subset ((sufficient_iff valid).mp suff)

theorem normal_minimum {tests : List Nat} (valid : ∀ n ∈ tests, Normal n)
    (suff : Sufficient Normal tests) : 762 ≤ tests.length := by
  obtain ⟨size, nd, _⟩ := counts
  rw [← size]
  exact nd.length_le_of_subset ((normal_sufficient_iff valid).mp suff)

end AsIf.LinearProbe
