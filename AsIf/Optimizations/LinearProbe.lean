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

def Accurate (domain : Nat → Prop) (d : Device) : Prop :=
  ∀ x : Word, domain x.toNat → Seed x (d x)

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

/-- Project the nine exceptional input/seed pairs onto the six distinct
reduced input words. The coefficient map is injective on [1,4). -/
theorem projected (x : Nat) :
    coefficient (reduce x) ∈ exceptions.map Prod.fst ↔ reduce x ∈ representatives := by
  obtain ⟨lo, hi⟩ := RootReduction.reduce_bounds x
  simp only [exceptions, List.map_cons, List.map_nil, representatives, List.mem_cons,
    List.not_mem_nil, or_false]
  unfold coefficient
  split <;> omega

private theorem away {x g : Word} (hx : Positive x.toNat) (seed : Seed x g)
    (miss : reduce x.toNat ∉ representatives) : (lane x g).toNat = direct x.toNat := by
  apply (LinearIEEE.correct_iff hx.1 hx.2 seed).mpr
  intro hit
  exact miss ((projected _).mp (List.mem_map.mpr ⟨pair x g, hit, rfl⟩))

private theorem checked {tests : List Nat} {d : Device} (ok : check tests d)
    (x : Word) (mem : x.toNat ∈ tests) : (lane x (d x)).toNat = direct x.toNat := by
  have h := of_decide_eq_true (List.all_eq_true.mp ok _ mem)
  simpa using h

private theorem qualify {domain : Nat → Prop} {tests : List Nat}
    (sub : ∀ {n}, domain n → Positive n)
    (cover : ∀ n, n ∈ tests ↔ domain n ∧ reduce n ∈ representatives)
    {d : Device} (acc : Accurate domain d) : check tests d ↔ Correct domain d := by
  constructor
  · intro ok x hx
    by_cases hit : reduce x.toNat ∈ representatives
    · exact checked ok x ((cover _).mpr ⟨hx, hit⟩)
    · exact away (sub hx) (acc x hx) hit
  · intro every
    apply List.all_eq_true.mpr
    intro n mem
    have h := ((cover n).mp mem).1
    have eq := fits (sub h)
    have test := every (BitVec.ofNat 32 n) (by rwa [eq])
    rw [eq] at test
    exact decide_eq_true test

private theorem all_cover (n : Nat) :
    n ∈ probes ↔ Positive n ∧ reduce n ∈ representatives := by
  rw [mem_probes, Positive, and_assoc]

private theorem normal_cover (n : Nat) :
    n ∈ normals ↔ Normal n ∧ reduce n ∈ representatives := by
  rw [mem_normals, Normal, and_assoc]

/-- One test on the 767 words suffices for this fixed seed function. -/
theorem qualification {d : Device} (acc : Accurate Positive d) :
    check probes d ↔ Correct Positive d :=
  qualify (fun h => h) all_cover acc

/-- A normal-only contract uses just 762 probes. -/
theorem normal_qualification {d : Device} (acc : Accurate Normal d) :
    check normals d ↔ Correct Normal d :=
  qualify normal_positive normal_cover acc

/-- The seed words alone can be checked against the nine excluded
pairs, without evaluating the six operations or the oracle. -/
def checkSeeds (tests : List Nat) (d : Device) : Bool :=
  tests.all fun n =>
    let x := BitVec.ofNat 32 n
    decide (pair x (d x) ∉ exceptions)

theorem checkSeeds_iff {domain : Nat → Prop} {tests : List Nat} {d : Device}
    (sub : ∀ {n}, domain n → Positive n) (valid : ∀ n ∈ tests, domain n)
    (acc : Accurate domain d) : checkSeeds tests d ↔ check tests d := by
  unfold checkSeeds check
  rw [List.all_eq_true, List.all_eq_true]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro mem
  let x := BitVec.ofNat 32 n
  have eq : x.toNat = n := fits (sub (valid n mem))
  have dx : domain x.toNat := by rw [eq]; exact valid n mem
  have hx := sub dx
  have iff := LinearIEEE.correct_iff hx.1 hx.2 (acc x dx)
  rw [eq] at iff
  simp only [decide_eq_true_eq]
  exact iff.symm

theorem seed_qualification {d : Device} (acc : Accurate Positive d) :
    checkSeeds probes d ↔ Correct Positive d :=
  (checkSeeds_iff (fun h => h) (fun n h => ((all_cover n).mp h).1) acc).trans (qualification acc)

theorem normal_seed_qualification {d : Device} (acc : Accurate Normal d) :
    checkSeeds normals d ↔ Correct Normal d :=
  (checkSeeds_iff normal_positive (fun n h => ((normal_cover n).mp h).1) acc).trans
    (normal_qualification acc)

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

/-- For a listed bad seed, take one step toward the exact reciprocal
root. Below one half the spacing is one reduced unit instead of two. -/
private def nearer (A G : Nat) : Nat :=
  if G < 2^24 then G+1 else if 4*A*G*G < 2^75 then G+2 else G-2

private theorem neighbors {A G : Nat} (hit : (A,G) ∈ exceptions) :
    OnGrid G ∧ OnGrid (nearer A G) ∧ InBand A (nearer A G) ∧ (A, nearer A G) ∉ exceptions := by
  have table : exceptions.all (fun p =>
      let H := nearer p.1 p.2
      decide (OnGrid p.2 ∧ OnGrid H ∧ InBand p.1 H ∧ (p.1,H) ∉ exceptions)) := by
    decide +kernel
  have test := of_decide_eq_true (List.all_eq_true.mp table (A,G) hit)
  exact test

/-- Each probe admits both a seed that misses by one and a seed that
returns the exact word. All other input words can be held fixed. -/
theorem alternatives {x : Word} (mem : x.toNat ∈ probes) :
    (∃ g : Word, Seed x g ∧ (lane x g).toNat + 1 = direct x.toNat) ∧
    (∃ g : Word, Seed x g ∧ (lane x g).toNat = direct x.toNat) := by
  obtain ⟨hx, rep⟩ := (all_cover _).mp mem
  obtain ⟨⟨A,G⟩, hit, eq⟩ := List.mem_map.mp ((projected _).mpr rep)
  change A = coefficient (reduce x.toNat) at eq
  subst A
  obtain ⟨y, t, py, fy, s, ep, _⟩ := LinearIEEE.witnesses hit
  have prod := LinearIEEE.product py fy s
  rw [ep] at prod
  have band : InBand (coefficient (reduce x.toNat)) G := by
    unfold InBand
    dsimp only at prod ⊢
    rw [← prod]
    exact s.2.2
  obtain ⟨grid, grid', band', clean⟩ := neighbors hit
  obtain ⟨g, sg, pairg⟩ := realize hx grid band
  obtain ⟨h, sh, pairh⟩ := realize hx grid' band'
  refine ⟨⟨g, sg, ?_⟩, ⟨h, sh, ?_⟩⟩
  · have miss := LinearIEEE.classify hx.1 hx.2 sg
    rw [pairg, ite_eq_left hit] at miss
    exact miss
  · rw [LinearIEEE.correct_iff hx.1 hx.2 sh, pairh]
    exact clean

/-- Every subset of the 767 probes can be exactly the failure set of
a deterministic function obeying the seed bound everywhere. In
particular the empty subset yields a correct function. -/
theorem patterns (fails : Word → Bool) (inside : ∀ x, fails x → x.toNat ∈ probes) :
    ∃ d : Device, Accurate Positive d ∧ ∀ x : Word, Positive x.toNat →
      (lane x (d x)).toNat + (if fails x then 1 else 0) = direct x.toNat := by
  have pick (x : Word) : ∃ g : Word, Positive x.toNat →
      Seed x g ∧ (lane x g).toNat + (if fails x then 1 else 0) = direct x.toNat := by
    by_cases pos : Positive x.toNat
    · by_cases fail : fails x
      · obtain ⟨g, seed, err⟩ := (alternatives (inside x fail)).1
        exact ⟨g, fun _ => ⟨seed, by rwa [ite_eq_left fail]⟩⟩
      simp only [ite_eq_right fail, Nat.add_zero]
      by_cases hit : x.toNat ∈ probes
      · obtain ⟨g, seed, ok⟩ := (alternatives hit).2
        exact ⟨g, fun _ => ⟨seed, ok⟩⟩
      obtain ⟨g, seed⟩ := LateIEEE.seed_exists pos.1 pos.2
      exact ⟨g, fun _ => ⟨seed, away pos seed fun h => hit ((all_cover _).mpr ⟨pos, h⟩)⟩⟩
    exact ⟨0, fun h => False.elim (pos h)⟩
  exact ⟨fun x => Classical.choose (pick x),
    fun x h => (Classical.choose_spec (pick x) h).1,
    fun x h => (Classical.choose_spec (pick x) h).2⟩

theorem nonvacuous : ∃ d : Device, Accurate Positive d ∧ Correct Positive d := by
  obtain ⟨d, acc, eq⟩ := patterns (fun _ => false) (by simp)
  exact ⟨d, acc, fun x hx => by simpa using eq x hx⟩

/-- A single seed can cause an error at x while preserving *every*
raw seed observation on other words, even outside the domain. -/
theorem perturb {domain : Nat → Prop} {d : Device} {x : Word}
    (acc : Accurate domain d) (hit : x.toNat ∈ probes) :
    ∃ e : Device, Accurate domain e ∧ (∀ y, y ≠ x → e y = d y) ∧
      (lane x (e x)).toNat + 1 = direct x.toNat := by
  obtain ⟨g, seed, bad⟩ := (alternatives hit).1
  let e : Device := fun y => if y = x then g else d y
  refine ⟨e, ?_, fun y ne => ite_eq_right ne, by simpa [e] using bad⟩
  intro y hy
  by_cases same : y = x
  · simpa [e, same] using seed
  · simpa [e, same] using acc y hy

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
def Sufficient (domain : Nat → Prop) (tests : List Nat) : Prop :=
  ∀ d : Device, Accurate domain d → check tests d → Correct domain d

private theorem minimal {domain : Nat → Prop} {suite tests : List Nat}
    (sub : ∀ {n}, domain n → Positive n)
    (cover : ∀ n, n ∈ suite ↔ domain n ∧ reduce n ∈ representatives)
    (valid : ∀ n ∈ tests, domain n) : Sufficient domain tests ↔ suite ⊆ tests := by
  constructor
  · intro suff n mem
    obtain ⟨hn, rep⟩ := (cover n).mp mem
    let x := BitVec.ofNat 32 n
    have xn : x.toNat = n := fits (sub hn)
    have dx : domain x.toNat := by rwa [xn]
    have hit : x.toNat ∈ probes := by rw [xn, all_cover]; exact ⟨sub hn, rep⟩
    obtain ⟨d, acc, eq⟩ := indispensable hit
    apply Classical.byContradiction
    intro absent
    have ok : check tests d := by
      apply List.all_eq_true.mpr
      intro m hm
      let y := BitVec.ofNat 32 m
      have pos := sub (valid m hm)
      have ym : y.toNat = m := fits pos
      have ne : y ≠ x := by
        intro same
        rw [same, xn] at ym
        exact absent (ym ▸ hm)
      have right := eq y (by rwa [ym])
      rw [ite_eq_right ne, Nat.add_zero, ym] at right
      exact decide_eq_true right
    have right := suff d (fun y hy => acc y (sub hy)) ok x dx
    have wrong := eq x (sub dx)
    rw [ite_eq_left rfl, right] at wrong
    omega
  · intro contains d acc ok
    apply (qualify sub cover acc).mp
    exact List.all_eq_true.mpr fun n hn => List.all_eq_true.mp ok n (contains hn)

theorem sufficient_iff {tests : List Nat} (valid : ∀ n ∈ tests, Positive n) :
    Sufficient Positive tests ↔ probes ⊆ tests :=
  minimal (fun h => h) all_cover valid

theorem normal_sufficient_iff {tests : List Nat} (valid : ∀ n ∈ tests, Normal n) :
    Sufficient Normal tests ↔ normals ⊆ tests :=
  minimal normal_positive normal_cover valid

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
