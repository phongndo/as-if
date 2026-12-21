import AsIf.Optimizations.LinearProbe

/-!
The radius 2^(-22.9) is 2·2^(1/10) in units of 2⁻²⁴. Integer tenth
powers place this strictly between 41/20 and 11/5. The same six
reduced pairs and 511 positive inputs apply throughout that interval.
The contract theorem also permits any seed predicate sandwiched
between the two rational endpoints.

The premise is a fixed deterministic seed function satisfying its
bound on every input in the chosen domain. No instruction, device,
compiler setting or subnormal behavior is certified by these tests.
-/

namespace AsIf.LinearPTX

open EFT.Lane (Word)
open DirectLinear (exceptions)
open LinearIEEE (pair)
open RootReduction (reduce)
open DirectGrid (coefficient)
open LateIEEE (SeedAt)
open LinearProbe (Positive Normal Device AccurateFor Correct SufficientFor Contract Covers
  check seed_mono)

/-- Clearing denominators in (41/40)¹⁰ < 2 < (11/10)¹⁰.
Multiplying the two rational bounds by two gives 41/20 and 11/5. -/
theorem brackets :
    41^10 < 2*40^10 ∧ 2*10^10 < 11^10 ∧
    ((41 : Rat)/20)^10 < 2^11 ∧ (2 : Rat)^11 < ((11 : Rat)/5)^10 := by
  decide +kernel

def retained : List (Nat × Nat) :=
  [(12200505,27823130), (12200505,27823124), (14346562,25657892),
   (33554428,16777215), (15544880,24649108), (15544880,24649102)]

def representatives : List Nat :=
  [0x3fba2a39, 0x3fdae942, 0x3fed3230, 0x407ffffe]

def normals : List Nat :=
  LinearProbe.normals.filter fun n => decide (reduce n ∈ representatives)

def subnormals : List Nat := [0x000ed323, 0x003b4c8c, 0x007fffff]

def probes : List Nat := normals ++ subnormals

private theorem kept {n : Nat} (hit : n ∈ representatives) :
    n ∈ LinearProbe.representatives := by
  have ok : representatives.all (fun r => decide (r ∈ LinearProbe.representatives)) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok _ hit)

private theorem projected (n : Nat) :
    coefficient (reduce n) ∈ retained.map Prod.fst ↔ reduce n ∈ representatives := by
  obtain ⟨lo, hi⟩ := RootReduction.reduce_bounds n
  simp only [retained, List.map_cons, List.map_nil, representatives, List.mem_cons,
    List.not_mem_nil, or_false]
  unfold coefficient
  split <;> omega

theorem normal_cover : Covers retained Normal normals := by
  intro n
  rw [normals, List.mem_filter, LinearProbe.mem_normals, decide_eq_true_eq, projected]
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩,
    fun h => ⟨⟨h.1.1, h.1.2, kept h.2⟩, h.2⟩⟩

private theorem tiny :
    LinearProbe.subnormals.filter (fun x => decide (reduce x ∈ representatives)) = subnormals := by
  decide +kernel

theorem cover : Covers retained Positive probes := by
  intro n
  rw [probes, ← tiny, normals, ← List.filter_append, ← LinearProbe.probes, List.mem_filter,
    LinearProbe.mem_probes, decide_eq_true_eq, projected]
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩,
    fun h => ⟨⟨h.1.1, h.1.2, kept h.2⟩, h.2⟩⟩

theorem counts :
    retained.length = 6 ∧ retained.Nodup ∧
    normals.length = 508 ∧ normals.Nodup ∧ subnormals.length = 3 ∧
    probes.length = 511 ∧ probes.Nodup := by
  obtain ⟨_, distinct, _, _, _, all⟩ := LinearProbe.counts
  have n : normals.length = 508 := by decide +kernel
  refine ⟨rfl, by decide +kernel, n, distinct.filter _, rfl,
    by rw [probes, List.length_append, n]; rfl, ?_⟩
  rw [probes, ← tiny, normals, ← List.filter_append, ← LinearProbe.probes]
  exact all.filter _

/-- Squared relative product x·g² from the reduced coordinates. -/
def product (p : Nat × Nat) : Rat := ((4*p.1*p.2*p.2 : Nat) : Rat)/2^75

/-- Strict checks at both ends. Each listed pair already fits the
smaller radius. Every omitted pair lies outside the larger one. -/
theorem separation :
    exceptions.all (fun p =>
      decide ((p ∈ retained ∧ (1-41/20/2^24 : Rat)^2 < product p ∧
          product p < (1+41/20/2^24 : Rat)^2) ∨
        (p ∉ retained ∧ (product p < (1-11/5/2^24 : Rat)^2 ∨
          (1+11/5/2^24 : Rat)^2 < product p)))) := by
  decide +kernel

/-- The same suite works for any seed condition containing the
smaller band and contained in the larger one. -/
theorem contract {R : Word → Word → Prop}
    (small : ∀ {x g : Word}, Positive x.toNat → SeedAt (41/20) x g → R x g)
    (large : ∀ {x g : Word}, Positive x.toNat → R x g → SeedAt (11/5) x g) :
    Contract R retained := by
  refine ⟨fun hx s => small hx
      (seed_mono (by decide +kernel) (by decide +kernel) (by decide +kernel) s),
    fun hx s => seed_mono (by decide +kernel) (by decide +kernel) (by decide +kernel) (large hx s),
    ?_, ?_⟩
  · have table : retained.all (fun p => decide (p ∈ exceptions)) := by decide +kernel
    exact fun _ h => of_decide_eq_true (List.all_eq_true.mp table _ h)
  intro x g hx seed hit
  have test := of_decide_eq_true (List.all_eq_true.mp separation (pair x g) hit)
  have eq := LinearIEEE.product hx.1 hx.2 seed
  change _ = product (pair x g) at eq
  rw [← eq] at test
  rcases test with ⟨keep, lo, hi⟩ | ⟨drop, outside⟩
  · exact iff_of_true (small hx ⟨seed.1, seed.2.1, Rat.le_of_lt lo, Rat.le_of_lt hi⟩) keep
  · apply iff_of_false _ drop
    intro ok
    obtain ⟨_, _, lo, hi⟩ := large hx ok
    exact outside.elim (fun h => Rat.not_lt.mpr lo h) (fun h => Rat.not_lt.mpr hi h)

/-- Express the upper cut of the radius 2^(11/10) using rational
comparisons only. Require the seed bound for every strictly larger
rational radius through 5/2, where the existing table applies. -/
def Seed (x g : Word) : Prop :=
  ∀ r : Rat, 0 ≤ r → 2^11 < r^10 → r ≤ 5/2 → SeedAt r x g

private theorem pow_mono {a b : Rat} (lo : 0 ≤ a) (le : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih lo)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans lo le)))

/-- Both endpoint checks transfer to the rational upper cut. -/
theorem cut_contract : Contract Seed retained := by
  apply contract
  · intro x g _ s r pos above cap
    have le : 41/20 ≤ r := by
      apply Rat.not_lt.mp
      intro lt
      have small := Rat.le_trans (pow_mono pos (Rat.le_of_lt lt) 10)
        (Rat.le_of_lt brackets.2.2.1)
      exact Rat.not_lt.mpr small above
    exact seed_mono (by decide +kernel) le cap s
  · exact fun _ s => s (11/5) (by decide +kernel) brackets.2.2.2 (by decide +kernel)

private theorem normal_positive {n : Nat} (h : Normal n) : Positive n :=
  ⟨Nat.lt_of_lt_of_le (by decide) h.1, h.2⟩

variable {b : Rat} (lo : 41/20 ≤ b) (hi : b ≤ 11/5)

include lo hi

theorem interval : Contract (SeedAt b) retained := by
  apply contract
  · exact fun _ s => seed_mono (by decide +kernel) lo (Rat.le_trans hi (by decide +kernel)) s
  · exact fun _ s => seed_mono (Rat.le_trans (by decide +kernel) lo) hi (by decide +kernel) s

/-- The checks can compare the actual lane outputs or just the seeds.
The seed-only version needs only the six retained pairs. -/
theorem qualification {d : Device} (acc : AccurateFor (SeedAt b) Positive d) :
    check probes d ↔ Correct Positive d :=
  (interval lo hi).qualification (fun h => h) cover acc

theorem normal_qualification {d : Device} (acc : AccurateFor (SeedAt b) Normal d) :
    check normals d ↔ Correct Normal d :=
  (interval lo hi).qualification normal_positive normal_cover acc

theorem seed_qualification {d : Device} (acc : AccurateFor (SeedAt b) Positive d) :
    LinearProbe.checkPairs retained probes d ↔ Correct Positive d :=
  (interval lo hi).seed_qualification (fun h => h) cover acc

theorem normal_seed_qualification {d : Device} (acc : AccurateFor (SeedAt b) Normal d) :
    LinearProbe.checkPairs retained normals d ↔ Correct Normal d :=
  (interval lo hi).seed_qualification normal_positive normal_cover acc

/-- Every subset of the 511 probes can fail, and the empty subset is
realizable. Each failure is one word below the correct result. -/
theorem patterns (fails : Word → Bool) (inside : ∀ x, fails x → x.toNat ∈ probes) :
    ∃ d : Device, AccurateFor (SeedAt b) Positive d ∧ ∀ x : Word, Positive x.toNat →
      (LinearIEEE.lane x (d x)).toNat + (if fails x then 1 else 0) =
        RootReduction.direct x.toNat :=
  (interval lo hi).patterns (fun h => h) cover fails inside

/-- A single bad seed at a probe leaves all other raw seeds unchanged. -/
theorem perturb {domain : Nat → Prop} {d : Device} {x : Word}
    (acc : AccurateFor (SeedAt b) domain d) (hit : x.toNat ∈ probes) :
    ∃ e : Device, AccurateFor (SeedAt b) domain e ∧ (∀ y, y ≠ x → e y = d y) ∧
      (LinearIEEE.lane x (e x)).toNat + 1 = RootReduction.direct x.toNat :=
  (interval lo hi).perturb acc ((cover _).mp hit).1 ((cover _).mp hit).2

theorem sufficient_iff {tests : List Nat} (valid : ∀ n ∈ tests, Positive n) :
    SufficientFor (SeedAt b) Positive tests ↔ probes ⊆ tests :=
  (interval lo hi).sufficient_iff (fun h => h) cover valid

theorem normal_sufficient_iff {tests : List Nat} (valid : ∀ n ∈ tests, Normal n) :
    SufficientFor (SeedAt b) Normal tests ↔ normals ⊆ tests :=
  (interval lo hi).sufficient_iff normal_positive normal_cover valid

theorem minimum {tests : List Nat} (valid : ∀ n ∈ tests, Positive n)
    (suff : SufficientFor (SeedAt b) Positive tests) : 511 ≤ tests.length := by
  obtain ⟨_, _, _, _, _, size, nd⟩ := counts
  rw [← size]
  exact nd.length_le_of_subset ((sufficient_iff lo hi valid).mp suff)

theorem normal_minimum {tests : List Nat} (valid : ∀ n ∈ tests, Normal n)
    (suff : SufficientFor (SeedAt b) Normal tests) : 508 ≤ tests.length := by
  obtain ⟨_, _, size, nd, _⟩ := counts
  rw [← size]
  exact nd.length_le_of_subset ((normal_sufficient_iff lo hi valid).mp suff)

end AsIf.LinearPTX
