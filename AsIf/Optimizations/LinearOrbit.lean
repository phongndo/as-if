import AsIf.Optimizations.RootReduction

/-!
Enumerate all positive finite binary32 words that reduce to one of
the six inputs of the linear reciprocal-root exception table. For
normal inputs the exponent has 127 choices of the required parity.
For subnormals the exact lift by 2²⁴ constrains the significand
and the exponent together.
-/

namespace AsIf.LinearProbe

open RootReduction
open Format (binary32)

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N

def representatives : List Nat :=
  [0x3fba2a39, 0x3fdae942, 0x3fed3230, 0x4009f038, 0x4023707b, 0x407ffffe]

/-- Block k holds raw exponents 2k+1 and 2k+2. The first three words
of the block come from the representatives in [1,2), the rest in [2,4). -/
def normals : List Nat :=
  (List.range 127).flatMap fun k =>
    representatives.map fun r => r - 0x3f000000 + k*0x1000000

def subnormals : List Nat :=
  [0x000ed323, 0x003b4c8c, 0x00113e07, 0x0044f81c, 0x007fffff]

def probes : List Nat := normals ++ subnormals

private theorem rep_range {r : Nat} (hit : r ∈ representatives) :
    0x3f800000 ≤ r ∧ r < 0x40800000 := by
  have h : representatives.all (fun i => decide (0x3f800000 ≤ i ∧ i < 0x40800000)) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hit)

theorem mem_normals (x : Nat) :
    x ∈ normals ↔ N ≤ x ∧ x < binary32.inf ∧ reduce x ∈ representatives := by
  simp only [normals, List.mem_flatMap, List.mem_range, List.mem_map]
  change _ ↔ N ≤ x ∧ x < 0x7f800000 ∧ _
  constructor
  · rintro ⟨k, hk, r, hr, eq⟩
    obtain ⟨lo, hi⟩ := rep_range hr
    have normal : N ≤ x := by omega
    have red : reduce x = r := by
      unfold reduce scale exponent normalize lift
      rw [ite_eq_right (Nat.not_lt.mpr normal), ite_eq_right (Nat.not_lt.mpr normal)]
      omega
    exact ⟨normal, by omega, red.symm ▸ hr⟩
  · rintro ⟨normal, fin, hit⟩
    refine ⟨(x/N-1)/2, by omega, reduce x, hit, ?_⟩
    unfold reduce scale exponent normalize lift
    rw [ite_eq_right (Nat.not_lt.mpr normal), ite_eq_right (Nat.not_lt.mpr normal)]
    omega

/-- Enumerate just the possible raw exponents of the lifted input.
For each candidate, require matching exponent parity and divisibility
by the scale used to lift a subnormal. -/
private theorem tiny_cases {e r : Nat} (small : 1 ≤ e ∧ e ≤ 24) (hit : r ∈ representatives)
    (parity : e%2 = r/N%2) (x : Nat) (eq : (N+r%N)*2^(e-1) = x*2^24) :
    x ∈ subnormals := by
  have cases : (List.range 24).all (fun i => representatives.all fun a =>
      let v := (N+a%N)*2^i
      decide ((i+1)%2 = a/N%2 → v%2^24 = 0 → v/2^24 ∈ subnormals)) := by
    decide +kernel
  have step := List.all_eq_true.mp cases (e-1) (List.mem_range.mpr (by omega))
  have test := of_decide_eq_true (List.all_eq_true.mp step _ hit)
  rw [Nat.sub_add_cancel small.1, eq, Nat.mul_mod_left,
    Nat.mul_div_cancel _ (by decide)] at test
  exact test parity rfl

theorem mem_subnormals (x : Nat) :
    x ∈ subnormals ↔ 0 < x ∧ x < N ∧ reduce x ∈ representatives := by
  constructor
  · have valid : subnormals.all (fun y =>
        decide (0 < y ∧ y < N ∧ reduce y ∈ representatives)) := by decide +kernel
    exact fun h => of_decide_eq_true (List.all_eq_true.mp valid _ h)
  rintro ⟨pos, tiny, hit⟩
  have fin : x < binary32.inf := Nat.lt_trans tiny (by decide)
  obtain ⟨lo, _, val⟩ := normalize_spec pos fin
  have xv : V x = x := by
    simp [Grid.value, Grid.spacing, Nat.div_eq_of_lt tiny, Nat.mod_eq_of_lt tiny]
  rw [xv, lift, ite_eq_left tiny] at val
  have hi : normalize x < 25*N := by
    apply Nat.lt_of_not_ge
    intro h
    have ge := Grid.monotone (by decide : 0 < N) h
    rw [show V (25*N) = N*2^24 by decide +kernel, val] at ge
    omega
  apply tiny_cases (e := normalize x / N) (by omega) hit
  · unfold reduce scale exponent
    omega
  · have frac : reduce x % N = normalize x % N := by unfold reduce; omega
    rw [frac]
    unfold Grid.value Grid.spacing at val
    rw [ite_eq_right (show normalize x / N ≠ 0 by omega)] at val
    exact val

theorem mem_probes (x : Nat) :
    x ∈ probes ↔ 0 < x ∧ x < binary32.inf ∧ reduce x ∈ representatives := by
  rw [probes, List.mem_append, mem_normals, mem_subnormals]
  constructor
  · rintro (⟨lo, hi, h⟩ | ⟨lo, hi, h⟩)
    · exact ⟨by omega, hi, h⟩
    · exact ⟨lo, Nat.lt_trans hi (by decide), h⟩
  · rintro ⟨lo, hi, h⟩
    rcases Nat.lt_or_ge x N with tiny | normal
    · exact Or.inr ⟨lo, tiny, h⟩
    · exact Or.inl ⟨normal, hi, h⟩

private theorem normals_nodup : normals.Nodup := by
  have unique : representatives.Nodup := by decide +kernel
  rw [normals, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_map]
    apply unique.imp_of_mem
    intro a b ha hb ne eq
    obtain ⟨_, _⟩ := rep_range ha
    obtain ⟨_, _⟩ := rep_range hb
    omega
  · apply List.nodup_range.imp
    intro i j ne x hx y hy eq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, _⟩ := rep_range ha
    obtain ⟨_, _⟩ := rep_range hb
    omega

theorem counts :
    normals.length = 762 ∧ normals.Nodup ∧
    subnormals.length = 5 ∧ subnormals.Nodup ∧
    probes.length = 767 ∧ probes.Nodup := by
  have n : normals.length = 762 := by decide +kernel
  have s : subnormals.Nodup := by decide +kernel
  refine ⟨n, normals_nodup, rfl, s, by rw [probes, List.length_append, n]; rfl, ?_⟩
  rw [probes, List.nodup_append]
  refine ⟨normals_nodup, s, ?_⟩
  intro a ha b hb
  have := ((mem_normals a).mp ha).1
  have := ((mem_subnormals b).mp hb).2.1
  omega

end AsIf.LinearProbe
