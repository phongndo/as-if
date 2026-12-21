import AsIf.Optimizations.MidpointStrip

/-!
A kernel-replayable cover of reciprocal-square-root midpoints.
Use M = 2²⁴, x = t/M and the midpoint (2j+1)/(2M). Then the
squared residual at the midpoint is t·(2j+1)²/(4M³) − 1.
The binary32 search spans M/2 ≤ j < M and 1 ≤ x < 4.

Each chunk consumes a little-endian stream of 32-bit words. A nonzero
word certifies an interval with no hard pairs. A zero consumes exactly
one midpoint and one entry of the proposed list. The widths, slopes,
list entries, chunk boundaries and total coverage need no trust in
the program choosing them.
-/

namespace AsIf.MidpointReplay

open MidpointStrip (Hard)

local notation "M" => (2^24 : Nat)
local notation "C" => (4*M^3 : Nat)

/-- Inputs in [1,4) in units of 2⁻²⁴. Spacing doubles at 2. -/
abbrev Compatible (t : Nat) : Prop :=
  M ≤ t ∧ t < 4*M ∧ 2 ∣ t ∧ (2*M ≤ t → 4 ∣ t)

/-- The given list contains exactly the hard pairs on [a,b), once each. -/
structure Covers (E a b : Nat) (hits : List (Nat × Nat)) : Prop where
  range : a ≤ b
  nodup : hits.Nodup
  mem : ∀ j t, (j,t) ∈ hits ↔ a ≤ j ∧ j < b ∧ Compatible t ∧ Hard C E j t

/-- At x = A·2⁻²³ the list test specializes to the integer gap of
`RootError.midpoint_gap_iff` at i = 2j+1. The spacing of A changes at M.
The radii 75 and 150 correspond to E = 300M and E = 600M. -/
theorem Covers.binary32 (radius : Nat) {hits : List (Nat × Nat)}
    (h : Covers (4*radius*M) (2^23) M hits) (A j : Nat) :
    (j,2*A) ∈ hits ↔ 2^23 ≤ j ∧ j < M ∧ 2^23 ≤ A ∧ A < 2*M ∧
      (M ≤ A → 2 ∣ A) ∧
      let v := A*(2*j+1)*(2*j+1)
      (if v < 2^73 then 2^73 - v else v - 2^73) < 2*radius*M := by
  have compat : Compatible (2*A) ↔ 2^23 ≤ A ∧ A < 2*M ∧ (M ≤ A → 2 ∣ A) := by
    unfold Compatible
    omega
  rw [h.mem, compat, MidpointStrip.hard_binary32_iff]
  simp only [and_assoc]

/-- Adjacent chunks compose at their common endpoint. -/
theorem Covers.append {E a b c : Nat} {xs ys : List (Nat × Nat)}
    (left : Covers E a b xs) (right : Covers E b c ys) :
    Covers E a c (xs ++ ys) := by
  refine ⟨Nat.le_trans left.range right.range, ?_, fun j t => ?_⟩
  · rw [List.nodup_append]
    refine ⟨left.nodup, right.nodup, ?_⟩
    rintro ⟨i,s⟩ hi ⟨j,t⟩ hj eq
    have := ((left.mem i s).mp hi).2.1
    have := ((right.mem j t).mp hj).1
    exact (Nat.ne_of_lt (by omega : i < j)) (Prod.mk.inj eq).1
  · rw [List.mem_append, left.mem, right.mem]
    have := left.range
    have := right.range
    constructor
    · rintro (⟨_,_,h⟩ | ⟨_,_,h⟩) <;> exact ⟨by omega, by omega, h⟩
    · rintro ⟨lo,hi,h⟩
      rcases Nat.lt_or_ge j b with lt | ge
      · exact .inl ⟨lo, lt, h⟩
      · exact .inr ⟨ge, hi, h⟩

private def hardTest (E j t : Nat) : Bool :=
  let v := t*(2*j+1)^2
  Nat.blt C (v+E) && Nat.blt v (C+E)

private theorem hardTest_iff (E j t : Nat) : hardTest E j t = true ↔ Hard C E j t := by
  simp only [hardTest, Bool.and_eq_true, Nat.blt_eq, Hard]

/-- Extract a tighter list from a previously checked, wider search. -/
def select (E : Nat) (hits : List (Nat × Nat)) : List (Nat × Nat) :=
  hits.filter fun p => hardTest E p.1 p.2

theorem Covers.shrink {E e a b : Nat} {hits : List (Nat × Nat)}
    (h : Covers E a b hits) (le : e ≤ E) : Covers e a b (select e hits) := by
  refine ⟨h.range, h.nodup.filter _, fun j t => ?_⟩
  rw [select, List.mem_filter, h.mem, hardTest_iff]
  constructor
  · rintro ⟨⟨lo,hi,c,_⟩,gap⟩
    exact ⟨lo,hi,c,gap⟩
  · rintro ⟨lo,hi,c,gap⟩
    refine ⟨⟨lo,hi,c,?_⟩,gap⟩
    unfold Hard at *
    omega

/- Use d = 4 only when even the largest t below 2M and the largest
midpoint of this strip cannot pass the strict lower bound. -/
private def spacing (E b : Nat) : Nat :=
  if (2*M-1)*(2*b-1)^2 + E ≤ C then 4 else 2

private theorem spacing_dvd {E b j t : Nat} (hi : j < b) (c : Compatible t)
    (gap : Hard C E j t) : spacing E b ∣ t := by
  unfold spacing
  split
  next small =>
    apply c.2.2.2
    apply Nat.le_of_not_lt
    intro lt
    have h : t*(2*j+1)^2 ≤ (2*M-1)*(2*b-1)^2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right h E) small) gap.1
  · exact c.2.2.1

private def strip (E a b w : Nat) : Bool :=
  let p := w / 4096 % 1024
  let q := w / 4194304
  let d := spacing E b
  let k := p*a + q*(C-E) / (d*(2*a+1)^2)
  MidpointStrip.check C E d a b p q k

private theorem strip_sound {E a b w : Nat} (ab : a ≤ b)
    (ok : strip E a b w = true) : Covers E a b [] := by
  refine ⟨ab, by simp, fun j t => ?_⟩
  simp only [List.not_mem_nil, false_iff]
  rintro ⟨lo,hi,c,gap⟩
  exact MidpointStrip.sound ok lo hi (spacing_dvd hi c gap) gap

/- A zero word consumes a genuine hard pair. The gap window is at most
one step wide, so division at its strict upper edge recovers every hit. -/
private def point (E a j t : Nat) : Bool :=
  decide (j = a ∧ 2*E ≤ (2*a+1)^2 ∧ t = (C+E-1)/(2*a+1)^2 ∧ Compatible t) &&
    hardTest E j t

private theorem unique {E j t : Nat} (width : 2*E ≤ (2*j+1)^2)
    (gap : Hard C E j t) : t = (C+E-1)/(2*j+1)^2 := by
  unfold Hard at gap
  symm
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul t]
    omega

private theorem point_sound {E a j t : Nat} (ok : point E a j t = true) :
    Covers E a (a+1) [(j,t)] := by
  simp only [point, Bool.and_eq_true, decide_eq_true_eq, hardTest_iff] at ok
  obtain ⟨⟨eq,width,div,c⟩,gap⟩ := ok
  subst j
  refine ⟨Nat.le_succ _, by simp, fun i s => ?_⟩
  rw [List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _, c, gap⟩
  · rintro ⟨lo,hi,_,hard⟩
    have : i = a := by omega
    subst i
    exact ⟨rfl, (unique width hard).trans div.symm⟩

/-- Check exactly n words, including leading zero words at the high end.
A nonzero word encodes (q · 2²² + p · 2¹² + length − 1). Both the
packed stream and the proposed hit list must be exhausted at b. -/
def check (E a b n packed : Nat) (hits : List (Nat × Nat)) : Bool :=
  match n with
  | 0 => packed == 0 && a == b && hits.isEmpty
  | n+1 =>
    let w := packed % 2^32
    if w = 0 then
      match hits with
      | [] => false
      | (j,t)::rest => point E a j t && check E (a+1) b n (packed/2^32) rest
    else
      let c := a + w%4096 + 1
      strip E a c w && check E c b n (packed/2^32) hits

/-- Accepted chunks give an exact list. No restriction is needed on E,
the proposed endpoints or the encoding of the candidate words. -/
theorem sound {E a b : Nat} {hits : List (Nat × Nat)} (n packed : Nat)
    (ok : check E a b n packed hits = true) : Covers E a b hits := by
  induction n generalizing a packed hits with
  | zero =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ok
    obtain ⟨⟨_,rfl⟩,rfl⟩ := ok
    refine ⟨Nat.le_refl _, by simp, fun j t => ?_⟩
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨_,_,_⟩
    omega
  | succ n ih =>
    simp only [check] at ok
    split at ok
    · cases hits with
      | nil => contradiction
      | cons pair rest =>
        obtain ⟨j,t⟩ := pair
        simp only [Bool.and_eq_true] at ok
        exact (point_sound ok.1).append (ih _ ok.2)
    · simp only [Bool.and_eq_true] at ok
      exact (strip_sound (by omega) ok.1).append (ih _ ok.2)

/- On this singleton p = q = 1 succeeds with d = 4, but the hard
input is 2 modulo 4. The replay must use d = 2 and reject the strip. -/
example : MidpointStrip.check C (600*M) 4 12143477 12143478 1 1 20149439 = true := by
  decide +kernel
example : check (600*M) 12143477 12143478 1 0x00401000 [] = false := by decide +kernel
example : Covers (600*M) 12143477 12143478 [(12143477,32023850)] :=
  sound 1 0 (by decide +kernel)

end AsIf.MidpointReplay
