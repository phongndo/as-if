import AsIf.Optimizations.NVScale

/-!
Minimum number of nonzero elementary products for a reduction order
difference in NVFP4 × Q8_0. Inputs are paired after decoding. One E2M1
nibble and a signed integer in [-127,127] share an unsigned finite E4M3FN
weight scale (codes 0..126) and a nonnegative finite binary16 activation
scale (including +0 and subnormals). Integer values count units of 2⁻¹⁴⁹.

The output is the nearest-even binary32 word before tensor-wide scaling,
using +0 for exact zero. Each group performs one FMA from an exact integer
dot and the NVScale product. Internal nodes may also add two binary32
accumulators. Packing, quantization, instruction selection, flags and traps
are outside the model.
-/

namespace AsIf.Optimizations.NVMinimal
open Format Grid IEEE754 NVBlock NVScale FP8MXFP4

set_option exponentiation.threshold 512

structure Lane where
  nibble : Nibble
  q : Int
  valid : q.natAbs ≤ 127
  deriving DecidableEq

def Lane.raw (l : Lane) : Int := mxfp4Int2 l.nibble.val * l.q

structure Term where
  s : Scale
  d : Half
  lane : Lane
  deriving DecidableEq

/-- The factor 1/2 for the E2M1 half units is in `productUnits`. -/
def Term.units (t : Term) : Int := t.lane.raw * ↑(productUnits t.s t.d)

theorem Term.decoded (t : Term) :
    t.units = mxfp4Int2 t.lane.nibble.val * t.lane.q * e4m3Int512 t.s.val *
      ↑(value binary16.n t.d.val) * 2^115 := by
  simp [units, Lane.raw, productUnits, scale_grid, Int.mul_assoc]

/-- Extract the powers of two in the nibble before counting significant
bits. The residual coefficient is at most 3 even when the payload is 12. -/
theorem Term.factor (t : Term) :
    ∃ m e : Nat, t.units.natAbs = m * 2^e ∧ m < 2^24 ∧ e ≤ 161 := by
  have nib : ∀ n : Nibble, ∃ a k : Fin 4,
      (mxfp4Int2 n.val).natAbs = a.val * 2^k.val ∧ (a.val = 0 ∨ a.val % 2 = 1) := by decide +kernel
  obtain ⟨a, k, ha, _⟩ := nib t.lane.nibble
  have hs : Dyadic.mant 8 t.s.val ≤ 15 := by
    unfold Dyadic.mant
    split <;> omega
  have hd : Dyadic.mant binary16.n t.d.val ≤ 2047 := by
    change (if t.d.val / 1024 = 0 then 0 else 1024) + t.d.val % 1024 ≤ 2047
    split <;> omega
  refine ⟨a.val * t.lane.q.natAbs * (Dyadic.mant 8 t.s.val * Dyadic.mant binary16.n t.d.val),
    k.val + Dyadic.shift 8 t.s.val + Dyadic.shift binary16.n t.d.val + 115, ?_, ?_, ?_⟩
  · simp only [units, Lane.raw, productUnits, Int.natAbs_mul, Int.natAbs_natCast, ha,
      Dyadic.fields, Nat.pow_add]
    ac_rfl
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (show a.val ≤ 3 by omega)
      t.lane.valid) (Nat.mul_le_mul hs hd)) (by decide)
  · have h : t.d.val < 0x7c00 := t.d.isLt
    change k.val + (t.s.val / 8 - 1) + (t.d.val / 1024 - 1) + 115 ≤ 161
    omega

theorem Term.bound (t : Term) : t.units.natAbs ≤ 2^185 := by
  obtain ⟨m, e, eq, hm, he⟩ := t.factor
  rw [eq]
  change m * 2^e ≤ 2^24 * 2^161
  exact Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right Nat.zero_lt_two he)

/-- A finite exact magnitude code exists for every elementary product. -/
theorem Term.representable (t : Term) :
    ∃ k < binary32.inf, value binary32.n k = t.units.natAbs := by
  obtain ⟨m, e, eq, hm, _⟩ := t.factor
  have hi := t.bound
  rw [eq] at hi ⊢
  exact EFT.exists_code_of_mant binary32 hm (Nat.le_trans hi (by decide))

/-- Round once to nearest, ties to even. Zero has the positive encoding. -/
def word (v : Int) : Nat :=
  binary32.pack (decide (v < 0)) (round binary32 1 v.natAbs)

private abbrev F := binary32
private abbrev D := (2^binary32.q : Nat)

/-- Read the signed grid value after rounding. Used only for finite words. -/
def rn (v : Int) := EFT.signedVal binary32 (word v)

private theorem mag_bound (v : Int) : round F 1 v.natAbs ≤ F.inf :=
  (round_correct F (by decide) _).1

theorem rn_eq (v : Int) : rn v =
    if v < 0 then -↑(value F.n (round F 1 v.natAbs)) else ↑(value F.n (round F 1 v.natAbs)) := by
  rw [rn, word, EFT.signedVal_pack F _ (Nat.lt_of_le_of_lt (mag_bound v) F.room)]
  simp

theorem rn_exact {v : Int} (rep : ∃ k < F.inf, value F.n k = v.natAbs) :
    rn v = v := by
  obtain ⟨k, fin, eq⟩ := rep
  have pt := round_exact F (by decide : 0 < 1) (Nat.le_of_lt fin)
  rw [Nat.one_mul, eq] at pt
  rw [rn_eq, pt, eq]
  split <;> omega

theorem Term.exact (t : Term) : rn t.units = t.units := rn_exact t.representable

private theorem rn_zero : rn 0 = 0 := rn_exact ⟨0, by decide, rfl⟩

private theorem rn_sign (v : Int) : decide (rn v < 0) = decide (v < 0) := by
  rw [rn_eq]
  by_cases h : v < 0
  · have mag := round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left 1 (show value F.n 1 ≤ v.natAbs from show 1 ≤ v.natAbs by omega))
    have pt := round_exact F (by decide : 0 < 1) (by decide : 1 ≤ F.inf)
    rw [Nat.one_mul] at pt
    rw [pt] at mag
    have pos := monotone F.nt mag
    change 1 ≤ value F.n (round F 1 v.natAbs) at pos
    rw [ite_eq_left h, decide_eq_true h, decide_eq_true (by omega)]
  · simp [h]

theorem word_rn (v : Int) : word (rn v) = word v := by
  have mag : (rn v).natAbs = value F.n (round F 1 v.natAbs) := by
    rw [rn_eq]
    split <;> simp
  have eq := round_exact F (by decide : 0 < 1) (mag_bound v)
  rw [Nat.one_mul] at eq
  rw [word, rn_sign, mag, eq]
  rfl

theorem read_word {v : Int} (hi : v.natAbs ≤ value F.n F.last) :
    Fused.read F (word v) = .finite (rn v) (decide (rn v < 0)) := by
  have le := round_mono F (by decide : 0 < 1) (by decide : 0 < 1) (Nat.mul_le_mul_left 1 hi)
  have pt := round_exact F (by decide : 0 < 1) (by decide : F.last ≤ F.inf)
  rw [Nat.one_mul] at pt
  rw [pt] at le
  have fin : round F 1 v.natAbs < F.inf := Nat.lt_of_le_of_lt le (by decide)
  have hs := Nat.lt_trans fin F.room
  rw [rn_sign, rn, word, Fused.read_pack _ hs, EFT.signedVal_pack F _ hs,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt fin)), ite_eq_right (Nat.ne_of_lt fin)]

theorem Term.read (t : Term) :
    Fused.read binary32 (word t.units) = .finite t.units (decide (t.units < 0)) := by
  rw [read_word (Nat.le_trans t.bound (by decide)), t.exact]

/-! ## Binary32 addition and fused groups -/

theorem write_word (nan : Nat) (v : Int) (s : Bool) (zero : v = 0 → s = false) :
    writeMode F .rn nan (.finite (v * ↑D) s) = word v := by
  have dp : (0 : Int) < ↑D := by decide
  have neg : Fused.negative (v * ↑D) s = decide (v < 0) := by
    have h : v * ↑D < 0 ↔ v < 0 := by
      simpa only [Int.zero_mul] using Int.mul_lt_mul_right (b := v) (c := 0) dp
    by_cases z : v = 0
    · simp [Fused.negative, z, zero z]
    · simp only [Fused.negative, h, Int.mul_ne_zero z (Int.ne_of_gt dp), decide_false,
        Bool.false_and, Bool.or_false]
  have ratio : round F D (v.natAbs * D) = round F 1 v.natAbs := by
    apply Nat.le_antisymm
    · exact round_mono F (Nat.two_pow_pos _) (by decide) (by simp [Nat.mul_comm])
    · exact round_mono F (by decide) (Nat.two_pow_pos _) (by simp [Nat.mul_comm])
  simp only [writeMode, neg, Int.natAbs_mul, Int.natAbs_natCast, roundMag_rn, ratio, word]

theorem add_word (nan : Nat) {x y : Int}
    (hx : x.natAbs ≤ value F.n F.last) (hy : y.natAbs ≤ value F.n F.last) :
    fadd F .rn nan (word x) (word y) = word (rn x + rn y) := by
  rw [fadd, read_word hx, read_word hy, addExact, Fused.Exact.scale]
  apply write_word
  simp [Fused.negative]
  omega

def total (ts : List Term) : Int := (ts.map Term.units).sum

/-- Each FMA may consume a dot over up to sixteen lanes with shared scales.
A singleton covers an individual multiplication with a zero accumulator. -/
structure Group where
  s : Scale
  d : Half
  lanes : List Lane
  width : lanes.length ≤ 16

def Group.terms (g : Group) := g.lanes.map (Term.mk g.s g.d)

def Group.raw (g : Group) := (g.lanes.map Lane.raw).sum

theorem Group.sum (g : Group) : total g.terms = g.raw * ↑(productUnits g.s g.d) := by
  unfold total terms raw
  induction g.lanes with
  | nil => simp
  | cons l ls ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih,
      List.map_cons, List.sum_cons, Int.add_mul]; rfl

theorem Group.raw_bound (g : Group) : g.raw.natAbs ≤ g.lanes.length * (12 * 127) := by
  have bound (ls : List Lane) : (ls.map Lane.raw).sum.natAbs ≤ ls.length * (12 * 127) := by
    induction ls with
    | nil => decide
    | cons l ls ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      have h := mxfp4_int2_bound l.nibble.val
      apply Nat.le_trans (Int.natAbs_add_le ..)
      rw [Lane.raw, Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul (by omega) l.valid) ih
  exact bound g.lanes

theorem Group.bound (g : Group) : g.raw.natAbs ≤ 24384 :=
  Nat.le_trans g.raw_bound (Nat.mul_le_mul_right _ g.width)

/-- The maximal raw dot, E4M3FN scale and binary16 scale already suffice
for a strict bound of 2³⁹ in real units. -/
theorem Group.grid (g : Group) :
    (2 : Int)^115 ∣ total g.terms ∧ (total g.terms).natAbs < 2^188 := by
  rw [g.sum, productUnits]
  constructor
  · rw [Int.natCast_mul, Int.natCast_pow]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_left ..)
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hs := monotone (n := 8) (by decide) (show g.s.val ≤ 126 by omega)
    have hd := monotone binary16.nt (Nat.le_sub_one_of_lt g.d.isLt)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul g.bound
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hd))) (by decide)

theorem Group.read_integer (g : Group) :
    Fused.read F (word (g.raw * ↑D)) = .finite (g.raw * ↑D) (decide (g.raw * ↑D < 0)) := by
  have hi : g.raw.natAbs * D ≤ value F.n F.last :=
    Nat.le_trans (Nat.mul_le_mul_right _ g.bound) (by decide)
  have mag : (g.raw * ↑D).natAbs = g.raw.natAbs * D := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have rep : rn (g.raw * ↑D) = g.raw * ↑D := by
    apply rn_exact
    rw [mag]
    exact EFT.exists_code_of_mant F (Nat.lt_of_le_of_lt g.bound (by decide)) hi
  rw [read_word (by rw [mag]; exact hi), rep]

/-- Convert the integer directly and fuse its multiplication by the scale
with addition to the accumulator. -/
def Group.step (g : Group) (nan acc : Nat) : Nat :=
  fma binary32 .rn nan (word (g.raw * ↑(2^binary32.q : Nat)))
    (product .rn .rn nan g.s g.d) acc

/-- The factor can use any encoding path whose decoded value is known. -/
theorem Group.step_factor (g : Group) (nan : Nat) {v : Int} {p u : Nat}
    (hv : v.natAbs ≤ value binary32.n binary32.last)
    (hp : Fused.read binary32 p = .finite (↑u) false) :
    fma binary32 .rn nan (word (g.raw * ↑(2^binary32.q : Nat))) p (word v) =
      word (g.raw * ↑u + rn v) := by
  simp only [fma, Bool.false_eq_true, ↓reduceIte, g.read_integer,
    hp, read_word hv, Fused.Exact.mul, Fused.Exact.scale, addExact]
  rw [Int.mul_right_comm g.raw, ← Int.add_mul]
  apply write_word
  intro h
  have scaled := congrArg (· * (2^binary32.q : Int)) h
  rw [Int.add_mul, Int.zero_mul] at scaled
  simp [Fused.negative]
  have nz : rn v * 2^binary32.q = 0 → rn v = 0 :=
    fun h => (Int.mul_eq_zero.mp h).resolve_right (by decide)
  omega

/-- The FMA rounds the sum of the exact elementary products in this group
plus the incoming accumulator once. This also holds for dense groups. -/
theorem Group.step_word (g : Group) (nan : Nat) {v : Int}
    (hv : v.natAbs ≤ value binary32.n binary32.last) :
    g.step nan (word v) = word (total g.terms + rn v) := by
  rw [step, g.sum]
  exact g.step_factor nan hv (exact_product .rn .rn nan g.s g.d).read

/-! ## Arbitrary additive reduction orders -/

/-- Count nonzero elementary products, before any grouped dot or cancellation. -/
def support (ts : List Term) := (ts.filter (fun t => t.units != 0)).length

private theorem support_append (xs ys : List Term) :
    support (xs ++ ys) = support xs + support ys := by simp [support]

private theorem total_append (xs ys : List Term) :
    total (xs ++ ys) = total xs + total ys := by simp [total]

private theorem total_bound (ts : List Term) : (total ts).natAbs ≤ support ts * 2^185 := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    change (t.units + total ts).natAbs ≤ _
    by_cases z : t.units = 0
    · simpa [support, z] using ih
    · have e : support (t :: ts) = support ts + 1 := by simp [support, z]
      rw [e, Nat.succ_mul, Nat.add_comm]
      exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add t.bound ih)

private theorem finite {ts : List Term} (h : support ts ≤ 2) :
    (total ts).natAbs ≤ value F.n F.last :=
  Nat.le_trans (total_bound ts) (Nat.le_trans (Nat.mul_le_mul_right _ h) (by decide))

private theorem total_zero {ts : List Term} (h : support ts = 0) : total ts = 0 := by
  have hi := total_bound ts
  rw [h, Nat.zero_mul] at hi
  omega

private theorem exact_one {ts : List Term} (h : support ts ≤ 1) : rn (total ts) = total ts := by
  induction ts with
  | nil => exact rn_zero
  | cons t ts ih =>
    change rn (t.units + total ts) = t.units + total ts
    by_cases z : t.units = 0
    · rw [z, Int.zero_add]
      exact ih (by simpa [support, z] using h)
    · have e : support (t :: ts) = support ts + 1 := by simp [support, z]
      rw [e] at h
      rw [total_zero (show support ts = 0 by omega), Int.add_zero, t.exact]

/-- At a join, either the two nonzero terms have already met on one
side, or both inputs are exactly representable. The second equality
also allows an unrounded group on the left. -/
private theorem join {xs ys : List Term} (h : support xs + support ys ≤ 2) :
    word (rn (total xs) + rn (total ys)) = word (total xs + total ys) ∧
    word (total xs + rn (total ys)) = word (total xs + total ys) := by
  by_cases x : support xs = 0
  · simp [total_zero x, rn_zero, word_rn]
  by_cases y : support ys = 0
  · simp [total_zero y, rn_zero, word_rn]
  rw [exact_one (show support xs ≤ 1 by omega), exact_one (show support ys ≤ 1 by omega)]
  exact ⟨rfl, rfl⟩

/-- Pure addition trees use individual leaves and optional zeros. A
group may also be fused directly into an existing accumulator. -/
inductive Tree where
  | zero
  | leaf (t : Term)
  | step (g : Group) (acc : Tree)
  | add (a b : Tree)

def Tree.terms : Tree → List Term
  | .zero => []
  | .leaf t => [t]
  | .step g t => g.terms ++ t.terms
  | .add a b => a.terms ++ b.terms

def Tree.run (nan : Nat) : Tree → Nat
  | .zero => 0
  | .leaf t => word t.units
  | .step g t => g.step nan (t.run nan)
  | .add a b => fadd binary32 .rn nan (a.run nan) (b.run nan)

theorem word_zero : word 0 = 0 := by
  have pt := round_exact F (by decide : 0 < 1) (Nat.zero_le F.inf)
  simpa [word, pack, value, F] using pt

theorem Group.from_zero (g : Group) (nan : Nat) :
    g.step nan 0 = word (total g.terms) := by
  have eq := g.step_word nan (v := 0) (by decide)
  rwa [word_zero, rn_zero, Int.add_zero] at eq

/-- Every such tree returns the single nearest-even rounding of the exact
total. A sum of two products need not itself be exactly representable. -/
theorem Tree.sparse (t : Tree) (nan : Nat) (h : support t.terms ≤ 2) :
    t.run nan = word (total t.terms) := by
  induction t with
  | zero => exact word_zero.symm
  | leaf t => simp [run, terms, total]
  | step g t ih =>
    rw [terms, support_append] at h
    have ht : support t.terms ≤ 2 := by omega
    rw [run, ih ht, g.step_word nan (finite ht), (join h).2, terms, total_append]
  | add a b ia ib =>
    rw [terms, support_append] at h
    have ha : support a.terms ≤ 2 := by omega
    have hb : support b.terms ≤ 2 := by omega
    rw [run, ia ha, ib hb, add_word nan (finite ha) (finite hb), (join h).1, terms, total_append]

/-- In particular, the bound also rules out nonfinite results. -/
theorem Tree.sparse_read (t : Tree) (nan : Nat) (h : support t.terms ≤ 2) :
    Fused.read binary32 (t.run nan) =
      .finite (rn (total t.terms)) (decide (rn (total t.terms) < 0)) := by
  rw [t.sparse nan h, read_word (finite h)]

/-- Freedom to choose both the partition and the order, preserving the
multiset of paired terms including duplicates and zero padding. -/
theorem Tree.independent {a b : Tree} (order : a.terms.Perm b.terms)
    (h : support a.terms ≤ 2) (nan₁ nan₂ : Nat) : a.run nan₁ = b.run nan₂ := by
  have count : support a.terms = support b.terms :=
    (order.filter (fun t : Term => t.units != 0)).length_eq
  have eq : total a.terms = total b.terms :=
    (order.map Term.units).foldr_eq' (f := Int.add) (fun _ _ _ _ _ => Int.add_left_comm ..) 0
  rw [a.sparse nan₁ h, b.sparse nan₂ (by omega), eq]

/-! ## A 64-lane witness for both reduction schedules -/

namespace Witness

/-- The paired data of the `tree` case in
`tests/inference/inkling/ggml_probe.py`, after Q8_0 quantization.
Both activation scales are binary16 1. Only lane 0 of each of the
first three 16-lane blocks contributes. -/
def one : Half := ⟨0x3c00, by decide⟩

def scale : Nat → Scale
  | 0 | 2 => 126
  | 1 => 1
  | _ => 0

def zero : Lane := ⟨0, 0, by decide⟩

def first : Nat → Lane
  | 0 => ⟨7, 127, by decide⟩
  | 1 => ⟨1, 1, by decide⟩
  | 2 => ⟨15, 127, by decide⟩
  | _ => zero

def whole (b : Nat) : Group :=
  ⟨scale b, one, first b :: List.replicate 15 zero, by simp⟩

def part (b k : Nat) : Group :=
  ⟨scale b, one, (if k = 0 then first b else zero) :: List.replicate 3 zero, by simp⟩

def armLane (b : Nat) := Tree.step (whole b) .zero

def arm : Tree :=
  .add (.add (armLane 0) (armLane 1)) (.add (armLane 2) (armLane 3))

/-- Slot `i` first sees block `i/4`, then block `i/4 + 2`. -/
def x86Lane (i : Nat) : Tree :=
  .step (part (i / 4 + 2) (i % 4)) (.step (part (i / 4) (i % 4)) .zero)

def x86 : Tree :=
  .add (.add (.add (x86Lane 0) (x86Lane 4)) (.add (x86Lane 2) (x86Lane 6)))
       (.add (.add (x86Lane 1) (x86Lane 5)) (.add (x86Lane 3) (x86Lane 7)))

theorem coverage : arm.terms.length = 64 ∧ arm.terms.Perm x86.terms ∧ support arm.terms = 3 := by
  decide +kernel

theorem nonzero :
    (arm.terms.map Term.units).filter (· != 0) =
      [341376 * 2^149, 2^139, -(341376 * 2^149)] := by
  decide +kernel

theorem once : word (total arm.terms) = 0x3a800000 := by decide +kernel

theorem arm_run (nan : Nat) : arm.run nan = 0 := by
  rw [arm, Tree.run, Tree.sparse _ nan (by decide +kernel), Tree.sparse _ nan (by decide +kernel),
    add_word nan (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem x86_run (nan : Nat) : x86.run nan = 0x3a800000 := by
  rw [x86, Tree.run]
  rw [Tree.run, Tree.run]
  repeat rw [Tree.sparse _ nan (by decide +kernel)]
  repeat rw [add_word nan (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- The same discrepancy with just three elementary products and two
binary additions, without any grouped multiply-adds or padding. -/
theorem triple (nan : Nat) :
    let leaf := fun b => word (Term.mk (scale b) one (first b)).units
    let add := fadd binary32 .rn nan
    add (add (leaf 0) (leaf 1)) (leaf 2) = 0 ∧
      add (add (leaf 0) (leaf 2)) (leaf 1) = 0x3a800000 ∧
      leaf 1 = 0x3a800000 := by
  dsimp only
  repeat rw [add_word nan (by decide +kernel) (by decide +kernel)]
  decide +kernel

end Witness

/-- Two is the sharp universal upper limit on nonzero elementary
products for independence of the grouping and reduction order. -/
theorem threshold (k : Nat) :
    (∀ a b : Tree, a.terms.Perm b.terms → support a.terms ≤ k →
      ∀ nan₁ nan₂ : Nat, a.run nan₁ = b.run nan₂) ↔ k ≤ 2 := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro h
    have eq := all Witness.arm Witness.x86 Witness.coverage.2.1
      (by rw [Witness.coverage.2.2]; omega) 0 0
    rw [Witness.arm_run, Witness.x86_run] at eq
    contradiction
  · intro h a b order count
    exact Tree.independent order (Nat.le_trans count h)

end AsIf.Optimizations.NVMinimal
