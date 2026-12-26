import AsIf.Optimizations.SoftmaxReciprocalCuts

/-!
A reduction can ask for all maximizing positions, the first one or any
other function of the mask. Compare division with reciprocal multiplication
on an arbitrary common weight row. No ordering or accuracy of the weights
is needed. All division and multiplication here are nearest-even binary32
with gradual underflow. Device observations need an independent comparison.
-/

namespace AsIf.SoftmaxArgmax.Mask

open MathCore EFT.Lane Observation

variable {ws : List W} {a d r : W}

/-- Unsigned codes enforce a clear sign bit, even for zero. -/
structure Weights (ws : List W) : Prop where
  peak : one ∈ ws
  small : ∀ a ∈ ws, a.toNat ≤ one.toNat

def maxima (ys : List W) := ys.map fun x => ys.all fun y => !(flt x y)

def firstSet (bits : List Bool) := bits.findIdx id

theorem firstSet_maxima (ys : List W) : firstSet (maxima ys) = first ys := by
  rw [firstSet, maxima, List.findIdx_map]
  rfl

def divide (ws : List W) (d : W) := maxima (ws.map fun a => fdiv a d)

def scale (ws : List W) (r : W) := maxima (ws.map fun a => fmul a r)

def within (j : Nat) (a : W) := decide (one.toNat - j ≤ a.toNat)

private theorem reduce {f : W → W} {top : W} {j : Nat} (weights : Weights ws)
    (hi : top.toNat ≤ one.toNat) (unit : f one = top)
    (spec : ∀ a ∈ ws, (f a).toNat ≤ top.toNat ∧
      (f a = top ↔ one.toNat - j ≤ a.toNat)) :
    maxima (ws.map f) = ws.map (within j) := by
  have mem := List.mem_map.mpr (show ∃ a ∈ ws, f a = top from ⟨one, weights.peak, unit⟩)
  have le : ∀ y ∈ ws.map f, y.toNat ≤ top.toNat := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact (spec a ha).1
  rw [maxima, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, largest mem hi le (List.mem_map_of_mem ha), within,
    decide_eq_true_eq, (spec a ha).2]

theorem direct (h : Weights ws) (hd : Denominator d) :
    divide ws d = ws.map (within (tag d)) :=
  reduce h (peak_le_one hd) rfl fun a ha => normalize hd (h.small a ha)

theorem scaled (h : Weights ws) (lo : 2^21 ≤ r.toNat) (hi : r.toNat ≤ one.toNat) :
    scale ws r = ws.map (within (Reciprocal.tier r)) := by
  have finite := Nat.lt_of_le_of_lt hi (by decide : one.toNat < F.inf)
  exact reduce h hi (Reciprocal.one_mul finite) fun a ha =>
    ⟨Reciprocal.bound (h.small a ha) finite, Reciprocal.tied_iff (h.small a ha) lo finite⟩

/-- For every observer of the mask this is an exact test for whether
the denominator can be ignored. The possible denominators are external,
independent of the weights. Both witnesses give the same peak word. -/
theorem guard {α : Type} [DecidableEq α] (observe : List Bool → α) (h : Weights ws) :
    let wide := observe (ws.map (within 1))
    let narrow := observe (ws.map (within 0))
    Exact (fun d => Denominator d ∧ d.toNat ≤ cap) (fun d => observe (divide ws d))
      (if wide = narrow then some wide else none) := by
  apply exact_two
  · intro t valid
    rw [direct h valid.1, short_tag (Nat.le_trans valid.2 (by decide : cap ≤ 0x7e800000))]
    cases fdiv prevOne t == fdiv one t <;> simp
  · have valid : Denominator 0x403ffffe ∧ (0x403ffffe : W).toNat ≤ cap := by
      unfold Denominator
      decide +kernel
    exact ⟨_, valid, by rw [direct h valid.1, show tag 0x403ffffe = 1 by decide +kernel]⟩
  · have valid : Denominator 0x403fffff ∧ (0x403fffff : W).toNat ≤ cap := by
      unfold Denominator
      decide +kernel
    exact ⟨_, valid, by rw [direct h valid.1, show tag 0x403fffff = 0 by decide +kernel]⟩

private theorem zero (ha : a.toNat ≤ one.toNat) : within 0 a = (a == one) := by
  apply Bool.eq_iff_iff.mpr
  rw [within, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
  omega

private theorem step (ha : a.toNat ≤ one.toNat) :
    within 1 a = (a == one || a == prevOne) := by
  apply Bool.eq_iff_iff.mpr
  rw [within, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    ← BitVec.toNat_inj, ← BitVec.toNat_inj (x := a) (y := prevOne)]
  have : prevOne.toNat + 1 = one.toNat := by decide
  omega

theorem scale_normal (h : Weights ws) (lo : F.n < r.toNat) (hi : r.toNat ≤ one.toNat) :
    scale ws r = ws.map (· == one) := by
  rw [scaled h (Nat.le_trans (by decide : 2^21 ≤ F.n) (Nat.le_of_lt lo)) hi,
    Reciprocal.tier, Nat.div_eq_of_lt lo]
  exact List.map_congr_left fun a ha => zero (h.small a ha)

theorem direct_normal (h : Weights ws) (hd : Denominator d) (normal : d.toNat ≤ 0x7e800000) :
    divide ws d = ws.map fun a => a == one || (useWide d && a == prevOne) := by
  rw [direct h hd, short_tag normal]
  apply List.map_congr_left
  intro a ha
  unfold useWide
  cases fdiv prevOne d == fdiv one d
  · simpa using zero (h.small a ha)
  · simpa using step (h.small a ha)

/-- Any predecessor matters to the mask. The multiplier can come from
a different reduction tree. -/
theorem change_mask (h : Weights ws) (hd : Denominator d) (normal : d.toNat ≤ 0x7e800000)
    (lo : F.n < r.toNat) (hi : r.toNat ≤ one.toNat) :
    divide ws d ≠ scale ws r ↔ useWide d ∧ prevOne ∈ ws := by
  rw [direct_normal h hd normal, scale_normal h lo hi, ne_eq, List.map_inj_left]
  constructor
  · intro different
    cases e : useWide d
    · exact False.elim (different (by simp [e]))
    · refine ⟨rfl, ?_⟩
      apply Classical.byContradiction
      intro absent
      exact different fun a ha => by
        have ne : a ≠ prevOne := fun eq => absent (eq ▸ ha)
        rw [beq_eq_false_iff_ne.mpr ne, Bool.and_false, Bool.or_false]
  · rintro ⟨yes,mem⟩ same
    have wrong := same prevOne mem
    simp [yes] at wrong

private theorem first_or (xs : List W) (p q : W → Bool) :
    xs.findIdx (fun x => p x || q x) = min (xs.findIdx p) (xs.findIdx q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.findIdx_cons, List.findIdx_cons, List.findIdx_cons, ih]
    cases p a <;> cases q a <;> simp only [Bool.false_or, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A predecessor matters to first-index selection only if it precedes
every unit weight. A missing predecessor has index `ws.length`. -/
theorem change_index (h : Weights ws) (hd : Denominator d) (normal : d.toNat ≤ 0x7e800000)
    (lo : F.n < r.toNat) (hi : r.toNat ≤ one.toNat) :
    firstSet (divide ws d) ≠ firstSet (scale ws r) ↔
      useWide d ∧ ws.findIdx (· == prevOne) < ws.findIdx (· == one) := by
  rw [direct_normal h hd normal, scale_normal h lo hi, firstSet, firstSet,
    List.findIdx_map, List.findIdx_map]
  cases e : useWide d
  · simp
  · simp only [Bool.true_and, Function.comp_def, id_eq, true_and]
    rw [first_or]
    omega

end AsIf.SoftmaxArgmax.Mask
