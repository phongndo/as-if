import AsIf.MathCore.SeluRuns

/-! The ranges of the sweeps cover the negative inputs, and the table of hard cases is right. -/

namespace AsIf.Selu
open MathCore EFT EFT.Lane Grid Alg Hyp
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000

theorem patches_fit : patches.all patchFits = true := by decide +kernel
theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- The ranges `[lo, hi)` for the scale `g`, in ascending order. -/
def patchEnds (g : Nat) : List Patch := (patches.filter fun r => r.g == g).reverse
def spanEnds (g : Nat) : List Span := (spans.filter fun r => r.g == g).reverse

theorem patches_cover : ((List.range 46).all fun i =>
    covers ((patchEnds (29+i)).map fun r => (r.lo, r.hi)) (-2^24+1) (-2^23+1)) = true := by decide +kernel
theorem spans_cover : ((List.range 10).all fun i =>
    covers ((spanEnds (19+i)).map fun r => (r.lo, r.hi)) (if i = 0 then -0xa00000+1 else -2^24+1) (-2^23+1)) = true := by
  decide +kernel

/-- The patch of an input with `2^-51 ≤ |x| < 1/32`. -/
theorem find_patch {g : Nat} {s : Int} (g1 : 29 ≤ g) (g2 : g ≤ 74) (s1 : -2^24 < s) (s2 : s ≤ -2^23) :
    ∃ r ∈ patches, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp patches_cover (g-29) (List.mem_range.mpr (by omega))
  rw [show 29 + (g-29) = g by omega] at c
  obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c (by omega) (by omega)
  have m := List.mem_filter.mp (List.mem_reverse.mp mem)
  exact ⟨r, m.1, beq_iff_eq.mp m.2, a, b⟩

/-- The span of an input with `1/32 ≤ |x| < 20`. -/
theorem find_span {g : Nat} {s : Int} (g1 : 19 ≤ g) (g2 : g ≤ 28) (s1 : -2^24 < s) (s2 : s ≤ -2^23)
    (low : g = 19 → -0xa00000 < s) : ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have c := List.all_eq_true.mp spans_cover (g-19) (List.mem_range.mpr (by omega))
  rw [show 19 + (g-19) = g by omega] at c
  obtain ⟨r, mem, a, b⟩ := covers_sound (s := s) c (by split <;> omega) (by omega)
  have m := List.mem_filter.mp (List.mem_reverse.mp mem)
  exact ⟨r, m.1, beq_iff_eq.mp m.2, a, b⟩

/-- `y` is the rounded value at the negative normal word `x`. -/
def hardOk (x y : W) : Bool :=
  decide (2^31 ≤ y.toNat) && decide (76*2^23 ≤ x.toNat % 2^31) && decide (x.toNat % 2^31 < 0x41a00000) &&
    ok (150 - x.toNat % 2^31 / 2^23) (-((2^23 + x.toNat % 2^23 : Nat) : Int)) (y.toNat % 2^31)

/-- The table holds one subnormal input. The others are in the range of the sweeps. -/
theorem entries_ok : (hardWords.all fun x => decide (x = 0x80395b45#32) || hardOk x (as_if_seluf_cr x)) = true := by
  decide +kernel

/-- The two inputs that the lines leave out. -/
theorem low_points : as_if_seluf_cr 0x80395b45#32 = 0x8064d6a5#32 ∧ as_if_seluf_cr 0x003591a3#32 = 0x003848ee#32 := by
  decide +kernel

/-- **What a point check proves.** -/
theorem point_sound {g : Nat} {s : Int} {x : W} (hx : wordOf g s = x) (soft : x ∉ hardWords)
    (h : Power.pointOk ok hardWords fast g s = true) : ok g s ((outcome x).toNat % 2^31) = true := by
  unfold Power.pointOk at h
  rw [forceWord_eq, hx, Bool.or_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  exact fast_sound h

end AsIf.Selu
