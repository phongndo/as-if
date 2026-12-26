import AsIf.Semantics.Frozen
import AsIf.Optimizations.RootBits
import AsIf.Optimizations.DivideDifference

/-!
# Source answers that rule out split reads

The reflection check evaluates a corrupted target at two different choices
of a frozen operand. Here we exclude its answer for the entire source
domain. For a quotient with a split sign and magnitude the last example
needs a restricted domain. The unrestricted one is closed under this splice.
-/

namespace AsIf.Observation.Frozen

open Division

private abbrev F := Format.binary32
private abbrev W := BitVec 32

/-- Ordered ≤ against −1. This also fails for invalid roots. -/
theorem root_never :
    ¬source (.undef : Input W) (.fixed 0xbf800000)
      (fun x y _ => Relation.test 5 (RootCompare.source F x.toNat y.toNat)) true := by
  rintro (h | ⟨⟨x,y,z⟩,⟨_,hy,_⟩,eq⟩)
  · simp at h
  change y = 0xbf800000 at hy
  subst y
  change Relation.test 5 (RootCompare.source F x.toNat (0xbf800000#32).toNat) = true at eq
  have neg : F.classify (0xbf800000#32).toNat = .negative := by decide +kernel
  unfold RootCompare.source at eq
  rw [neg] at eq
  cases hx : F.classify x.toNat <;> rw [hx] at eq <;> exact Bool.false_ne_true eq

/-- With +0 in the numerator no denominator can make the quotient exceed
a positive normal threshold. The denominator can be zero, infinite or NaN. -/
theorem zero_never {f : Format} {nan c d : Nat}
    (normal : f.n ≤ c) (finite : c < f.inf) (hn : f.inf < nan % f.sign)
    (bound : d < 2*f.sign) :
    compare f 2 (divide f nan 0 d) c = false := by
  obtain ⟨t,b,hb,rfl⟩ := Format.words bound
  rw [compare_gt]
  change gt f (divide f nan (f.pack false 0) (f.pack t b)) c = false
  rw [Division.source normal finite hn _ _ (Nat.lt_trans f.pos f.room) hb]
  simp [above, Grid.value, Nat.ne_of_lt f.pos]

/-- In `+0 / (y - +0) > 1/2` every legal y fails. Both source reads of
the numerator are fixed, even when y is completely unrestricted. -/
theorem difference_never :
    ¬source (.fixed (0 : W)) .undef
      (fun x y z => reference F 2 false
        (divide F 0x7fc00000 x.toNat (NMS.IoU.sub F 0x7fc00000 y.toNat z.toNat))
        0x3f000000) true := by
  rintro (h | ⟨⟨x,y,z⟩,⟨hx,_,hz⟩,eq⟩)
  · simp at h
  change x = 0 at hx
  change z = 0 at hz
  subst x z
  change compare F 2 (divide F 0x7fc00000 0 (NMS.IoU.sub F 0x7fc00000 y.toNat 0))
    0x3f000000 = true at eq
  have bound : NMS.IoU.sub F 0x7fc00000 y.toNat 0 < 2*F.sign :=
    Fused.write_bound (by decide) _ _
  rw [zero_never (by decide) (by decide) (by decide) bound] at eq
  contradiction

/-- Each of −1 and +∞ makes `1/y > 0.3f` false. Mixing their fields
can give +1. The two-element domain is essential to this counterexample. -/
theorem residual_never :
    ¬answers False (fun y : W => y = 0xbf800000 ∨ y = 0x7f800000)
      (fun y => reference F 2 false (divide F 0x7fc00000 0x3f800000 y.toNat)
        0x3e99999a) true := by
  rintro (h | ⟨y,h,eq⟩)
  · exact h
  rcases h with rfl | rfl <;> revert eq <;> decide +kernel

end AsIf.Observation.Frozen
