import AsIf.Optimizations.AcoshCompare

/-!
Cut lemmas for a total nonincreasing function, such as erfc.

The function is an arbitrary map on order keys that satisfies the stated
interface. The caller supplies the least key that meets the
threshold. Nothing here defines erfc.
-/

namespace AsIf.ErfcCompare

open AsIf.TanhErfCompare

/-- A nonincreasing function on `[0, maxOrd]` with end values `hiVal` and
`loVal`. -/
structure AntitoneTotal (f : Nat → Nat) (loVal hiVal : Nat) where
  anti : ∀ x1 x2, x1 ≤ maxOrd → x2 ≤ maxOrd → x1 ≤ x2 → f x2 ≤ f x1
  at_lo : f 0 = hiVal
  at_hi : f maxOrd = loVal

theorem antitone_bounds {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (x : Nat) (hx : x ≤ maxOrd) :
    loVal ≤ f x ∧ f x ≤ hiVal := by
  have h1 := atf.anti x maxOrd hx (Nat.le_refl _) hx
  have h2 := atf.anti 0 x (Nat.zero_le _) hx (Nat.zero_le _)
  rw [atf.at_hi] at h1
  rw [atf.at_lo] at h2
  exact ⟨h1, h2⟩

/-- If `k` is the least key with `f k ≤ c`, then `f x ≤ c` is `k ≤ x`. -/
theorem antitone_le_iff_ge_cut {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (c k : Nat)
    (hk : k ≤ maxOrd) (hfk : f k ≤ c)
    (hprev : ∀ x < k, c < f x) (x : Nat) (hx : x ≤ maxOrd) :
    f x ≤ c ↔ k ≤ x := by
  constructor
  · intro hfx
    match Nat.lt_or_ge x k with
    | Or.inl hlt => have := hprev x hlt; omega
    | Or.inr hge => exact hge
  · intro hkx
    have hanti := atf.anti k x hk hx hkx
    omega

/-- If `k` is the least key with `f k < c`, then `f x < c` is `k ≤ x`. -/
theorem antitone_lt_iff_ge_cut {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (c k : Nat)
    (hk : k ≤ maxOrd) (hfk : f k < c)
    (hprev : ∀ x < k, c ≤ f x) (x : Nat) (hx : x ≤ maxOrd) :
    f x < c ↔ k ≤ x := by
  constructor
  · intro hfx
    match Nat.lt_or_ge x k with
    | Or.inl hlt => have := hprev x hlt; omega
    | Or.inr hge => exact hge
  · intro hkx
    have hanti := atf.anti k x hk hx hkx
    omega

/-- No result lies outside the end values. -/
theorem antitone_out_of_range_false {f : Nat → Nat} {loVal hiVal : Nat}
    (atf : AntitoneTotal f loVal hiVal) (x : Nat) (hx : x ≤ maxOrd) :
    ¬ (f x < loVal) ∧ ¬ (hiVal < f x) := by
  have ⟨h1, h2⟩ := antitone_bounds atf x hx
  omega

end AsIf.ErfcCompare
