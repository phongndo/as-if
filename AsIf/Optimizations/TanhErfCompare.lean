import AsIf.Float.IEEE754

/-!
Order keys for binary32 and cut lemmas for monotone functions on them.

The keys `0` to `maxOrd` run from -∞ to +∞ and merge the two zeros. The cut
lemmas hold for any `f` that meets `MonotoneCuts`, whose fields are the cuts
themselves. Nothing here defines tanh or erf, so using a lemma for either one
needs its cuts from elsewhere.
-/

namespace AsIf.TanhErfCompare

def zeroOrd : Nat := 0x7f800000
def maxOrd  : Nat := 0xff000000

/-- Binary32 pattern of an order key: `0` is -∞, `zeroOrd` is +0 and `maxOrd` is +∞. -/
def ordToBits (ord : Nat) : Nat :=
  if ord < zeroOrd then 0xff800000 - ord else ord - zeroOrd

theorem ordToBits_lt_2_32 (ord : Nat) (h : ord ≤ maxOrd) :
    ordToBits ord < 2 ^ 32 := by
  unfold ordToBits zeroOrd maxOrd at *
  split <;> omega

theorem ordToBits_not_nan (ord : Nat) (h : ord ≤ maxOrd) :
    ordToBits ord % 0x80000000 ≤ 0x7f800000 := by
  unfold ordToBits zeroOrd maxOrd at *
  split <;> omega

theorem ordToBits_injective (a b : Nat) (ha : a ≤ maxOrd) (hb : b ≤ maxOrd)
    (heq : ordToBits a = ordToBits b) : a = b := by
  unfold ordToBits zeroOrd maxOrd at *
  split at heq <;> split at heq <;> omega

/-! ### Cuts -/

/-- The largest key below `C` and the largest key at most `C`, if any. The
fields assume the equivalences, which hold for a nondecreasing `f`. -/
structure MonotoneCuts (f : Nat → Nat) (M C : Nat) where
  strictCut : Option Nat
  inclCut   : Option Nat
  strict_spec : ∀ x ≤ M, f x < C ↔ ∃ k, strictCut = some k ∧ x ≤ k
  incl_spec   : ∀ x ≤ M, f x ≤ C ↔ ∃ k, inclCut = some k ∧ x ≤ k

theorem monotone_cut_lt_iff {f : Nat → Nat} {M C : Nat} (mc : MonotoneCuts f M C)
    (x : Nat) (hx : x ≤ M) :
    f x < C ↔ match mc.strictCut with | none => False | some k => x ≤ k := by
  rw [mc.strict_spec x hx]
  cases mc.strictCut <;> simp

theorem monotone_cut_le_iff {f : Nat → Nat} {M C : Nat} (mc : MonotoneCuts f M C)
    (x : Nat) (hx : x ≤ M) :
    f x ≤ C ↔ match mc.inclCut with | none => False | some k => x ≤ k := by
  rw [mc.incl_spec x hx]
  cases mc.inclCut <;> simp

theorem monotone_cut_gt_iff {f : Nat → Nat} {M C : Nat} (mc : MonotoneCuts f M C)
    (x : Nat) (hx : x ≤ M) :
    C < f x ↔ match mc.inclCut with | none => True | some k => k < x := by
  have hle := monotone_cut_le_iff mc x hx
  cases hc : mc.inclCut with
  | none =>
    rw [hc] at hle
    constructor
    · intro _; trivial
    · intro _
      have hnot : ¬(f x ≤ C) := fun h => hle.mp h
      omega
  | some k =>
    rw [hc] at hle
    omega

theorem monotone_cut_ge_iff {f : Nat → Nat} {M C : Nat} (mc : MonotoneCuts f M C)
    (x : Nat) (hx : x ≤ M) :
    C ≤ f x ↔ match mc.strictCut with | none => True | some k => k < x := by
  have hlt := monotone_cut_lt_iff mc x hx
  cases hc : mc.strictCut with
  | none =>
    rw [hc] at hlt
    constructor
    · intro _; trivial
    · intro _
      have hnot : ¬(f x < C) := fun h => hlt.mp h
      omega
  | some k =>
    rw [hc] at hlt
    omega

theorem monotone_cut_eq_iff {f : Nat → Nat} {M C : Nat} (mc : MonotoneCuts f M C)
    (x : Nat) (hx : x ≤ M) :
    f x = C ↔
      (match mc.strictCut with | none => True | some ks => ks < x) ∧
      (match mc.inclCut with | none => False | some ki => x ≤ ki) := by
  have hge := monotone_cut_ge_iff mc x hx
  have hle := monotone_cut_le_iff mc x hx
  constructor
  · intro heq
    exact ⟨hge.mp (by omega), hle.mp (by omega)⟩
  · intro ⟨h1, h2⟩
    have h1' := hge.mpr h1
    have h2' := hle.mpr h2
    omega

/-! ### Saturation -/

/-- If `f` reaches `C` at a key `sat < M` and stays there, `f x = C` selects
`sat ≤ x`, not only the endpoint `M`. -/
theorem saturation_plateau_eq_iff {f : Nat → Nat} {M C sat : Nat}
    (hsat : 0 < sat) (hsatM : sat < M)
    (mc : MonotoneCuts f M C)
    (hs : mc.strictCut = some (sat - 1))
    (hi : mc.inclCut = some M) :
    (∀ x ≤ M, f x = C ↔ sat ≤ x) ∧ (f sat = C ∧ sat ≠ M) := by
  have hiff : ∀ x ≤ M, f x = C ↔ sat ≤ x := by
    intro x hx
    rw [monotone_cut_eq_iff mc x hx, hs, hi]
    omega
  exact ⟨hiff, (hiff sat (by omega)).mpr (Nat.le_refl sat), by omega⟩

end AsIf.TanhErfCompare
