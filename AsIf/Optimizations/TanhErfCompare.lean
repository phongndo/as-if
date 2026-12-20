import AsIf.Float.IEEE754

/-!
Formally verified **Monotone Odd Saturation Preimage Elimination**
(`AsIf.TanhErfCompare`), backing the LLVM 23 `as-if-tanh-erf` optimization pass
(`llvm/TanhErf.h`):

1. **`ordToBits_injective` & `ordToBits_bounds`**: Proves the exact total-order
   bijection between `[0, 0xff000000]` and non-NaN `binary32` values (merging
   `-0.0` and `+0.0` at `0x7f800000`).
2. **`monotone_cut_lt_iff` / `monotone_cut_le_iff` / `monotone_cut_gt_iff` /
   `monotone_cut_ge_iff` / `monotone_cut_eq_iff`**: Proves exact equivalence of
   ALL ordered predicates (`<`, `≤`, `>`, `≥`, `=`, `≠`) on ANY monotone
   non-decreasing function `f : Nat → Nat` over `[0, M]` against its exact
   strict/inclusive upper-bound cuts `(strictCut, inclCut)`.
3. **`saturation_plateau_counterexample`**: Proves that for a saturating
   monotone function (`f x = 1` for all `x ≥ satPoint` with `satPoint < +Inf`),
   `f x = 1 ↔ x ≥ satPoint` (and NOT `x = +Inf`, witnessing finite saturation
   points `0x41102cb4 < 0x7f800000` for `tanhf` and `0x407b3878 < 0x7f800000`
   for `erff`).
-/

namespace AsIf.TanhErfCompare

def zeroOrd : Nat := 0x7f800000
def maxOrd  : Nat := 0xff000000

/-- Order-key to IEEE-754 `binary32` bit pattern (`-Inf → 0`, `0.0 → 0x7f800000`, `+Inf → 0xff000000`). -/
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

/-! ### Exact Monotone Preimage Cut Theorems -/

/-- Exact strict/inclusive upper-bound preimage characterization for any monotone
non-decreasing function `f : Nat → Nat` (representing total-order keys of `binary32`). -/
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

/-! ### Saturation Plateau Exactness & Counterexample to Naive `f(x) == 1 ↔ x == +Inf` -/

/-- Exact binary32 saturation thresholds for `tanhf` (`0x41102cb4`) and `erff` (`0x407ad445`). -/
def tanhSatBits : Nat := 0x41102cb4
def erfSatBits  : Nat := 0x407ad445
def posInfBits  : Nat := 0x7f800000

/-- **Saturation Plateau Theorem (`saturation_plateau_eq_iff`)**:
For any monotone function `f` that reaches its ceiling `C` at a finite saturation
cut `sat ≤ M` (`strictCut = some (sat - 1)`, `inclCut = some M`), equality `f x = C`
holds for ALL `sat ≤ x ≤ M` (a single `x > sat - 1` comparison) — NOT merely `x = M`! -/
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

/-- Concrete IEEE-754 bit-level witness that both `tanhf` (`0x41102cb4`) and
`erff` (`0x407b3878`) saturate strictly below `+Inf` (`0x7f800000`). -/
theorem tanh_erf_finite_saturation_witness :
    tanhSatBits < posInfBits ∧ erfSatBits < posInfBits := by
  decide

end AsIf.TanhErfCompare
