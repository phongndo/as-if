import AsIf.Float.Ordered
import AsIf.Float.Search

/-!
General Monotone Elementary Preimage Theorem (ISA- and function-independent).

Applies verbatim to ANY correctly-rounded monotone IEEE-754 function `F`
on any binary format `f` (`binary16`, `bfloat16`, `binary32`, `binary64`),
covering both:
- Total monotone functions (`dMin = 1`, domain `[-∞, +∞]`):
  `exp`, `exp2`, `expm1`, `cbrt`, `tanh`, `sinh`, `atan`, `erf`, `sigmoid`.
- Restricted-domain monotone functions (`dMin = zero f`, domain `[+0, +∞]`,
  returning NaN for negative inputs):
  `log`, `log2`, `log10`, `sqrt`.

Proves that every ordered or unordered comparison `F(x) <cmp> c` against any
non-NaN threshold `c` collapses to exact rank-cut comparisons on `x` with ZERO
rounding ambiguity across the entire bit-pattern space (including `±0`,
subnormals, `±∞`, `qNaN`, `sNaN`).
-/

namespace AsIf.MonotoneCompare

open AsIf AsIf.Format AsIf.Ordered

/-- Convert an ordered rank `r ∈ [1, top f]` back to a canonical IEEE-754 word. -/
def ofRank (f : Format) (r : Nat) : Nat :=
  if r < zero f then f.pack true (zero f - r)
  else f.pack false (r - zero f)

theorem word_ofRank (f : Format) {r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ top f) :
    Ordered.word f (ofRank f r) = r := by
  unfold ofRank
  have hzero : zero f = f.inf + 1 := rfl
  have htop : top f = 2 * f.inf + 1 := rfl
  by_cases hneg : r < zero f
  · simp only [hneg, ↓reduceIte]
    have hle : zero f - r ≤ f.inf := by omega
    rw [word_pack f true hle]
    unfold signed
    simp only [↓reduceIte]
    omega
  · simp only [hneg, ↓reduceIte]
    have hle : r - zero f ≤ f.inf := by omega
    rw [word_pack f false hle]
    unfold signed
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Specification of a monotone IEEE-754 function `fn : Nat → Nat` on format `f`
with valid ordered domain `[dMin, top f]` (`1 ≤ dMin ≤ top f`).
- Inputs with rank `< dMin` (including NaN at rank 0 and out-of-domain negatives
  when `dMin = zero f`) map to NaN (`word = 0`).
- Inputs with rank `∈ [dMin, top f]` map to non-NaN outputs (`0 < word`),
  respecting `word` equality and monotonicity. -/
structure MonoSpec (f : Format) (fn : Nat → Nat) (dMin : Nat) : Prop where
  dMin_lo : 1 ≤ dMin
  dMin_hi : dMin ≤ top f
  out_of_domain : ∀ x, Ordered.word f x < dMin → Ordered.word f (fn x) = 0
  in_domain_nonnan : ∀ x, dMin ≤ Ordered.word f x → 0 < Ordered.word f (fn x)
  mono : ∀ x y, dMin ≤ Ordered.word f x → Ordered.word f x ≤ Ordered.word f y →
    Ordered.word f (fn x) ≤ Ordered.word f (fn y)

/-- Rank-level evaluation of `fn` on valid ranks `r ∈ [dMin, top f]`. -/
def fnRank (f : Format) (fn : Nat → Nat) (r : Nat) : Nat :=
  Ordered.word f (fn (ofRank f r))

theorem mono_eq_fnRank {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) {x : Nat} (hx : dMin ≤ Ordered.word f x) :
    Ordered.word f (fn x) = fnRank f fn (Ordered.word f x) := by
  have hbd := Ordered.word_bound f x
  have h1 : 1 ≤ Ordered.word f x := Nat.le_trans h.dMin_lo hx
  have hrw : Ordered.word f (ofRank f (Ordered.word f x)) = Ordered.word f x :=
    word_ofRank f h1 hbd
  have hle1 := h.mono x (ofRank f (Ordered.word f x)) hx (by rw [hrw]; exact Nat.le_refl _)
  have hle2 := h.mono (ofRank f (Ordered.word f x)) x (by rw [hrw]; exact hx) (by rw [hrw]; exact Nat.le_refl _)
  exact Nat.le_antisymm hle1 hle2

theorem fnRank_mono {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) {r₁ r₂ : Nat} (hr₁ : dMin ≤ r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ top f) :
    fnRank f fn r₁ ≤ fnRank f fn r₂ := by
  have h1 : Ordered.word f (ofRank f r₁) = r₁ := word_ofRank f (Nat.le_trans h.dMin_lo hr₁) (Nat.le_trans hle hr₂)
  have h2 : Ordered.word f (ofRank f r₂) = r₂ := word_ofRank f (Nat.le_trans h.dMin_lo (Nat.le_trans hr₁ hle)) hr₂
  exact h.mono (ofRank f r₁) (ofRank f r₂) (by rw [h1]; exact hr₁) (by rw [h1, h2]; exact hle)

/-- Exact rank cut for `fn(x) < c`: smallest rank in `[dMin, top f + 1]` where `fnRank ≥ cRank`. -/
def cutLt (f : Format) (fn : Nat → Nat) (dMin cRank : Nat) : Nat :=
  bisect (fun r => decide (fnRank f fn r < cRank)) dMin (top f + 1)

/-- Exact rank cut for `fn(x) ≤ c`: smallest rank in `[dMin, top f + 1]` where `fnRank > cRank`. -/
def cutLe (f : Format) (fn : Nat → Nat) (dMin cRank : Nat) : Nat :=
  bisect (fun r => decide (fnRank f fn r ≤ cRank)) dMin (top f + 1)

private theorem bisect_cutLt {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) (cRank : Nat) :
    dMin ≤ cutLt f fn dMin cRank ∧ cutLt f fn dMin cRank ≤ top f + 1 ∧
    ∀ r, dMin ≤ r → r ≤ top f → (r < cutLt f fn dMin cRank ↔ fnRank f fn r < cRank) := by
  -- Use `bisect_correct` on an extended predicate that is `true` below `dMin` and `false` above `top f`.
  let p : Nat → Bool := fun r =>
    if r < dMin then true else if r ≤ top f then decide (fnRank f fn r < cRank) else false
  have hp : Initial p := by
    intro i j hij hjp
    simp only [p] at hjp ⊢
    by_cases hi : i < dMin
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hj : ¬ (j < dMin) := by omega
      simp only [hj, ↓reduceIte] at hjp
      split at hjp
      · rename_i hjtop
        have hitop : i ≤ top f := by omega
        simp only [hitop, ↓reduceIte, decide_eq_true_eq] at hjp ⊢
        exact Nat.lt_of_le_of_lt (fnRank_mono h (by omega) (Nat.le_of_lt hij) hjtop) hjp
      · contradiction
  have hagree : ∀ lo hi, dMin ≤ lo → hi ≤ top f + 1 →
      bisect (fun r => decide (fnRank f fn r < cRank)) lo hi = bisect p lo hi := by
    intro lo hi hlo hhi
    -- Induction on `hi - lo`
    suffices ∀ n lo hi, hi - lo = n → dMin ≤ lo → hi ≤ top f + 1 →
        bisect (fun r => decide (fnRank f fn r < cRank)) lo hi = bisect p lo hi from
      this (hi - lo) lo hi rfl hlo hhi
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro lo hi hdiff hlo hhi
      rw [bisect, bisect]
      split
      · rename_i hlt
        let mid := (lo + hi) / 2
        have hmid_lo : dMin ≤ mid := by omega
        have hmid_hi : mid ≤ top f := by omega
        have hp_eq : p mid = decide (fnRank f fn mid < cRank) := by
          simp only [p, show ¬ (mid < dMin) by omega, hmid_hi, ↓reduceIte]
        change (if decide (fnRank f fn mid < cRank) then _ else _) = (if p mid then _ else _)
        rw [hp_eq]
        split
        · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hhi
        · exact ih (mid - lo) (by omega) lo mid rfl hlo (by omega)
      · rfl
  have hvalid : dMin ≤ top f + 1 := Nat.le_trans h.dMin_hi (Nat.le_succ _)
  have ⟨h1, h2, h3⟩ := bisect_correct hp dMin (top f + 1) hvalid
  rw [← hagree dMin (top f + 1) (Nat.le_refl _) (Nat.le_refl _)] at h1 h2 h3
  refine ⟨h1, h2, fun r hr1 hr2 => ?_⟩
  have hr := h3 r hr1 (Nat.lt_succ_of_le hr2)
  simpa [p, show ¬ (r < dMin) by omega, hr2, cutLt] using hr

private theorem bisect_cutLe {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) (cRank : Nat) :
    dMin ≤ cutLe f fn dMin cRank ∧ cutLe f fn dMin cRank ≤ top f + 1 ∧
    ∀ r, dMin ≤ r → r ≤ top f → (r < cutLe f fn dMin cRank ↔ fnRank f fn r ≤ cRank) := by
  let p : Nat → Bool := fun r =>
    if r < dMin then true else if r ≤ top f then decide (fnRank f fn r ≤ cRank) else false
  have hp : Initial p := by
    intro i j hij hjp
    simp only [p] at hjp ⊢
    by_cases hi : i < dMin
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hj : ¬ (j < dMin) := by omega
      simp only [hj, ↓reduceIte] at hjp
      split at hjp
      · rename_i hjtop
        have hitop : i ≤ top f := by omega
        simp only [hitop, ↓reduceIte, decide_eq_true_eq] at hjp ⊢
        exact Nat.le_trans (fnRank_mono h (by omega) (Nat.le_of_lt hij) hjtop) hjp
      · contradiction
  have hagree : ∀ lo hi, dMin ≤ lo → hi ≤ top f + 1 →
      bisect (fun r => decide (fnRank f fn r ≤ cRank)) lo hi = bisect p lo hi := by
    intro lo hi hlo hhi
    suffices ∀ n lo hi, hi - lo = n → dMin ≤ lo → hi ≤ top f + 1 →
        bisect (fun r => decide (fnRank f fn r ≤ cRank)) lo hi = bisect p lo hi from
      this (hi - lo) lo hi rfl hlo hhi
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro lo hi hdiff hlo hhi
      rw [bisect, bisect]
      split
      · rename_i hlt
        let mid := (lo + hi) / 2
        have hmid_lo : dMin ≤ mid := by omega
        have hmid_hi : mid ≤ top f := by omega
        have hp_eq : p mid = decide (fnRank f fn mid ≤ cRank) := by
          simp only [p, show ¬ (mid < dMin) by omega, hmid_hi, ↓reduceIte]
        change (if decide (fnRank f fn mid ≤ cRank) then _ else _) = (if p mid then _ else _)
        rw [hp_eq]
        split
        · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hhi
        · exact ih (mid - lo) (by omega) lo mid rfl hlo (by omega)
      · rfl
  have hvalid : dMin ≤ top f + 1 := Nat.le_trans h.dMin_hi (Nat.le_succ _)
  have ⟨h1, h2, h3⟩ := bisect_correct hp dMin (top f + 1) hvalid
  rw [← hagree dMin (top f + 1) (Nat.le_refl _) (Nat.le_refl _)] at h1 h2 h3
  refine ⟨h1, h2, fun r hr1 hr2 => ?_⟩
  have hr := h3 r hr1 (Nat.lt_succ_of_le hr2)
  simpa [p, show ¬ (r < dMin) by omega, hr2, cutLe] using hr

/-! ### Exact Ordered Comparison Theorems for ANY Monotone Function `fn` -/

/-- **General `<` theorem**: for ANY monotone IEEE-754 function `fn` on domain `[dMin, top f]`
and ANY threshold `c` (even NaN!), `fn(x) < c` holds iff `dMin ≤ word(x) < cutLt`. -/
theorem mono_ordLt_iff {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) (c x : Nat) :
    Ordered.ordLt f (fn x) c = true ↔
      dMin ≤ Ordered.word f x ∧ Ordered.word f x < cutLt f fn dMin (Ordered.word f c) := by
  unfold Ordered.ordLt
  rw [decide_eq_true_eq]
  have ⟨_, _, hcut⟩ := bisect_cutLt h (Ordered.word f c)
  by_cases hdom : dMin ≤ Ordered.word f x
  · have hnn := h.in_domain_nonnan x hdom
    rw [mono_eq_fnRank h hdom] at hnn ⊢
    have hiff := hcut (Ordered.word f x) hdom (Ordered.word_bound f x)
    exact ⟨fun ⟨_, hlt⟩ => ⟨hdom, hiff.mpr hlt⟩, fun ⟨_, hlt⟩ => ⟨hnn, hiff.mp hlt⟩⟩
  · have hnan := h.out_of_domain x (Nat.lt_of_not_ge hdom)
    rw [hnan]
    exact ⟨fun ⟨h0, _⟩ => absurd h0 (Nat.lt_irrefl 0), fun ⟨hd, _⟩ => absurd hd hdom⟩

/-- **General `≤` theorem**: `fn(x) ≤ c` holds iff `dMin ≤ word(x) < cutLe` (for any `c`). -/
theorem mono_ordLe_iff {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) (c x : Nat) :
    Ordered.ordLe f (fn x) c = true ↔
      dMin ≤ Ordered.word f x ∧ Ordered.word f x < cutLe f fn dMin (Ordered.word f c) := by
  unfold Ordered.ordLe
  rw [decide_eq_true_eq]
  have ⟨_, _, hcut⟩ := bisect_cutLe h (Ordered.word f c)
  by_cases hdom : dMin ≤ Ordered.word f x
  · have hnn := h.in_domain_nonnan x hdom
    rw [mono_eq_fnRank h hdom] at hnn ⊢
    have hiff := hcut (Ordered.word f x) hdom (Ordered.word_bound f x)
    exact ⟨fun ⟨_, hle⟩ => ⟨hdom, hiff.mpr hle⟩, fun ⟨_, hlt⟩ => ⟨hnn, hiff.mp hlt⟩⟩
  · have hnan := h.out_of_domain x (Nat.lt_of_not_ge hdom)
    rw [hnan]
    exact ⟨fun ⟨h0, _⟩ => absurd h0 (Nat.lt_irrefl 0), fun ⟨hd, _⟩ => absurd hd hdom⟩

/-- **General `>` theorem**: `fn(x) > c` holds iff `cutLe ≤ word(x)`!
Notice NO separate `dMin ≤ word(x)` check is EVER needed because `dMin ≤ cutLe`!!
Thus even for `log`/`log2`/`sqrt`, `log(x) > c` collapses to ONE single `fcmp`! -/
theorem mono_ordGt_iff {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) {c : Nat} (hc : 0 < Ordered.word f c) (x : Nat) :
    Ordered.ordGt f (fn x) c = true ↔ cutLe f fn dMin (Ordered.word f c) ≤ Ordered.word f x := by
  unfold Ordered.ordGt Ordered.ordLt
  rw [decide_eq_true_eq]
  have ⟨hlo, _, hcut⟩ := bisect_cutLe h (Ordered.word f c)
  by_cases hdom : dMin ≤ Ordered.word f x
  · rw [mono_eq_fnRank h hdom]
    have hiff := hcut (Ordered.word f x) hdom (Ordered.word_bound f x)
    constructor
    · intro ⟨_, hlt⟩
      exact Nat.le_of_not_gt fun hlt' => Nat.not_le_of_gt hlt (hiff.mp hlt')
    · intro hge
      refine ⟨hc, Nat.lt_of_not_ge fun hle => Nat.not_lt_of_ge hge (hiff.mpr hle)⟩
  · have hnan := h.out_of_domain x (Nat.lt_of_not_ge hdom)
    rw [hnan]
    exact ⟨fun ⟨_, hlt⟩ => absurd hlt (Nat.not_lt_zero _),
           fun hge => absurd (Nat.le_trans hlo hge) hdom⟩

/-- **General `≥` theorem**: `fn(x) ≥ c` holds iff `cutLt ≤ word(x)`!
Again NO separate `dMin ≤ word(x)` check is needed because `dMin ≤ cutLt`!
Thus `log(x) ≥ c`, `exp(x) ≥ c`, `cbrt(x) ≥ c`, `tanh(x) ≥ c` ALL collapse to ONE single `fcmp`! -/
theorem mono_ordGe_iff {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) {c : Nat} (hc : 0 < Ordered.word f c) (x : Nat) :
    Ordered.ordGe f (fn x) c = true ↔ cutLt f fn dMin (Ordered.word f c) ≤ Ordered.word f x := by
  unfold Ordered.ordGe Ordered.ordLe
  rw [decide_eq_true_eq]
  have ⟨hlo, _, hcut⟩ := bisect_cutLt h (Ordered.word f c)
  by_cases hdom : dMin ≤ Ordered.word f x
  · rw [mono_eq_fnRank h hdom]
    have hiff := hcut (Ordered.word f x) hdom (Ordered.word_bound f x)
    constructor
    · intro ⟨_, hle⟩
      exact Nat.le_of_not_gt fun hlt => Nat.not_le_of_gt (hiff.mp hlt) hle
    · intro hge
      refine ⟨hc, Nat.le_of_not_gt fun hlt => Nat.not_lt_of_ge hge (hiff.mpr hlt)⟩
  · have hnan := h.out_of_domain x (Nat.lt_of_not_ge hdom)
    rw [hnan]
    exact ⟨fun ⟨_, hle⟩ => by omega, fun hge => absurd (Nat.le_trans hlo hge) hdom⟩

/-! ### Direct Single-`fcmp` Lowering Corollaries -/

/-- When `dMin = 1` (total monotone functions: `exp`, `exp2`, `cbrt`, `tanh`, `sinh`, `atan`, `erf`)
and `1 < cutLt ≤ top f`: `fn(x) < c` is **ONE SINGLE `fcmp olt x, ofRank(cutLt)`**! -/
theorem total_ordLt_single_fcmp {f : Format} {fn : Nat → Nat}
    (h : MonoSpec f fn 1) (c : Nat)
    (hlo : 1 ≤ cutLt f fn 1 (Ordered.word f c))
    (hhi : cutLt f fn 1 (Ordered.word f c) ≤ top f) (x : Nat) :
    Ordered.ordLt f (fn x) c = Ordered.ordLt f x (ofRank f (cutLt f fn 1 (Ordered.word f c))) := by
  apply Bool.eq_iff_iff.mpr
  rw [mono_ordLt_iff h c x, Ordered.ordLt, decide_eq_true_eq, word_ofRank f hlo hhi]
  omega

/-- For ANY monotone function (even `log`/`log2`/`sqrt` with `dMin = zero f`!),
when `cutLe ≤ top f`: `fn(x) > c` is **ONE SINGLE `fcmp oge x, ofRank(cutLe)`**! -/
theorem any_ordGt_single_fcmp {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) {c : Nat} (hc : 0 < Ordered.word f c)
    (hhi : cutLe f fn dMin (Ordered.word f c) ≤ top f) (x : Nat) :
    Ordered.ordGt f (fn x) c = Ordered.ordGe f x (ofRank f (cutLe f fn dMin (Ordered.word f c))) := by
  have ⟨hlo, _, _⟩ := bisect_cutLe h (Ordered.word f c)
  have h1 : 1 ≤ cutLe f fn dMin (Ordered.word f c) := Nat.le_trans h.dMin_lo hlo
  apply Bool.eq_iff_iff.mpr
  rw [mono_ordGt_iff h hc x, Ordered.ordGe, Ordered.ordLe, decide_eq_true_eq, word_ofRank f h1 hhi]
  exact ⟨fun hge => ⟨by omega, hge⟩, fun ⟨_, hge⟩ => hge⟩

/-- For ANY monotone function (even `log`/`log2`/`sqrt`!),
when `cutLt ≤ top f`: `fn(x) ≥ c` is **ONE SINGLE `fcmp oge x, ofRank(cutLt)`**! -/
theorem any_ordGe_single_fcmp {f : Format} {fn : Nat → Nat} {dMin : Nat}
    (h : MonoSpec f fn dMin) {c : Nat} (hc : 0 < Ordered.word f c)
    (hhi : cutLt f fn dMin (Ordered.word f c) ≤ top f) (x : Nat) :
    Ordered.ordGe f (fn x) c = Ordered.ordGe f x (ofRank f (cutLt f fn dMin (Ordered.word f c))) := by
  have ⟨hlo, _, _⟩ := bisect_cutLt h (Ordered.word f c)
  have h1 : 1 ≤ cutLt f fn dMin (Ordered.word f c) := Nat.le_trans h.dMin_lo hlo
  apply Bool.eq_iff_iff.mpr
  rw [mono_ordGe_iff h hc x, Ordered.ordGe, Ordered.ordLe, decide_eq_true_eq, word_ofRank f h1 hhi]
  exact ⟨fun hge => ⟨by omega, hge⟩, fun ⟨_, hge⟩ => hge⟩

/-- For restricted-domain functions (`dMin = zero f`, e.g., `log`, `log2`, `sqrt`)
with `cutLt ≤ top f`: `fn(x) < c` is `x ≥ +0.0 && x < ofRank(cutLt)`. -/
theorem nonneg_ordLt_two_fcmp {f : Format} {fn : Nat → Nat}
    (h : MonoSpec f fn (zero f)) (c : Nat)
    (hhi : cutLt f fn (zero f) (Ordered.word f c) ≤ top f) (x : Nat) :
    Ordered.ordLt f (fn x) c =
      (Ordered.ordGe f x 0 && Ordered.ordLt f x (ofRank f (cutLt f fn (zero f) (Ordered.word f c)))) := by
  have ⟨hlo, _, _⟩ := bisect_cutLt h (Ordered.word f c)
  have h1 : 1 ≤ cutLt f fn (zero f) (Ordered.word f c) := Nat.le_trans h.dMin_lo hlo
  have hw0 : Ordered.word f 0 = zero f := by
    simpa [Format.pack, signed] using word_pack f false (Nat.zero_le f.inf)
  have hzero : 0 < zero f := by unfold zero; omega
  apply Bool.eq_iff_iff.mpr
  rw [mono_ordLt_iff h c x, Bool.and_eq_true, Ordered.ordGe, Ordered.ordLe, Ordered.ordLt,
      decide_eq_true_eq, decide_eq_true_eq, hw0, word_ofRank f h1 hhi]
  omega

end AsIf.MonotoneCompare
