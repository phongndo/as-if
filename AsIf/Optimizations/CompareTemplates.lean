/-!
Order lemmas behind the rules that replace `f(x) < c` by a test on `x`.

Every `f` here is an arbitrary function on integer order keys. No theorem
mentions exp, a Bessel function or any other named function, and none covers
the C++ search that finds a cut. To use one for a real function, supply its
monotonicity and the two values beside the cut from elsewhere. `none` stands
for NaN.
-/

namespace AsIf.CompareTemplates

variable {f : Int → Int} {lo hi c : Int}

/-- For `f` nondecreasing on `[lo, hi]`, two adjacent values that straddle `c`
fix the whole answer to `f x < c`. Use `c + 1` for `≤` and negate for `>` and
`≥`. -/
theorem mono_lt_iff {cut : Int}
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → f a ≤ f b)
    (hlo : lo ≤ cut) (hhi : cut < hi) (below : f cut < c) (above : c ≤ f (cut + 1))
    {x : Int} (hx : lo ≤ x) (hx' : x ≤ hi) : f x < c ↔ x ≤ cut := by
  constructor
  · intro h
    by_cases hc : x ≤ cut
    · exact hc
    · have := mono (cut + 1) x (by omega) (by omega) hx'
      omega
  · intro h
    have := mono x cut hx h (by omega)
    omega

/-- The same for `f` nonincreasing on `[lo, hi]`. -/
theorem anti_lt_iff {cut : Int}
    (anti : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → f b ≤ f a)
    (hlo : lo < cut) (hhi : cut ≤ hi) (below : f cut < c) (above : c ≤ f (cut - 1))
    {x : Int} (hx : lo ≤ x) (hx' : x ≤ hi) : f x < c ↔ cut ≤ x := by
  constructor
  · intro h
    by_cases hc : cut ≤ x
    · exact hc
    · have := anti x (cut - 1) hx (by omega) (by omega)
      omega
  · intro h
    have := anti cut x (by omega) h hx'
    omega

/-- For `f` falling on `[lo, m]` and rising on `[m, hi]`, four values fix the
interval where `f x < c`. -/
theorem unimodal_lt_iff {m left right : Int}
    (anti : ∀ a b, lo ≤ a → a ≤ b → b ≤ m → f b ≤ f a)
    (mono : ∀ a b, m ≤ a → a ≤ b → b ≤ hi → f a ≤ f b)
    (hlo : lo < left) (hleft : left ≤ m) (hright : m ≤ right) (hhi : right < hi)
    (leftIn : f left < c) (leftOut : c ≤ f (left - 1))
    (rightIn : f right < c) (rightOut : c ≤ f (right + 1))
    {x : Int} (hx : lo ≤ x) (hx' : x ≤ hi) : f x < c ↔ left ≤ x ∧ x ≤ right := by
  by_cases hm : x ≤ m
  · rw [anti_lt_iff anti hlo hleft leftIn leftOut hx hm]
    omega
  · rw [mono_lt_iff mono hright hhi rightIn rightOut (by omega) hx']
    omega

/-- No input gives a value below the minimum of a unimodal function. -/
theorem unimodal_empty {m : Int}
    (anti : ∀ a b, lo ≤ a → a ≤ b → b ≤ m → f b ≤ f a)
    (mono : ∀ a b, m ≤ a → a ≤ b → b ≤ hi → f a ≤ f b)
    (hmin : c ≤ f m)
    {x : Int} (hx : lo ≤ x) (hx' : x ≤ hi) : ¬ f x < c := by
  by_cases hm : x ≤ m
  · have := anti x m hx hm (Int.le_refl _)
    omega
  · have := mono m x (Int.le_refl _) (by omega) hx'
    omega

/-- An even function needs its cut only on nonnegative keys. `p` can be any
comparison of the result, including one that is false on `none`. -/
theorem even_iff {α : Type _} {g : Int → α} {p : α → Prop} {q : Int → Prop}
    (even : ∀ x, g x = g x.natAbs) (cut : ∀ a : Int, 0 ≤ a → (p (g a) ↔ q a)) (x : Int) :
    p (g x) ↔ q x.natAbs := by
  rw [even x]
  exact cut _ (Int.natCast_nonneg _)

/-- Equality with a constant selects an interval of `|x|` when `f` is even and
nonincreasing on nonnegative keys. The two cuts carry the monotonicity. -/
theorem even_eq_interval {first last : Int}
    (even : ∀ x, f x = f x.natAbs)
    (le_cut : ∀ a : Int, 0 ≤ a → (f a ≤ c ↔ first ≤ a))
    (lt_cut : ∀ a : Int, 0 ≤ a → (f a < c ↔ last < a)) (x : Int) :
    f x = c ↔ first ≤ (x.natAbs : Int) ∧ (x.natAbs : Int) ≤ last := by
  rw [even x]
  have h1 := le_cut _ (Int.natCast_nonneg x.natAbs)
  have h2 := lt_cut _ (Int.natCast_nonneg x.natAbs)
  omega

/-! ### Results that may be NaN -/

/-- An ordered comparison is false on NaN. -/
def ordered (p : Int → Prop) (y : Option Int) : Prop := ∃ v, y = some v ∧ p v

/-- If `g` is a number exactly on `dom`, and `q` decides the comparison there,
the comparison is `dom ∧ q` on all inputs. -/
theorem ordered_iff {g : Int → Option Int} {dom p q : Int → Prop}
    (defined : ∀ x, (∃ v, g x = some v) ↔ dom x)
    (cut : ∀ x v, g x = some v → (p v ↔ q x)) (x : Int) :
    ordered p (g x) ↔ dom x ∧ q x := by
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨(defined x).mp ⟨v, hv⟩, (cut x v hv).mp hp⟩
  · rintro ⟨hd, hq⟩
    obtain ⟨v, hv⟩ := (defined x).mpr hd
    exact ⟨v, hv, (cut x v hv).mpr hq⟩

/-- The domain test cannot be dropped. If `g` is NaN below `d`, some input
below any cut `k ≥ d` fails every ordered comparison. -/
theorem lower_guard_needed {g : Int → Option Int} {d k : Int}
    (nan : ∀ x, x < d → g x = none) (hk : d ≤ k) :
    ∃ x, x < k ∧ ∀ p, ¬ ordered p (g x) :=
  ⟨d - 1, by omega, fun _ ⟨v, hv, _⟩ => by simp [nan (d - 1) (by omega)] at hv⟩

/-- A comparison that no value of `g` satisfies is false on all inputs. -/
theorem ordered_false {g : Int → Option Int} {p : Int → Prop}
    (range : ∀ x v, g x = some v → ¬ p v) (x : Int) : ¬ ordered p (g x) :=
  fun ⟨v, hv, hp⟩ => range x v hv hp

end AsIf.CompareTemplates
