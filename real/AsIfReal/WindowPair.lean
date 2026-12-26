import AsIfReal.CoprimePair

/-!
# Table-specific certificates from the same two lemmas

Both reducers admit two coprime probes at the last window. For Bessel
they recover all 160 bits. For trig the remaining interval is nontrivial.
Both use the odd significand 2^23 + 1 to extend a known overlap.
-/

namespace AsIfReal.WindowSlack

theorem last_pair {c : ℤ} (lo : 0 ≤ c) (hi : c < 2^160)
    (a : window (2^32) (2^128) c 8388735 =
      window (2^32) (2^128) 440828605578599049658269951352912448178778888301 8388735)
    (b : window (2^32) (2^128) c 8389114 =
      window (2^32) (2^128) 440828605578599049658269951352912448178778888301 8389114) :
    c = 440828605578599049658269951352912448178778888301 := by
  obtain ⟨left,right⟩ := canonical_pair (u := 1151013) (v := -1150961)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨lo, hi⟩ (by decide +kernel) a b
  omega

/-- The final window overlaps the first in 36 bits. Once those bits
are known, an odd multiplier is invertible on the remaining bits. -/
theorem first_overlap {c : ℤ} (lo : 0 ≤ c) (hi : c < 2^160)
    (known : c % 2^36 = 221829614561187467360055761859708821373805 % 2^36)
    (same : window (2^32) (2^128) c 8388609 =
      window (2^32) (2^128) 221829614561187467360055761859708821373805 8388609) :
    c = 221829614561187467360055761859708821373805 := by
  apply from_overlap (u := 348449102188671070067441415547269641404417) (v := -2)
    ⟨lo, hi⟩ (by decide +kernel) (by decide +kernel) _ same
  omega

/-- The two extremal mantissas alone enforce both adjustment bounds. -/
theorem trig_pair {c : ℤ} (lo : 0 ≤ c) (hi : c < 2^128)
    (a : window (2^62) (2^66) c 14318497 =
      window (2^62) (2^66) 102638407977903040512062132207889214199 14318497)
    (b : window (2^62) (2^66) c 9857633 =
      window (2^62) (2^66) 102638407977903040512062132207889214199 9857633) :
    102638407977903040512062132207889214199 - 17729 ≤ c ∧
      c ≤ 102638407977903040512062132207889214199 + 14943 := by
  obtain ⟨left,right⟩ := canonical_pair (u := 2601626) (v := -3778937)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨lo, hi⟩ (by decide +kernel) a b
  omega

/-- The overlap fixes more than the 62 discarded bits. The odd multiplier
then distinguishes the 56 remaining bits of the canonical window. -/
theorem trig_overlap {c d : ℤ} (lc : 0 ≤ c) (hc : c < 2^128)
    (ld : 0 ≤ d) (hd : d < 2^128) (overlap : c % 2^72 = d % 2^72)
    (a : window (2^62) (2^66) c 8388609 = window (2^62) (2^66) d 8388609) :
    c = d := by
  apply from_overlap (u := 340240828551021944409192144570761084929) (v := -8387585)
    ⟨lc, hc⟩ ⟨ld, hd⟩ (by decide +kernel) _ a
  omega

end AsIfReal.WindowSlack
