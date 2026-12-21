import AsIf.Optimizations.SplitNorm
import AsIf.Optimizations.NormGuard

/-! Compose cutoff construction, guarded binary32 arithmetic and the
widened fallback. The two adjacent tests have the same truth value,
even where the upper threshold is positive infinity. -/

namespace AsIf.HybridNorm

open Grid Format Ordered Hypot NormGuard

set_option exponentiation.threshold 2048 in
def guarded (nan x y z i : Nat) : Bool :=
  let f := binary32
  let exact := SplitNorm.atMost .fast x y z (zero f + i)
  let v := value binary64.n (SplitNorm.cutoffCode i)
  if 2^972 ≤ v ∧ v ≤ 2^1199 then
    let c := round f (2^925) v
    let d := fma3 f nan c x y z
    let b := bound3Code c
    if ordLt f d (f.pack true b) then true
    else if ordLt f b d then false
    else exact
  else exact

/-- All binary32 operands, an arbitrary valid NaN result and a finite
nonnegative lower magnitude i. The fallback also handles unordered
residuals, ties at either guard marker and cutoffs outside the band. -/
theorem guarded_iff {nan x y z i : Nat}
    (hn : binary32.inf < nan % binary32.sign) (hw : nan < 2 * binary32.sign)
    (hx : x < 2 * binary32.sign) (hy : y < 2 * binary32.sign)
    (hz : z < 2 * binary32.sign) (hi : i < binary32.inf) :
    let H := hypot3 binary32 nan x y z
    ordLe binary32 H i = guarded nan x y z i ∧
    ordLt binary32 H (i+1) = guarded nan x y z i := by
  have hlo := (SplitNorm.hypot3_words .fast hn x y z i).2
  have hhi := (SplitNorm.hypot3_words .fast hn x y z (i+1)).1
  rw [show word binary32 i = zero binary32 + i from word_pack binary32 false (Nat.le_of_lt hi)] at hlo
  rw [show word binary32 (i+1) = zero binary32 + (i+1) from word_pack binary32 false hi,
      ← Nat.add_assoc, Nat.add_sub_cancel] at hhi
  dsimp only [guarded]
  split
  · rename_i band
    have hp := (SplitNorm.cutoffCode_exact hi).2.2.2.2.2
    have h := (binary32_guard hn hw hi hp band.1 band.2 hx hy hz).2
    split
    · exact h.1 (by assumption)
    · split
      · exact h.2 (by assumption)
      · exact ⟨hlo, hhi⟩
  · exact ⟨hlo, hhi⟩

end AsIf.HybridNorm
