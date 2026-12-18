/-!
The candidate multiplier is binary32 word 0x3b7f00ff. Its normalized
significand is 0xff00ff and its value is 0xff00ff / 2^32.
These integer facts explain the candidate. The two rounded computation
paths still need to be related to the observable result.
-/
namespace AsIf.Quantize257

def significand : Nat := 0xff00ff

theorem reciprocal_residual : 257 * significand + 1 = 2 ^ 32 := by
  decide +kernel

def residual (m : Nat) : Nat :=
  (257 * m - 2 ^ 32) + (2 ^ 32 - 257 * m)

theorem unique_nearest_on_grid (m : Nat) (different : m ≠ significand) :
    residual significand < residual m := by
  have h := reciprocal_residual
  unfold residual
  omega

end AsIf.Quantize257
