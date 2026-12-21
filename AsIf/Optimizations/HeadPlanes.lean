import AsIf.Optimizations.HeadRange

/-!
Signed-byte columns for the exact greedy projection. Model the unsigned
16-bit cast by reduction modulo 65536, the low-byte mask by Nat.and, and
the signed division of the remaining multiple by division toward zero.
No CUDA execution or cuBLAS rounding rule is assumed in these identities.
-/

namespace AsIf.Head.Planes

def byte (z : Int) : Int := Int.ofNat ((z % 65536).toNat &&& 255)
def high (z : Int) : Int := (z - byte z).tdiv 256
def low (z : Int) : Int := byte z - 128

theorem mask (z : Int) : byte z = z % 256 := by
  unfold byte
  rw [show 255 = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change (((z % 65536).toNat % 256 : Nat) : Int) = _
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  omega

theorem quotient (z : Int) : high z = z / 256 := by
  apply Int.tdiv_eq_of_eq_mul_right (by decide)
  rw [mask]
  omega

theorem reconstruct (z : Int) : 256 * high z + low z + 128 = z := by
  unfold low
  rw [mask, quotient]
  omega

theorem bytes {z : Int} (hz : -32768 ≤ z ∧ z < 32768) :
    (-128 ≤ high z ∧ high z < 128) ∧ (-128 ≤ low z ∧ low z < 128) := by
  unfold low
  rw [mask, quotient]
  omega

def accumulate (u v : Vec) (n : Nat) : Int :=
  256 * dot u (high ∘ v) n + dot u (low ∘ v) n + 128 * dot u (fun _ => 1) n

theorem recover (u v : Vec) (n : Nat) : accumulate u v n = dot u v n := by
  unfold accumulate
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot, Function.comp_apply]
    have h := congrArg (u n * ·) (reconstruct (v n))
    grind

theorem projected (w x : Approx) (n : Nat) :
    let mid := accumulate w.code x.code n * w.scale * x.scale
    mid - radius w x n ≤ dot w.exact x.exact n ∧
    dot w.exact x.exact n ≤ mid + radius w x n := by
  rw [recover]
  exact enclosure w x n

/-- The high and low sums are safe also on every subset in any order,
provided each contains at most 4096 signed-byte products. The row-sum
correction is small enough to compute before widening. -/
theorem bounds {u v : Vec} {n : Nat} (hn : n ≤ 4096) (hu : Fits u n 128)
    (hv : Fits v n 32767) :
    (dot u (high ∘ v) n).natAbs ≤ 2^26 ∧
    (dot u (low ∘ v) n).natAbs ≤ 2^26 ∧
    (128 * dot u (fun _ => 1) n).natAbs ≤ 2^26 ∧
    (accumulate u v n).natAbs < 2^34 := by
  have hh : Fits (high ∘ v) n 128 := by
    intro i hi
    have a := hv i hi
    have b := bytes (z := v i) (by omega)
    simp only [Function.comp_apply]
    omega
  have hl : Fits (low ∘ v) n 128 := by
    intro i hi
    have a := hv i hi
    have b := bytes (z := v i) (by omega)
    simp only [Function.comp_apply]
    omega
  have h₁ : Fits (fun _ => 1) n 1 := by intro i hi; exact Nat.le_refl _
  have a := dot_bound hu hh
  have b := dot_bound hu hl
  have c := dot_bound hu h₁
  have d := dot_bound hu hv
  rw [recover, Int.natAbs_mul, show (128 : Int).natAbs = 128 from rfl]
  omega

end AsIf.Head.Planes
