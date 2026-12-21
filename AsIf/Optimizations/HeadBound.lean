/-!
Integer intervals for screening dot products. All components use a common
lattice. Quantized vectors need not be nearest to their originals. Charge
the error to the residuals that were actually produced, including clipping.
-/

namespace AsIf.Head

abbrev Vec := Nat → Int

def dot (x y : Vec) : Nat → Int
  | 0 => 0
  | n+1 => dot x y n + x n * y n

variable {n : Nat} {x y : Vec}

theorem square (a : Int) : 0 ≤ a*a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem positive (x : Vec) (n : Nat) : 0 ≤ dot x x n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg ih (square _)

private theorem expand (x y : Vec) (a b : Int) (n : Nat) :
    let z := fun i => a * x i - b * y i
    dot z z n = a*a * dot x x n + b*b * dot y y n - 2*a*b * dot x y n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [dot, ih]
    grind

/-- Adding a coordinate extends the Gram determinant by a sum of squares. -/
theorem cauchy (x y : Vec) (n : Nat) :
    dot x y n * dot x y n ≤ dot x x n * dot y y n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have nonneg := positive (fun i => y n * x i - x n * y i) n
    rw [expand] at nonneg
    have h :
        dot x x (n+1) * dot y y (n+1) - dot x y (n+1) * dot x y (n+1) =
        dot x x n * dot y y n - dot x y n * dot x y n +
          (y n*y n * dot x x n + x n*x n * dot y y n - 2*y n*x n * dot x y n) := by
      simp only [dot]
      grind
    omega

def ceilRoot (a : Nat) : Nat :=
  if a.sqrt * a.sqrt = a then a.sqrt else a.sqrt+1

theorem ceiling (a : Nat) : a ≤ ceilRoot a * ceilRoot a := by
  unfold ceilRoot
  split
  · omega
  · exact Nat.le_of_lt (Nat.lt_succ_sqrt a)

theorem least {a b : Nat} (h : a ≤ b*b) : ceilRoot a ≤ b := by
  have lo := Nat.sqrt_le a
  have hb : a.sqrt ≤ b := by
    by_cases lt : b < a.sqrt
    · have h1 := Nat.mul_le_mul_right b (Nat.le_of_lt lt)
      have h2 := Nat.mul_lt_mul_of_pos_left lt (show 0 < a.sqrt by omega)
      omega
    · omega
  unfold ceilRoot
  split
  · exact hb
  · have : a.sqrt ≠ b := by
      intro eq
      rw [← eq] at h
      omega
    omega

def norm (x : Vec) (n : Nat) : Int := ceilRoot (dot x x n).natAbs

theorem majorant (x : Vec) (n : Nat) :
    dot x x n ≤ norm x n * norm x n := by
  have h := ceiling (dot x x n).natAbs
  unfold norm
  rw [← Int.natCast_mul]
  have := Int.ofNat_le.mpr h
  rw [Int.natAbs_of_nonneg (positive x n)] at this
  exact this

theorem bound (x y : Vec) (n : Nat) :
    -(norm x n * norm y n) ≤ dot x y n ∧
    dot x y n ≤ norm x n * norm y n := by
  have h := Int.le_trans (cauchy x y n)
    (Int.mul_le_mul (majorant x n) (majorant y n) (positive y n) (square _))
  rw [show ∀ a b : Int, a*a*(b*b) = a*b*(a*b) by intros; ac_rfl] at h
  have p : 0 ≤ norm x n * norm y n :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have cut (z s : Int) (hs : 0 ≤ s) (hz : z*z ≤ s*s) : z ≤ s := by
    by_cases lt : s < z
    · have h1 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt lt) hs
      have h2 := Int.mul_lt_mul_of_pos_left lt (show 0 < z by omega)
      omega
    · omega
  constructor
  · have neg := cut (-dot x y n) _ p (by rw [Int.neg_mul_neg]; exact h)
    omega
  · exact cut _ _ p h

structure Approx where
  exact : Vec
  code : Vec
  scale : Int

def Approx.restored (w : Approx) : Vec := fun i => w.scale * w.code i

def Approx.residual (w : Approx) : Vec := fun i => w.exact i - w.restored i

def center (w x : Approx) (n : Nat) : Int :=
  dot w.code x.code n * w.scale * x.scale

def radius (w x : Approx) (n : Nat) : Int :=
  norm w.residual n * norm x.exact n + norm w.restored n * norm x.residual n

theorem residual (w x : Approx) (n : Nat) :
    dot w.exact x.exact n = center w x n +
      dot w.residual x.exact n + dot w.restored x.residual n := by
  unfold center
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot, ih, Approx.residual, Approx.restored]
    grind

theorem enclosure (w x : Approx) (n : Nat) :
    center w x n - radius w x n ≤ dot w.exact x.exact n ∧
    dot w.exact x.exact n ≤ center w x n + radius w x n := by
  have a := bound w.residual x.exact n
  have b := bound w.restored x.residual n
  have h := residual w x n
  unfold radius
  omega

end AsIf.Head
