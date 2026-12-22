import AsIf.Float.CbrtCases
import AsIf.Float.Cbrt

/-!
`as_if_cbrtf_cr` from `kernels/x86_64/math_core_cr.h`, step by step, and its
equality with the correctly rounded cube root for every binary32 word.

The operations are the nearest-even ones of `EFT.Lane`, and every NaN result is the
word `0x7fc00000`. The C function returns `x + x` for a NaN, so its payload can
differ. Integer variables that are never negative are natural numbers.
-/

namespace AsIf.CbrtKernel
open Grid Real32 EFT EFT.Lane CbrtUnit

set_option exponentiation.threshold 500

/-- The binary32 part, in the order of the C source. -/
def value (r : Nat) (z X : Word) : Word :=
  let z2 := mul z z
  let z4 := mul z2 z2
  let p01 := fused 0x3f71988a z 0x3ee5b47d
  let p23 := fused 0x3ec01356 z 0xbf27b293
  let p45 := fused 0x3cf1a313 z 0xbe0e972b
  let p46 := fused 0xbb312a6b z2 p45
  let yz := fused p46 z4 (fused p23 z2 p01)
  let esc : Word := match r with | 0 => 0x3f800000 | 1 => 0x3fa14518 | _ => 0x3fcb2ff5
  let y := mul yz esc
  let y2_hi := mul y y
  let y2_lo := fused y y (neg y2_hi)
  let y3_hi := mul y2_hi y
  let y3_lo := fused y2_lo y (fused y2_hi y (neg y3_hi))
  let res := add (sub y3_hi X) y3_lo
  let inv := div 0x3f800000 (mul 0x40400000 y2_hi)
  let delta1 := mul res inv
  let res_h := fused (mul (mul 0x40400000 y) delta1) delta1 res
  fused (neg res_h) inv y

theorem value_run (r : Nat) (z X : Word) : value r z X =
    Program.get (Program.exec (Program.run (CbrtCore.program r) [z, X]) CbrtCore.last) 0 := by
  unfold value CbrtCore.program CbrtCore.last
  extract_lets z2 z4 p01 p23 p45 p46 yz esc y y2_hi y2_lo y3_hi y3_lo res inv delta1 res_h
  simp only [Program.run, Program.exec, Program.get, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, prodError]
  rfl

/-- `__builtin_clz` for a nonzero 32-bit number. -/
def clz (a : Nat) : Nat := 31 - a.log2

/-- `mant` and `es = e_unbiased + 150`. -/
def fields (ax : Nat) : Nat × Nat :=
  if ax < 0x00800000 then
    let lz := clz ax - 8
    (ax*2^lz % 2^23, 24 - lz)
  else (ax % 2^23, ax/2^23 + 23)

def kernel (x : Word) : Word :=
  let sign := x.toNat / 2^31 * 2^31
  let ax := x.toNat % 2^31
  if ax = 0 then x
  else if 0x7f800000 ≤ ax then add x x
  else
    let mant := (fields ax).1
    let es := (fields ax).2
    let q := es*43691/2^17
    let r := es - 3*q
    let uz := 0x3f800000 + mant
    let yf := value r (BitVec.ofNat 32 uz) (BitVec.ofNat 32 (uz + r*2^23))
    let out := yf + BitVec.ofInt 32 (((q:Int) - 50)*2^23)
    out ||| BitVec.ofNat 32 sign

theorem value_at {k m : Nat} (lo : 2^23 ≤ m) (hi : m ≤ 2^24) :
    Grid.value F.n (k*2^23+m) = m*2^k := by
  have n : F.n = 2^23 := rfl
  unfold Grid.value spacing
  rw [n]
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · rw [show (k*2^23+m)/2^23 = k+1 by omega, show (k*2^23+m)%2^23 = m-2^23 by omega,
      ite_eq_right (by omega), show 2^23+(m-2^23) = m by omega, Nat.add_sub_cancel]
  · rw [show (k*2^23+2^24)/2^23 = k+2 by omega, show (k*2^23+2^24)%2^23 = 0 by omega,
      ite_eq_right (by omega), show k+2-1 = k+1 by omega, Nat.pow_succ]
    omega

theorem value_next {k m : Nat} (lo : 2^23 ≤ m) (hi : m ≤ 2^24) :
    (m+1)*2^k ≤ Grid.value F.n (k*2^23+m+1) := by
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · rw [Nat.add_assoc, value_at (by omega) lt]
    exact Nat.le_refl _
  · rw [show k*2^23+2^24+1 = (k+1)*2^23+(2^23+1) by omega, value_at (by decide) (by decide),
      Nat.pow_succ]
    omega

/-- The scaled core result is the nearest value. -/
theorem scaled {ax m es n : Nat} (hes : 1 ≤ es) (he : es ≤ 300) (lo : 2^23 ≤ m) (hi : m < 2^24)
    (shape : Grid.value F.n ax * 2^24 = m*2^es) (h : Right (es - 3*(es/3)) m n) :
    Cbrt.mag F ax = (76 + es/3)*2^23 + n := by
  obtain ⟨_, n0, below, above⟩ := h
  generalize hq : es/3 = q at *
  generalize hr : es - 3*q = r at *
  have rad : 8 * Cbrt.cubeRadicand F ax = m*2^(r+49) * (2^(76+q)*2^(76+q)*2^(76+q)) := by
    have p : 2^(76+q)*2^(76+q)*2^(76+q)*2^24*2^(r+49) = 2^(3*q+r)*2^301 := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      exact congrArg (fun k => 2^k) (by omega)
    rw [show es = 3*q+r by omega] at shape
    change 8 * (Grid.value F.n ax * 2^298) = _
    generalize Grid.value F.n ax = v at *
    generalize 2^(76+q)*2^(76+q)*2^(76+q) = c at *
    generalize 2^(r+49) = d at *
    generalize 2^(3*q+r) = e at *
    have big : 2^301 = 8*2^298 := by decide +kernel
    rw [big] at p
    generalize 2^298 = g at *
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^24 by decide)
    calc 8*(v*g)*2^24 = (v*2^24)*(8*g) := by ac_rfl
      _ = m*(e*(8*g)) := by rw [shape]; ac_rfl
      _ = m*(c*2^24*d) := by rw [← p]
      _ = m*d*c*2^24 := by ac_rfl
  have size : 2^72 ≤ m*2^(r+49) := by
    have : 2^49 ≤ 2^(r+49) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul lo this
    omega
  have top : m*2^(r+49) < 2^75 := by
    have a : 2^(r+49) ≤ 2^51 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul (show m ≤ 2^24-1 by omega) a
    omega
  generalize m*2^(r+49) = y at *
  have lo' : 2^23 ≤ n := by
    apply Decidable.byContradiction
    intro no
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 2*n+1 ≤ 2^24 by omega)
      (show 2*n+1 ≤ 2^24 by omega)) (show 2*n+1 ≤ 2^24 by omega)
    omega
  have hi' : n ≤ 2^24 := by
    apply Decidable.byContradiction
    intro no
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 2^25 ≤ 2*n-1 by omega)
      (show 2^25 ≤ 2*n-1 by omega)) (show 2^25 ≤ 2*n-1 by omega)
    omega
  have inf : F.inf = 0x7f800000 := by decide
  have cube_eq (a : Nat) : a^3 = a*a*a := by rw [Nat.pow_succ, Nat.pow_two]
  have cubes (a c : Nat) : (a*c)*(a*c)*(a*c) = a*a*a*(c*c*c) := by ac_rfl
  have pos : 0 < 2^(76+q)*2^(76+q)*2^(76+q) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  have here := value_at (k := 76+q) lo' hi'
  have up : ¬ (76+q)*2^23 + n < Cbrt.mag F ax := by
    rw [Cbrt.mag_lt_iff F (by omega), rad]
    unfold Cbrt.midpoint8
    have next := value_next (k := 76+q) lo' hi'
    rw [here]
    have wide := Nat.pow_le_pow_left (show (2*n+1)*2^(76+q) ≤
      n*2^(76+q) + Grid.value F.n ((76+q)*2^23 + n + 1) by
        rw [show (2*n+1)*2^(76+q) = n*2^(76+q) + (n+1)*2^(76+q) by
          rw [← Nat.add_mul]; exact congrArg (· * _) (by omega)]
        exact Nat.add_le_add_left next _) 3
    have strict := Nat.mul_lt_mul_of_pos_right above pos
    rw [cube_eq, cubes] at wide
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt strict) wide)
  have down : (76+q)*2^23 + n - 1 < Cbrt.mag F ax := by
    rw [Cbrt.mag_lt_iff F (by omega), rad]
    unfold Cbrt.midpoint8
    rw [show (76+q)*2^23 + n - 1 + 1 = (76+q)*2^23 + n by omega, here]
    rcases Nat.lt_or_eq_of_le lo' with lt | eq
    · rw [show (76+q)*2^23 + n - 1 = (76+q)*2^23 + (n-1) by omega,
        value_at (by omega) (by omega), ← Nat.add_mul, show n-1+n = 2*n-1 by omega, cube_eq, cubes]
      exact Nat.mul_lt_mul_of_pos_right below pos
    · subst eq
      have before : Grid.value F.n ((76+q)*2^23 + 2^23 - 1) + 2^23*2^(76+q) < 2^24*2^(76+q) := by
        rw [show (76+q)*2^23 + 2^23 - 1 = (75+q)*2^23 + (2^24-1) by omega,
          value_at (by decide) (by decide), show 76+q = 75+q+1 by omega, Nat.pow_succ]
        have := Nat.pow_pos (n := 75+q) (show 0 < 2 by decide)
        omega
      have strict := Nat.pow_lt_pow_left before (show 3 ≠ 0 by decide)
      rw [cube_eq (2^24*_), cubes] at strict
      exact Nat.lt_of_lt_of_le strict (Nat.mul_le_mul_right _ size)
  omega

/-- The significand and exponent that the C code extracts, also for subnormals. -/
theorem fields_spec {ax : Nat} (pos : 0 < ax) (lt : ax < 0x7f800000) :
    (fields ax).1 < 2^23 ∧ 1 ≤ (fields ax).2 ∧ (fields ax).2 ≤ 277 ∧
      Grid.value F.n ax * 2^24 = (2^23 + (fields ax).1)*2^(fields ax).2 := by
  have n : F.n = 2^23 := rfl
  unfold fields
  by_cases sub : ax < 0x00800000
  · rw [ite_eq_left sub]
    have lo := Nat.log2_self_le (Nat.ne_of_gt pos)
    have hi := Nat.lt_log2_self (n := ax)
    have small : ax.log2 ≤ 22 := by
      apply Decidable.byContradiction
      intro no
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 23 ≤ ax.log2 by omega)
      omega
    dsimp only
    rw [show clz ax - 8 = 23 - ax.log2 by unfold clz; omega]
    generalize ax.log2 = l at *
    have a := Nat.mul_le_mul_right (2^(23-l)) lo
    have b := Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (n := 23-l) (show 0 < 2 by decide))
    rw [← Nat.pow_add, show l+(23-l) = 23 by omega] at a
    rw [← Nat.pow_add, show l+1+(23-l) = 24 by omega] at b
    have m : 2^23 + ax*2^(23-l) % 2^23 = ax*2^(23-l) := by omega
    refine ⟨Nat.mod_lt _ (by decide), by omega, by omega, ?_⟩
    rw [m, Nat.mul_assoc, ← Nat.pow_add, show 23-l + (24-(23-l)) = 24 by omega]
    have : Grid.value F.n ax = ax := by
      unfold Grid.value spacing
      rw [n, show ax/2^23 = 0 by omega, Nat.mod_eq_of_lt (show ax < 2^23 from sub)]
      simp
    rw [this]
  · rw [ite_eq_right sub]
    dsimp only
    refine ⟨Nat.mod_lt _ (by decide), by omega, by omega, ?_⟩
    have := value_at (k := ax/2^23 - 1) (m := 2^23 + ax%2^23) (by omega) (by omega)
    rw [show (ax/2^23 - 1)*2^23 + (2^23 + ax%2^23) = ax by omega] at this
    rw [this, Nat.mul_assoc, ← Nat.pow_add, show ax/2^23 - 1 + 24 = ax/2^23 + 23 by omega]

theorem third {es : Nat} (h : es ≤ 277) : es*43691/2^17 = es/3 := by
  have all : ∀ y : Fin 278, y.val*43691/2^17 = y.val/3 := by decide +kernel
  exact all ⟨es, by omega⟩

/-- **The kernel is the correctly rounded cube root**, for every binary32 word. -/
theorem kernel_eq (x : Word) : (kernel x).toNat = Cbrt.cbrt F 0x7fc00000 x.toNat := by
  have sign : F.sign = 2^31 := rfl
  have inf : F.inf = 0x7f800000 := by decide
  have hx := x.isLt
  unfold kernel Cbrt.cbrt
  rw [sign, inf]
  dsimp only
  generalize ha : x.toNat % 2^31 = ax
  have la : ax < 2^31 := by omega
  by_cases zero : ax = 0
  · subst zero
    rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), Cbrt.mag_zero]
    unfold Format.pack
    rw [sign]
    by_cases s : 2^31 ≤ x.toNat <;> simp [s] <;> omega
  rw [ite_eq_right zero]
  by_cases special : 0x7f800000 ≤ ax
  · rw [ite_eq_left special]
    unfold add Fused.read
    rw [sign, inf, ha]
    dsimp only
    by_cases nan : 0x7f800000 < ax
    · rw [ite_eq_left nan, ite_eq_left nan]; rfl
    · rw [ite_eq_right nan, ite_eq_right nan, ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [Fused.Exact.add, ↓reduceIte, Fused.Exact.scale, Fused.write, BitVec.toNat_ofNat]
      rw [inf]
      apply Nat.mod_eq_of_lt
      unfold Format.pack
      rw [sign]
      split <;> omega
  · rw [ite_eq_right special, ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨hm, e1, e2, shape⟩ := fields_spec (by omega) (Nat.lt_of_not_le special)
    generalize (fields ax).1 = m at *
    generalize (fields ax).2 = es at *
    rw [third e2]
    obtain ⟨n, h⟩ := right (r := es - 3*(es/3)) (m := 2^23+m) (by omega) (by omega) (by omega)
    have mag := scaled e1 (by omega) (by omega) (by omega) shape h
    have lim := Cbrt.mag_lt_inf F (x := ax) (by omega)
    rw [mag] at lim ⊢
    have res := h.1
    unfold CbrtUnit.core at res
    rw [← value_run] at res
    unfold unitWord at res
    rw [show 0x3f000000 + (2^23+m) + 0*2^23 = 0x3f800000 + m by omega,
      show 0x3f000000 + (2^23+m) + (es - 3*(es/3))*2^23 =
        0x3f800000 + m + (es - 3*(es/3))*2^23 by omega] at res
    generalize CbrtKernel.value _ _ _ = w at *
    have low : (w + BitVec.ofInt 32 (((es/3 : Nat) - 50 : Int)*2^23)).toNat =
        (76 + es/3)*2^23 + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofInt, res]
      omega
    have top : x.toNat/2^31*2^31 = 0 ∨ x.toNat/2^31*2^31 = 2^31 := by omega
    rw [BitVec.toNat_or, low, BitVec.toNat_ofNat]
    unfold Format.pack
    rw [sign]
    rcases top with t | t
    · rw [t, decide_eq_false (by omega)]
      simp
    · rw [t, decide_eq_true (by omega), show 2^31 % 2^32 = 2^31*1 by decide, Nat.or_comm,
        ← Nat.two_pow_add_eq_or_of_lt (by omega)]
      simp

end AsIf.CbrtKernel
