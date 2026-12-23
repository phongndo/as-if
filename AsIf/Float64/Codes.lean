import AsIf.Float64.Ops

/-!
The code of a quotient and of a square root of finite words. A quotient is one rounding of a
fraction of integers. A square root is found by comparisons with the squared midpoints.
-/

namespace AsIf.Float64
open Grid

variable {f : Format} {nan x y : Nat}

theorem fdiv_code (hx : x % f.sign < f.inf) (hy : y % f.sign < f.inf) (ny : y % f.sign ≠ 0) :
    IEEE754.fdiv f .rn nan x y = f.pack (decide (f.sign ≤ x) ^^ decide (f.sign ≤ y))
      (round f (value f.n (y % f.sign)) (value f.n (x % f.sign) * 2^f.q)) := by
  unfold IEEE754.fdiv
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  by_cases z : x % f.sign = 0
  · have pos : 0 < value f.n (y % f.sign) := by
      simpa [value] using increasing f.nt (Nat.pos_of_ne_zero ny)
    have e := round_exact f (i := 0) pos (Nat.zero_le _)
    rw [show value f.n 0 = 0 by simp [value], Nat.mul_zero] at e
    rw [ite_eq_left (.inl z), z, show value f.n 0 = 0 by simp [value], Nat.zero_mul, e]
  · rw [ite_eq_right (by omega)]
    rfl

theorem fsqrt_code (hx : x < f.inf) (nx : x ≠ 0) :
    IEEE754.fsqrt f .rn nan x = root f.n f.q x f.last := by
  have room := f.room
  unfold IEEE754.fsqrt
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_right nx,
    ite_eq_right (by simp; omega), ite_eq_right (by omega)]

/-- The code of the rounded value of `x` units of `2^-2148`. -/
theorem write_code (x : Int) (z : Bool) :
    (BitVec.ofNat 64 (Fused.write F .nearest 0x7ff8000000000000 (.finite x z))).toNat =
      F.pack (Fused.negative x z) (round F (EFT.Product.scale F) x.natAbs) := by
  have bound : Fused.write F .nearest 0x7ff8000000000000 (.finite x z) < 2^64 :=
    Fused.write_bound (f := F) (by decide) _ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  rfl

/-- A finite value is zero exactly for a zero code. -/
theorem val_zero_iff (a : Word) : val a = 0 ↔ a.toNat % F.sign = 0 := by
  have z : value F.n 0 = 0 := by simp [value]
  have p : 0 < a.toNat % F.sign → 0 < value F.n (a.toNat % F.sign) := fun h => by
    simpa [value] using increasing F.nt h
  unfold val EFT.signedVal
  dsimp only
  generalize a.toNat % F.sign = i at *
  constructor
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro n
    have := p n
    split at h <;> omega
  · rintro rfl
    rw [z]
    split <;> rfl

theorem div_code {a b : Word} (ha : finite a) (hb : finite b) (nb : val b ≠ 0) :
    (div a b).toNat = F.pack (decide (F.sign ≤ a.toNat) ^^ decide (F.sign ≤ b.toNat))
      (round F (value F.n (b.toNat % F.sign)) (value F.n (a.toNat % F.sign) * 2^F.q)) ∧
    0 < value F.n (b.toNat % F.sign) := by
  have nz := mt (val_zero_iff b).mpr nb
  have pos : 0 < value F.n (b.toNat % F.sign) := by
    simpa [value] using increasing F.nt (Nat.pos_of_ne_zero nz)
  refine ⟨?_, pos⟩
  have bound := (round_correct F pos (value F.n (a.toNat % F.sign) * 2^F.q)).1
  have room := F.room
  have two : F.sign + F.sign = 2^64 := by decide
  unfold div
  rw [BitVec.toNat_ofNat, fdiv_code ha hb nz, Nat.mod_eq_of_lt]
  unfold Format.pack
  split <;> omega

theorem sqrt_code {a : Word} (ha : a.toNat < F.inf) (na : a.toNat ≠ 0) :
    (sqrt a).toNat = root F.n F.q a.toNat F.last ∧
      RootRNE F.n F.q a.toNat (root F.n F.q a.toNat F.last) ∧ (sqrt a).toNat < F.inf := by
  have e := F.endpoint
  obtain ⟨bound, cuts⟩ := root_correct (q := F.q) (last := F.last) F.precision
    (show a.toNat ≤ F.last by omega) (by rw [e]; exact F.one)
  have room := F.room
  have two : F.sign < 2^64 := by decide
  have c : (sqrt a).toNat = root F.n F.q a.toNat F.last := by
    unfold sqrt
    rw [BitVec.toNat_ofNat, fsqrt_code ha na, Nat.mod_eq_of_lt (by omega)]
  exact ⟨c, cuts, by omega⟩

theorem sqrt_zero {a : Word} (ha : a.toNat % F.sign = 0) : sqrt a = a := by
  apply BitVec.eq_of_toNat_eq
  have := F.pos
  have lt := a.isLt
  unfold sqrt IEEE754.fsqrt
  dsimp only
  rw [ha, ite_eq_right (by omega), ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

/-! Comparisons. -/

private theorem key_eq {a : Word} (ha : finite a) :
    Ordered.word F a.toNat = Ordered.signed F (decide (F.sign ≤ a.toNat)) (a.toNat % F.sign) :=
  Ordered.word_of_nonnan F (by have := a.isLt; have : F.sign = 2^63 := rfl; omega) (Nat.le_of_lt ha)

/-- The keys of finite words are ordered as their values. -/
theorem key_order {a b : Word} (ha : finite a) (hb : finite b) :
    (Ordered.word F a.toNat < Ordered.word F b.toNat ↔ val a < val b) ∧
    0 < Ordered.word F a.toNat := by
  rw [key_eq ha, key_eq hb]
  have z : value F.n 0 = 0 := by simp [value]
  have up {i j : Nat} (h : i < j) : value F.n i < value F.n j := increasing F.nt h
  unfold finite at ha hb
  unfold val EFT.signedVal Ordered.signed Ordered.zero
  dsimp only
  generalize a.toNat % F.sign = i at *
  generalize b.toNat % F.sign = j at *
  have e : i = j → value F.n i = value F.n j := fun h => by rw [h]
  have lt := @up i j
  have gt := @up j i
  have pi := @up 0 i
  have pj := @up 0 j
  have zi : i = 0 → value F.n i = 0 := fun h => by rw [h, z]
  have zj : j = 0 → value F.n j = 0 := fun h => by rw [h, z]
  rw [z] at pi pj
  clear up z
  generalize value F.n i = v at *
  generalize value F.n j = w at *
  generalize F.inf = top at *
  by_cases sa : F.sign ≤ a.toNat <;> by_cases sb : F.sign ≤ b.toNat <;>
    simp only [sa, sb, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem lt_iff {a b : Word} (ha : finite a) (hb : finite b) :
    Ordered.ordLt F a.toNat b.toNat = true ↔ val a < val b := by
  have := key_order ha hb
  unfold Ordered.ordLt
  rw [decide_eq_true_eq]
  omega

theorem le_iff {a b : Word} (ha : finite a) (hb : finite b) :
    Ordered.ordLe F a.toNat b.toNat = true ↔ val a ≤ val b := by
  have := key_order ha hb
  have := key_order hb ha
  unfold Ordered.ordLe
  rw [decide_eq_true_eq]
  omega

theorem eq_iff {a b : Word} (ha : finite a) (hb : finite b) :
    Ordered.ordEq F a.toNat b.toNat = true ↔ val a = val b := by
  have := key_order ha hb
  have := key_order hb ha
  unfold Ordered.ordEq
  rw [decide_eq_true_eq]
  omega

/-! Words that are not finite. -/

def isNaN (a : Word) : Prop := F.inf < a.toNat % F.sign

def posInf : Word := 0x7ff0000000000000#64
def negInf : Word := 0xfff0000000000000#64

theorem word_cases (a : Word) : finite a ∨ a = posInf ∨ a = negInf ∨ isNaN a := by
  unfold finite isNaN posInf negInf
  have lt := a.isLt
  have e (n : Nat) (hn : n < 2^64) : a = BitVec.ofNat 64 n ↔ a.toNat = n := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [e _ (by decide), e _ (by decide), show F.inf = 0x7ff0000000000000 from rfl,
    show F.sign = 0x8000000000000000 from rfl]
  omega

/-- A NaN is not below, equal to or above any word. -/
theorem compare_nan {a b : Word} (h : isNaN a ∨ isNaN b) :
    Ordered.ordLt F a.toNat b.toNat = false ∧ Ordered.ordLe F a.toNat b.toNat = false ∧
      Ordered.ordEq F a.toNat b.toNat = false := by
  unfold Ordered.ordLt Ordered.ordLe Ordered.ordEq
  rcases h with h | h <;> rw [Ordered.word_nan h] <;> simp <;> omega

/-- The infinities are on both sides of all finite words. -/
theorem compare_inf {a : Word} (ha : finite a) :
    Ordered.ordLt F a.toNat posInf.toNat = true ∧ Ordered.ordLe F a.toNat posInf.toNat = true ∧
    Ordered.ordEq F a.toNat posInf.toNat = false ∧ Ordered.ordLt F posInf.toNat a.toNat = false ∧
    Ordered.ordLe F posInf.toNat a.toNat = false ∧ Ordered.ordLt F negInf.toNat a.toNat = true ∧
    Ordered.ordLe F negInf.toNat a.toNat = true ∧ Ordered.ordEq F a.toNat negInf.toNat = false ∧
    Ordered.ordLt F a.toNat negInf.toNat = false ∧ Ordered.ordLe F a.toNat negInf.toNat = false := by
  have p : Ordered.word F posInf.toNat = 2*F.inf+1 := by
    rw [show posInf.toNat = F.pack false F.inf from rfl, Ordered.word_pack F _ (Nat.le_refl _)]
    simp [Ordered.signed, Ordered.zero]; omega
  have n : Ordered.word F negInf.toNat = 1 := by
    rw [show negInf.toNat = F.pack true F.inf from rfl, Ordered.word_pack F _ (Nat.le_refl _)]
    simp [Ordered.signed, Ordered.zero]
  have k := key_eq ha
  unfold Ordered.signed Ordered.zero at k
  unfold finite at ha
  unfold Ordered.ordLt Ordered.ordLe Ordered.ordEq
  rw [p, n]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  split at k <;> omega

theorem read_nan {a : Word} (h : isNaN a) : Fused.read F a.toNat = .nan := by
  unfold isNaN at h
  unfold Fused.read
  dsimp only
  rw [ite_eq_left h]

/-- An operation with a NaN operand returns the word `0x7ff8000000000000`. -/
theorem nan_result {a b : Word} (h : isNaN a ∨ isNaN b) (c : Word) :
    add a b = 0x7ff8000000000000#64 ∧ mul a b = 0x7ff8000000000000#64 ∧
    div a b = 0x7ff8000000000000#64 ∧ fused a b c = 0x7ff8000000000000#64 := by
  have d : div a b = 0x7ff8000000000000#64 := by
    unfold isNaN at h
    unfold div IEEE754.fdiv
    dsimp only
    rw [ite_eq_left h]
  have s : add a b = 0x7ff8000000000000#64 := by
    unfold add
    rcases h with h | h <;> rw [read_nan h]
    · rfl
    · cases Fused.read F a.toNat <;> rfl
  have m : mul a b = 0x7ff8000000000000#64 := by
    unfold mul
    rcases h with h | h <;> rw [read_nan h]
    · rfl
    · cases Fused.read F a.toNat <;> rfl
  refine ⟨s, m, d, ?_⟩
  unfold fused Fused.fma
  rcases h with h | h <;> rw [read_nan h]
  · rfl
  · cases Fused.read F a.toNat <;> rfl

end AsIf.Float64
