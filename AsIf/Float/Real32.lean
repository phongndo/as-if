import AsIf.Float.LaneTwoProd
import AsIf.Float.Division

/-!
Binary32 words as rational numbers. Each operation returns a finite word within
`u*B + tiny` of the exact result when that result is at most `B` in magnitude.
The relative constant is slightly more than half an ULP.
-/

namespace AsIf.Real32
open Grid EFT EFT.Lane EFT.Product

set_option exponentiation.threshold 500

/-- The rational value of a finite word. -/
def rv (w : Word) : Rat := (val w : Rat) / 2^149

def u : Rat := 8388609 / 140737488355328
def tiny : Rat := 1 / 2^149

/-- `v` is close to `t`, on the scale of a bound `B` for the magnitude of `t`. -/
def Close (t v B : Rat) : Prop := t - v ≤ u*B + tiny ∧ v - t ≤ u*B + tiny

theorem spacing_le (k : Nat) : spacing F.n k = 1 ∨ spacing F.n k * 2^23 ≤ value F.n k := by
  change spacing (2^23) k = 1 ∨ spacing (2^23) k * 2^23 ≤ value (2^23) k
  by_cases h : k / 2^23 = 0
  · left; simp [spacing, h]
  · right
    rw [value, ite_eq_right h, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- Results below `2^100` do not overflow. -/
theorem in_range {x : Int} (h : x.natAbs ≤ 2^398) : round F (scale F) x.natAbs < F.inf := by
  have top : value F.n (227*2^23) = 2^249 := by decide +kernel
  have := round_mono F (a := x.natAbs) (b := scale F * value F.n (227*2^23)) (positive F)
    (positive F) (Nat.mul_le_mul_left _ (by rw [top]; exact h))
  rw [round_exact F (positive F) (by decide)] at this
  exact Nat.lt_of_le_of_lt this (by decide)

theorem rounded_close {x p : Int} (h : Rounded F x p) {B : Rat}
    (lo : -B ≤ (x : Rat)/2^298) (hi : (x : Rat)/2^298 ≤ B) :
    Close ((x : Rat)/2^298) ((p : Rat)/2^149) B := by
  have near : 2^24 * (x - 2^149*p).natAbs ≤ 2^149 * p.natAbs + 2^172 := by
    have := h.bound
    rw [← h.mag]
    change 2 * (x - (2^149 : Nat)*p).natAbs ≤ 2^149 * _ at this
    rcases spacing_le (round F (scale F) x.natAbs) with one | le
    · rw [one] at this
      omega
    · omega
  have cast {a b : Int} (h : a ≤ b) : (a : Rat) ≤ b := Rat.intCast_le_intCast.mpr h
  unfold Close u tiny
  rcases Int.le_total 0 p with pos | neg
  · have h1 := cast (show 2^24*(x - 2^149*p) ≤ 2^149*p + 2^172 by omega)
    have h2 := cast (show 2^24*(2^149*p - x) ≤ 2^149*p + 2^172 by omega)
    push_cast at h1 h2
    constructor <;> grind
  · have h1 := cast (show 2^24*(x - 2^149*p) ≤ 2^149*(-p) + 2^172 by omega)
    have h2 := cast (show 2^24*(2^149*p - x) ≤ 2^149*(-p) + 2^172 by omega)
    push_cast at h1 h2
    constructor <;> grind

/-- Results at most `2^100` are finite and close. -/
theorem word_close {x : Int} {w : Word} (h : RoundedWord x w) {B : Rat} (hB : B ≤ 2^100)
    (lo : -B ≤ (x : Rat)/2^298) (hi : (x : Rat)/2^298 ≤ B) :
    finite w ∧ Close ((x : Rat)/2^298) (rv w) B := by
  have small : x.natAbs ≤ 2^398 := by
    have h1 : (x : Rat) ≤ ((2^398 : Int) : Rat) := by push_cast; grind
    have h2 : ((-2^398 : Int) : Rat) ≤ x := by push_cast; grind
    have := Rat.intCast_le_intCast.mp h1
    have := Rat.intCast_le_intCast.mp h2
    omega
  have fin := h.iff.mpr (in_range small)
  exact ⟨fin, rounded_close (h.spec fin) lo hi⟩

private theorem unit : ((scale F : Int) : Rat) = 2^149 := by decide +kernel

variable {a b c : Word} {B : Rat}

theorem mul_close (ha : finite a) (hb : finite b) (hB : B ≤ 2^100)
    (lo : -B ≤ rv a * rv b) (hi : rv a * rv b ≤ B) :
    finite (mul a b) ∧ Close (rv a * rv b) (rv (mul a b)) B := by
  have eq : ((val a * val b : Int) : Rat)/2^298 = rv a * rv b := by
    unfold rv; push_cast; grind
  rw [← eq] at lo hi ⊢
  exact word_close (mul_result ha hb) hB lo hi

theorem fused_close (ha : finite a) (hb : finite b) (hc : finite c) (hB : B ≤ 2^100)
    (lo : -B ≤ rv a * rv b + rv c) (hi : rv a * rv b + rv c ≤ B) :
    finite (fused a b c) ∧ Close (rv a * rv b + rv c) (rv (fused a b c)) B := by
  have eq : ((val a * val b + val c * (scale F : Int) : Int) : Rat)/2^298 =
      rv a * rv b + rv c := by
    unfold rv
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, unit]
    grind
  rw [← eq] at lo hi ⊢
  exact word_close (fused_result ha hb hc) hB lo hi

theorem sum_word {x : Int} {w : Word} (h : Result x w) : RoundedWord (x * (scale F : Int)) w := by
  have same : round F (scale F) (x * (scale F : Int)).natAbs = round F 1 x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact cancel_scale F (positive F) _
  have pos : (0 : Int) < (scale F : Int) := Int.natCast_pos.mpr (positive F)
  constructor
  · rw [h.iff, same, Overflow]
    have := (round_correct F (by decide : 0 < 1) x.natAbs).1
    omega
  · intro fin
    have r := h.spec fin
    refine ⟨by rw [same]; exact r.fin, by rw [same]; exact r.mag, fun hx => r.pos ?_,
      fun hx => r.neg ?_⟩
    · exact Int.nonneg_of_mul_nonneg_left hx pos
    · exact Int.nonpos_of_mul_nonpos_left hx pos

theorem add_close (ha : finite a) (hb : finite b) (hB : B ≤ 2^100)
    (lo : -B ≤ rv a + rv b) (hi : rv a + rv b ≤ B) :
    finite (add a b) ∧ Close (rv a + rv b) (rv (add a b)) B := by
  have eq : (((val a + val b) * (scale F : Int) : Int) : Rat)/2^298 = rv a + rv b := by
    unfold rv
    rw [Rat.intCast_mul, Rat.intCast_add, unit]
    grind
  rw [← eq] at lo hi ⊢
  exact word_close (sum_word (add_result ha hb)) hB lo hi

theorem rv_neg (a : Word) : rv (neg a) = -rv a := by
  unfold rv; rw [neg_val]; push_cast; grind

theorem sub_close (ha : finite a) (hb : finite b) (hB : B ≤ 2^100)
    (lo : -B ≤ rv a - rv b) (hi : rv a - rv b ≤ B) :
    finite (sub a b) ∧ Close (rv a - rv b) (rv (sub a b)) B := by
  have := add_close (B := B) ha (finite_neg hb) hB
  rw [rv_neg, ← Rat.sub_eq_add_neg] at this
  exact this lo hi

/-- Binary32 division of words. -/
def div (a b : Word) : Word :=
  BitVec.ofNat 32 (Division.divide F 0x7fc00000 a.toNat b.toNat)

/-- A positive finite word is its own magnitude code. -/
theorem code_of_pos (h : 0 < rv a) :
    a.toNat < F.sign ∧ val a = value F.n a.toNat ∧ 0 < value F.n a.toNat := by
  have pos : 0 < val a := by
    apply Rat.intCast_lt_intCast.mp
    unfold rv at h
    push_cast
    grind
  unfold val signedVal at pos ⊢
  by_cases s : F.sign ≤ a.toNat
  · simp only [s, ↓reduceIte] at pos
    omega
  · have lt := Nat.lt_of_not_le s
    simp only [s, ↓reduceIte, Nat.mod_eq_of_lt lt] at pos ⊢
    exact ⟨lt, trivial, by omega⟩

theorem div_close (ha : finite a) (hb : finite b) (pa : 0 < rv a) (pb : 0 < rv b)
    (hB : B ≤ 2^100) (hi : rv a / rv b ≤ B) :
    finite (div a b) ∧ Close (rv a / rv b) (rv (div a b)) B := by
  obtain ⟨la, va, xa⟩ := code_of_pos pa
  obtain ⟨lb, vb, xb⟩ := code_of_pos pb
  unfold finite at ha hb
  rw [Nat.mod_eq_of_lt la] at ha
  rw [Nat.mod_eq_of_lt lb] at hb
  have na : a.toNat ≠ 0 := fun h => by simp [h, value] at xa
  have nb : b.toNat ≠ 0 := fun h => by simp [h, value] at xb
  have form : (div a b).toNat = round F (value F.n b.toNat) (value F.n a.toNat * 2^F.q) := by
    unfold div Division.divide
    simp only [Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb, Nat.not_le.mpr la, Nat.not_le.mpr lb,
      decide_false, Bool.xor_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Format.pack, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := (round_correct F xb (value F.n a.toNat * 2^F.q)).1
    exact Nat.lt_of_le_of_lt this (by decide)
  generalize hd : value F.n b.toNat = d at *
  generalize hn : value F.n a.toNat = n at *
  have qd : rv b = (d : Rat)/2^149 := by unfold rv; rw [vb]; rfl
  have qn : rv a = (n : Rat)/2^149 := by unfold rv; rw [va]; rfl
  have dpos : (0 : Rat) < d := by exact_mod_cast xb
  have ratio : rv a / rv b = (n : Rat)/d := by rw [qd, qn]; grind
  rw [ratio] at hi ⊢
  generalize ht : (n : Rat)/d = r at hi ⊢
  have rd : r*d = n := by rw [← ht]; grind
  have small : n ≤ d*2^100 := by
    have : (n : Rat) ≤ d*2^100 := by
      rw [← rd, Rat.mul_comm]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hi hB) (Rat.le_of_lt dpos)
    exact_mod_cast this
  have top : value F.n (227*2^23) = 2^249 := by decide +kernel
  have fin : round F d (n*2^F.q) < F.inf := by
    have := round_mono F (a := n*2^F.q) (b := d*value F.n (227*2^23)) xb xb
      (Nat.mul_le_mul_left _ (by rw [top]; change n*2^149 ≤ _; omega))
    rw [round_exact F xb (by decide)] at this
    exact Nat.lt_of_le_of_lt this (by decide)
  have err := round_error F xb _ fin
  have gap := spacing_le (round F d (n*2^F.q))
  have value_eq : rv (div a b) = (value F.n (round F d (n*2^F.q)) : Rat)/2^149 := by
    unfold rv val signedVal
    rw [form, Nat.mod_eq_of_lt (Nat.lt_trans fin F.room),
      ite_eq_right (Nat.not_le.mpr (Nat.lt_trans fin F.room))]
    rfl
  refine ⟨by unfold finite; rw [form, Nat.mod_eq_of_lt (Nat.lt_trans fin F.room)]; exact fin, ?_⟩
  rw [value_eq]
  generalize value F.n (round F d (n*2^F.q)) = k at *
  generalize spacing F.n (round F d (n*2^F.q)) = s at *
  change 2 * distance (d*k) (n*2^149) ≤ d*s at err
  have near : 2^24 * distance (d*k) (n*2^149) ≤ d*(k + 2^23) := by
    have : d*s*2^23 ≤ d*(k + 2^23) := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      omega
    omega
  unfold distance at near
  have h1 : 2^24*(d*k) ≤ d*(k + 2^23) + 2^24*(n*2^149) := by omega
  have h2 : 2^24*(n*2^149) ≤ d*(k + 2^23) + 2^24*(d*k) := by omega
  have cast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := by exact_mod_cast h
  have h1 := cast h1
  have h2 := cast h2
  push_cast at h1 h2
  rw [← rd] at h1 h2
  have g1 : (2^24 : Rat)*k ≤ k + 2^23 + 2^24*(r*2^149) := by
    apply Rat.le_of_mul_le_mul_left _ dpos
    grind
  have g2 : (2^24 : Rat)*(r*2^149) ≤ k + 2^23 + 2^24*k := by
    apply Rat.le_of_mul_le_mul_left _ dpos
    grind
  unfold Close u tiny
  constructor <;> grind

end AsIf.Real32
