import AsIf.Optimizations.QuantScale
import AsIf.X86.ISA.Semantics

/-!
The arithmetic of the instructions in the tiles of `kernels/x86_64/q4_columns.h` as that of
`AsIf.QuantScale` and `AsIf.QuantDot`.

A processor of this kind keeps the payload of a NaN operand, and the model of the kernel has one
chosen NaN word. `Like` is what holds between the two: the words are equal, or both are NaN.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open Grid Format Fused IEEE754 QuantDot QuantScale

/-- The word is a NaN. -/
def IsNaN (x : Nat) : Prop := binary32.inf < x % binary32.sign

/-- Two words are equal, or both are NaN. -/
def Like (x y : Nat) : Prop := x = y ∨ IsNaN x ∧ IsNaN y

theorem Like.refl (x : Nat) : Like x x := .inl rfl

theorem read_nan {x : Nat} (h : IsNaN x) : Fused.read binary32 x = .nan := by
  unfold Fused.read; exact ite_eq_left h

/-- An operation sees no difference between words that are alike. -/
theorem Like.read {x y : Nat} : Like x y → Fused.read binary32 x = Fused.read binary32 y
  | .inl h => by rw [h]
  | .inr h => by rw [read_nan h.1, read_nan h.2]

theorem isNaN_of_read {x : Nat} (h : Fused.read binary32 x = .nan) : IsNaN x := by
  unfold Fused.read at h
  dsimp only at h
  split at h
  · assumption
  · split at h <;> cases h

/-! ## The NaN of an operation -/

theorem quiet_nan {x : Nat} (h : IsNaN x) : IsNaN (quietNaN qbit32 x) := by
  unfold IsNaN quietNaN at *
  rw [show binary32.sign = 2^31 from rfl, Nat.or_mod_two_pow] at *
  exact Nat.lt_of_lt_of_le h Nat.left_le_or

theorem isNaN_iff {x : Nat} : isNaN binary32 x = true ↔ IsNaN x := decide_eq_true_iff

theorem nan2_nan (a b : Nat) : IsNaN (nan2 binary32 qbit32 qnan32 a b) := by
  unfold nan2
  split
  · exact quiet_nan (isNaN_iff.1 ‹_›)
  · split
    · exact quiet_nan (isNaN_iff.1 ‹_›)
    · unfold IsNaN; decide

theorem nan3_nan (a b c : Nat) : IsNaN (nan3 binary32 qbit32 qnan32 a b c) := by
  unfold nan3
  split
  · exact quiet_nan (isNaN_iff.1 ‹_›)
  · split
    · exact quiet_nan (isNaN_iff.1 ‹_›)
    · split
      · exact quiet_nan (isNaN_iff.1 ‹_›)
      · unfold IsNaN; decide

theorem quiet_lt {x : Nat} (h : x < 2^32) : quietNaN qbit32 x < 2^32 :=
  Nat.or_lt_two_pow h (by decide)

theorem nan2_lt {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    nan2 binary32 qbit32 qnan32 a b < 2^32 := by
  unfold nan2
  split
  · exact quiet_lt ha
  · split
    · exact quiet_lt hb
    · decide

theorem nan3_lt {a b c : Nat} (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32) :
    nan3 binary32 qbit32 qnan32 a b c < 2^32 := by
  unfold nan3
  split
  · exact quiet_lt ha
  · split
    · exact quiet_lt hb
    · split
      · exact quiet_lt hc
      · decide

/-! ## Writing a result -/

theorem pack_lt {k : Nat} (s : Bool) (h : k ≤ binary32.inf) : binary32.pack s k < 2^32 := by
  have e : binary32.inf < 2^31 := by decide
  unfold Format.pack
  rw [show binary32.sign = 2^31 from rfl]
  split <;> omega

theorem write_lt {nan : Nat} (h : nan < 2^32) (e : Exact) :
    writeMode binary32 .rn nan e < 2^32 := by
  cases e with
  | nan => exact h
  | infinity s => exact pack_lt s (Nat.le_refl _)
  | finite v z => exact pack_lt _ (roundMag_bound _ _ _ (Nat.two_pow_pos _) _)

/-- The same exact result, with one NaN word or another. -/
theorem write_like {n n' : Nat} (h : IsNaN n) (h' : IsNaN n') (e : Exact) :
    Like (writeMode binary32 .rn n e) (writeMode binary32 .rn n' e) := by
  cases e with
  | nan => exact .inr ⟨h, h'⟩
  | infinity | finite => exact .inl rfl

theorem write_nearest (nan : Nat) (e : Exact) :
    Fused.write binary32 .nearest nan e = writeMode binary32 .rn nan e := by
  cases e with
  | nan | infinity => rfl
  | finite v z =>
    simp only [Fused.write, writeMode, Fused.magnitude, roundMag_rn]

theorem add_nearest (a b : Exact) : a.add .nearest b = addExact .rn a b := by
  cases a <;> cases b <;> rfl

theorem mul_comm' (a b : Exact) : a.mul b = b.mul a := by
  cases a with
  | nan => cases b <;> rfl
  | infinity s => cases b <;> simp only [Exact.mul, Bool.xor_comm]
  | finite v z => cases b <;> simp only [Exact.mul, Int.mul_comm, Bool.xor_comm]

theorem add_comm' (a b : Exact) : addExact .rn a b = addExact .rn b a := by
  cases a with
  | nan => cases b <;> rfl
  | infinity s =>
    cases b with
    | nan | finite => rfl
    | infinity t =>
      by_cases h : s = t
      · subst h; rfl
      · simp only [addExact, h, Ne.symm h, ↓reduceIte]
  | finite v z =>
    cases b <;> simp only [addExact, Int.add_comm, Bool.and_comm, Bool.or_comm]

/-! ## The operations -/

theorem mul32_eq (a b : DWord) : (mul32 a b).toNat =
    fmul binary32 .rn (nan2 binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat := by
  unfold mul32 FloatOps.fmul IEEE754.fmul
  dsimp only
  rw [write_nearest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (write_lt (nan2_lt a.isLt b.isLt) _)]

theorem add32_eq (a b : DWord) : (add32 a b).toNat =
    fadd binary32 .rn (nan2 binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat := by
  unfold add32 FloatOps.fadd IEEE754.fadd
  dsimp only
  rw [write_nearest, add_nearest, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (write_lt (nan2_lt a.isLt b.isLt) _)]

theorem fmadd32_eq (a b c : DWord) : (fmadd32 a b c).toNat =
    IEEE754.fma binary32 .rn (nan3 binary32 qbit32 qnan32 a.toNat b.toNat c.toNat)
      a.toNat b.toNat c.toNat := by
  unfold fmadd32 FloatOps.fma IEEE754.fma Fused.fma
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [write_nearest, add_nearest, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (write_lt (nan3_lt a.isLt b.isLt c.isLt) _)]

variable {nan : Nat} {a b c : DWord} {x y z : Nat}

theorem mul_like (h : IsNaN nan) (ha : Like a.toNat x) (hb : Like b.toNat y) :
    Like (mul32 a b).toNat (fmul binary32 .rn nan x y) := by
  rw [mul32_eq]
  unfold IEEE754.fmul
  rw [ha.read, hb.read]
  exact write_like (nan2_nan ..) h _

theorem mul_like' (h : IsNaN nan) (ha : Like a.toNat x) (hb : Like b.toNat y) :
    Like (mul32 a b).toNat (fmul binary32 .rn nan y x) := by
  rw [mul32_eq]
  unfold IEEE754.fmul
  rw [ha.read, hb.read, mul_comm']
  exact write_like (nan2_nan ..) h _

theorem add_like (h : IsNaN nan) (ha : Like a.toNat x) (hb : Like b.toNat y) :
    Like (add32 a b).toNat (fadd binary32 .rn nan x y) := by
  rw [add32_eq]
  unfold IEEE754.fadd
  rw [ha.read, hb.read]
  exact write_like (nan2_nan ..) h _

theorem add_like' (h : IsNaN nan) (ha : Like a.toNat x) (hb : Like b.toNat y) :
    Like (add32 a b).toNat (fadd binary32 .rn nan y x) := by
  rw [add32_eq]
  unfold IEEE754.fadd
  rw [ha.read, hb.read, add_comm']
  exact write_like (nan2_nan ..) h _

/-- The factors in the other order. -/
theorem fma_like (h : IsNaN nan) (ha : Like a.toNat x) (hb : Like b.toNat y)
    (hc : Like c.toNat z) :
    Like (fmadd32 a b c).toNat (IEEE754.fma binary32 .rn nan y x z) := by
  rw [fmadd32_eq]
  unfold IEEE754.fma
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ha.read, hb.read, hc.read, mul_comm']
  exact write_like (nan3_nan ..) h _

/-- `VCVTDQ2PS` of the low 32 bits of an integer. -/
theorem cvt_dot (d : Int) : (cvtdq2ps .rn (BitVec.ofInt 32 d)).toNat = dotWord d := by
  unfold cvtdq2ps dotWord
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  unfold sInt32ToF
  dsimp only
  split
  · decide
  · split <;> exact pack_lt _ (roundMag_bound _ _ _ (by decide) _)

/-! ## The guarded step makes no NaN -/

/-- The accumulator is a number or an infinity. -/
def Sound (x : Nat) : Prop := ¬ IsNaN x

theorem Like.eq {x y : Nat} (h : Like x y) (s : Sound y) : x = y := h.resolve_right fun n => s n.2

theorem pack_sound {k : Nat} (s : Bool) (h : k ≤ binary32.inf) : Sound (binary32.pack s k) := by
  unfold Sound IsNaN
  rw [(packed s (Nat.lt_of_le_of_lt h binary32.room)).1]
  exact Nat.not_lt.2 h

/-- Products of checked scales and a dot product are finite, so a sum of them can only become an
infinity, and never a NaN. -/
theorem fused_sound {acc : Nat} {w x : QBlock} (hw : WeightBlock w) (hx : ActivationBlock x)
    (s : Sound acc) : Sound (fusedStep nan acc (w, x)) := by
  obtain ⟨sw, lw, qw⟩ := hw
  obtain ⟨sx, lx, qx⟩ := hx
  have bound := int4_int8_block32_bound w.quants x.quants lw lx
    (fun q h => by have := qw q h; omega) (fun q h => by have := qx q h; omega)
  obtain ⟨v, z, hs, -⟩ := rounded_scale nan sw sx
  have hd := read_dotWord (d := intDot w.quants x.quants) (by omega)
  unfold fusedStep IEEE754.fma
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hs, hd]
  cases ha : Fused.read binary32 acc with
  | nan => exact absurd (isNaN_of_read ha) s
  | infinity t => exact pack_sound t (Nat.le_refl _)
  | finite u t => exact pack_sound _ (roundMag_bound _ _ _ (Nat.two_pow_pos _) _)

end AsIf.X86.QuantColumns
