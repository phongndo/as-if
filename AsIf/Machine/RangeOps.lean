import AsIf.Machine.Range

/-!
The rest of the interval arithmetic: conversions between the formats, integers, and the tables
`Un.range`, `Bi.range` and `Tr.range` with a rule for every operation.
-/

namespace AsIf.Machine

open AsIf.Math64 Grid Format

set_option exponentiation.threshold 4000

namespace Range

variable {w a b c : W64}

/-! Binary32 -/

/-- The binary32 number with the code `i`, in units of `2^-149`. -/
def mag32 (i : Nat) : Nat :=
  cond (Nat.beq (i / 2^23) 0) i ((2^23 + i % 2^23) * 2^(i / 2^23 - 1))

theorem mag32_eq (i : Nat) : mag32 i = value 0x800000 i := by
  unfold mag32 value spacing
  change _ = ((if i / 2^23 = 0 then 0 else 2^23) + i % 2^23) * 2^(i / 2^23 - 1)
  cases h : Nat.beq (i / 2^23) 0 with
  | true =>
    have h := Nat.eq_of_beq_eq_true h
    have := Nat.div_add_mod i (2^23)
    rw [h] at this ⊢
    simp only [Bool.cond_true, ↓reduceIte]
    omega
  | false =>
    have h := Nat.ne_of_beq_eq_false h
    simp only [h, Bool.cond_false, ↓reduceIte]

/-- The exact conversion of a positive number or of one of which only little is known. -/
def widen (A : Abs) : Abs :=
  match A.ints.nats 32 with
  | (a, b) => cond (Nat.ble b 0x7f7fffff)
      (box ((mag32 a : Int) * 2^925) ((mag32 b : Int) * 2^925) 1 1)
      (match A with
        | .single => .num (-top) top
        | _ => .any)

theorem f2d_nan {x : W} (h : isNaN32 x = false) : isNaN64 (f2d x) = false := by
  have h : ¬ 0x7f800000 < x.toNat % 2^31 := of_decide_eq_false h
  unfold f2d Fused.read
  dsimp only
  change isNaN64 (match (if 0x7f800000 < x.toNat % 2^31 then Fused.Exact.nan else _) with
    | .nan => _ | e => _) = false
  rw [ite_eq_right h]
  split
  · rename_i g
    split at g <;> cases g
  · split
    · cases decide (binary32.sign ≤ x.toNat) <;> decide +kernel
    · exact nan_iff.mpr (store_rounds _ _).nan

theorem f2d_rounds {x : W} (h : x.toNat ≤ 0x7f7fffff) :
    Rounds ((mag32 x.toNat : Int) * 2^925) 1 (f2d x) := by
  have e : Fused.read binary32 x.toNat = .finite (mag32 x.toNat) false := by
    unfold Fused.read
    dsimp only
    rw [mag32_eq]
    change (if 0x7f800000 < x.toNat % 2^31 then _ else if x.toNat % 2^31 = 0x7f800000 then _ else
      Fused.Exact.finite (if decide (2^31 ≤ x.toNat) = true then
        -(value 0x800000 (x.toNat % 2^31) : Int) else (value 0x800000 (x.toNat % 2^31) : Int))
        (decide (2^31 ≤ x.toNat))) = _
    rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      decide_eq_false (by omega)]
    rfl
  unfold f2d
  rw [e]
  exact store_rounds _ _

theorem widen_has {A : Abs} (ha : A.Has a) : (widen A).Has (f2d (lo a)) := by
  have h := ha.ints.nats (k := 32) (by decide)
  rw [← BitVec.toNat_setWidth] at h
  change _ ≤ (lo a).toNat ∧ (lo a).toNat ≤ _ at h
  unfold widen
  cases e : Nat.ble (A.ints.nats 32).2 0x7f7fffff with
  | true =>
    have g := Nat.ble_eq.mp e
    have mono {i j : Nat} (h : i ≤ j) : (mag32 i : Int) * 2^925 ≤ (mag32 j : Int) * 2^925 := by
      refine Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) (Int.pow_nonneg (by decide))
      rw [mag32_eq, mag32_eq]
      exact monotone (by decide) h
    dsimp only
    rw [e, Bool.cond_true]
    exact box_has (f2d_rounds (Nat.le_trans h.2 g)) (mono h.1) (mono h.2) (Nat.le_refl _)
      (Nat.le_refl _)
  | false =>
    dsimp only
    rw [e, Bool.cond_false]
    split
    · have g := f2d_nan ha
      exact ⟨g, (nan_iff.mp g).1, (nan_iff.mp g).2⟩
    · trivial

theorem d2f_nan (h : isNaN64 a = false) : isNaN32 (d2f a) = false := by
  have h : ¬ 0x7ff0000000000000 < a.toNat % 2^63 := of_decide_eq_false h
  have pack (s : Bool) {m : Nat} (hm : m ≤ 0x7f800000) :
      isNaN32 (BitVec.ofNat 32 (binary32.pack s m)) = false := by
    unfold isNaN32
    rw [BitVec.toNat_ofNat]
    refine decide_eq_false ?_
    change ¬ 0x7f800000 < (if s = true then 2^31 + m else m) % 2^32 % 2^31
    split <;> omega
  unfold d2f Fused.read
  dsimp only
  change isNaN32 (match (if 0x7ff0000000000000 < a.toNat % 2^63 then Fused.Exact.nan else _) with
    | .nan => _ | .infinity s => _ | .finite v z => _) = false
  rw [ite_eq_right h]
  split
  · rename_i g
    split at g <;> cases g
  · exact pack _ (Nat.le_refl _)
  · exact pack _ (round_correct binary32 (Nat.pow_pos (by decide)) _).1

/-! Integers -/

theorem of_nats {n0 n1 : Nat} (h0 : n0 ≤ w.toNat) (h1 : w.toNat ≤ n1) :
    (Abs.word n0 n1).Has w :=
  ⟨w.toNat, Int.ofNat_le.mpr h0, Int.ofNat_le.mpr h1, ofInt_toNat w⟩

theorem of_ints {n0 n1 : Int} (h0 : n0 ≤ w.toInt) (h1 : w.toInt ≤ n1) : (Abs.word n0 n1).Has w :=
  ⟨w.toInt, h0, h1, (BitVec.ofInt_toInt (x := w)).symm⟩

theorem of_bit (b : Bool) : (Abs.word 0 1).Has (bit64 b) := by
  cases b
  · exact ⟨0, by decide, by decide, rfl⟩
  · exact ⟨1, by decide, by decide, rfl⟩

theorem Abs.Has.nats {A : Abs} (h : A.Has w) :
    (A.ints.nats 64).1 ≤ w.toNat ∧ w.toNat ≤ (A.ints.nats 64).2 := by
  have := h.ints.nats (Nat.le_refl 64)
  rwa [Nat.mod_eq_of_lt w.isLt] at this

/-- Sums, differences and products of integers. -/
def joined (A B : Abs) (f : Int → Int → Int → Int → Int × Int) : Abs :=
  match A.ints, B.ints with
  | ⟨p, a, b⟩, ⟨q, c, d⟩ => match f a b c d with
    | (x, y) => (Ints.mk (p && q) x y).abs

theorem joined_has {A B : Abs} {f : Int → Int → Int → Int → Int × Int} {r : W64}
    (g : Int → Int → Int)
    (ha : A.Has a) (hb : B.Has b)
    (hf : ∀ {p q s t x y : Int}, p ≤ x → x ≤ q → s ≤ y → y ≤ t →
      (f p q s t).1 ≤ g x y ∧ g x y ≤ (f p q s t).2)
    (full : ∀ x y, a = BitVec.ofInt 64 x → b = BitVec.ofInt 64 y → r = BitVec.ofInt 64 (g x y))
    (half : ∀ x y, lo a = BitVec.ofInt 32 x → lo b = BitVec.ofInt 32 y →
      lo r = BitVec.ofInt 32 (g x y)) : (joined A B f).Has r := by
  obtain ⟨x, x0, x1, xf, xl⟩ := ha.ints
  obtain ⟨y, y0, y1, yf, yl⟩ := hb.ints
  have h := hf x0 x1 y0 y1
  exact Ints.abs_has ⟨g x y, h.1, h.2, fun e => by
    rw [Bool.and_eq_true] at e
    exact full x y (xf e.1) (yf e.2), half x y xl yl⟩

def sums (a b c d : Int) : Int × Int := (a + c, b + d)
def differences (a b c d : Int) : Int × Int := (a - d, b - c)

theorem ofInt_sub' (n : Nat) (x y : Int) :
    BitVec.ofInt n (x - y) = BitVec.ofInt n x - BitVec.ofInt n y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem add_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (joined A B sums).Has (a + b) :=
  joined_has (· + ·) ha hb (fun _ _ _ _ => by unfold sums; omega)
    (fun x y h g => by rw [h, g, BitVec.ofInt_add])
    fun x y h g => by
      unfold lo at *
      rw [BitVec.setWidth_add _ _ (by decide), h, g, BitVec.ofInt_add]

theorem sub_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) :
    (joined A B differences).Has (a - b) :=
  joined_has (· - ·) ha hb (fun _ _ _ _ => by unfold differences; omega)
    (fun x y h g => by rw [h, g, ofInt_sub'])
    fun x y h g => by
      unfold lo at *
      rw [show (a - b).setWidth 32 = a.setWidth 32 - b.setWidth 32 by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
        omega, h, g, ofInt_sub']

theorem mul_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (joined A B corners).Has (a * b) :=
  joined_has (· * ·) ha hb corners_spec
    (fun x y h g => by rw [h, g, BitVec.ofInt_mul])
    fun x y h g => by
      unfold lo at *
      rw [BitVec.setWidth_mul _ _ (by decide), h, g, BitVec.ofInt_mul]

/-- A constant shift count. -/
def shift (B : Abs) (f : Nat → Abs) (e : Abs) : Abs :=
  match B.ints.nats 64 with
  | (c, d) => cond (Nat.beq c d) (force (c % 64) f) e

theorem shift_has {B : Abs} {f : Nat → Abs} {e : Abs} {r : W64} (hb : B.Has b)
    (hf : (f (b.toNat % 64)).Has r) (he : e.Has r) : (shift B f e).Has r := by
  have h := hb.nats
  unfold shift
  dsimp only
  rw [force_eq]
  cases g : Nat.beq (B.ints.nats 64).1 (B.ints.nats 64).2 with
  | false => exact he
  | true =>
    have g := Nat.eq_of_beq_eq_true g
    rw [Bool.cond_true, show (B.ints.nats 64).1 = b.toNat by omega]
    exact hf

theorem ofInt_shl (n c : Nat) (z : Int) :
    BitVec.ofInt n z <<< c = BitVec.ofInt n (z * 2^c) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, show (2:Int)^c = ((2^c : Nat) : Int) by rw [Int.natCast_pow]; rfl,
    BitVec.ofInt_natCast, BitVec.toNat_ofNat]

def shlRange (A B : Abs) : Abs := shift B (fun c => match A.ints with
  | ⟨true, a, b⟩ => .step c a b
  | ⟨false, a, b⟩ => .half (a * 2^c) (b * 2^c)) .any

theorem shlRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) :
    (shlRange A B).Has (a <<< (b.toNat % 64)) := by
  refine shift_has hb ?_ trivial
  generalize b.toNat % 64 = c
  obtain ⟨z, h0, h1, f, l⟩ := ha.ints
  have p : (0:Int) ≤ 2^c := Int.pow_nonneg (by decide)
  split
  · rename_i x y e
    rw [e] at f h0 h1
    exact ⟨z, h0, h1, by rw [f rfl, ofInt_shl]⟩
  · rename_i x y e
    rw [e] at h0 h1
    refine ⟨z * 2^c, Int.mul_le_mul_of_nonneg_right h0 p, Int.mul_le_mul_of_nonneg_right h1 p, ?_⟩
    rw [← ofInt_shl, ← l]
    unfold lo
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64), Nat.mod_mul_mod]

def shrRange (A B : Abs) : Abs :=
  match A.ints.nats 64 with
  | (a, b) => shift B (fun c => .word (a / 2^c : Nat) (b / 2^c : Nat)) (.word 0 b)

theorem shrRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) :
    (shrRange A B).Has (a >>> (b.toNat % 64)) := by
  have h := ha.nats
  have e : (a >>> (b.toNat % 64)).toNat = a.toNat / 2^(b.toNat % 64) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine shift_has hb (of_nats ?_ ?_) (of_nats (Nat.zero_le _) ?_) <;> rw [e]
  · exact Nat.div_le_div_right h.1
  · exact Nat.div_le_div_right h.2
  · exact Nat.le_trans (Nat.div_le_self _ _) h.2

def sarRange (A B : Abs) : Abs :=
  match A.ints.signed 64 with
  | (a, b) => shift B (fun c => .word (a / 2^c) (b / 2^c)) .any

theorem sarRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) :
    (sarRange A B).Has (a.sshiftRight (b.toNat % 64)) := by
  have h := ha.ints.signed (k := 64) (by decide) (by decide)
  rw [BitVec.setWidth_eq] at h
  have p : (0:Int) < 2^(b.toNat % 64) := Int.pow_pos (by decide)
  have e : (a.sshiftRight (b.toNat % 64)).toInt = a.toInt / 2^(b.toNat % 64) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.natCast_pow]
    rfl
  refine shift_has hb (of_ints ?_ ?_) trivial <;> rw [e]
  · exact Int.ediv_le_ediv p h.1
  · exact Int.ediv_le_ediv p h.2

def andRange (A B : Abs) : Abs :=
  .word 0 (Nat.min (A.ints.nats 64).2 (B.ints.nats 64).2)

theorem andRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (andRange A B).Has (a &&& b) := by
  refine of_nats (Nat.zero_le _) ?_
  rw [BitVec.toNat_and]
  exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left ha.nats.2,
    Nat.le_trans Nat.and_le_right hb.nats.2⟩

/-- All bits up to the first one of `n`. -/
def ones (n : Nat) : Nat := 2^(n.log2 + 1) - 1

theorem lt_ones {x n : Nat} (h : x ≤ n) : x < 2^(n.log2 + 1) :=
  Nat.lt_of_le_of_lt h Nat.lt_log2_self

/-- No bit of a number up to `b` meets a bit of `c`. -/
def apart (b c : Nat) : Bool := Nat.beq (c % 2^(b.log2 + 1)) 0

theorem or_apart {x b c : Nat} (h : x ≤ b) (e : apart b c = true) : c ||| x = c + x := by
  have e := Nat.eq_of_beq_eq_true e
  have d : c = 2^(b.log2 + 1) * (c / 2^(b.log2 + 1)) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)).symm
  rw [d]
  exact (Nat.two_pow_add_eq_or_of_lt (lt_ones h) _).symm

/-- With one constant that has no common bits, such as an exponent, this is the sum. -/
def orRange (A B : Abs) : Abs :=
  match A.ints.nats 64, B.ints.nats 64 with
  | (a, b), (c, d) =>
    cond (Nat.beq c d && apart b c) (.word (a + c : Nat) (b + c : Nat))
      (cond (Nat.beq a b && apart d a) (.word (a + c : Nat) (a + d : Nat))
        (.word (Nat.max a c) (ones (Nat.max b d))))

theorem orRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (orRange A B).Has (a ||| b) := by
  have h := ha.nats
  have g := hb.nats
  unfold orRange
  generalize A.ints.nats 64 = p at h ⊢
  generalize B.ints.nats 64 = q at g ⊢
  dsimp only
  cases e : (Nat.beq q.1 q.2 && apart p.2 q.1) with
  | true =>
    rw [Bool.and_eq_true] at e
    have c := Nat.eq_of_beq_eq_true e.1
    have o := or_apart h.2 e.2
    refine of_nats ?_ ?_ <;>
      rw [BitVec.toNat_or, Nat.or_comm, show b.toNat = q.1 by omega, o] <;> omega
  | false =>
    cases e : (Nat.beq p.1 p.2 && apart q.2 p.1) with
    | true =>
      rw [Bool.and_eq_true] at e
      have c := Nat.eq_of_beq_eq_true e.1
      have o := or_apart g.2 e.2
      refine of_nats ?_ ?_ <;> rw [BitVec.toNat_or, show a.toNat = p.1 by omega, o] <;> omega
    | false =>
      refine of_nats ?_ ?_ <;> rw [BitVec.toNat_or]
      · exact Nat.max_le.mpr ⟨Nat.le_trans h.1 Nat.left_le_or, Nat.le_trans g.1 Nat.right_le_or⟩
      · exact Nat.le_sub_one_of_lt (Nat.or_lt_two_pow
          (lt_ones (Nat.le_trans h.2 (Nat.le_max_left _ _)))
          (lt_ones (Nat.le_trans g.2 (Nat.le_max_right _ _))))

def xorRange (A B : Abs) : Abs := .word 0 (ones (Nat.max (A.ints.nats 64).2 (B.ints.nats 64).2))

theorem xorRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (xorRange A B).Has (a ^^^ b) := by
  refine of_nats (Nat.zero_le _) ?_
  rw [BitVec.toNat_xor]
  exact Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow
    (lt_ones (Nat.le_trans ha.nats.2 (Nat.le_max_left _ _)))
    (lt_ones (Nat.le_trans hb.nats.2 (Nat.le_max_right _ _))))

/-! Sums with one infinite operand -/

/-- A result that is only known to be no NaN, if `p` holds. -/
def Abs.orNum (R : Abs) (p : Bool) : Abs :=
  match R with
  | .any => cond p (.num (-top) top) .any
  | R => R

theorem orNum_has {R : Abs} {p : Bool} (h : R.Has w) (g : p = true → isNaN64 w = false) :
    (R.orNum p).Has w := by
  unfold Abs.orNum
  split
  · cases p with
    | false => trivial
    | true => exact ⟨g rfl, (nan_iff.mp (g rfl)).1, (nan_iff.mp (g rfl)).2⟩
  · exact h

theorem write_num {e : Fused.Exact} (h : e ≠ .nan) :
    isNaN64 (BitVec.ofNat 64 (Fused.write Float64.F .nearest 0x7ff8000000000000 e)) = false := by
  have pack (s : Bool) {m : Nat} (hm : m ≤ 0x7ff0000000000000) :
      isNaN64 (BitVec.ofNat 64 (Float64.F.pack s m)) = false := by
    unfold isNaN64
    rw [BitVec.toNat_ofNat]
    refine decide_eq_false ?_
    change ¬ 0x7ff0000000000000 < (if s = true then 2^63 + m else m) % 2^64 % 2^63
    split <;> omega
  cases e with
  | nan => exact absurd rfl h
  | infinity s => exact pack s (Nat.le_refl _)
  | finite v z => exact pack _ (round_correct Float64.F (Nat.pow_pos (by decide)) _).1

/-- What `read` gives for a word that is no NaN: an infinity, or its value. -/
theorem read_num (h : isNaN64 a = false) : Fused.read Float64.F a.toNat ≠ .nan := by
  have h : ¬ 0x7ff0000000000000 < a.toNat % 2^63 := of_decide_eq_false h
  unfold Fused.read
  dsimp only
  change (if 0x7ff0000000000000 < a.toNat % 2^63 then _ else _) ≠ _
  rw [ite_eq_right h]
  split <;> nofun

theorem scale_num {e : Fused.Exact} {q : Nat} (h : e ≠ .nan) : e.scale q ≠ .nan := by
  cases e <;> first | exact absurd rfl h | nofun

theorem add_num {x : Fused.Exact} {v : Int} {z : Bool} (h : x ≠ .nan) :
    (Fused.Exact.finite v z).add .nearest x ≠ .nan ∧ x.add .nearest (.finite v z) ≠ .nan := by
  cases x <;> first | exact absurd rfl h | exact ⟨nofun, nofun⟩

theorem dadd_num (h : Float64.finite a ∧ isNaN64 b = false ∨ isNaN64 a = false ∧ Float64.finite b) :
    isNaN64 (dadd a b) = false := by
  refine write_num (scale_num ?_)
  rcases h with ⟨h, g⟩ | ⟨g, h⟩ <;> rw [Float64.read_val h]
  · exact (add_num (read_num g)).1
  · exact (add_num (read_num g)).2

theorem dfma_num (ha : Float64.finite a) (hb : Float64.finite b) (hc : isNaN64 c = false) :
    isNaN64 (dfma a b c) = false := by
  refine write_num ?_
  rw [Float64.read_val ha, Float64.read_val hb]
  exact (add_num (scale_num (read_num hc))).1

theorem isSome_num {A : Abs} (ha : A.Has a) (e : A.nums.isSome = true) : isNaN64 a = false := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp e
  exact (ha.nums (a := x.1) (b := x.2) e).1

theorem isSome_finite {A : Abs} (ha : A.Has a) (e : A.inner.isSome = true) : Float64.finite a := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp e
  exact (ha.inner (a := x.1) (b := x.2) e).1

def addAll (A B : Abs) : Abs := (addRange A B).orNum
  (A.inner.isSome && B.nums.isSome || A.nums.isSome && B.inner.isSome)

theorem addAll_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (addAll A B).Has (dadd a b) :=
  orNum_has (addRange_has ha hb) fun e => by
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at e
    exact dadd_num (e.imp (fun e => ⟨isSome_finite ha e.1, isSome_num hb e.2⟩)
      fun e => ⟨isSome_num ha e.1, isSome_finite hb e.2⟩)

theorem neg_parts (a : W64) : (dneg a).toNat % 2^63 = a.toNat % 2^63 ∧
    (2^63 ≤ (dneg a).toNat ↔ a.toNat < 2^63) := by
  have h := key_abs a
  have g := key_abs (dneg a)
  have e : (dneg a).toNat = a.toNat ^^^ 2^63 := by
    unfold dneg Float64.neg
    rw [BitVec.toNat_xor]
    rfl
  have m : (dneg a).toNat % 2^63 = a.toNat % 2^63 := by
    rw [e]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : i < 63
    · simp [hi, show 63 ≠ i by omega]
    · simp [hi]
  have flip : (dneg a).toNat.testBit 63 = !(a.toNat.testBit 63) := by
    rw [e, Nat.testBit_xor, Nat.testBit_two_pow]
    simp
  have la := a.isLt
  have ln := (dneg a).isLt
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at flip
  refine ⟨m, ?_⟩
  by_cases h : a.toNat < 2^63
  · have hx : a.toNat / 2^63 % 2 ≠ 1 := by omega
    simp [hx] at flip
    omega
  · have hx : a.toNat / 2^63 % 2 = 1 := by omega
    simp [hx] at flip
    omega

theorem key_neg (a : W64) : key (dneg a) = -key a := by
  have := neg_parts a
  rw [key_eq, key_eq]
  split <;> split <;> omega

theorem isNaN64_neg (h : isNaN64 b = false) : isNaN64 (dneg b) = false := by
  have h := nan_iff.mp h
  exact nan_iff.mpr (by rw [key_neg]; omega)

def subAll (A B : Abs) : Abs := (subRange A B).orNum
  (A.inner.isSome && B.nums.isSome || A.nums.isSome && B.inner.isSome)

theorem subAll_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (subAll A B).Has (dsub a b) :=
  orNum_has (subRange_has ha hb) fun e => by
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at e
    exact dadd_num (e.imp (fun e => ⟨isSome_finite ha e.1, isNaN64_neg (isSome_num hb e.2)⟩)
      fun e => ⟨isSome_num ha e.1, Float64.finite_neg (isSome_finite hb e.2)⟩)

def fmaAll (A B C : Abs) : Abs := (fmaRange A B C).orNum
  (A.inner.isSome && B.inner.isSome && C.nums.isSome)

theorem fmaAll_has {A B C : Abs} (ha : A.Has a) (hb : B.Has b) (hc : C.Has c) :
    (fmaAll A B C).Has (dfma a b c) :=
  orNum_has (fmaRange_has ha hb hc) fun e => by
    rw [Bool.and_eq_true, Bool.and_eq_true] at e
    exact dfma_num (isSome_finite ha e.1.1) (isSome_finite hb e.1.2) (isSome_num hc e.2)

/-! ### The tables -/

/-- What is known about a word that is one of two. For numbers with different signs the keys say
more than the words. -/
def Abs.hull : Abs → Abs → Abs
  | .word a b, .word c d => match Abs.nums (.word a b), Abs.nums (.word c d) with
    | some (x, y), some (z, u) => cond (leb 0 x && leb 0 z) (.word (least a c) (most b d))
        (.num (least x z) (most y u))
    | _, _ => .word (least a c) (most b d)
  | .half a b, .half c d => .half (least a c) (most b d)
  | .single, .single => .single
  | A, B => match A.nums, B.nums with
    | some (a, b), some (c, d) => .num (least a c) (most b d)
    | _, _ => .any

theorem hull_num {A B : Abs} (h : A.Has w ∨ B.Has w) : (match A.nums, B.nums with
    | some (a, b), some (c, d) => Abs.num (least a c) (most b d)
    | _, _ => .any).Has w := by
  split
  · rename_i a b c d ea eb
    have := least_le a c
    have := le_most b d
    rcases h with h | h
    · have g := h.nums ea
      exact ⟨g.1, by omega, by omega⟩
    · have g := h.nums eb
      exact ⟨g.1, by omega, by omega⟩
  · trivial

theorem hull_has {A B : Abs} (h : A.Has w ∨ B.Has w) : (A.hull B).Has w := by
  have wide {a b c d : Int} {P : Int → Prop}
      (h : (∃ z, a ≤ z ∧ z ≤ b ∧ P z) ∨ (∃ z, c ≤ z ∧ z ≤ d ∧ P z)) :
      ∃ z, least a c ≤ z ∧ z ≤ most b d ∧ P z := by
    have := least_le a c
    have := le_most b d
    rcases h with ⟨z, h0, h1, h⟩ | ⟨z, h0, h1, h⟩ <;> exact ⟨z, by omega, by omega, h⟩
  unfold Abs.hull
  split
  · split
    · rename_i a b c d x y z u ea eb
      cases leb 0 x && leb 0 z with
      | true => exact wide h
      | false =>
        have g := hull_num h
        rw [ea, eb] at g
        exact g
    · exact wide h
  · exact wide h
  · exact h.elim id id
  · exact hull_num h

def selRange (C A B : Abs) : Abs :=
  match C.ints.nats 64 with
  | (c, d) => cond (Nat.beq d 0) B (cond (Nat.beq c 0) (A.hull B) A)

theorem selRange_has {C A B : Abs} (hc : C.Has c) (ha : c ≠ 0#64 → A.Has a)
    (hb : c = 0#64 → B.Has b) : (selRange C A B).Has (cond (c == 0#64) b a) := by
  have h := hc.nats
  unfold selRange
  dsimp only
  by_cases z : c = 0#64
  · have hb := hb z
    rw [beq_iff_eq.mpr z, Bool.cond_true]
    have h1 : (C.ints.nats 64).1 ≤ 0 := by rw [z] at h; exact h.1
    cases Nat.beq (C.ints.nats 64).2 0 with
    | true => exact hb
    | false =>
      rw [Nat.le_zero.mp h1]
      exact hull_has (.inr hb)
  · have ha := ha z
    rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false]
    cases e : Nat.beq (C.ints.nats 64).2 0 with
    | true =>
      refine absurd (BitVec.eq_of_toNat_eq ?_) z
      have := Nat.eq_of_beq_eq_true e
      exact Nat.le_zero.mp (by omega)
    | false =>
      cases Nat.beq (C.ints.nats 64).1 0 with
      | true => exact hull_has (.inl ha)
      | false => exact ha

/-- Sign changes. -/
def negRange (A : Abs) : Abs :=
  match A.nums with
  | some (a, b) => .num (-b) (-a)
  | none => .any

theorem negRange_has {A : Abs} (ha : A.Has a) : (negRange A).Has (dneg a) := by
  unfold negRange
  split
  · rename_i x y e
    obtain ⟨n, h0, h1⟩ := ha.nums e
    rw [nan_iff] at n
    refine ⟨?_, ?_, ?_⟩
    · rw [nan_iff, key_neg]; omega
    · rw [key_neg]; omega
    · rw [key_neg]; omega
  · trivial

/-- The code without the sign, as an integer. -/
def absRange (A : Abs) : Abs :=
  match A.nums with
  | some (a, b) => .word (most 0 (most a (-b))) (most b (-a))
  | none => .word 0 (2^63-1)

theorem abs_toNat (a : W64) : (dabs a).toNat = a.toNat % 2^63 := by
  unfold dabs
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 63

theorem absRange_has {A : Abs} (ha : A.Has a) : (absRange A).Has (dabs a) := by
  have t := abs_toNat a
  have k := key_abs a
  unfold absRange
  split
  · rename_i x y e
    obtain ⟨n, h0, h1⟩ := ha.nums e
    have m1 := le_most 0 (most x (-y))
    have m2 := le_most x (-y)
    have m3 := le_most y (-x)
    have u0 : most 0 (most x (-y)) ≤ (dabs a).toNat :=
      most_le (Int.natCast_nonneg _) (most_le (by omega) (by omega))
    exact ⟨(dabs a).toNat, u0, by omega, ofInt_toNat _⟩
  · exact ⟨(dabs a).toNat, by omega, by omega, ofInt_toNat _⟩

def zextRange (n : Nat) (A : Abs) : Abs :=
  cond (Nat.ble 65 n) .any (match A.ints.nats n with
    | (a, b) => cond (Nat.ble 32 n && Nat.beq a 0 && Nat.beq b (2^n-1))
      (match A.ints with
        | ⟨_, c, d⟩ => cond (leb (d - c) 0xfffffffe) (.half c d) (.word a b))
      (.word a b))

theorem zextRange_has {n : Nat} {A : Abs} (ha : A.Has a) :
    (zextRange n A).Has ((a.setWidth n).setWidth 64) := by
  unfold zextRange
  cases e : Nat.ble 65 n with
  | true => trivial
  | false =>
    have e := ble_not.mp e
    have h := ha.ints.nats (k := n) (by omega)
    have t : ((a.setWidth n).setWidth 64).toNat = a.toNat % 2^n := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
      have := Nat.mod_le a.toNat (2^n)
      have := a.isLt
      omega
    rw [Bool.cond_false]
    dsimp only
    cases g : (Nat.ble 32 n && Nat.beq (A.ints.nats n).1 0 &&
        Nat.beq (A.ints.nats n).2 (2^n-1)) with
    | false => exact of_nats (by rw [t]; exact h.1) (by rw [t]; exact h.2)
    | true =>
      rw [Bool.cond_true]
      cases leb (A.ints.b - A.ints.a) 0xfffffffe with
      | false => exact of_nats (by rw [t]; exact h.1) (by rw [t]; exact h.2)
      | true =>
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at g
        obtain ⟨z, h0, h1, _, l⟩ := ha.ints
        refine ⟨z, h0, h1, ?_⟩
        rw [← l]
        unfold lo
        rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ g.1.1]

def sextRange (n : Nat) (A : Abs) : Abs :=
  cond (Nat.beq n 0 || Nat.ble 65 n) .any (match A.ints.signed n with
    | (a, b) => .word a b)

theorem sextRange_has {n : Nat} {A : Abs} (ha : A.Has a) :
    (sextRange n A).Has ((a.setWidth n).signExtend 64) := by
  unfold sextRange
  cases e : (Nat.beq n 0 || Nat.ble 65 n) with
  | true => trivial
  | false =>
    rw [Bool.or_eq_false_iff, ble_not] at e
    have n0 := Nat.ne_of_beq_eq_false e.1
    have h := ha.ints.signed (k := n) (by omega) (by omega)
    have t : ((a.setWidth n).signExtend 64).toInt = (a.setWidth n).toInt :=
      BitVec.toInt_signExtend_of_le (by omega)
    exact of_ints (by rw [t]; exact h.1) (by rw [t]; exact h.2)

end Range

open Range

/-- What is known about the result of an operation. -/
def Un.range : Un → Abs → Abs
  | .zext w, A => zextRange w A
  | .sext w, A => sextRange w A
  | .clz w, _ => .word 0 w
  | .dneg, A => negRange A
  | .dabs, A => absRange A
  | .dsqrt, A => rootRange A
  | .drint, A => wholeRange (nearestInt · (2^1074)) A
  | .dfloor, A => wholeRange (· / 2^1074) A
  | .dceil, A => wholeRange (fun n => -((-n) / 2^1074)) A
  | .dtrunc, A => wholeRange (·.tdiv (2^1074)) A
  | .s2d, A => widen A
  | .d2s, A => match A.nums with
    | some _ => .single
    | none => .any
  | .i2d w, A => ofSigned w A
  | .u2d w, A => ofUnsigned w A
  | .d2iX w, A | .d2iA w, A => cutRange w A
  | _, _ => .any

def Bi.range : Bi → Abs → Abs → Abs
  | .add, A, B => joined A B sums
  | .sub, A, B => joined A B differences
  | .mul, A, B => joined A B corners
  | .and, A, B => andRange A B
  | .or, A, B => orRange A B
  | .xor, A, B => xorRange A B
  | .shl, A, B => shlRange A B
  | .shr, A, B => shrRange A B
  | .sar, A, B => sarRange A B
  | .eq, _, _ | .ult, _, _ | .slt, _, _ | .dlt, _, _ | .dle, _, _ | .deq, _, _ | .duno, _, _
  | .slts, _, _ | .sles, _, _ | .seqs, _, _ | .suno, _, _ => .word 0 1
  | .dadd, A, B => addAll A B
  | .dsub, A, B => subAll A B
  | .dmul, A, B => mulRange A B
  | .ddiv, A, B => divRange A B
  | _, _, _ => .any

def Tr.range : Tr → Abs → Abs → Abs → Abs
  | .sel, C, A, B => selRange C A B
  | .borrow, _, _, _ => .word 0 1
  | .dfma, A, B, C => fmaAll A B C
  | _, _, _, _ => .any

variable {a b c : W64}

theorem Un.range_has (o : Un) {A : Abs} (h : A.Has a) : (o.range A).Has (o.eval a) := by
  cases o with
  | zext w => exact zextRange_has h
  | sext w => exact sextRange_has h
  | clz w =>
    change (Abs.word 0 w).Has (cond (Nat.beq (a.toNat % 2^w) 0) (BitVec.ofNat 64 w)
      (BitVec.ofNat 64 (w - 1 - (a.toNat % 2^w).log2)))
    cases Nat.beq (a.toNat % 2^w) 0 with
    | true => exact ⟨w, by omega, Int.le_refl _, (BitVec.ofInt_natCast _ _).symm⟩
    | false => exact ⟨(w - 1 - (a.toNat % 2^w).log2 : Nat), by omega, by omega,
        (BitVec.ofInt_natCast _ _).symm⟩
  | dneg => exact negRange_has h
  | dabs => exact absRange_has h
  | dsqrt => exact rootRange_has h
  | drint => exact wholeRange_has drint_mono h
  | dfloor => exact wholeRange_has dfloor_mono h
  | dceil => exact wholeRange_has dceil_mono h
  | dtrunc => exact wholeRange_has dtrunc_mono h
  | s2d => exact widen_has h
  | d2s =>
    change (match A.nums with | some _ => Abs.single | none => .any).Has (up (d2f a))
    split
    · rename_i x e
      change isNaN32 (lo (up (d2f a))) = false
      unfold lo up
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
      exact d2f_nan (h.nums (a := x.1) (b := x.2) e).1
    · trivial
  | i2d w => exact ofSigned_has h
  | u2d w => exact ofUnsigned_has h
  | d2iX w => exact cutRange_has h Cuts.onX
  | d2iA w => exact cutRange_has h Cuts.onA
  | _ => trivial

theorem Bi.range_has (o : Bi) {A B : Abs} (h : A.Has a) (g : B.Has b) :
    (o.range A B).Has (o.eval a b) := by
  cases o with
  | add => exact add_has h g
  | sub => exact sub_has h g
  | mul => exact mul_has h g
  | and => exact andRange_has h g
  | or => exact orRange_has h g
  | xor => exact xorRange_has h g
  | shl => exact shlRange_has h g
  | shr => exact shrRange_has h g
  | sar => exact sarRange_has h g
  | dadd => exact addAll_has h g
  | dsub => exact subAll_has h g
  | dmul => exact mulRange_has h g
  | ddiv => exact divRange_has h g
  | eq | ult | slt | dlt | dle | deq | duno | slts | sles | seqs | suno => exact of_bit _
  | _ => trivial

theorem Tr.range_has (o : Tr) {A B C : Abs} (h : A.Has a) (g : B.Has b) (k : C.Has c) :
    (o.range A B C).Has (o.eval a b c) := by
  cases o with
  | sel => exact selRange_has h (fun _ => g) fun _ => k
  | borrow => exact of_bit _
  | dfma => exact fmaAll_has h g k
  | _ => trivial

end AsIf.Machine
