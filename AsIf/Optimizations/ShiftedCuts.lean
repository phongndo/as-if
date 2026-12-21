import AsIf.Float.Ordered

/-!
Move a rounded subtraction out of two strict comparisons. All integer
products in this file are in units of the square of the least subnormal.
The projected output ignores signs of zeros, flags and NaN payloads.
The target computes one cutoff per offset, shared across all queries.
-/

namespace AsIf.ShiftedCuts
open Format Grid Ordered Fused
set_option exponentiation.threshold 512

/-- Directed rounding is the right adjoint of the finite grid inclusion.
The result may be infinite, including on negative overflow. -/
theorem floor_iff (f : Format) (s : Bool) {m : Nat} (hm : m < f.inf) (z : Int)
    (zs : Bool) (nan : Nat) :
    signed f s m ≤ word f (write f .downward nan (.finite z zs)) ↔
      integer f (signed f s m) * (↑(2^f.q : Nat) : Int) ≤ z := by
  rw [integer_signed f s (Nat.le_of_lt hm), write, word_pack f _ (magnitude_bound ..)]
  have ml : m ≤ f.last := by unfold Format.last; omega
  have du := down_correct f.nt f.q f.last z.natAbs
  have hu := up_correct f.nt f.q f.last z.natAbs
  have h := f.endpoint
  have neg : negative z zs = true → z ≤ 0 := by simp [negative]; omega
  have pos : negative z zs = false → 0 ≤ z := by simp [negative]; omega
  cases hn : negative z zs
  · have := pos hn
    have hd := du.2 m ml
    cases s <;> simp only [magnitude, signed, zero, Bool.false_eq_true, ite_false, ite_true,
      Int.neg_mul, ← Int.natCast_mul] <;> omega
  · have := neg hn
    have hi := hu.2 m ml
    have hz := (up_zero f.nt f.q f.last z.natAbs)
    have hzv : value f.n m * 2^f.q = 0 ↔ m = 0 := by
      by_cases h0 : m = 0
      · simp [h0, value]
      · have hp := Nat.mul_pos (show 0 < value f.n m from Nat.lt_of_le_of_lt
          (Nat.zero_le _) (increasing f.nt (show 0 < m by omega)))
          (show 0 < 2^f.q from Nat.pow_pos (by decide))
        omega
    have hd := du.2 m ml
    cases s <;> simp only [magnitude, signed, zero, Bool.false_eq_true, ite_false, ite_true,
      Int.neg_mul, ← Int.natCast_mul] <;> omega


/-- Upward rounding expressed by reversing the order and rounding down. -/
def ceiling (f : Format) (z : Int) : Nat :=
  2 * zero f - word f (write f .downward 0 (.finite (-z) false))

theorem ceiling_iff (f : Format) (s : Bool) {m : Nat} (hm : m < f.inf) (z : Int) :
    ceiling f z ≤ signed f s m ↔
      z ≤ integer f (signed f s m) * (↑(2^f.q : Nat) : Int) := by
  have h := floor_iff f (!s) hm (-z) false 0
  unfold ceiling
  rw [integer_signed f _ (Nat.le_of_lt hm)] at h ⊢
  cases s <;> simp only [Bool.not_false, Bool.not_true, signed, zero, Bool.false_eq_true,
    ite_false, ite_true, Int.neg_mul] at h ⊢ <;> omega

private theorem expEdge (z : Int) :
    word binary32 0xbf317217 < rounded binary32 (2^149) z ↔
    -(23258157 * (2: Int)^273) ≤ z := by
  rw [← Nat.not_le, ← roundedLe_iff binary32 (by decide : 0 < 2^149)]
  unfold roundedLe
  rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
  split
  · rw [ite_eq_right (by decide +kernel), exceeds, decide_eq_true_eq]
    have edge : 2^149 * value binary32.n (binary32.inf - word binary32 0xbf317217) +
        2^149 * value binary32.n (binary32.inf - word binary32 0xbf317217 + 1) =
        2*23258157*2^273 := by decide +kernel
    have par : (binary32.inf - word binary32 0xbf317217) % 2 = 0 := by decide +kernel
    rw [edge, par]
    omega
  · rw [ite_eq_left (by decide +kernel)]
    simp
    omega

private theorem logEdge (z : Int) :
    word binary32 0x3ebc5ab2 < rounded binary32 (2^149) z ↔
    24687973 * (2: Int)^272 < z := by
  rw [← Nat.not_le, ← roundedLe_iff binary32 (by decide : 0 < 2^149)]
  unfold roundedLe
  rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
  split
  · rw [ite_eq_left (by decide +kernel)]
    simp
    omega
  · rw [ite_eq_right (by decide +kernel), Bool.not_eq_true', ← Bool.not_eq_true,
        Classical.not_not, exceeds, decide_eq_true_eq]
    have edge : 2^149 * value binary32.n (word binary32 0x3ebc5ab2 - zero binary32) +
        2^149 * value binary32.n (word binary32 0x3ebc5ab2 - zero binary32 + 1) =
          2*24687973*2^272 := by decide +kernel
    have par : (word binary32 0x3ebc5ab2 - zero binary32) % 2 = 0 := by decide +kernel
    rw [edge, par]
    omega

private abbrev F := binary32

/-- Integer keys for the last failing query. For the odd cutoff the
upward FMA is evaluated as negation of the downward FMA on the negated
operands. The sign of a resulting zero disappears in the projection. -/
def cuts : Exact → Nat × Nat
  | .finite v s =>
    (2*zero F - word F (fma F .downward 0 (read F 0x40400000) (read F 0x3e6c981e)
      (.finite (-v) (!s))) - 1,
     word F (fma F .downward 0 (read F 0x41980000) (read F 0x3c9e9d38) (.finite v s)))
  | .infinity true => (1, 1)
  | _ => (top F, top F)

def sub (a b : Exact) (nan : Nat) : Nat :=
  write F .nearest nan ((a.add .nearest b.neg).scale F.q)

def pair (u : Nat) : Bool × Bool := (ordGt F u 0xbf317217, ordGt F u 0x3ebc5ab2)
def probe (k : Nat) (y : Exact) : Bool × Bool :=
  (decide ((cuts y).1 < k), decide ((cuts y).2 < k))

private theorem evalCuts (v : Int) (s : Bool) :
    cuts (.finite v s) = (ceiling F (v*(2: Int)^149 - 23258157*2^273) - 1,
      word F (write F .downward 0 (.finite (24687973*2^272 + v*(2: Int)^149) false))) := by
  have e : (read F 0x40400000).mul (read F 0x3e6c981e) =
      .finite (23258157*2^273) false := by decide +kernel
  have l : (read F 0x41980000).mul (read F 0x3c9e9d38) =
      .finite (24687973*2^272) false := by decide +kernel
  rw [cuts, fma, fma, e, l]
  simp only [Exact.add, Exact.scale, show F.q = 149 by rfl, Int.natCast_pow,
    Int.cast_ofNat_Int, negative, ceiling, ite_true]
  have h : 23258157*2^273 + -v*(2: Int)^149 = -(v*2^149 - 23258157*2^273) := by omega
  rw [h]
  have merge (a : Int) (sign : Bool) :
      word F (write F .downward 0 (.finite a sign)) =
      word F (write F .downward 0 (.finite a false)) := by
    by_cases hz : a = 0
    · subst a
      cases sign <;> decide +kernel
    · simp [write, negative, hz]
  rw [merge _ (_ || _), merge _ (_ || _)]


private theorem floor_bounds (z : Int) :
    let k := word F (write F .downward 0 (.finite z false))
    1 ≤ k ∧ k < top F := by
  dsimp only
  rw [write, word_pack F _ (magnitude_bound ..)]
  have h := F.endpoint
  have hp := F.pos
  have hd := (down_correct F.nt F.q F.last z.natAbs).1
  have hu := (up_correct F.nt F.q F.last z.natAbs).1
  cases negative z false <;> simp [magnitude, signed, zero, top] <;> omega

private theorem finiteCuts (v : Int) (s : Bool) :
    let k := cuts (.finite v s)
    (1 ≤ k.1 ∧ k.1 < top F) ∧ (1 ≤ k.2 ∧ k.2 < top F) := by
  rw [evalCuts, ceiling]
  have := floor_bounds (-(v*2^149 - 23258157*2^273))
  have := floor_bounds (24687973*2^272 + v*2^149)
  simp only [zero, top] at *
  omega

private theorem finitePair (sx : Bool) {m : Nat} (hm : m < F.inf) (v : Int) (sy : Bool)
    (nan : Nat) (hn : F.inf < nan % F.sign) :
    pair (sub (.finite (integer F (signed F sx m)) sx) (.finite v sy) nan) =
      probe (signed F sx m) (.finite v sy) := by
  have h := ceiling_iff F sx hm (v*(2: Int)^149 - 23258157*2^273)
  have l := floor_iff F sx hm (24687973*2^272 + v*(2: Int)^149) false 0
  have e : 0 < word F 0xbf317217 := by decide +kernel
  have b : 0 < word F 0x3ebc5ab2 := by decide +kernel
  have p := (finiteCuts v sy).1.1
  rw [evalCuts] at p
  simp only [pair, sub, Exact.neg, Exact.add, Exact.scale, ordGt, ordLt,
    word_write hn, e, b, true_and, probe, evalCuts, show F.q = 149 by rfl,
    Int.natCast_pow, Int.cast_ofNat_Int, expEdge, logEdge, Prod.mk.injEq, decide_eq_decide] at *
  constructor <;> omega


private theorem pairNan (nan : Nat) (hn : F.inf < nan % F.sign) :
    pair nan = (false, false) := by simp [pair, ordGt, ordLt, word_nan hn]

private theorem minusInf : pair (F.pack true F.inf) = (false, false) := by decide +kernel
private theorem plusInf : pair (F.pack false F.inf) = (true, true) := by decide +kernel

private theorem probeFinite (sx : Bool) {m : Nat} (hm : m < F.inf) (y : Exact)
    (nan : Nat) (hn : F.inf < nan % F.sign) :
    pair (sub (.finite (integer F (signed F sx m)) sx) y nan) =
      probe (signed F sx m) y := by
  have b : 1 < signed F sx m ∧ signed F sx m < top F := by
    unfold signed zero top; split <;> omega
  cases y with
  | finite v sy => exact finitePair sx hm v sy nan hn
  | nan =>
    change pair nan = _
    simp [pairNan nan hn, probe, cuts, Nat.not_lt.mpr (Nat.le_of_lt b.2)]
  | infinity sy =>
    cases sy
    · change pair (F.pack true F.inf) = _
      simp [minusInf, probe, cuts, Nat.not_lt.mpr (Nat.le_of_lt b.2)]
    · change pair (F.pack false F.inf) = _
      simp [plusInf, probe, cuts, b.1]

private theorem probeInf (sx : Bool) (y : Exact) (nan : Nat) (hn : F.inf < nan % F.sign) :
    pair (sub (.infinity sx) y nan) = probe (signed F sx F.inf) y := by
  have hp : signed F false F.inf = top F := by decide
  have hm : signed F true F.inf = 1 := by decide
  cases y with
  | finite v sy =>
    obtain ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩ := finiteCuts v sy
    cases sx
    · change pair (F.pack false F.inf) = _
      simp [plusInf, probe, hp, hi, hi']
    · change pair (F.pack true F.inf) = _
      simp [minusInf, probe, hm, Nat.not_lt.mpr lo, Nat.not_lt.mpr lo']
  | nan =>
    change pair nan = _
    cases sx <;> rw [pairNan nan hn] <;> decide +kernel
  | infinity sy =>
    cases sx <;> cases sy <;>
      simp only [sub, Exact.neg, Bool.not_false, Bool.not_true, Exact.add, Exact.scale, write,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, pairNan nan hn,
        minusInf, plusInf] <;> decide +kernel


/-- All input word pairs. This proves both predicates separately, before
summing. The two thresholds are the inputs to this theorem. Deriving
them from correctly rounded exp and log is a separate obligation. -/
theorem shifted (x y : BitVec 32) (nan : Nat) (hn : binary32.inf < nan % binary32.sign) :
    pair (sub (read binary32 x.toNat) (read binary32 y.toNat) nan) =
      probe (word binary32 x.toNat) (read binary32 y.toNat) := by
  have hx : x.toNat < 2 * F.sign := x.isLt
  obtain ⟨s, m, hm, eq⟩ := Format.words hx
  rw [eq, read_pack s hm]
  by_cases h : F.inf < m
  · have t : F.inf < F.pack s m % F.sign := by rw [(Format.packed s hm).1]; exact h
    rw [ite_eq_left h, word_nan t]
    change pair nan = _
    simp [pairNan nan hn, probe]
  have ml := Nat.le_of_not_gt h
  rw [ite_eq_right h, word_pack F s ml]
  by_cases hi : m = F.inf
  · subst m
    rw [ite_eq_left rfl]
    exact probeInf s _ nan hn
  rw [ite_eq_right hi, ← integer_signed F s ml]
  exact probeFinite s (by omega) _ nan hn

end AsIf.ShiftedCuts
