import AsIf.MathCore.Source
import AsIf.Machine.Math32.Range
import AsIf.Machine.Math32.Rto

/-!
# The two loops of `asif_tgamma_pos_df`

With `n = floor(y.hi)` the function takes `gamma` of a number near 2.5 (`first`) to `y`. For `n < 2`
it divides by the product of `y`, ..., `y + 1 - n` (`lower`). For `n > 2` it multiplies by `y - 1`,
..., `y - (n-2)`, and takes out `2^-96` where the product is large (`upper`). `n` is at most 64
here, so all the counters are small numbers.
-/

namespace AsIf.Machine.Math32.Tgamma

open AsIf.MathCore

def whole (y : DF) : W := toInt (floorf y.hi)

def first (y : DF) : DF :=
  asif_tgamma_25_df (asif_df_add_f (asif_df_add_f y (fneg (ofInt (whole y)))) (fneg 0x3f000000#32))

def down (y : DF) (j : W) (d : DF) : DF := asif_df_mul d (asif_df_add_f y (ofInt j))

def lower (y : DF) (i : Nat) : DF :=
  loop (fun k d => down y (BitVec.ofNat 32 k) d) i ⟨0x3f800000#32, 0#32⟩

def up (y : DF) (j : W) (s : DF × W) : DF × W :=
  let g : DF := asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))
  cond (flt 0x5f800000#32 g.hi)
    (⟨fmul g.hi 0x1f800000#32, fmul g.lo 0x1f800000#32⟩, s.2 + 64#32) (g, s.2)

def upper (y : DF) (i : Nat) : DF × W :=
  loop (fun k s => up y (1#32 + BitVec.ofNat 32 k) s) i (first y, 0#32)

section Source

variable {y : DF}

theorem shifted : asif_tgamma_25_df (asif_df_add_f (asif_df_add_f y
    (fneg (ofInt (whole y - 2#32 + 2#32)))) (fneg 0x3f000000#32)) = first y := by
  rw [BitVec.sub_add_cancel]; rfl

theorem source_low (h : BitVec.slt (whole y - 2#32) 0#32 = true) : asif_tgamma_pos_df y =
    (asif_df_div (first y) (lower y (steps 0#32 (-(whole y - 2#32)))), 0#32) := by
  rw [← shifted]
  show (cond (BitVec.slt (whole y - 2#32) 0#32) _ _ : DF × W) = _
  rw [h]; rfl

theorem source_high (h : BitVec.slt (whole y - 2#32) 0#32 = false)
    (g : BitVec.slt 0#32 (whole y - 2#32) = true) :
    asif_tgamma_pos_df y = upper y (stepsTo 1#32 (whole y - 2#32)) := by
  unfold upper
  rw [← shifted]
  show (cond (BitVec.slt (whole y - 2#32) 0#32) _
    (cond (BitVec.slt 0#32 (whole y - 2#32)) _ _) : DF × W) = _
  rw [h, g]; rfl

theorem source_two (h : BitVec.slt (whole y - 2#32) 0#32 = false)
    (g : BitVec.slt 0#32 (whole y - 2#32) = false) : asif_tgamma_pos_df y = (first y, 0#32) := by
  rw [← shifted]
  show (cond (BitVec.slt (whole y - 2#32) 0#32) _
    (cond (BitVec.slt 0#32 (whole y - 2#32)) _ _) : DF × W) = _
  rw [h, g]; rfl

end Source

/-! ### The counters -/

/-- What the counts are for `n ≤ 64`. -/
theorem counts : ∀ n < 65, let w := BitVec.ofNat 32 n
    BitVec.slt (w - 2#32) 0#32 = Nat.blt n 2 ∧ BitVec.slt 0#32 (w - 2#32) = Nat.blt 2 n ∧
      steps 0#32 (-(w - 2#32)) = 2 - n ∧ stepsTo 1#32 (w - 2#32) = n-2 := by
  decide +kernel

/-- The condition of the contract. The callers have a `y` below 36.04. -/
theorem whole_lt {y : DF} (h : Span.Is y.hi [(0, 0x42800000)]) : (whole y).toNat < 65 := by
  have f : (Range32.wholeRange (· / 2^149) (Range32.hull [(0, 0x42800000)])).Has (floorf y.hi) :=
    Range32.wholeRange_has Range32.floorf_mono (Range32.hull_has h)
  obtain ⟨_, l, u⟩ := Range32.toInt_range (x := 0) (y := 0x42800000) f (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [show (Range32.num 0).tdiv (2^149) = 0 by decide +kernel] at l
  rw [show (Range32.num 0x42800000).tdiv (2^149) = 64 by decide +kernel] at u
  have e := BitVec.toInt_eq_toNat_cond (whole y)
  have lt := (whole y).isLt
  change 0 ≤ (whole y).toInt at l
  change (whole y).toInt ≤ 64 at u
  split at e <;> omega

/-- At the head of the loop for `n < 2`: `j` factors are done, and `j` is less than `2 - n`. -/
def Low (y : DF) (j : W) (d : DF) : Prop :=
  (whole y).toNat < 2 ∧ j.toNat < 2 - (whole y).toNat ∧ d = lower y j.toNat

/-- At the head of the loop for `n > 2`: the next factor is `y - j`, and `j` is at most `n - 2`. -/
def High (y : DF) (j : W) (s : DF × W) : Prop :=
  2 < (whole y).toNat ∧ (whole y).toNat < 65 ∧ 1 ≤ j.toNat ∧ j.toNat ≤ (whole y).toNat - 2 ∧
    s = upper y (j.toNat - 1)

/-- After the factor `y - j` in the loop for `n > 2`. -/
def Up (y : DF) (j : W) (s : DF × W) : Prop :=
  2 < (whole y).toNat ∧ (whole y).toNat < 65 ∧ 1 ≤ j.toNat ∧ j.toNat ≤ (whole y).toNat - 2 ∧
    s = upper y j.toNat

section Rounds

variable {y d : DF} {j : W} {s : DF × W}

theorem word_eq (w : W) : w = BitVec.ofNat 32 w.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem succ {j : W} (h : j.toNat < 100) : (j + 1#32).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add]
  show (j.toNat + 1) % 2^32 = _
  omega

theorem Low.start (h : (whole y).toNat < 2) : Low y 0#32 ⟨0x3f800000#32, 0#32⟩ :=
  ⟨h, by show 0 < _; omega, rfl⟩

theorem Low.step (h : Low y j d) : down y j d = lower y (j.toNat + 1) := by
  obtain ⟨_, _, rfl⟩ := h
  show down y j (lower y j.toNat) = down y (BitVec.ofNat 32 j.toNat) (lower y j.toNat)
  rw [← word_eq]

theorem Low.next (h : Low y j d) (more : j.toNat + 1 ≠ 2 - (whole y).toNat) :
    Low y (j + 1#32) (down y j d) := by
  have e := h.step
  obtain ⟨n, l, _⟩ := h
  have s := succ (show j.toNat < 100 by omega)
  exact ⟨n, by omega, by rw [s, e]⟩

theorem Low.done (h : Low y j d) (last : j.toNat + 1 = 2 - (whole y).toNat) :
    asif_tgamma_pos_df y = (asif_df_div (first y) (down y j d), 0#32) := by
  have c := counts (whole y).toNat (by have := h.1; omega)
  rw [← word_eq] at c
  rw [source_low (by rw [c.1]; exact Nat.ble_eq.mpr h.1), c.2.2.1, h.step, last]

theorem High.start (h : 2 < (whole y).toNat) (g : (whole y).toNat < 65) :
    High y 1#32 (first y, 0#32) :=
  ⟨h, g, Nat.le_refl _, by show 1 ≤ _; omega, rfl⟩

theorem High.step (h : High y j s) : up y j s = upper y j.toNat := by
  obtain ⟨_, _, a, _, rfl⟩ := h
  have e : j = 1#32 + BitVec.ofNat 32 (j.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have low := j.isLt
    have t : (BitVec.ofNat 32 (j.toNat - 1)).toNat = j.toNat - 1 := by
      rw [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_add, t]
    show _ = (1 + _) % 2^32
    omega
  have : upper y (j.toNat - 1 + 1) =
      up y (1#32 + BitVec.ofNat 32 (j.toNat - 1)) (upper y (j.toNat - 1)) := rfl
  rw [← e, Nat.sub_add_cancel a] at this
  exact this.symm

theorem High.after (h : High y j s) : Up y j (up y j s) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.step⟩

theorem Up.next (h : Up y j s) (more : j.toNat ≠ (whole y).toNat - 2) : High y (j + 1#32) s := by
  obtain ⟨n, m, a, l, e⟩ := h
  have t := succ (show j.toNat < 100 by omega)
  exact ⟨n, m, by omega, by omega, by rw [t, e]; rfl⟩

theorem Up.done (h : Up y j s) (last : j.toNat = (whole y).toNat - 2) :
    asif_tgamma_pos_df y = s := by
  obtain ⟨n, m, _, _, e⟩ := h
  have c := counts (whole y).toNat m
  rw [← word_eq] at c
  have f : Nat.blt (whole y).toNat 2 = false := by
    cases g : Nat.blt (whole y).toNat 2 with
    | true => have := Nat.ble_eq.mp g; omega
    | false => rfl
  rw [source_high (by rw [c.1, f]) (by rw [c.2.1]; exact Nat.ble_eq.mpr n), c.2.2.2, e, last]

theorem High.next (h : High y j s) (more : j.toNat ≠ (whole y).toNat - 2) :
    High y (j + 1#32) (up y j s) := h.after.next more

theorem High.done (h : High y j s) (last : j.toNat = (whole y).toNat - 2) :
    asif_tgamma_pos_df y = up y j s := h.after.done last

/-- No loop for `n = 2`. -/
theorem two (h : (whole y).toNat = 2) : asif_tgamma_pos_df y = (first y, 0#32) := by
  have w : whole y = 2#32 := by rw [word_eq (whole y), h]
  exact source_two (by rw [w]; decide) (by rw [w]; decide)

end Rounds

/-! ### The program

On x86-64 two lanes are converted together. `low_half` and `signs` give the first one. -/

section Program

variable {y : DF} {j : W} {s : DF × W}

/-- Both CPUs convert `floor(y.hi)` as C does. -/
theorem whole_same (h : Span.Is y.hi [(0, 0x42800000)]) :
    toIntX (floorf y.hi) = whole y ∧ toIntA (floorf y.hi) = whole y := by
  have f : (Range32.wholeRange (· / 2^149) (Range32.hull [(0, 0x42800000)])).Has (floorf y.hi) :=
    Range32.wholeRange_has Range32.floorf_mono (Range32.hull_has h)
  obtain ⟨⟨a, b⟩, -⟩ := Range32.toInt_range (x := 0) (y := 0x42800000) f (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨toIntX_of a, toIntA_of b⟩

theorem low_half (a : W) (b : W64) : lo (AsIf.Machine.up a ||| b <<< 32) = a := by
  have z : lo b <<< 32 = 0#32 := BitVec.shiftLeft_eq_zero (Nat.le_refl _)
  rw [lo_or, lo_shl, AsIf.Machine.lo_up, z, BitVec.or_zero]

theorem signs (a : W) (b : W64) :
    lo ((AsIf.Machine.up a ||| b <<< 32) ^^^ 0x8000000080000000#64) = fneg a := by
  rw [lo_xor, low_half]; rfl

/-- `first` as the programs compute it. -/
theorem first_eq (a b : W) : asif_tgamma_25_df
    ⟨(asif_df_add_f ⟨(asif_df_add_f ⟨a, b⟩ (fneg (ofInt (whole ⟨a, b⟩)))).hi,
        (asif_df_add_f ⟨a, b⟩ (fneg (ofInt (whole ⟨a, b⟩)))).lo⟩ 0xbf000000#32).hi,
      (asif_df_add_f ⟨(asif_df_add_f ⟨a, b⟩ (fneg (ofInt (whole ⟨a, b⟩)))).hi,
        (asif_df_add_f ⟨a, b⟩ (fneg (ofInt (whole ⟨a, b⟩)))).lo⟩ 0xbf000000#32).lo⟩ =
    first ⟨a, b⟩ := by
  unfold first
  rw [show fneg 0x3f000000#32 = 0xbf000000#32 by decide +kernel]

/-- The tests of the programs for `n ≤ 64`. -/
theorem tests : ∀ n < 65, let w := BitVec.ofNat 32 n
    (w == 1#32 || !BitVec.slt (w - 1#32) 0#32 == subOver w 1#32 (w - 1#32)) = Nat.blt n 2 ∧
      BitVec.slt w 2#32 = Nat.blt n 2 ∧ (w == 2#32) = Nat.beq n 2 ∧
      (n < 2 → (bif BitVec.slt (2#32 - w) 2#32 then 1#32 else 2#32 - w).toNat = 2 - n) ∧
      (2 < n → (w - 2#32).toNat + 1 = n - 1) := by
  decide +kernel

theorem unsigned : ∀ n < 100, ofUInt (BitVec.ofNat 32 n) = ofInt (BitVec.ofNat 32 n) := by
  decide +kernel

theorem unsigned_eq (h : j.toNat < 100) : ofUInt j = ofInt j := by
  rw [word_eq j]; exact unsigned _ h

theorem flags {w : W} (h : w.toNat < 65) :
    (w == 1#32 || !BitVec.slt (w - 1#32) 0#32 == subOver w 1#32 (w - 1#32)) = Nat.blt w.toNat 2 ∧
      BitVec.slt w 2#32 = Nat.blt w.toNat 2 ∧ (w == 2#32) = Nat.beq w.toNat 2 ∧
      (w.toNat < 2 → (bif BitVec.slt (2#32 - w) 2#32 then 1#32 else 2#32 - w).toNat = 2 - w.toNat) ∧
      (2 < w.toNat → (w - 2#32).toNat + 1 = w.toNat - 1) := by
  have t := tests w.toNat h
  rwa [← word_eq] at t

theorem Up.last (g : Up y j s) :
    (j + (2#32 - whole y) == 0#32) = Nat.beq j.toNat ((whole y).toNat - 2) := by
  obtain ⟨n, m, a, l, -⟩ := g
  have t : (j + (2#32 - whole y)).toNat =
      (j.toNat + (2^32 - (whole y).toNat + 2) % 2^32) % 2^32 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub]; rfl
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← BitVec.toNat_inj, t]
  show _ = 0 ↔ _
  omega

/-- The next count, as a number of 64 bits. -/
theorem count_eq {n : W64} {j : W} (h : j.toNat < 100) :
    (n == AsIf.Machine.up (j + 1#32)) = Nat.beq (j.toNat + 1) n.toNat := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← BitVec.toNat_inj, toNat_up, succ h]
  exact eq_comm

theorem up_big (h : flt 0x5f800000#32
      (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi = true) :
    up y j s =
      (⟨fmul (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi 0x1f800000#32,
        fmul (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).lo 0x1f800000#32⟩,
        s.2 + 64#32) := by
  unfold up
  dsimp only
  rw [h, Bool.cond_true]

theorem up_small (h : flt 0x5f800000#32
      (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi = false) :
    up y j s = (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j))), s.2) := by
  unfold up
  dsimp only
  rw [h, Bool.cond_false]

/-- `up` with a choice for each part. -/
theorem up_eq : up y j s =
    (⟨bif flt 0x5f800000#32 (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi then
        fmul (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi 0x1f800000#32
        else (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi,
      bif flt 0x5f800000#32 (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi then
        fmul (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).lo 0x1f800000#32
        else (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).lo⟩,
      bif flt 0x5f800000#32 (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi then s.2 + 64#32
        else s.2) := by
  cases h : flt 0x5f800000#32 (asif_df_mul s.1 (asif_df_add_f y (fneg (ofInt j)))).hi with
  | true => exact up_big h
  | false => exact up_small h

theorem is_last {m : W64} : (m == 1#64) = Nat.beq m.toNat 1 := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← BitVec.toNat_inj]; rfl

theorem less_one {m : W64} (h1 : 1 ≤ m.toNat) (h2 : m.toNat < 100) :
    (AsIf.Machine.up (lo m - 1#32)).toNat = m.toNat - 1 := by
  rw [toNat_up, BitVec.toNat_sub, show (lo m).toNat = m.toNat % 2^32 from BitVec.toNat_setWidth ..]
  show (2^32 - 1 + m.toNat % 2^32) % 2^32 = _
  omega

theorem ne_of {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun e => by
  rw [Nat.beq_eq.mpr e] at h; cases h

end Program

end AsIf.Machine.Math32.Tgamma
