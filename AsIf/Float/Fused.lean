import AsIf.Float.Round

/-!
Fused multiply-add, using exact signed integers on the product grid.
Input values use units `u = 2⁻ᵠ`. Multiplication gives units `u²` and
the third operand is rescaled before addition. Round only the sum.
NaN sign/payload are arbitrary. No trap, status flag or errno observable.
-/

namespace AsIf.Fused
open Grid Format

inductive Mode where
  | nearest
  | downward
  deriving DecidableEq, Repr

/-- `minusZero` is used only when the integer is zero. -/
inductive Exact where
  | nan
  | infinity (minus : Bool)
  | finite (v : Int) (minusZero : Bool)
  deriving DecidableEq, Repr

def negative (v : Int) (minusZero : Bool) : Bool :=
  decide (v < 0) || (decide (v = 0) && minusZero)

def read (f : Format) (b : Nat) : Exact :=
  let m := b % f.sign
  let s := decide (f.sign ≤ b)
  if f.inf < m then .nan
  else if m = f.inf then .infinity s
  else .finite (if s then -↑(value f.n m) else ↑(value f.n m)) s

theorem read_pack {f : Format} {m : Nat} (s : Bool) (h : m < f.sign) :
    read f (f.pack s m) =
      if f.inf < m then .nan
      else if m = f.inf then .infinity s
      else .finite (if s then -↑(value f.n m) else ↑(value f.n m)) s := by
  simp only [read, (packed s h).1, (packed s h).2]

def Exact.neg : Exact → Exact
  | .nan => .nan
  | .infinity s => .infinity (!s)
  | .finite a za => .finite (-a) (!za)

def Exact.scale (q : Nat) : Exact → Exact
  | .finite a za => .finite (a * ↑(2^q : Nat)) za
  | a => a

def Exact.mul : Exact → Exact → Exact
  | .finite a za, .finite b zb =>
    .finite (a*b) (negative a za ^^ negative b zb)
  | .infinity sa, .infinity sb => .infinity (sa ^^ sb)
  | .finite a za, .infinity s | .infinity s, .finite a za =>
    if a = 0 then .nan else .infinity (s ^^ negative a za)
  | _, _ => .nan

/-- Opposite signs cancelling exactly give −0 only for downward
rounding. Same-sign zeros retain their common sign in both modes. -/
def Exact.add (mode : Mode) : Exact → Exact → Exact
  | .finite a za, .finite b zb =>
    .finite (a+b) (if mode = .downward then negative a za || negative b zb
                   else negative a za && negative b zb)
  | .infinity sa, .infinity sb => if sa = sb then .infinity sa else .nan
  | .finite .., .infinity s | .infinity s, .finite .. => .infinity s
  | _, _ => .nan

def magnitude (f : Format) (mode : Mode) (s : Bool) (v : Nat) : Nat :=
  match mode with
  | .nearest => round f (2^f.q) v
  | .downward => if s then up f.n f.q f.last v else down f.n f.q f.last v

theorem magnitude_bound (f : Format) (mode : Mode) (s : Bool) (v : Nat) :
    magnitude f mode s v ≤ f.inf := by
  cases mode
  · exact (round_correct f (Nat.pow_pos (by decide : 0 < 2)) v).1
  · cases s
    · exact Nat.le_trans (down_correct f.nt f.q f.last v).1 (Nat.sub_le _ _)
    · simpa [magnitude, f.endpoint] using (up_correct f.nt f.q f.last v).1

/-- Encode the rounded result. `nan` is any chosen NaN word. -/
def write (f : Format) (mode : Mode) (nan : Nat) : Exact → Nat
  | .nan => nan
  | .infinity s => f.pack s f.inf
  | .finite v z =>
    let s := negative v z
    f.pack s (magnitude f mode s v.natAbs)

def fma (f : Format) (mode : Mode) (nan : Nat) (a b c : Exact) : Nat :=
  write f mode nan ((a.mul b).add mode (c.scale f.q))

theorem write_bound {f : Format} {nan : Nat} (hn : nan < 2*f.sign)
    (mode : Mode) (a : Exact) :
    write f mode nan a < 2*f.sign := by
  have := f.room
  cases a with
  | nan => exact hn
  | infinity s => simp only [write, pack]; split <;> omega
  | finite v z =>
    have := magnitude_bound f mode (negative v z) v.natAbs
    simp only [write, pack]; split <;> omega

/-- A round-trip through the narrow format before the final FMA.
Negating a representable nonnegative magnitude is exact, including
when its sign at zero is explicitly specified. -/
theorem read_negated {f : Format} {i : Nat} (hi : i < f.inf) (nan : Nat) (z : Bool) :
    let a : Exact := .finite (-↑(value f.n i)) z
    read f (write f .nearest nan (a.scale f.q)) =
      .finite (-↑(value f.n i)) (negative (-↑(value f.n i)) z) := by
  have pos : 0 < 2^f.q := Nat.pow_pos (by decide)
  have s : negative (-↑(value f.n i) * ↑(2^f.q : Nat)) z =
      negative (-↑(value f.n i)) z := by
    rw [Int.neg_mul, ← Int.natCast_mul]
    by_cases h : value f.n i = 0
    · simp [h]
    have hp := Nat.mul_pos (Nat.pos_of_ne_zero h) pos
    generalize value f.n i * 2^f.q = k at hp ⊢
    apply Bool.eq_iff_iff.mpr
    simp [negative]
    omega
  simp only [Exact.scale, write, magnitude, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast,
    Nat.mul_comm (value f.n i), round_exact f pos (Nat.le_of_lt hi), s]
  rw [read_pack _ (Nat.lt_trans hi f.room), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h : value f.n i = 0
  · simp [h]
  · rw [ite_eq_left (by simp [negative]; omega)]

/-- The auxiliary zero-sign field is immaterial for nonzero integers. -/
theorem canonical_add (q : Nat) (mode : Mode) (p : Exact) (v : Int) (z : Bool) :
    p.add mode ((Exact.finite v (negative v z)).scale q) =
      p.add mode ((Exact.finite v z).scale q) := by
  by_cases h : v = 0
  · simp [h, negative]
  have nz : v * ↑(2^q : Nat) ≠ 0 := Int.mul_ne_zero h
    (by exact_mod_cast Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2) (n := q)))
  cases p <;> simp only [Exact.scale, Exact.add, negative, nz, decide_false,
    Bool.false_and, Bool.or_false]

/-- The nearest-mode consumer inspects the integer sign, including −0.
The downward-mode consumer uses ordered floating comparisons, so both
zero encodings have a nonnegative result. Neither accepts any NaN. -/
def inspect (f : Format) (mode : Mode) (bits : Nat) : Option Bool :=
  if bits ≤ f.inf then some false
  else if f.sign ≤ bits ∧ bits ≤ f.sign + f.inf then
    some (mode == .nearest || bits != f.sign)
  else none

def sign (mode : Mode) : Exact → Option Bool
  | .nan => none
  | .infinity s => some s
  | .finite v z => some (negative v (mode == .nearest && z))

theorem inspect_pack (f : Format) (mode : Mode) (s : Bool) {m : Nat}
    (h : m ≤ f.inf) :
    inspect f mode (f.pack s m) = some (s && (mode == .nearest || m != 0)) := by
  have := f.room
  cases s
  · simp [inspect, pack, h]
  · have b : (f.sign + m != f.sign) = (m != 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne]
      omega
    simp [inspect, pack, show ¬(f.sign + m ≤ f.inf) by omega, h, b]

theorem inspect_nan {f : Format} {nan : Nat} (mode : Mode)
    (h : f.inf < nan % f.sign) : inspect f mode nan = none := by
  unfold inspect
  have := f.room
  split
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  split
  · rw [show nan = f.sign + (nan - f.sign) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h
    omega
  rfl

/-- The two tests agree with the corresponding exact sign decisions even
when the product exceeds the format's range, the sum underflows, or
nonzero terms cancel to an exact zero. -/
theorem inspect_write {f : Format} {nan : Nat} (hn : f.inf < nan % f.sign)
    (mode : Mode) (a : Exact) :
    inspect f mode (write f mode nan a) = sign mode a := by
  cases a with
  | nan => exact inspect_nan mode hn
  | infinity s =>
    rw [write, inspect_pack f mode s (Nat.le_refl _)]
    simp [sign, Nat.ne_of_gt f.pos]
  | finite v z =>
    rw [write, inspect_pack f mode _ (magnitude_bound ..)]
    cases mode
    · simp [sign]
    · by_cases h : negative v z
      · simp [h, sign, magnitude, show (Mode.downward == Mode.nearest) = false from rfl]
        apply Bool.eq_iff_iff.mpr
        rw [bne_iff_ne, ne_eq, up_zero f.nt]
        simp [negative] at h ⊢
        omega
      · simp [h, sign]
        simp [negative] at h ⊢
        omega

end AsIf.Fused
