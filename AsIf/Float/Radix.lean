import AsIf.Float.Grid

/-!
Integer kernels for the two binary32 operations in `kernels/vulkan/rn32.spvinc`.
These lemmas concern naturals. The dividend shifts and restoring recurrence
are explicit. Only the stream of incoming square-root digits wraps modulo
2^32. A separate step relates the remainder tests to the floating-point grid.
-/

namespace AsIf.Radix

/-- A quotient (or root) and a remainder. -/
structure QR where
  q : Nat
  r : Nat

/-- Divide a prefix and compute its remainder by a multiply and subtraction. -/
def first (x m : Nat) : QR :=
  let q := x / m
  ⟨q, x - m*q⟩

/-- Append one zero digit in base b, using the previous remainder. -/
def appendZero (m b : Nat) (p : QR) : QR :=
  let t := first (p.r * b) m
  ⟨p.q * b + t.q, t.r⟩

theorem first_eq (x m : Nat) : first x m = ⟨x/m, x%m⟩ := by
  rw [Nat.mod_eq_sub_mul_div]
  rfl

theorem appendZero_eq (x m b : Nat) (hm : 0 < m) :
    appendZero m b (first x m) = first (x*b) m := by
  have e : x*b = m*(x/m*b) + x%m*b := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
  rw [appendZero, first_eq, first_eq, first_eq, e, Nat.mul_add_div hm, Nat.mul_add_mod]

/-- Both appended digits fit in b, and the multiplication in `first`
never exceeds its dividend. This allows non-overlapping OR and subtraction. -/
theorem digit_bound {m b r : Nat} (hm : 0 < m) (hr : r < m) (hb : 0 < b) :
    (first (r*b) m).q < b ∧ m*(first (r*b) m).q ≤ r*b ∧ (first (r*b) m).r < m := by
  rw [first_eq]
  exact ⟨(Nat.div_lt_iff_lt_mul hm).mpr (by
      rw [Nat.mul_comm b m]; exact Nat.mul_lt_mul_of_pos_right hr hb),
    Nat.mul_div_le _ _, Nat.mod_lt _ hm⟩

/-- Three small divisions, the last two producing bytes. -/
def div16 (x m : Nat) : QR :=
  appendZero m 256 (appendZero m 256 (first x m))

theorem div16_eq (x m : Nat) (hm : 0 < m) :
    div16 x m = ⟨x * 2^16 / m, x * 2^16 % m⟩ := by
  rw [div16, appendZero_eq _ _ _ hm, appendZero_eq _ _ _ hm, Nat.mul_assoc, first_eq]

theorem div16_width {x m : Nat} (hx : x ≤ 2^31) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    let a := first x m
    let b := appendZero m 256 a
    m*a.q ≤ x ∧ a.q ≤ 256 ∧ a.r*256 < 2^32 ∧
    b.q < 2^17 ∧ b.r*256 < 2^32 ∧ (div16 x m).q ≤ 2^24 := by
  have hm : 0 < m := by omega
  have le : x/m ≤ 256 :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_div_le _ _) (by omega)) hm
  have le' : (x*256)/m < 2^17 :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have le'' : (x*2^16)/m ≤ 2^24 :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_div_le _ _) (by omega)) hm
  dsimp only
  rw [appendZero_eq _ _ _ hm, first_eq, first_eq, div16_eq _ _ hm]
  have := Nat.mod_lt x hm
  have := Nat.mod_lt (x*256) hm
  exact ⟨Nat.mul_div_le x m, le, by dsimp; omega, le', by dsimp; omega, le''⟩

/-- Restoring square root. Append one base-4 input digit and produce one bit. -/
def restore (p : QR) (d : Nat) : QR :=
  let t := 4*p.r+d
  let c := 4*p.q+1
  if c ≤ t then ⟨2*p.q+1, t-c⟩ else ⟨2*p.q, t⟩

private theorem sq_even (q : Nat) : (2*q)^2 = 4*q^2 := by
  rw [Nat.mul_pow]

private theorem sq_odd (q : Nat) : (2*q+1)^2 = 4*q^2 + (4*q+1) := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
    ← Nat.pow_two, sq_even]
  omega

theorem restore_correct (p : QR) {d : Nat} (hd : d < 4) (hr : p.r ≤ 2*p.q) :
    let t := restore p d
    t.q^2 + t.r = 4*(p.q^2+p.r)+d ∧ t.r ≤ 2*t.q ∧ t.q < 2*(p.q+1) := by
  dsimp only [restore]
  split
  · dsimp
    rw [sq_odd]
    omega
  · dsimp
    rw [sq_even]
    omega

/-- A left-shift register. `digits` is the low word, `partialRoot`
describes the square and remainder of all bits that have already left. -/
structure Stream where
  digits : Nat
  partialRoot : QR

def consume (s : Stream) : Stream :=
  ⟨4*s.digits % 2^32, restore s.partialRoot (s.digits / 2^30)⟩

def run (word : Nat) : Nat → Stream
  | 0 => ⟨word, ⟨0, 0⟩⟩
  | i+1 => consume (run word i)

/-- A single invariant for every prefix, including after all 32 input bits
have left the register and the remaining operations only bring in zeros. -/
theorem run_correct (w : Nat) (hw : w < 2^32) (i : Nat) :
    let s := run w i
    let p := s.partialRoot
    w*4^i = (p.q^2 + p.r) * 2^32 + s.digits ∧
    s.digits < 2^32 ∧ p.r ≤ 2*p.q ∧ p.q < 2^i := by
  induction i with
  | zero => simpa [run] using hw
  | succ i ih =>
    obtain ⟨eq, small, rem, bound⟩ := ih
    have digit : (run w i).digits / 2^30 < 4 := by omega
    obtain ⟨next, rle, qle⟩ := restore_correct _ digit rem
    dsimp only [run, consume]
    rw [next, Nat.pow_succ 4 i, Nat.pow_succ 2 i, ← Nat.mul_assoc, eq]
    omega

theorem restore_width (w : Nat) (hw : w < 2^32) {i : Nat} (hi : i < 24) :
    let s := run w i
    let p := s.partialRoot
    4*p.r + s.digits / 2^30 < 2^26 ∧ 4*p.q+1 < 2^25 ∧ 2*p.q+1 < 2^24 := by
  obtain ⟨_, d, r, q⟩ := run_correct w hw i
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 23 by omega)
  dsimp only
  omega

/-- The 24-bit result is the floor square root of w·2^16, with an exact
remainder. No assertion about a floating-point interpretation is needed. -/
theorem root24 (w : Nat) (hw : w < 2^32) :
    let p := (run w 24).partialRoot
    p.q^2 + p.r = w * 2^16 ∧ p.r ≤ 2*p.q ∧ p.q < 2^24 := by
  obtain ⟨eq, d, r, q⟩ := run_correct w hw 24
  exact ⟨by omega, r, q⟩

end AsIf.Radix
