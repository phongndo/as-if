import AsIf.Float.IEEE754

/-!
Certificates for nearest-even operations on finite, nonnegative encodings.
The inequalities test the two adjacent midpoints, avoiding evaluation of
binary search in concrete applications.
-/

namespace AsIf.Grid

theorem round_eq_of_bracket (f : Format) {d z k : Nat} (hd : 0 < d) (hk : k < f.inf)
    (hlo : k = 0 ∨ Above (d * value f.n (k - 1)) (d * value f.n k) (k - 1) z)
    (hhi : ¬ Above (d * value f.n k) (d * value f.n (k + 1)) k z) :
    round f d z = k := by
  have ⟨_, cut⟩ := round_correct f hd z
  have hle := Nat.le_of_not_gt (fun hgt => hhi ((cut k hk).mp hgt))
  cases k with
  | zero => omega
  | succ k =>
    have hlt := (cut k (by omega)).mpr (hlo.resolve_left (by omega))
    omega

end AsIf.Grid

namespace AsIf.IEEE754
open Grid Fused

private theorem read_nonneg (f : Format) {a : Nat} (ha : a < f.inf) :
    read f a = .finite (value f.n a) false := by
  unfold Fused.read
  simp [Nat.mod_eq_of_lt (Nat.lt_trans ha f.room), Nat.not_lt.mpr (Nat.le_of_lt ha),
    Nat.ne_of_lt ha, Nat.not_le.mpr (Nat.lt_trans ha f.room)]

private theorem nonnegative (a : Nat) : negative (↑a) false = false := by
  simp [negative]

theorem fadd_nonneg_rn (f : Format) (nan : Nat) {a b : Nat}
    (ha : a < f.inf) (hb : b < f.inf) :
    fadd f .rn nan a b = round f (2 ^ f.q) ((value f.n a + value f.n b) * 2 ^ f.q) := by
  rw [fadd, read_nonneg f ha, read_nonneg f hb]
  simp only [addExact, Exact.scale, ← Int.natCast_add, ← Int.natCast_mul, nonnegative,
    Bool.and_self, Bool.or_self, ite_self, writeMode, Format.pack, Bool.false_eq_true,
    ↓reduceIte, roundMag, Int.natAbs_natCast]

theorem fmul_nonneg_rn (f : Format) (nan : Nat) {a b : Nat}
    (ha : a < f.inf) (hb : b < f.inf) :
    fmul f .rn nan a b = round f (2 ^ f.q) (value f.n a * value f.n b) := by
  rw [fmul, read_nonneg f ha, read_nonneg f hb]
  simp only [Exact.mul, ← Int.natCast_mul, nonnegative, Bool.xor_self, writeMode,
    Format.pack, Bool.false_eq_true, ↓reduceIte, roundMag, Int.natAbs_natCast]

theorem fdiv_nonneg_rn (f : Format) (nan : Nat) {a b : Nat}
    (ha : a < f.inf) (hb : b < f.inf) (ha' : 0 < a) (hb' : 0 < b) :
    fdiv f .rn nan a b = round f (value f.n b) (value f.n a * 2 ^ f.q) := by
  have ax := Nat.lt_trans ha f.room
  have bx := Nat.lt_trans hb f.room
  simp [fdiv, Nat.mod_eq_of_lt ax, Nat.mod_eq_of_lt bx, Nat.not_le.mpr ax,
    Nat.not_le.mpr bx, Nat.not_lt.mpr (Nat.le_of_lt ha), Nat.not_lt.mpr (Nat.le_of_lt hb), Nat.ne_of_lt ha,
    Nat.ne_of_lt hb, Nat.ne_of_gt ha', Nat.ne_of_gt hb', Format.pack, roundMag]

end AsIf.IEEE754
