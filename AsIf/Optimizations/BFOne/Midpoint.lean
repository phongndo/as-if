import AsIf.Optimizations.OddBits

/-!
Single binary32 FMA with ordinary nearest rounding and a correction
when its result is a BF16 midpoint. Use units of 2⁻²⁶⁶ for the exact
product and addend. If a midpoint is returned, the difference between
the exact sum and that midpoint must be zero or the entire addend.
-/

namespace AsIf.BFOne
open Grid AsIf.Dyadic Fused

/-- A bound on the integer before scaling by a power of two. -/
def Small (n : Nat) (x : Int) : Prop :=
  ∃ m e : Nat, x.natAbs = m * 2^e ∧ m ≤ n

private theorem multiple {n : Nat} {x : Int} (h : Small n x) {e : Nat}
    (large : n * 2^e < 2*x.natAbs) : (↑(2^e : Nat) : Int) ∣ x := by
  obtain ⟨m, k, eq, le⟩ := h
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, eq]
  by_cases l : e ≤ k
  · exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ l) _
  rw [eq, Nat.mul_left_comm, ← Nat.pow_succ'] at large
  exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul le
    (Nat.pow_le_pow_right (by decide) (show k+1 ≤ e by omega))) large)

/-- Spacing of binary32 at the midpoint above code `i`, in product units. -/
def ulp (i : Nat) := 2^(117 + shift 128 i)

/-- The raw binary32 encoding and the exact scaled magnitude of this midpoint. -/
def code (i : Nat) := 65536*i + 32768
def mid (i : Nat) := (65536 * mant 128 i + 32768) * ulp i

/-- The addend magnitude is nonzero and its BF16 encoding trails the
truncated result magnitude by at least 16 exponent bins. -/
abbrev Far (i c : Nat) := c ≠ 0 ∧ c + 2048 ≤ i

theorem mant_bound (i : Nat) : mant 128 i ≤ 255 := by
  unfold mant; split <;> omega

private theorem sum_small {i c : Nat} {a : Int}
    (ha : a.natAbs = value 128 c * 2^133) (far : Far i c) :
    a ≠ 0 ∧ a.natAbs ≤ 255 * ulp i := by
  have nz : a ≠ 0 := by
    have pos := increasing (n := 128) (by decide) (Nat.pos_of_ne_zero far.1)
    rw [show value 128 0 = 0 by rfl] at pos
    exact Int.natAbs_pos.mp (by rw [ha]; exact Nat.mul_pos pos (by decide))
  refine ⟨nz, ?_⟩
  rw [ha, fields, Nat.mul_assoc, ← Nat.pow_add]
  have gap := far.2
  by_cases tiny : c/128 = 0
  · have h : mant 128 c ≤ 127 := by simp only [mant, tiny, ↓reduceIte]; omega
    have le := Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show shift 128 c + 133 ≤ (117 + shift 128 i)+1 by unfold shift; omega))
    rw [Nat.pow_succ 2 (117 + shift 128 i)] at le
    unfold ulp
    omega
  · exact Nat.mul_le_mul (mant_bound c)
      (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))

private theorem sum_aligned {i c : Nat} {a : Int}
    (ha : a.natAbs = value 128 c * 2^133) (close : ¬ Far i c) :
    (ulp i : Int) ∣ a := by
  by_cases zero : c = 0
  · rw [zero, show value 128 0 = 0 by rfl] at ha
    rw [show a = 0 by omega]
    exact Int.dvd_zero _
  have h : i < c + 2048 := Nat.lt_of_not_ge fun le => close ⟨zero, le⟩
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, ha, fields, Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (by unfold shift; omega)) _

private theorem normal_mid {i : Nat} (h : 128 ≤ i) : 8421376 * ulp i ≤ mid i := by
  apply Nat.mul_le_mul_right
  simp only [mant, show i/128 ≠ 0 by omega, ↓reduceIte]
  omega

private theorem mid_multiple (i : Nat) : (↑(256 * ulp i : Nat) : Int) ∣ mid i := by
  apply Int.natCast_dvd_natCast.mpr
  rw [mid, Nat.mul_comm 256, Nat.mul_comm _ (ulp i)]
  exact Nat.mul_dvd_mul_left _ (by omega)

private theorem separation {i c : Nat} {a : Int}
    (ha : a.natAbs = value 128 c * 2^133) :
    32768 * (ulp i : Int) ≤ (a - ↑(mid i)).natAbs := by
  have u : 0 < ulp i := Nat.pow_pos (by decide)
  apply Int.le_of_not_gt
  intro small
  have dvd : (↑(65536 * ulp i : Nat) : Int) ∣ a := by
    by_cases hi : 128 ≤ i
    · have := normal_mid hi
      have desc : Small 255 a := ⟨mant 128 c, shift 128 c + 133, by
        rw [ha, fields, Nat.mul_assoc, Nat.pow_add], mant_bound c⟩
      rw [ulp, show 65536 = 2^16 by rfl, ← Nat.pow_add]
      apply multiple desc
      rw [Nat.pow_add 2 16]
      change 255 * (65536 * ulp i) < _
      omega
    · rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, ha]
      have eq : 65536 * ulp i = 2^133 := by
        rw [ulp, show shift 128 i = 0 by unfold shift; omega]
      rw [eq]
      exact Nat.dvd_mul_left _ _
  have other : (↑(65536 * ulp i : Nat) : Int) ∣ ↑(mid i - 32768 * ulp i) := by
    apply Int.natCast_dvd_natCast.mpr
    rw [mid, Nat.add_mul, Nat.add_sub_cancel, Nat.mul_right_comm]
    exact Nat.dvd_mul_right _ _
  have lower : 32768 * ulp i ≤ mid i := Nat.mul_le_mul_right _ (by omega)
  have h := Int.dvd_sub dvd other
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

/-- Orient the signed product `p` and signed addend `a` so their sum is
nonnegative. If the sum rounds to the wide encoding of a narrow midpoint,
the only possible hidden perturbation is the entire small addend. -/
theorem isolate {i c : Nat} {p a : Int} (hp : Small 65025 p)
    (ha : a.natAbs = value 128 c * 2^133)
    (near : 2 * (p + a - ↑(mid i)).natAbs ≤ ulp i) :
    (Far i c ∧ p = ↑(mid i) ∧ a ≠ 0) ∨ (¬ Far i c ∧ p + a = ↑(mid i)) := by
  have u : 0 < ulp i := Nat.pow_pos (by decide)
  have hm := mid_multiple i
  by_cases far : Far i c
  · have ⟨nz, bound⟩ := sum_small ha far
    have := normal_mid (i := i) (by have := far.2; omega)
    have dvd : (↑(256 * ulp i : Nat) : Int) ∣ p := by
      rw [ulp, show 256 = 2^8 by rfl, ← Nat.pow_add]
      apply multiple hp
      rw [Nat.pow_add 2 8]
      change 65025 * (256 * ulp i) < _
      omega
    exact .inl ⟨far, Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_sub dvd hm) (by omega)), nz⟩
  · have sep := separation (i := i) ha
    have dvd : (ulp i : Int) ∣ p := multiple hp (by change 65025 * ulp i < _; omega)
    have dm : (ulp i : Int) ∣ mid i :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left ..)
    exact .inr ⟨far, Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (Int.dvd_sub (Int.dvd_add dvd (sum_aligned ha far)) dm) (by omega))⟩

private theorem mid_eq (i : Nat) :
    2^133 * value 128 i + 2^133 * value 128 (i+1) = 2 * mid i := by
  rw [step (by decide : 0 < 128), fields]
  change _ + 2^133 * (_ + 2^shift 128 i) = _
  rw [mid, ulp, Nat.pow_add 2 117, ← Nat.mul_assoc _ (2^117),
    Nat.add_mul, Nat.mul_right_comm 65536, Nat.add_mul,
    Nat.mul_assoc (65536*2^117) (mant 128 i), Nat.mul_add (2^133)]
  omega

private theorem wide_neighborhood (i : Nat) :
    2^117 * value 0x800000 (code i - 1) + ulp i = mid i ∧
    2^117 * value 0x800000 (code i) = mid i ∧
    2^117 * value 0x800000 (code i + 1) = mid i + ulp i := by
  have at_delta (d : Nat) (small : d < 65536) :
      2^117 * value 0x800000 (65536 * i + d) =
      65536 * (2^117 * value 128 i) + d * ulp i := by
    rw [refine_value 128 65536, Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt small, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt small,
      Nat.mul_add, Nat.mul_left_comm (2^117) 65536, Nat.mul_left_comm (2^117) d,
      ulp, Nat.pow_add]
    rfl
  have a := at_delta 32767 (by decide)
  have b := at_delta 32768 (by decide)
  have d := at_delta 32769 (by decide)
  have m := mid_eq i
  rw [step (by decide : 0 < 128), Nat.mul_add (2^133)] at m
  have u : ulp i = 2^117 * spacing 128 i := Nat.pow_add ..
  rw [show code i-1 = 65536*i+32767 by unfold code; omega,
      show code i+1 = 65536*i+32769 by unfold code; omega]
  unfold code
  omega

def wide (z : Nat) := round .binary32 (2^117) z

/-- The lower neighbor of a wide midpoint code is odd, and the code
itself is even. Thus the wide rounding interval is closed at both ends. -/
theorem wide_cut {i : Nat} (hi : i < 0x7f80) (z : Nat) :
    (wide z < code i ↔ 2*z + ulp i < 2*mid i) ∧
    (code i < wide z ↔ 2*mid i + ulp i < 2*z) := by
  have h := (round_correct .binary32 (by decide : 0 < 2^117) z).2
  have a := h (code i-1) (by change _ < 0x7f800000; unfold code; omega)
  have b := h (code i) (by change _ < 0x7f800000; unfold code; omega)
  rw [Nat.sub_add_cancel (by unfold code; omega)] at a
  change _ < wide z ↔ Above (2^117 * value 0x800000 _) (2^117 * value 0x800000 _) _ z at a b
  have ⟨p,q,r⟩ := wide_neighborhood i
  have even : code i % 2 = 0 := by unfold code; omega
  have odd : (code i - 1)%2 = 1 := by unfold code; omega
  unfold Above at a b
  omega

def bump (i c : Nat) (away : Bool) : Nat :=
  if Far i c then away.toNat else i%2

def reduce (j c : Nat) (away : Bool) : Nat :=
  (j + 32767 + bump (j/65536) c away) / 65536

theorem bump_bound (i c : Nat) (away : Bool) : bump i c away ≤ 1 := by
  cases away <;> simp only [bump, Bool.toNat_true, Bool.toNat_false] <;> split <;> omega

theorem reduce_cut (j c i : Nat) (away : Bool) :
    i < reduce j c away ↔ code i < j ∨ (code i = j ∧ bump i c away = 1) := by
  have h := bump_bound (j/65536) c away
  unfold reduce
  by_cases eq : code i = j
  · rw [show j/65536 = i by unfold code at eq; omega] at h ⊢
    unfold code at *
    omega
  unfold code at *
  omega

private theorem direction {i c z : Nat} {p a : Int} {away : Bool}
    (hi : i < 0x7f80) (hp : Small 65025 p) (ha : a.natAbs = value 128 c * 2^133)
    (sum : p+a = (z : Int)) (sign : a ≠ 0 → (away = true ↔ 0 < a)) :
    i < reduce (wide z) c away ↔
      Above (2^133 * value 128 i) (2^133 * value 128 (i+1)) i z := by
  have ⟨low, high⟩ := wide_cut hi z
  rw [reduce_cut, Above, mid_eq]
  rcases Nat.lt_trichotomy (wide z) (code i) with lt|eq|gt
  · omega
  · have near : 2 * (p + a - ↑(mid i)).natAbs ≤ ulp i := by omega
    rcases isolate hp ha near with ⟨far, same, nz⟩ | ⟨close, same⟩
    · have up : bump i c away = 1 ↔ 0 < a := by
        rw [bump, ite_eq_left far, ← sign nz]
        cases away <;> decide
      rw [up]
      omega
    · rw [bump, ite_eq_right close]
      omega
  · omega

/-- Exact rounded result magnitude. The only extra information beyond
the ordinarily rounded FMA is the addend word and the sign of the result. -/
theorem magnitude {c z : Nat} {p a : Int} {away : Bool}
    (hp : Small 65025 p) (ha : a.natAbs = value 128 c * 2^133)
    (sum : p+a = (z : Int)) (sign : a ≠ 0 → (away = true ↔ 0 < a)) :
    reduce (wide z) c away = round .bfloat16 (2^133) z := by
  have ⟨b, cuts⟩ := round_correct .bfloat16 (by decide : 0 < 2^133) z
  have u : wide z ≤ 0x7f800000 := (round_correct .binary32 (by decide : 0 < 2^117) z).1
  have v : reduce (wide z) c away ≤ 0x7f80 := by
    have := bump_bound (wide z/65536) c away
    unfold reduce
    omega
  have same (i : Nat) (hi : i < 0x7f80) :
      i < reduce (wide z) c away ↔ i < round .bfloat16 (2^133) z :=
    (direction hi hp ha sum sign).trans (cuts i hi).symm
  change _ ≤ 0x7f80 at b
  rcases Nat.lt_trichotomy (reduce (wide z) c away) (round .bfloat16 (2^133) z) with l|e|g
  · exact False.elim (Nat.lt_irrefl _ ((same _ (by omega)).mpr l))
  · exact e
  · exact False.elim (Nat.lt_irrefl _ ((same _ (by omega)).mp g))

/-- The conventional two-rounding route, with gradual final narrowing.
The virtual binary32 overflow neighbor converts to BF16 infinity. -/
def ordinary (z : Nat) := round .bfloat16 65536 (value 0x800000 (wide z))

private theorem ordinary_cut {i : Nat} (hi : i < 0x7f80) (z : Nat) :
    i < ordinary z ↔ code i < wide z ∨ (code i = wide z ∧ i%2 = 1) := by
  have m := mid_eq i
  have v := (wide_neighborhood i).2.1
  have h := (round_correct .bfloat16 (by decide : 0 < 65536)
    (value 0x800000 (wide z))).2 i hi
  change i < ordinary z ↔ Above (65536 * value 128 i) (65536 * value 128 (i+1))
    i (value 0x800000 (wide z)) at h
  rw [h, Above]
  rcases Nat.lt_trichotomy (code i) (wide z) with lt|eq|gt
  · have := increasing (n := 0x800000) (by decide) lt; omega
  · rw [eq] at v; omega
  · have := increasing (n := 0x800000) (by decide) gt; omega

/-- An exact characterization of double rounding. Work in the sign of
the exact result: the product must be a midpoint and the addend must
push away from its even owner by at most half a wide ulp. -/
theorem wrong_iff {c z : Nat} {p a : Int}
    (hp : Small 65025 p) (ha : a.natAbs = value 128 c * 2^133)
    (sum : p+a = (z : Int)) :
    ordinary z ≠ round .bfloat16 (2^133) z ↔
    ∃ i, i < 0x7f80 ∧ p = ↑(mid i) ∧ 2*a.natAbs ≤ ulp i ∧
      ((0 < a ∧ i%2 = 0) ∨ (a < 0 ∧ i%2 = 1)) := by
  have ⟨bound, cuts⟩ := round_correct .bfloat16 (by decide : 0 < 2^133) z
  have other : ordinary z ≤ 0x7f80 := (round_correct .bfloat16
    (by decide : 0 < 65536) (value 0x800000 (wide z))).1
  change _ ≤ 0x7f80 at bound
  have cut (i : Nat) (hi : i < 0x7f80) :
      (¬ (i < ordinary z ↔ i < round .bfloat16 (2^133) z)) ↔
      p = ↑(mid i) ∧ 2*a.natAbs ≤ ulp i ∧
        ((0 < a ∧ i%2 = 0) ∨ (a < 0 ∧ i%2 = 1)) := by
    have d := cuts i hi
    change _ ↔ Above (2^133 * value 128 i) (2^133 * value 128 (i+1)) i z at d
    rw [ordinary_cut hi, d, Above, mid_eq]
    have ⟨low, high⟩ := wide_cut hi z
    by_cases eq : code i = wide z
    · have near : 2 * (p+a-↑(mid i)).natAbs ≤ ulp i := by omega
      rcases isolate hp ha near with ⟨_, same, nz⟩ | ⟨_, same⟩
      · omega
      · omega
    · omega
  constructor
  · intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · have hi := Nat.lt_of_lt_of_le lt bound
      exact ⟨_, hi, (cut _ hi).mp (by omega)⟩
    · have hi := Nat.lt_of_lt_of_le gt other
      exact ⟨_, hi, (cut _ hi).mp (by omega)⟩
  · rintro ⟨i, hi, mismatch⟩
    have := (cut i hi).mpr mismatch
    omega

end AsIf.BFOne
