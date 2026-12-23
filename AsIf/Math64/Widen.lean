import AsIf.Math64.C
import AsIf.Optimizations.HypotMidpoint

/-!
Binary32 words in binary64 and back. `f2d` is exact for every word, and so is the product of two
such words. A number that was rounded to odd in binary64 rounds to binary32 as the exact number
does. Comparisons and absolute values of finite words are those of the numbers.

One unit is the least positive subnormal of the format: `2^-149` or `2^-1074`.
-/

namespace AsIf.Math64.Widen
open Grid Format Fused EFT

set_option exponentiation.threshold 2200

abbrev S := Format.binary32
abbrev D := Format.binary64

/-! Signs of exact numbers -/

theorem negative_scale (v : Int) {k : Nat} (hk : 0 < k) (z : Bool) :
    negative (v * (k : Int)) z = negative v z := by
  have pos : (0 : Int) < k := Int.natCast_pos.mpr hk
  have lt : v * (k : Int) < 0 ↔ v < 0 := by
    constructor
    · intro h
      apply Int.not_le.mp
      intro le
      have := Int.mul_nonneg le (Int.le_of_lt pos)
      omega
    · exact fun h => Int.mul_neg_of_neg_of_pos h pos
  have eq : v * (k : Int) = 0 ↔ v = 0 := by
    rw [Int.mul_eq_zero]
    omega
  unfold negative
  simp only [lt, eq]

/-- The number with a sign and a magnitude. -/
def signed (s : Bool) (m : Nat) : Int := if s then -(m : Int) else m

theorem signed_natAbs (s : Bool) (m : Nat) : (signed s m).natAbs = m := by
  cases s <;> simp [signed]

theorem negative_signed (s : Bool) (m : Nat) : negative (signed s m) s = s := by
  cases s <;> simp [negative, signed]
  omega

theorem signed_negative (v : Int) (z : Bool) : signed (negative v z) v.natAbs = v := by
  unfold signed negative
  by_cases h : v < 0
  · simp [h]; omega
  · by_cases h0 : v = 0
    · simp [h0]
    · simp [h, h0]; omega

theorem negative_idem (v : Int) (z : Bool) : negative v (negative v z) = negative v z := by
  unfold negative
  by_cases h : v = 0 <;> simp [h]

/-! What a word means -/

theorem read_code {f : Format} {b m : Nat} {s : Bool} (e : b = f.pack s m) (h : m < f.inf) :
    read f b = .finite (signed s (value f.n m)) s := by
  rw [e, read_pack s (Nat.lt_trans h f.room), ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem read_store {x : Int} (z : Bool) (h : Fits D x) :
    read D (Float64.store x z).toNat = .finite x (negative x z) := by
  obtain ⟨i, hi, e⟩ := h
  have r : round D 1 x.natAbs = i := by
    rw [← e, ← Nat.one_mul (value D.n i), round_exact D (by decide) (Nat.le_of_lt hi)]
  rw [read_code (by rw [Float64.stored, r]) hi, e, signed_negative]

theorem read_word32 (a : W) :
    (Lane.finite a ∧ read S a.toNat = .finite (Lane.val a) (decide (S.sign ≤ a.toNat))) ∨
      (¬ Lane.finite a ∧ (read S a.toNat = .nan ∨ ∃ s, read S a.toNat = .infinity s)) := by
  by_cases h : Lane.finite a
  · exact .inl ⟨h, Lane.read_val h⟩
  · refine .inr ⟨h, ?_⟩
    change ¬ a.toNat % S.sign < S.inf at h
    unfold Fused.read
    dsimp only
    by_cases n : S.inf < a.toNat % S.sign
    · left; rw [ite_eq_left n]
    · right
      rw [ite_eq_right n, ite_eq_left (by omega)]
      exact ⟨_, rfl⟩

theorem negative_val (a : W) :
    negative (Lane.val a) (decide (S.sign ≤ a.toNat)) = decide (S.sign ≤ a.toNat) := by
  have : Lane.val a = signed (decide (S.sign ≤ a.toNat)) (value S.n (a.toNat % S.sign)) := by
    unfold Lane.val signedVal signed
    simp only [decide_eq_true_eq]
  rw [this, negative_signed]

/-! Widening -/

theorem widen_fits {a : W} (h : Lane.finite a) : Fits D (Lane.val a * ((2^925 : Nat) : Int)) := by
  obtain ⟨i, hi, e⟩ := Lane.fits h
  obtain ⟨u, hu, _, hv⟩ := HypotExact.widen_f32_exact hi
  refine ⟨u, hu, ?_⟩
  rw [hv, Int.natAbs_mul, Int.natAbs_natCast, ← e]
  rfl

theorem f2d_store {a : W} (h : Lane.finite a) :
    f2d a = Float64.store (Lane.val a * ((2^925 : Nat) : Int)) (decide (S.sign ≤ a.toNat)) := by
  unfold f2d
  rw [Lane.read_val h]
  rfl

/-- A finite word keeps its value. -/
theorem f2d_finite {a : W} (h : Lane.finite a) :
    Float64.finite (f2d a) ∧ Float64.val (f2d a) = Lane.val a * ((2^925 : Nat) : Int) := by
  rw [f2d_store h]
  exact (Float64.store_result _ _).exact (widen_fits h)

theorem read_nan64 : read D (0x7ff8000000000000#64).toNat = .nan := by decide +kernel

theorem read_inf64 (s : Bool) :
    read D (BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000 (.infinity s))).toNat =
      .infinity s := by
  cases s <;> decide +kernel

/-- **Widening is exact for every word**: numbers, both zeros, infinities and NaNs. -/
theorem read_f2d (a : W) : read D (f2d a).toNat = (read S a.toNat).scale 925 := by
  rcases read_word32 a with ⟨h, e⟩ | ⟨_, e | ⟨s, e⟩⟩
  · rw [f2d_store h, read_store _ (widen_fits h), e,
      negative_scale _ (Nat.pow_pos (by decide)), negative_val]
    rfl
  · unfold f2d
    rw [e]
    exact read_nan64
  · unfold f2d
    rw [e]
    exact read_inf64 s

/-! Narrowing -/

theorem d2f_code {u : W64} {s : Bool} {k : Nat} (e : u.toNat = D.pack s k) (h : k < D.inf) :
    d2f u = BitVec.ofNat 32 (S.pack s (round S (2^925) (value D.n k))) := by
  unfold d2f
  rw [read_code e h]
  simp only [negative_signed, signed_natAbs]

theorem round_scale (f : Format) {d k : Nat} (hd : 0 < d) (hk : 0 < k) (z : Nat) :
    round f (d*k) (z*k) = round f d z := by
  have hdk := Nat.mul_pos hd hk
  apply Nat.le_antisymm
  · exact round_mono f hdk hd (Nat.le_of_eq (by ac_rfl))
  · exact round_mono f hd hdk (Nat.le_of_eq (by ac_rfl))

/-- `k` is the number `T` itself, or it is odd and the numbers next to it enclose `T`. -/
def ToOdd (T k : Nat) : Prop :=
  value D.n k = T ∨ (k % 2 = 1 ∧ value D.n (k-1) < T ∧ T < value D.n (k+1))

/-- **Rounding to odd and then to nearest is one rounding.** Every midpoint of binary32 is an even
code of binary64, so a number and its odd neighbor are on one side of it. -/
theorem narrow_odd {T k : Nat} (h : ToOdd T k) :
    round S (2^925) (value D.n k) = round S (2^925) T := by
  have pos : 0 < 2^925 := Nat.pow_pos (by decide)
  generalize hK : 2^925 = K at pos ⊢
  obtain ⟨bk, ck⟩ := round_correct S pos (value D.n k)
  obtain ⟨bt, ct⟩ := round_correct S pos T
  have same : ∀ i, i < S.inf →
      (i < round S K (value D.n k) ↔ i < round S K T) := by
    intro i hi
    obtain ⟨j, _, even, mid⟩ := HypotMidpoint.midpoint hi
    rw [show HypotExact.f32ToF64Shift = 925 from rfl, hK] at mid
    have sum : K * value S.n i + K * value S.n (i+1) = 2 * value D.n j := by
      rw [mid, ← Nat.mul_add, Nat.mul_comm]
    rw [ck i hi, ct i hi]
    unfold Above
    rw [sum]
    rcases h with h | ⟨odd, lo, hi⟩
    · rw [h]
    · have ne : j ≠ k := by omega
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · have := monotone D.nt (show j ≤ k-1 by omega)
        have := increasing D.nt lt
        omega
      · have := monotone D.nt (show k+1 ≤ j by omega)
        have := increasing D.nt gt
        omega
  rcases Nat.lt_trichotomy (round S K (value D.n k)) (round S K T) with lt | eq | gt
  · exact absurd ((same _ (Nat.lt_of_lt_of_le lt bt)).mpr lt) (Nat.lt_irrefl _)
  · exact eq
  · exact absurd ((same _ (Nat.lt_of_lt_of_le gt bk)).mp gt) (Nat.lt_irrefl _)

/-! Products of widened words -/

/-- The product of two numbers of binary32 is a number of binary64. -/
theorem product_fits {a b : W} (ha : Lane.finite a) (hb : Lane.finite b) :
    Fits D (Lane.val a * Lane.val b * ((2^776 : Nat) : Int)) := by
  obtain ⟨i, hi, ei⟩ := Lane.fits ha
  obtain ⟨j, hj, ej⟩ := Lane.fits hb
  obtain ⟨M, E, hM, hE, hv⟩ := HypotExact.f32_value_decomp hi
  obtain ⟨N, F, hN, hF, hw⟩ := HypotExact.f32_value_decomp hj
  have small : M*N < 2^53 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hM) (Nat.le_of_lt hN)
    omega
  obtain ⟨u, hu, e⟩ := HypotExact.exact_binary64 small (show E+F+776 ≤ 2045 by omega)
  refine ⟨u, hu, ?_⟩
  rw [e, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, ← ei, ← ej]
  change _ = value S.n i * value S.n j * 2^776
  rw [show value S.n i = M*2^E from hv, show value S.n j = N*2^F from hw, Nat.pow_add, Nat.pow_add]
  ac_rfl

theorem units : (((2^925 : Nat) : Int) * ((2^925 : Nat) : Int)) =
    ((2^776 : Nat) : Int) * ((2^1074 : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add]

theorem mul_store {a b : W} (ha : Lane.finite a) (hb : Lane.finite b) :
    dmul (f2d a) (f2d b) = Float64.store (Lane.val a * Lane.val b * ((2^776 : Nat) : Int))
      (decide (S.sign ≤ a.toNat) ^^ decide (S.sign ≤ b.toNat)) := by
  unfold dmul Float64.mul Float64.store
  rw [read_f2d, read_f2d, Lane.read_val ha, Lane.read_val hb]
  simp only [Exact.scale, Exact.mul]
  rw [negative_scale _ (Nat.pow_pos (by decide)), negative_scale _ (Nat.pow_pos (by decide)),
    negative_val, negative_val]
  have e : Lane.val a * ((2^925 : Nat) : Int) * (Lane.val b * ((2^925 : Nat) : Int)) =
      Lane.val a * Lane.val b * ((2^776 : Nat) : Int) * ((2^D.q : Nat) : Int) := by
    rw [Int.mul_assoc (Lane.val a * Lane.val b), show D.q = 1074 from rfl, ← units]
    ac_rfl
  rw [e]

/-- **The product of two widened words is exact.** -/
theorem mul_finite {a b : W} (ha : Lane.finite a) (hb : Lane.finite b) :
    Float64.finite (dmul (f2d a) (f2d b)) ∧
      Float64.val (dmul (f2d a) (f2d b)) = Lane.val a * Lane.val b * ((2^776 : Nat) : Int) := by
  rw [mul_store ha hb]
  exact (Float64.store_result _ _).exact (product_fits ha hb)

/-! Comparisons and absolute values -/

theorem word_val {a : W64} (h : Float64.finite a) :
    Ordered.integer D (Ordered.word D a.toNat) = Float64.val a ∧ 0 < Ordered.word D a.toNat := by
  have le : a.toNat % D.sign ≤ D.inf := Nat.le_of_lt h
  rw [Ordered.word_of_nonnan D (show a.toNat < 2 * D.sign from a.isLt) le,
    Ordered.integer_signed D _ le]
  constructor
  · unfold Float64.val signedVal
    simp only [decide_eq_true_eq]
  · unfold Float64.finite at h
    unfold Ordered.signed Ordered.zero
    split <;> omega

theorem integer_strict (f : Format) {x y : Nat} (h : x < y) :
    Ordered.integer f x < Ordered.integer f y := by
  have zero : value f.n 0 = 0 := by simp [value]
  unfold Ordered.integer
  split <;> split
  · have := increasing f.nt (show Ordered.zero f - y < Ordered.zero f - x by omega)
    omega
  · have := increasing f.nt (show 0 < Ordered.zero f - x by omega)
    omega
  · omega
  · have := increasing f.nt (show x - Ordered.zero f < y - Ordered.zero f by omega)
    omega

/-- A comparison of finite words is that of their values. -/
theorem dlt_val {a b : W64} (ha : Float64.finite a) (hb : Float64.finite b) :
    dlt a b = decide (Float64.val a < Float64.val b) := by
  obtain ⟨ea, pa⟩ := word_val ha
  obtain ⟨eb, _⟩ := word_val hb
  unfold dlt Ordered.ordLt
  rw [← ea, ← eb]
  generalize Ordered.word D a.toNat = p at pa ⊢
  generalize Ordered.word D b.toNat = q
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => integer_strict D h.2
  · intro h
    refine ⟨pa, Nat.lt_of_not_le fun le => ?_⟩
    have := Ordered.integer_mono D le
    omega

theorem dabs_toNat (a : W64) : (dabs a).toNat = a.toNat % D.sign := by
  unfold dabs
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2^63-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem dabs_val {a : W64} (h : Float64.finite a) :
    Float64.finite (dabs a) ∧ Float64.val (dabs a) = (Float64.val a).natAbs := by
  have lt : a.toNat % D.sign < D.sign := Nat.mod_lt _ (by decide)
  constructor
  · unfold Float64.finite
    rw [dabs_toNat, Nat.mod_eq_of_lt lt]
    exact h
  · unfold Float64.val signedVal
    rw [dabs_toNat, Nat.mod_eq_of_lt lt, ite_eq_right (Nat.not_le.mpr lt)]
    split <;> simp

theorem nan_field {a : W64} (h : read D a.toNat = .nan) : D.inf < a.toNat % D.sign := by
  unfold Fused.read at h
  dsimp only at h
  split at h
  · assumption
  · split at h <;> cases h

/-- Nothing is below a NaN. -/
theorem dlt_nan (a : W64) {b : W64} (h : read D b.toNat = .nan) : dlt a b = false := by
  unfold dlt Ordered.ordLt
  rw [Ordered.word_nan (nan_field h)]
  simp

theorem dabs_nan {a : W64} (h : read D a.toNat = .nan) : read D (dabs a).toNat = .nan := by
  have n := nan_field h
  unfold Fused.read
  rw [dabs_toNat, Nat.mod_mod, ite_eq_left n]

/-! Infinities and NaNs in sums -/

theorem add_nan {a b : W64} (h : (read D a.toNat).add .nearest (read D b.toNat) = .nan) :
    read D (dadd a b).toNat = .nan := by
  unfold dadd Float64.add
  rw [h]
  exact read_nan64

theorem add_inf {a b : W64} {s : Bool}
    (h : (read D a.toNat).add .nearest (read D b.toNat) = .infinity s) :
    read D (dadd a b).toNat = .infinity s := by
  unfold dadd Float64.add
  rw [h]
  exact read_inf64 s

theorem neg_field (a : W64) : (Float64.neg a).toNat % D.sign = a.toNat % D.sign := by
  unfold Float64.neg
  rw [BitVec.toNat_xor, show (0x8000000000000000#64).toNat = 2^63 from rfl]
  change (a.toNat ^^^ 2^63) % 2^63 = a.toNat % 2^63
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < 63
  · simp [hi, show 63 ≠ i by omega]
  · simp [hi]

theorem read_inf_word {a : W64} {s : Bool} (h : read D a.toNat = .infinity s) :
    a.toNat = D.pack s D.inf := by
  obtain ⟨t, m, hm, e⟩ := Format.words (f := D) (show a.toNat < 2 * D.sign from a.isLt)
  rw [e, read_pack t hm] at h
  split at h
  · cases h
  · split at h
    · rename_i eq
      cases h
      rw [e, eq]
    · cases h

theorem read_neg_inf {a : W64} {s : Bool} (h : read D a.toNat = .infinity s) :
    read D (Float64.neg a).toNat = .infinity (!s) := by
  have e : a = BitVec.ofNat 64 (D.pack s D.inf) := by
    rw [← read_inf_word h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  cases s <;> decide +kernel

theorem read_neg_nan {a : W64} (h : read D a.toNat = .nan) :
    read D (Float64.neg a).toNat = .nan := by
  have n := nan_field h
  unfold Fused.read
  rw [neg_field, ite_eq_left n]

end AsIf.Math64.Widen
