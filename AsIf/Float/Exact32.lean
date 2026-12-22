import AsIf.Float.Real32
import AsIf.Float.Nearest

/-!
Binary32 results that are exact, and rounding after a change of the exponent.
-/

namespace AsIf.EFT.Lane
open Grid Fused Product

theorem F_n : F.n = 2^23 := rfl
theorem F_inf : F.inf = 0x7f800000 := by decide
theorem F_sign : F.sign = 2^31 := rfl

/-- The magnitude code of a finite word. -/
theorem val_code (w : Word) : (val w).natAbs = value F.n (w.toNat % 2^31) ∧
    (w.toNat < 2^31 → 0 ≤ val w) ∧ (2^31 ≤ w.toNat → val w ≤ 0) := by
  unfold val signedVal
  rw [F_sign]
  dsimp only
  split <;> omega

theorem value_fields {c : Nat} (h : 2^23 ≤ c) :
    value F.n c = (2^23 + c % 2^23) * 2^(c/2^23 - 1) := by
  rw [F_n, value, spacing, ite_eq_right (by omega)]

theorem value_low {c : Nat} (h : c < 2^24) : value F.n c = c := by
  rw [F_n, value, spacing]
  by_cases l : c < 2^23
  · rw [Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]
    simp
  · rw [ite_eq_right (by omega), show c/2^23 = 1 by omega]
    omega

theorem value_strict {i j : Nat} (h : i < j) : value F.n i < value F.n j :=
  increasing (by decide) h

theorem value_le {i j : Nat} : value F.n i ≤ value F.n j ↔ i ≤ j := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro lt
    have := value_strict lt
    omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with lt | rfl
    · exact Nat.le_of_lt (value_strict lt)
    · exact Nat.le_refl _

theorem value_inj {i j : Nat} (h : value F.n i = value F.n j) : i = j := by
  have := value_le (i := i) (j := j)
  have := value_le (i := j) (j := i)
  omega

/-- A finite word is a significand of 24 bits times a power of two. -/
theorem mantissa {w : Word} (h : finite w) : ∃ m s : Nat, (val w).natAbs = m*2^s ∧ m < 2^24 ∧
    (s = 0 ∨ 2^23 ≤ m) ∧ s ≤ 253 := by
  have b : w.toNat % 2^31 < 0x7f800000 := by have := h; unfold finite at this; rwa [F_inf] at this
  rw [(val_code w).1]
  generalize w.toNat % 2^31 = c at *
  by_cases l : c < 2^23
  · exact ⟨c, 0, by rw [value_low (by omega)]; omega, by omega, .inl rfl, by omega⟩
  · exact ⟨_, _, value_fields (by omega), by omega, .inr (by omega), by omega⟩

theorem fits_of {x : Int} (m s : Nat) (h : x.natAbs = m*2^s) (hm : m ≤ 2^24) (hs : s ≤ 252) :
    Fits F x := by
  have top : value F.n (F.inf-1) = (2^24-1)*2^253 := by decide +kernel
  have p : 2^s ≤ 2^252 := Nat.pow_le_pow_right (by decide) hs
  have room (m' s') (e : m'*2^s' = m*2^s) : m'*2^s' ≤ value F.n (F.inf-1) := by
    rw [top, e]
    exact Nat.le_trans (Nat.mul_le_mul hm p) (by decide)
  rcases Nat.lt_or_eq_of_le hm with lt | rfl
  · obtain ⟨k, hk, e⟩ := exists_code_of_mant F (m := m) (s := s) (by rw [F_n]; omega) (room _ _ rfl)
    exact ⟨k, hk, by rw [e, h]⟩
  · have e : 2^23*2^(s+1) = 2^24*2^s := by rw [Nat.pow_succ]; omega
    obtain ⟨k, hk, e'⟩ := exists_code_of_mant F (m := 2^23) (s := s+1) (by rw [F_n]; omega)
      (room _ _ e)
    exact ⟨k, hk, by rw [e', h, e]⟩

/-- A result that fits is returned unchanged. -/
theorem RoundedWord.exact {x y : Int} {w : Word} (h : RoundedWord x w) (e : x = y*2^149)
    (fit : Fits F y) : finite w ∧ val w = y := by
  obtain ⟨i, hi, v⟩ := fit
  have r : round F (scale F) x.natAbs = i := by
    rw [e, Int.natAbs_mul, ← v]
    change round F (scale F) (value F.n i * scale F) = i
    rw [Nat.mul_comm, round_exact F (positive F) (Nat.le_of_lt hi)]
  have fin := h.iff.mpr (by rw [r]; exact hi)
  have s := h.spec fin
  have mag := s.mag
  rw [r, v] at mag
  have := s.pos
  have := s.neg
  exact ⟨fin, by omega⟩

theorem mul_exact {a b : Word} {y : Int} (ha : finite a) (hb : finite b)
    (e : val a * val b = y*2^149) (fit : Fits F y) : finite (mul a b) ∧ val (mul a b) = y :=
  (mul_result ha hb).exact e fit

theorem fused_exact {a b c : Word} {y : Int} (ha : finite a) (hb : finite b) (hc : finite c)
    (e : val a * val b + val c * 2^149 = y*2^149) (fit : Fits F y) :
    finite (fused a b c) ∧ val (fused a b c) = y :=
  (fused_result ha hb hc).exact e fit

/-- Adding a zero of either sign to a nonzero word, or `-0` to any word. -/
theorem word_of_store {w : Word} (h : finite w) {z : Bool}
    (hz : val w = 0 → z = decide (2^31 ≤ w.toNat)) : store (val w) z = w := by
  apply BitVec.eq_of_toNat_eq
  have lt := w.isLt
  have c := val_code w
  have b : w.toNat % 2^31 < F.inf := by have := h; unfold finite at this; rwa [F_sign] at this
  have r : round F 1 (val w).natAbs = w.toNat % 2^31 := by
    rw [c.1]
    simpa using round_exact F (d := 1) (by decide) (Nat.le_of_lt b)
  rw [stored, r]
  unfold negative Format.pack
  rw [F_sign]
  by_cases zero : val w = 0
  · rw [hz zero, zero]
    by_cases s : 2^31 ≤ w.toNat <;> simp [s] <;> omega
  · by_cases s : 2^31 ≤ w.toNat
    · have := c.2.2 s
      simp [show val w < 0 by omega]; omega
    · have := c.2.1 (by omega)
      simp [show ¬ val w < 0 by omega, zero]; omega

theorem add_val {a b : Word} (ha : finite a) (hb : finite b) : add a b = store (val a + val b)
    (negative (val a) (decide (F.sign ≤ a.toNat)) && negative (val b) (decide (F.sign ≤ b.toNat))) := by
  unfold add
  rw [read_val ha, read_val hb]
  rfl

theorem neg_zero_iff (a : Word) : (F.sign ≤ (neg a).toNat) ↔ ¬ F.sign ≤ a.toNat := by
  have h : ∀ x : Word, 2^31 ≤ x.toNat ↔ x.msb = true := fun x => by
    rw [BitVec.msb_eq_decide]; simp
  unfold neg
  rw [F_sign, h, h, BitVec.msb_xor, show (0x80000000#32 : Word).msb = true by decide]
  simp

theorem sub_self {a : Word} (ha : finite a) : sub a a = 0#32 := by
  unfold sub
  rw [add_val ha (finite_neg ha), neg_val]
  have z : (negative (val a) (decide (F.sign ≤ a.toNat)) &&
      negative (-val a) (decide (F.sign ≤ (neg a).toNat))) = false := by
    have := neg_zero_iff a
    unfold negative
    by_cases s : F.sign ≤ a.toNat <;> simp_all <;> omega
  rw [z, show val a + -val a = 0 by omega]
  decide +kernel

theorem sub_zero {a : Word} (ha : finite a) : sub a 0#32 = a := by
  unfold sub
  rw [show neg 0#32 = 0x80000000#32 by decide, add_val ha (by unfold finite; decide),
    show val 0x80000000#32 = 0 by decide +kernel, Int.add_zero,
    show negative 0 (decide (F.sign ≤ (0x80000000#32 : Word).toNat)) = true by decide, Bool.and_true]
  apply word_of_store ha
  intro zero
  rw [zero, F_sign]
  simp [negative]

/-- A nonzero sum does not depend on how it is split. -/
theorem add_congr {a b c d : Word} (ha : finite a) (hb : finite b) (hc : finite c) (hd : finite d)
    (e : val a + val b = val c + val d) (ne : val a + val b ≠ 0) : add a b = add c d := by
  rw [add_val ha hb, add_val hc hd, ← e]
  apply BitVec.eq_of_toNat_eq
  rw [stored, stored]
  unfold negative
  simp [ne]

/-- The pair that `FastTwoSum` returns is exact and normalized. -/
theorem fastTwoSum_pair {a b : Word} (ha : finite a) (hb : finite b)
    (order : (val b).natAbs ≤ (val a).natAbs) (ne : val a + val b ≠ 0) (hs : finite (add a b))
    (ht : finite (sub (add a b) a)) (he : finite (sub b (sub (add a b) a))) :
    val (add a b) + val (sub b (sub (add a b) a)) = val a + val b ∧
      add (add a b) (sub b (sub (add a b) a)) = add a b := by
  have eq := (fastTwoSum (fits ha) (fits hb) order ((add_result ha hb).spec hs)
    ((sub_result hs ha).spec ht) ((sub_result hb ht).spec he)).2
  exact ⟨eq, add_congr hs he ha hb eq (by rw [eq]; exact ne)⟩

/-! Rounding after a change of the exponent. -/

variable {T c p q : Nat}

/-- Rounding commutes with a scaling between normal numbers. -/
theorem round_shift (h : round F 1 T = c) (e : 2 ≤ c/2^23) {c' : Nat}
    (hc : c' + q*2^23 = c + p*2^23) (lo : 2^23 ≤ c') (hi : c' < F.inf) (ci : c < F.inf) :
    round F (2^q) (T*2^p) = c' := by
  have ⟨_, cut⟩ := round_correct F (show 0 < 1 by decide) T
  rw [h] at cut
  have below := (cut (c-1) (by omega)).mp (by omega)
  have above := mt (cut c ci).mpr (Nat.lt_irrefl c)
  rw [show c-1+1 = c by omega] at below
  simp only [Nat.one_mul] at below above
  have P : 0 < 2^p := Nat.pow_pos (by decide)
  have eq : 2^q*value F.n c' = value F.n c*2^p := by
    rw [value_fields lo, value_fields (by omega), show c' % 2^23 = c % 2^23 by omega,
      Nat.mul_left_comm, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  have up : 2^q*value F.n (c'+1) = value F.n (c+1)*2^p := by
    rw [step (by decide), step (by decide), Nat.mul_add, eq, Nat.add_mul]
    congr 1
    unfold spacing
    rw [F_n, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have down : 2^q*value F.n (c'-1) ≤ value F.n (c-1)*2^p := by
    have a := step (n := F.n) (by decide) (c'-1)
    have b := step (n := F.n) (by decide) (c-1)
    rw [show c'-1+1 = c' by omega] at a
    rw [show c-1+1 = c by omega] at b
    have s : spacing F.n (c-1)*2^p ≤ 2^q*spacing F.n (c'-1) := by
      unfold spacing
      rw [F_n, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [a, b, Nat.mul_add, Nat.add_mul] at eq
    omega
  refine round_eq_of_bracket F (Nat.pow_pos (by decide)) hi (.inr ?_) ?_
  · unfold Above at below ⊢
    rw [eq]
    rcases below with lt | ⟨tie, odd⟩
    · have := Nat.mul_lt_mul_of_pos_right lt P
      rw [Nat.add_mul, Nat.mul_assoc] at this
      left; omega
    · have := congrArg (· * 2^p) tie
      simp only [Nat.add_mul, Nat.mul_assoc] at this
      rcases Nat.lt_or_eq_of_le down with lt | same
      · left; omega
      · right; omega
  · unfold Above at above ⊢
    rw [eq, up]
    intro bad
    apply above
    rcases bad with lt | ⟨tie, odd⟩
    · left
      apply Nat.lt_of_mul_lt_mul_right (a := 2^p)
      rw [Nat.add_mul, Nat.mul_assoc]; exact lt
    · right
      refine ⟨Nat.eq_of_mul_eq_mul_right P ?_, by omega⟩
      rw [Nat.add_mul, Nat.mul_assoc]; exact tie

/-- What a rounding to `c` says about the exact value. `2^k` is the spacing at `c`. -/
theorem round_bounds (h : round F 1 T = c) (e : 2 ≤ c/2^23) (ci : c < F.inf) :
    let k := c/2^23 - 1
    let m := 2^23 + c % 2^23
    2*T ≤ 2*(m*2^k) + 2^k ∧ 2*(m*2^k) ≤ 2*T + 2^k ∧ 4*(2^23*2^k) ≤ 4*T + 2^k := by
  have ⟨_, cut⟩ := round_correct F (show 0 < 1 by decide) T
  rw [h] at cut
  have below := (cut (c-1) (by omega)).mp (by omega)
  have above := mt (cut c ci).mpr (Nat.lt_irrefl c)
  rw [show c-1+1 = c by omega] at below
  simp only [Nat.one_mul] at below above
  have up := step (n := F.n) (by decide) c
  have dn := step (n := F.n) (by decide) (c-1)
  rw [show c-1+1 = c by omega] at dn
  have s1 : spacing F.n c = 2^(c/2^23-1) := rfl
  have s0 : spacing F.n (c-1) ≤ 2^(c/2^23-1) := by
    unfold spacing; rw [F_n]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have half : c % 2^23 = 0 → 2*spacing F.n (c-1) = 2^(c/2^23-1) := by
    intro z
    unfold spacing
    rw [F_n, ← Nat.pow_succ']
    congr 1; omega
  have v := value_fields (c := c) (by omega)
  dsimp only
  rw [s1] at up
  generalize 2^(c/2^23-1) = K at *
  generalize spacing F.n (c-1) = K' at *
  generalize c % 2^23 = f at *
  unfold Above at below above
  rw [up, v] at above
  rw [v] at dn below
  have low : 2^23*K ≤ (2^23+f)*K := Nat.mul_le_mul_right _ (by omega)
  have next : f ≠ 0 → 2^23*K + K ≤ (2^23+f)*K := by
    intro z
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  generalize (2^23+f)*K = X at *
  generalize value F.n (c-1) = Y at *
  have cases : 2*T ≤ 2*X + K ∧ 2*X ≤ 2*T + K' := by
    constructor <;> omega
  by_cases z : f = 0
  · have := half z
    clear above below half next
    omega
  · have := next z
    clear above below half next
    omega

end AsIf.EFT.Lane
