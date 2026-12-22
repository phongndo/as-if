import AsIf.Float.Exact32
import AsIf.Float.Program

/-!
Binary32 operations that the kernel evaluates quickly. `round` searches all encodings.
`roundTo` finds the exponent from the length of the number and rounds once. The two are
equal, so every operation here is equal to the one it replaces.
-/

namespace AsIf.EFT.Lane
open Grid Fused Product Program

/-- `x/2^t` rounded to an integer, ties to even. -/
def nearestShift (x t : Nat) : Nat :=
  let q := x / 2^t
  let r := x % 2^t
  if 2^t < 2*r ∨ (2*r = 2^t ∧ q % 2 = 1) then q+1 else q

theorem nearestShift_spec (x t : Nat) : let m := nearestShift x t
    2*x ≤ 2*(m*2^t) + 2^t ∧ 2*(m*2^t) ≤ 2*x + 2^t ∧
      (2*x = 2*(m*2^t) + 2^t ∨ 2*(m*2^t) = 2*x + 2^t → m % 2 = 0) := by
  have a := Nat.div_add_mod x (2^t)
  have b := Nat.mod_lt x (Nat.pow_pos (n := t) (show 0 < 2 by decide))
  unfold nearestShift
  dsimp only
  generalize x % 2^t = r at *
  rw [Nat.mul_comm] at a
  split
  · rw [show (x/2^t + 1)*2^t = x/2^t*2^t + 2^t from Nat.succ_mul _ _]; omega
  · omega

/-- The encoding nearest to `x/2^s`, in units of the least subnormal. -/
def roundTo (s x : Nat) : Nat :=
  let t := max s (x.log2 - 23)
  min 0x7f800000 (nearestShift x t + (t-s)*2^23)

theorem roundTo_eq (s x : Nat) : round F (2^s) x = roundTo s x := by
  have inf := F_inf
  have pos : 0 < 2^s := Nat.pow_pos (by decide)
  have spec := nearestShift_spec x (max s (x.log2 - 23))
  unfold roundTo
  dsimp only at spec ⊢
  have top : x < 2^(max s (x.log2 - 23) + 24) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have low : s < max s (x.log2 - 23) → 2^(max s (x.log2 - 23) + 23) ≤ x := fun h => by
    have : x ≠ 0 := by rintro rfl; simp at h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le this)
  have st : s ≤ max s (x.log2 - 23) := Nat.le_max_left _ _
  generalize max s (x.log2 - 23) = t at *
  generalize nearestShift x t = m at *
  have T0 : 0 < 2^t := Nat.pow_pos (by decide)
  rw [Nat.pow_add] at top low
  have m24 : m ≤ 2^24 := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right (2^t) (show 2^24+1 ≤ m from lt)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have m23 : s < t → 2^23 ≤ m := fun h => by
    have := low h
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right (2^t) (show m+1 ≤ 2^23 from lt)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le st
  rw [Nat.add_sub_cancel_left]
  -- The value of the code `c`, and of the next one.
  have val (m : Nat) (hm : m ≤ 2^24) (he : 0 < e → 2^23 ≤ m) :
      2^s*value F.n (m + e*2^23) = m*2^(s+e) := by
    rw [Nat.pow_add]
    by_cases e0 : e = 0
    · subst e0
      by_cases eq : m = 2^24
      · subst eq
        rw [show value F.n (2^24 + 0*2^23) = 2^24 by decide +kernel]
        simp [Nat.mul_comm]
      · rw [Nat.zero_mul, Nat.add_zero, value_low (by omega)]
        simp [Nat.mul_comm]
    · have := he (by omega)
      rw [value_fields (by omega)]
      by_cases eq : m = 2^24
      · subst eq
        rw [show (2^24 + e*2^23) % 2^23 = 0 by omega,
          show (2^24 + e*2^23)/2^23 - 1 = e+1 by omega, Nat.pow_succ 2 e]
        generalize 2^e = E
        rw [Nat.add_zero, show 2^23*(E*2) = 2^24*E by omega, Nat.mul_left_comm]
      · rw [show (m + e*2^23) % 2^23 = m - 2^23 by omega,
          show (m + e*2^23)/2^23 - 1 = e by omega, show 2^23 + (m - 2^23) = m by omega]
        exact Nat.mul_left_comm _ _ _
  have at' := val m m24 (fun h => m23 (by omega))
  have next : m*2^(s+e) + 2^(s+e) ≤ 2^s*value F.n (m + e*2^23 + 1) := by
    rw [← Nat.succ_mul]
    by_cases eq : m = 2^24
    · subst eq
      rw [step (by decide), Nat.mul_add, at', Nat.succ_mul]
      apply Nat.add_le_add_left
      unfold spacing
      rw [Nat.pow_add]
      apply Nat.mul_le_mul_left
      rw [F_n]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have := val (m+1) (by omega) (fun h => by have := m23 (by omega); omega)
      rw [show m + e*2^23 + 1 = m + 1 + e*2^23 by omega, this]
      exact Nat.le_refl _
  have prev : m + e*2^23 ≠ 0 → 2^s*value F.n (m + e*2^23 - 1) + 2^(s+e) ≤ m*2^(s+e) ∨
      (2^s*value F.n (m + e*2^23 - 1) < m*2^(s+e) ∧ m*2^(s+e) ≤ x) := by
    intro ne
    by_cases edge : 0 < e ∧ m = 2^23
    · right
      constructor
      · rw [← at']
        exact Nat.mul_lt_mul_of_pos_left (value_strict (by omega)) pos
      · rw [edge.2, Nat.mul_comm]; exact low (by omega)
    · left
      have m0 : 0 < m := by
        by_cases e0 : e = 0
        · subst e0; omega
        · have := m23 (by omega); omega
      have := val (m-1) (by omega) (fun h => by have := m23 (by omega); omega)
      rw [show m + e*2^23 - 1 = m - 1 + e*2^23 by omega, this, ← Nat.succ_mul,
        show (m-1).succ = m by omega]
      exact Nat.le_refl _
  rw [Nat.min_def]
  split
  · rename_i over
    have ⟨bound, cut⟩ := round_correct F pos x
    rw [inf] at bound cut
    have := (cut 0x7f7fffff (by omega)).mpr (by
      have a : 2^s*value F.n (0x7f7fffff+1) ≤ m*2^(s+e) := by
        rw [← at']; exact Nat.mul_le_mul_left _ (value_le.mpr (by omega))
      have b := Nat.mul_lt_mul_of_pos_left (value_strict (show 0x7f7fffff < 0x7f7fffff+1 by omega)) pos
      unfold Above
      rcases Nat.lt_or_eq_of_le over with lt | eq
      · have p := prev (by omega)
        have := Nat.mul_le_mul_left (2^s) (value_le.mpr (show 0x7f7fffff+1 ≤ m + e*2^23 - 1 by omega))
        omega
      · rw [show 0x7f7fffff = m + e*2^23 - 1 by omega, show m + e*2^23 - 1 + 1 = m + e*2^23 by omega,
          at']
        have p := prev (by omega)
        have odd : (m + e*2^23 - 1) % 2 = 1 := by omega
        omega)
    omega
  · rename_i under
    refine round_eq_of_bracket F pos (by omega) ?_ ?_
    · by_cases z : m + e*2^23 = 0
      · exact .inl z
      right
      unfold Above
      rw [at']
      rcases prev z with p | p <;> omega
    · unfold Above
      rw [at']
      omega

noncomputable def forceInt {α : Type} (n : Int) (f : Int → α) : α :=
  match n with
  | .ofNat n => forceNat n fun n => f (.ofNat n)
  | .negSucc n => forceNat n fun n => f (.negSucc n)

theorem forceInt_eq {α : Type} (n : Int) (f : Int → α) : forceInt n f = f n := by
  cases n <;> simp only [forceInt, forceNat_eq]

/-- Find the length of `x` by halving. Nothing has to be proved about it. -/
noncomputable def guess : List Nat → Nat → Nat → Nat
  | [], _, e => e
  | s::l, x, e => cond (Nat.ble (Nat.pow 2 s) x)
    (forceNat (Nat.div x (Nat.pow 2 s)) fun x => forceNat (Nat.add e s) fun e => guess l x e)
    (guess l x e)

/-- The kernel has no fast `Nat.log2`, so check a guess. -/
noncomputable def length (x : Nat) : Nat :=
  forceNat (guess [512, 256, 128, 64, 32, 16, 8, 4, 2, 1] x 0) fun e =>
  cond (Nat.beq (Nat.div x (Nat.pow 2 e)) 1) e (Nat.log2 x)

theorem length_eq (x : Nat) : length x = x.log2 := by
  simp only [length, forceNat_eq]
  generalize guess _ x 0 = e
  cases h : Nat.beq (Nat.div x (Nat.pow 2 e)) 1 with
  | false => rfl
  | true =>
    have h : x / 2^e = 1 := Nat.beq_eq.mp h
    have p : 0 < 2^e := Nat.pow_pos (by decide)
    have a := Nat.div_add_mod x (2^e)
    have b := Nat.mod_lt x p
    rw [h] at a
    have eq : x.log2 = e :=
      (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩
    exact eq.symm

/-- `roundTo 149` with the magnitude, the shift and the two parts evaluated once. -/
noncomputable def roundOnce (x : Nat) : Nat :=
  forceNat x fun x => forceNat (Nat.sub (length x) 23) fun t =>
  forceNat (cond (Nat.ble 149 t) t 149) fun t => forceNat (Nat.pow 2 t) fun d =>
  forceNat (Nat.div x d) fun q => forceNat (Nat.mul 2 (Nat.mod x d)) fun r =>
  forceNat (Nat.add (cond (Nat.blt d r || (Nat.beq r d && Nat.beq (Nat.mod q 2) 1)) (Nat.succ q) q)
    (Nat.mul (Nat.sub t 149) 8388608)) fun c =>
  cond (Nat.ble 2139095040 c) 2139095040 c

theorem roundOnce_eq (x : Nat) : roundOnce x = roundTo 149 x := by
  simp only [roundOnce, forceNat_eq, length_eq, roundTo, nearestShift]
  have t : (cond (Nat.ble 149 (x.log2.sub 23)) (x.log2.sub 23) 149) = max 149 (x.log2 - 23) := by
    change (cond (Nat.ble 149 (x.log2 - 23)) (x.log2 - 23) 149) = _
    rw [Nat.max_def]
    by_cases h : 149 ≤ x.log2 - 23
    · rw [Nat.ble_eq_true_of_le h, ite_eq_left h]; rfl
    · rw [Bool.eq_false_iff.mpr fun e => h (Nat.ble_eq.mp e), ite_eq_right h]; rfl
  rw [t]
  generalize max 149 (x.log2 - 23) = t
  change (cond (Nat.ble 2139095040 ((cond (Nat.blt (2^t) (2*(x%2^t)) || (Nat.beq (2*(x%2^t)) (2^t) &&
    Nat.beq (x/2^t%2) 1)) (x/2^t+1) (x/2^t)) + (t-149)*8388608)) 2139095040
    ((cond (Nat.blt (2^t) (2*(x%2^t)) || (Nat.beq (2*(x%2^t)) (2^t) &&
    Nat.beq (x/2^t%2) 1)) (x/2^t+1) (x/2^t)) + (t-149)*8388608)) = _
  have b : (Nat.blt (2^t) (2*(x%2^t)) || (Nat.beq (2*(x%2^t)) (2^t) && Nat.beq (x/2^t%2) 1)) =
      decide (2^t < 2*(x%2^t) ∨ 2*(x%2^t) = 2^t ∧ x/2^t%2 = 1) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq]
  rw [b, Bool.cond_decide, Nat.min_def]
  generalize (if 2^t < 2*(x%2^t) ∨ 2*(x%2^t) = 2^t ∧ x/2^t%2 = 1 then x/2^t+1 else x/2^t) = m
  rw [show (t-149)*8388608 = (t-149)*2^23 from congrArg _ (by decide), Bool.cond_eq_ite]
  simp only [Nat.ble_eq]

noncomputable def writeFast : Exact → Nat
  | .nan => 0x7fc00000
  | .infinity s => F.pack s F.inf
  | .finite v z => forceInt v fun v => forceNat (roundOnce v.natAbs) fun m =>
    F.pack (negative v z) m

theorem writeFast_eq (x : Exact) : writeFast x = write F .nearest 0x7fc00000 x := by
  cases x with
  | finite v z =>
    simp only [writeFast, forceInt_eq, forceNat_eq, roundOnce_eq]
    change F.pack (negative v z) (roundTo 149 v.natAbs) =
      F.pack (negative v z) (round F (2^149) v.natAbs)
    rw [roundTo_eq]
  | _ => rfl

noncomputable def addFast (a b : Word) : Word := BitVec.ofNat 32 (writeFast
  (((read F a.toNat).add .nearest (read F b.toNat)).scale 149))
noncomputable def mulFast (a b : Word) : Word := BitVec.ofNat 32 (writeFast ((read F a.toNat).mul (read F b.toNat)))
noncomputable def fusedFast (a b c : Word) : Word := BitVec.ofNat 32 (writeFast
  (((read F a.toNat).mul (read F b.toNat)).add .nearest ((read F c.toNat).scale 149)))

theorem addFast_eq (a b : Word) : addFast a b = add a b := by
  unfold addFast add; rw [writeFast_eq]; rfl
theorem mulFast_eq (a b : Word) : mulFast a b = mul a b := by
  unfold mulFast mul; rw [writeFast_eq]
theorem fusedFast_eq (a b c : Word) : fusedFast a b c = fused a b c := by
  unfold fusedFast fused fma; rw [writeFast_eq]; rfl

noncomputable def forceWord {α : Type} (w : Word) (f : Word → α) : α :=
  forceNat w.toNat fun n => f (BitVec.ofNat 32 n)

theorem forceWord_eq {α : Type} (w : Word) (f : Word → α) : forceWord w f = f w := by
  simp only [forceWord, forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end AsIf.EFT.Lane
