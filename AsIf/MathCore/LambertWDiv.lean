import AsIf.MathCore.LambertWRound

/-! Soundness of the fast division. -/

namespace AsIf.Lam
open MathCore EFT EFT.Lane Grid Alg

theorem code_pos (h : val b ≠ 0) : 0 < (val b).natAbs := by omega

theorem div_out (ha : finite a) (hb : finite b) (nb : val b ≠ 0) {Y : Int}
    (fin : round F (val b).natAbs ((val a).natAbs*S) < F.inf)
    (mag : value F.n (round F (val b).natAbs ((val a).natAbs*S)) = Y.natAbs)
    (sign : (0 ≤ val a ∧ 0 ≤ val b) ∨ (val a ≤ 0 ∧ val b ≤ 0) → 0 ≤ Y)
    (sign' : (0 ≤ val a ∧ val b ≤ 0) ∨ (val a ≤ 0 ∧ 0 ≤ val b) → Y ≤ 0) :
    finite (fdiv a b) ∧ val (fdiv a b) = Y := by
  have ⟨xb, zb⟩ := word_ne nb
  have q : S = 2^F.q := by decide +kernel
  have form := fdiv_form ha hb zb
  rw [val_mag a, val_mag b, q] at fin mag
  have r := pack_val form fin
  refine ⟨r.1, ?_⟩
  rw [r.2, mag]
  have va := val_if a
  have vb := val_if b
  generalize value F.n (a.toNat % F.sign) = p at *
  generalize value F.n (b.toNat % F.sign) = q at *
  cases ca : decide (F.sign ≤ a.toNat) <;> cases cb : decide (F.sign ≤ b.toNat) <;>
    rw [ca] at va <;> rw [cb] at vb <;>
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false] at va vb ⊢ <;> omega

theorem pick_eq (c a b : Bool) : pick c a b = cond c a b := by cases c <;> rfl

theorem sub_cast {V : Nat} (s : V ≤ 2^275) : ((Nat.sub B V : Nat) : Int) = -(V:Int) + (B:Int) := by
  have p : (2:Nat)^275 ≤ 2^278 := by decide +kernel
  have big : V ≤ B := Nat.le_trans s (Nat.le_trans p (Nat.le_of_lt B_big))
  clear s p
  rw [Nat.sub_eq]
  generalize B = b at *
  omega

theorem quot_pos {d m : Nat} (fa : finite a) (fb : finite b) (nb : val b ≠ 0) (ed : (val b).natAbs = d)
    (em : (val a).natAbs = m) (sg : (0 ≤ val a ∧ 0 ≤ val b) ∨ (val a ≤ 0 ∧ val b ≤ 0))
    (h : rnd d (Nat.mul m S) (fun r => frc (Nat.add B r) k) = true) : ∃ z, Is z (fdiv a b) ∧ k z = true := by
  subst ed em
  obtain ⟨fin, small, h⟩ := rnd_sound (code_pos nb) h
  rw [frc_eq] at h
  rw [Nat.mul_eq] at fin small h
  generalize eV : value F.n (round F (val b).natAbs ((val a).natAbs*S)) = V at small h
  have v := div_out fa fb nb (Y := (V:Int)) fin (by rw [eV, Int.natAbs_natCast]) (fun _ => Int.natCast_nonneg V) (by
    intro c
    have z : val a = 0 := by omega
    rw [z, Int.natAbs_zero, Nat.zero_mul, round_zero (code_pos nb), value_zero] at eV
    rw [← eV]; decide)
  exact ⟨_, ⟨v.1, by rw [v.2, Nat.add_eq, Int.natCast_add]; exact Int.add_comm _ _,
    by rw [v.2, Int.natAbs_natCast]; exact small⟩, h⟩

theorem quot_neg {d m : Nat} (fa : finite a) (fb : finite b) (nb : val b ≠ 0) (ed : (val b).natAbs = d)
    (em : (val a).natAbs = m) (sg : (0 ≤ val a ∧ val b ≤ 0) ∨ (val a ≤ 0 ∧ 0 ≤ val b))
    (h : rnd d (Nat.mul m S) (fun r => frc (Nat.sub B r) k) = true) : ∃ z, Is z (fdiv a b) ∧ k z = true := by
  subst ed em
  obtain ⟨fin, small, h⟩ := rnd_sound (code_pos nb) h
  rw [frc_eq] at h
  rw [Nat.mul_eq] at fin small h
  generalize eV : value F.n (round F (val b).natAbs ((val a).natAbs*S)) = V at small h
  have v := div_out fa fb nb (Y := -(V:Int)) fin (by rw [eV, Int.natAbs_neg, Int.natAbs_natCast]) (by
    intro c
    have z : val a = 0 := by omega
    rw [z, Int.natAbs_zero, Nat.zero_mul, round_zero (code_pos nb), value_zero] at eV
    rw [← eV]; decide) (fun _ => by have := Int.natCast_nonneg V; omega)
  exact ⟨_, ⟨v.1, by rw [v.2]; exact sub_cast small, by rw [v.2, Int.natAbs_neg, Int.natAbs_natCast]; exact small⟩, h⟩

theorem size_hi (h : Is y b) (t : Nat.ble B y = true) : (val b).natAbs = Nat.sub y B ∧ 0 ≤ val b := by
  have e := h.eq
  have t := Nat.le_of_ble_eq_true t
  clear h
  rw [Nat.sub_eq]
  generalize B = c at *
  omega

theorem size_lo (h : Is y b) (t : Nat.ble B y = false) : (val b).natAbs = Nat.sub B y ∧ val b < 0 := by
  have e := h.eq
  have t : y < B := Nat.lt_of_not_le fun le => by rw [Nat.ble_eq.mpr le] at t; cases t
  clear h
  rw [Nat.sub_eq]
  generalize B = c at *
  omega

theorem divK_sound (ha : Is x a) (hb : Is y b) (h : divK x y k = true) :
    ∃ z, Is z (fdiv a b) ∧ k z = true := by
  unfold divK at h
  rw [rec_eq] at h
  cases t : Nat.ble B y with
  | true =>
    obtain ⟨eb, sb⟩ := size_hi hb t
    rw [t, cond_t, frc_eq] at h
    -- `unfold pick` would make the kernel evaluate `y - B` by recursion on `B`.
    rw [pick_eq] at h
    cases z : Nat.beq (Nat.sub y B) 0 with
    | true => rw [z, cond_t] at h; cases h
    | false =>
      rw [z, cond_f, rec_eq] at h
      have nb : val b ≠ 0 := fun z' => by
        rw [z', Int.natAbs_zero] at eb
        rw [← eb] at z
        exact absurd z (by decide)
      cases s : Nat.ble B x with
      | true =>
        obtain ⟨ea, sa⟩ := size_hi ha s
        rw [s, cond_t] at h
        exact quot_pos ha.fin hb.fin nb eb ea (.inl ⟨sa, sb⟩) h
      | false =>
        obtain ⟨ea, sa⟩ := size_lo ha s
        rw [s, cond_f] at h
        exact quot_neg ha.fin hb.fin nb eb ea (.inr ⟨Int.le_of_lt sa, sb⟩) h
  | false =>
    obtain ⟨eb, sb⟩ := size_lo hb t
    rw [t, cond_f, frc_eq, rec_eq] at h
    have nb : val b ≠ 0 := by omega
    cases s : Nat.ble B x with
    | true =>
      obtain ⟨ea, sa⟩ := size_hi ha s
      rw [s, cond_t] at h
      exact quot_neg ha.fin hb.fin nb eb ea (.inl ⟨sa, Int.le_of_lt sb⟩) h
    | false =>
      obtain ⟨ea, sa⟩ := size_lo ha s
      rw [s, cond_f] at h
      exact quot_pos ha.fin hb.fin nb eb ea (.inr ⟨Int.le_of_lt sa, Int.le_of_lt sb⟩) h

end AsIf.Lam
