import AsIf.Optimizations.TwoSumExecution
import AsIf.X86.AbsTwoSum

/-!
The VRANGEPS pair forms a permutation even for unlike signs and
equal magnitudes. The sum may therefore start in parallel, before
the comparisons finish. No exceptional inputs to exclude beyond
nonfinite operands or a nonfinite sum.
-/

namespace AsIf.TwoSumExecution
open EFT EFT.Lane X86.ISA.FloatOps X86 X86.ISA

variable {a b : Lane.Word}

private theorem ordered_code (h : b.toNat % F.sign ≤ a.toNat % F.sign) :
    (val b).natAbs ≤ (val a).natAbs := by
  have e (w : Lane.Word) : (val w).natAbs = Grid.value F.n (w.toNat % F.sign) := by
    unfold val signedVal
    split <;> simp
  rw [e,e]
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (Grid.increasing F.nt lt)

theorem selected (ha : finite a) (hb : finite b) :
    let hi := rangeAbs32 true a b
    let lo := rangeAbs32 false a b
    ((hi = a ∧ lo = b) ∨ (hi = b ∧ lo = a)) ∧
      (val lo).natAbs ≤ (val hi).natAbs := by
  have h1 := Nat.not_lt_of_ge (Nat.le_of_lt ha)
  have h2 := Nat.not_lt_of_ge (Nat.le_of_lt hb)
  simp only [rangeAbs32,h1,h2,false_and,↓reduceIte,Bool.false_eq_true]
  split
  · exact ⟨Or.inl ⟨rfl,rfl⟩,ordered_code (by unfold F; omega)⟩
  · exact ⟨Or.inr ⟨rfl,rfl⟩,ordered_code (by unfold F; omega)⟩

theorem magnitude_order (h : Domain a b) :
    Correct a b (add32 a b) (AbsTwoSum.error a b) := by
  obtain ⟨ha,hb,safe⟩ := h
  let hi := rangeAbs32 true a b
  let lo := rangeAbs32 false a b
  obtain ⟨perm,order⟩ := selected ha hb
  have parts : finite hi ∧ finite lo ∧ val a + val b = val hi + val lo := by
    change (hi = a ∧ lo = b) ∨ (hi = b ∧ lo = a) at perm
    rcases perm with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]; exact ⟨ha,hb,rfl⟩
    · rw [e,f]; exact ⟨hb,ha,Int.add_comm _ _⟩
  obtain ⟨hh,hl,eq⟩ := parts
  have hs := (add_result ha hb).iff.mpr safe
  have sr := (add_result ha hb).spec hs
  have er := sr
  rw [eq] at er
  obtain ⟨hv,ev⟩ := (sub_result hs hh).exact (er.difference (fits hh) (fits hl) order)
  have diff := sub_result hl hv
  rw [ev,show val lo - (val (add a b) - val hi) =
      val hi + val lo - val (add a b) by omega] at diff
  obtain ⟨he,ee⟩ := diff.exact (er.residual (fits hh) (fits hl))
  have h₁ : add a b = add32 a b := AArch64.EFTDot2NEON.fadd32_eq_x86 a b ha hb
  have h₂ : sub (add a b) hi = sub32 (add a b) hi := AArch64.EFTDot2NEON.fsub32_eq_x86 _ _ hs hh
  have h₃ : sub lo (sub (add a b) hi) = sub32 lo (sub (add a b) hi) :=
    AArch64.EFTDot2NEON.fsub32_eq_x86 _ _ hl hv
  change Correct a b (add32 a b) (sub32 lo (sub32 (add32 a b) hi))
  rw [← h₁,← h₂,← h₃]
  exact ⟨hs,sr,he,by omega⟩

/-- Both zero encodings have value zero. The stored words themselves
are specified by AbsTwoSum.execute. -/
theorem avx512dq {p : Permissions} {s : Machine}
    (hp_s   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_e   : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_a   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_b   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_se  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_ssp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_esp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p AbsTwoSum.bytes 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let x := readD s.mem ((s.reg rdx).toNat + 4*i.val)
        let y := readD s.mem ((s.reg rcx).toNat + 4*i.val)
        Domain x y → Correct x y
          (readD t.mem ((s.reg rdi).toNat + 4*i.val))
          (readD t.mem ((s.reg rsi).toNat + 4*i.val))) := by
  obtain ⟨t,run,ret,frame,high,low⟩ := AbsTwoSum.execute
    hp_s hp_e hp_a hp_b hpstk hd_se hd_ssp hd_esp
  refine ⟨t,run,ret,frame,fun i h => ?_⟩
  rw [high,low]
  exact magnitude_order h

end AsIf.TwoSumExecution
