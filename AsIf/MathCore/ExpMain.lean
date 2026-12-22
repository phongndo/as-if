import AsIf.MathCore.ExpPoints
import AsIf.MathCore.Compare

/-! The branches of the C function `as_if_expf_cr`. -/

namespace AsIf.Exp
open Program MathCore EFT EFT.Lane Grid

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_EXP.map fun l => at1 l 0#32

/-- The core and the last rounding. -/
def outcome (x : W) : W :=
  asif_mc_scale_df_pow2 (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2

theorem fields {x : W} (fx : finite x) : x.toNat % 2^31 < 0x7f800000 := by
  have := fx; unfold finite at this; rwa [F_sign, F_inf] at this

theorem flt_iff {a b : W} (ha : finite a) (hb : finite b) : flt a b = true ↔ val a < val b := by
  have la := a.isLt
  have lb := b.isLt
  have fa := fields ha
  have fb := fields hb
  have wa := Ordered.word_of_nonnan F (d := a.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  have wb := Ordered.word_of_nonnan F (d := b.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  unfold flt Ordered.ordLt
  rw [decide_eq_true_eq, wa, wb, val_signed, val_signed]
  unfold Ordered.signed Ordered.zero
  rw [F_sign, F_inf]
  generalize a.toNat % 2^31 = m at *
  generalize b.toNat % 2^31 = n at *
  have mn := value_le (i := m) (j := n)
  have nm := value_le (i := n) (j := m)
  have m0 := value_le (i := m) (j := 0)
  have n0 := value_le (i := n) (j := 0)
  rw [show value F.n 0 = 0 by decide +kernel] at m0 n0
  by_cases ga : 2^31 ≤ a.toNat <;> by_cases gb : 2^31 ≤ b.toNat <;>
    simp only [ga, gb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- `0x42b17218`, the first result that overflows. -/
theorem top_val : val 0x42b17218#32 = 0xb17218*2^132 := by decide +kernel
theorem low_val : val (fneg 0x42d00000#32) = -104*2^149 := by decide +kernel

/-- The tests before the core, for finite inputs other than 0. -/
theorem tests {x : W} (fx : finite x) (ne : val x ≠ 0) :
    (x &&& 0x7fffffff#32 == 0#32) = false ∧
    BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false ∧
    ((x == 0x42b17218#32) || flt 0x42b17218#32 x) = decide (0xb17218*2^132 ≤ val x) ∧
    fle x (fneg 0x42d00000#32) = decide (val x ≤ -104*2^149) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = decide ((val x).natAbs < 2^124) := by
  have f := fields fx
  have m := mag_eq x
  have ft : finite (0x42b17218#32 : W) := by unfold finite; decide
  have fl : finite (fneg 0x42d00000#32) := by unfold finite; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [beq_eq_false_iff_ne]; intro z; rw [z] at m
    have := (val_code x).1
    rw [← m, show value F.n (0#32 : W).toNat = 0 by decide +kernel] at this
    omega
  · rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  · rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, flt_iff ft fx, top_val, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · rw [h, top_val]; exact Int.le_refl _
      · omega
    · intro h
      rcases Int.lt_or_eq_of_le h with lt | eq
      · exact .inr lt
      · exact .inl (word_eq fx ft (by rw [top_val]; exact eq.symm) ne)
  · rw [Bool.eq_iff_iff, fle_iff fx fl, low_val, decide_eq_true_eq]
  · rw [BitVec.ult, m, (val_code x).1, show (2:Nat)^124 = value F.n 0x33000000 by decide +kernel]
    rw [decide_eq_decide]
    have := value_le (i := 0x33000000) (j := x.toNat % 2^31)
    have r : (0x33000000#32 : W).toNat = 0x33000000 := rfl
    rw [r]
    omega

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (fx : finite x) (big : 2^124 ≤ (val x).natAbs) (edge : x ≠ 0xb3000000#32)
    (lo : -104*2^149 < val x) (hi : val x < 0xb17218*2^132) (soft : x ∉ hardWords) :
    as_if_expf_cr x = outcome x := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests fx (by omega)
  rw [decide_eq_false (by omega)] at c3 c4 c5
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_EXP (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_EXP (BitVec.ofNat 32 k)) 1#32)) none) 29 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_EXP (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 29).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_EXP (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_expf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, or_f, beq_eq_false_iff_ne.mpr edge, cond_f, none]
  exact Bool.cond_self _ (outcome x)

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_expf_cr x = fadd x x := by
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  have c3 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_expf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t, c3, cond_t]

theorem of_infinity : as_if_expf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_expf_cr 0xff800000#32 = 0#32 := by decide +kernel

theorem of_zero {x : W} (h : val x = 0) : as_if_expf_cr x = 0x3f800000#32 := by
  have c := (val_code x).1
  rw [h, show Int.natAbs 0 = value F.n 0 by decide +kernel] at c
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [mag_eq, ← value_inj c]; rfl
  unfold as_if_expf_cr
  dsimp only
  rw [c1, cond_t]

theorem of_large {x : W} (fx : finite x) (h : 0xb17218*2^132 ≤ val x) :
    as_if_expf_cr x = 0x7f800000#32 := by
  obtain ⟨c1, c2, c3, -, -⟩ := tests fx (by omega)
  rw [decide_eq_true h] at c3
  unfold as_if_expf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

theorem of_small {x : W} (fx : finite x) (h : val x ≤ -104*2^149) : as_if_expf_cr x = 0#32 := by
  obtain ⟨c1, c2, c3, c4, -⟩ := tests fx (by omega)
  rw [decide_eq_false (by omega)] at c3
  rw [decide_eq_true h] at c4
  unfold as_if_expf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

/-- **Arguments near 0** give 1, the word `-2^-25` included. -/
theorem of_tiny {x : W} (fx : finite x) (h : (val x).natAbs < 2^124 ∨ x = 0xb3000000#32) :
    as_if_expf_cr x = 0x3f800000#32 := by
  by_cases z : val x = 0
  · exact of_zero z
  have small : (val x).natAbs ≤ 2^124 := by
    rcases h with h | h
    · omega
    · rw [h]; decide +kernel
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests fx z
  rw [decide_eq_false (by omega)] at c3 c4
  have c6 : (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 || x == 0xb3000000#32) = true := by
    rw [Bool.or_eq_true, c5, decide_eq_true_eq, beq_iff_eq]; exact h
  unfold as_if_expf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c6, cond_t]

/-! The input as `s/2^g`. -/

/-- A normal word as `s/2^g`. -/
theorem word_at {x : W} (lo : 0x00800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x43800000) :
    ∃ (g : Nat) (s : Int), g = 150 - x.toNat % 2^31 / 2^23 ∧
      s.natAbs = 2^23 + x.toNat % 2^31 % 2^23 ∧ (s < 0 ↔ 2^31 ≤ x.toNat) ∧ 2^23 ≤ s.natAbs ∧ s.natAbs < 2^24 ∧
      val x = s*2^(149-g) ∧ wordOf g s = x := by
  have v := val_signed x
  have lt := x.isLt
  rw [value_fields (by omega)] at v
  refine ⟨150 - x.toNat % 2^31 / 2^23, if 2^31 ≤ x.toNat then -((2^23 + x.toNat % 2^31 % 2^23 : Nat) : Int)
    else ((2^23 + x.toNat % 2^31 % 2^23 : Nat) : Int), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · rw [v, show 149 - (150 - x.toNat % 2^31 / 2^23) = x.toNat % 2^31 / 2^23 - 1 by omega]
    split <;> simp only [Int.natCast_mul, Int.natCast_pow, Int.neg_mul] <;> rfl
  · apply BitVec.eq_of_toNat_eq
    unfold wordOf
    rw [show 149 - (150 - x.toNat % 2^31 / 2^23) = x.toNat % 2^31 / 2^23 - 1 by omega]
    by_cases s : 2^31 ≤ x.toNat
    · rw [ite_eq_left s, decide_eq_true (by omega), Bool.cond_true, toNat_small] <;> omega
    · rw [ite_eq_right s, decide_eq_false (by omega), Bool.cond_false, toNat_small] <;> omega

theorem word_shape {x : W} (fx : finite x) (big : 2^124 ≤ (val x).natAbs) (top : (val x).natAbs < 2^157) :
    ∃ (g : Nat) (s : Int), 16 ≤ g ∧ g ≤ 48 ∧ 2^23 ≤ s.natAbs ∧ s.natAbs < 2^24 ∧
      val x = s*2^(149-g) ∧ wordOf g s = x := by
  have f := fields fx
  have c := (val_code x).1
  have lo : 0x33000000 ≤ x.toNat % 2^31 := by
    apply value_le.mp; rw [← c]
    rw [show value F.n 0x33000000 = 2^124 by decide +kernel]; exact big
  have hi : x.toNat % 2^31 < 0x43800000 := by
    apply Nat.lt_of_not_le; intro le
    have := value_le.mpr le
    rw [← c, show value F.n 0x43800000 = 2^157 by decide +kernel] at this
    omega
  obtain ⟨g, s, hg, -, -, h⟩ := word_at (by omega) hi
  exact ⟨g, s, by omega, by omega, h⟩

/-- The argument of `power` in `asif_exp_df_scaled (x, 0)`. -/
noncomputable def argFast (x : W) (f : W → W → Bool) : Bool := runFast 9 11 reduction [0#32, x] 2 f

theorem argFast_eq (x : W) (f : W → W → Bool) :
    argFast x f = f (product ⟨x, 0#32⟩).hi (product ⟨x, 0#32⟩).lo := by
  have c : (reduction.map width).sum = 10 := by decide +kernel
  unfold argFast product
  rw [runFast_eq (n := 2) reduction _ rfl (by decide +kernel) (by simp [run_length, c])
    (by simp [run_length, c]), show [0#32, x].reverse = [x, 0#32] from rfl]

/-- Skipped inputs of a run of `expf`. -/
noncomputable abbrev Run.points (r : Run) (i n : Nat) : Bool := pointRange (2^100) hardWords argFast r i n

/-- **What a point check proves**: the value and the unrounded result lie between the same
midpoints. -/
theorem point_sound {g : Nat} {s : Int} {x : W} (hx : wordOf g s = x) (soft : x ∉ hardWords)
    (h : pointOk (2^100) hardWords argFast g s = true) :
    ∃ c : Int, inCell (offset (2^100) g s c) = true ∧
      ∃ n : Int, (asif_exp_df_scaled ⟨x, 0#32⟩).2.toInt = n/64 ∧
        pairOk (precise (2^100) g s c) (c/32) n (asif_exp_df_scaled ⟨x, 0#32⟩).1.hi
          (asif_exp_df_scaled ⟨x, 0#32⟩).1.lo = true := by
  simp only [pointOk, forceWord_eq, forceInt_eq, hx, argFast_eq, Bool.or_eq_true, Bool.and_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  obtain ⟨n, -, hk, ok⟩ := powerFast_sound h.2
  rw [core_eq]
  exact ⟨_, h.1, n, hk, ok⟩

/-- The table entries are right. -/
theorem entries_ok : (hardWords.all fun x => hardOk (2^100) x (as_if_expf_cr x)) = true := by
  decide +kernel

end AsIf.Exp
