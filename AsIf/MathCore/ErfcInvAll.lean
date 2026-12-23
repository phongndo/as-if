import AsIf.MathCore.ErfcInvSweep1
import AsIf.MathCore.ErfcInvSweep2
import AsIf.MathCore.ErfcInvSweep3
import AsIf.MathCore.ErfcInvSweep4
import AsIf.MathCore.ErfcInvSweep5
import AsIf.MathCore.ErfcInvPoints1
import AsIf.MathCore.ErfcInvPoints2
import AsIf.MathCore.ErfcInvPoints3
import AsIf.MathCore.ErfcInvPoints4
import AsIf.MathCore.ErfcInvPoints5

/-! The checks of `erfcinvf`. -/

namespace AsIf.ErfcInv
open ErfInv MathCore EFT EFT.Lane Alg Packed Grid Mills

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem tail_clear : ∀ s ∈ tailStrips, s.Clear side := by
  intro s h
  unfold tailStrips at h
  simp only [List.mem_append] at h
  rcases h with ((((((((((((((((((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact lanes_all tail_clear0 s h
  · exact lanes_all tail_clear1 s h
  · exact lanes_all tail_clear2 s h
  · exact lanes_all tail_clear3 s h
  · exact lanes_all tail_clear4 s h
  · exact lanes_all tail_clear5 s h
  · exact lanes_all tail_clear6 s h
  · exact lanes_all tail_clear7 s h
  · exact lanes_all tail_clear8 s h
  · exact lanes_all tail_clear9 s h
  · exact lanes_all tail_clear10 s h
  · exact lanes_all tail_clear11 s h
  · exact lanes_all tail_clear12 s h
  · exact lanes_all tail_clear13 s h
  · exact lanes_all tail_clear14 s h
  · exact lanes_all tail_clear15 s h
  · exact lanes_all tail_clear16 s h
  · exact lanes_all tail_clear17 s h
  · exact lanes_all tail_clear18 s h
  · exact lanes_all tail_clear19 s h
  · exact lanes_all tail_clear20 s h
  · exact lanes_all tail_clear21 s h
  · exact lanes_all tail_clear22 s h
  · exact lanes_all tail_clear23 s h
  · exact lanes_all tail_clear24 s h
  · exact lanes_all tail_clear25 s h
  · exact lanes_all tail_clear26 s h
  · exact lanes_all tail_clear27 s h
  · exact lanes_all tail_clear28 s h
  · exact lanes_all tail_clear29 s h
  · exact lanes_all tail_clear30 s h
  · exact lanes_all tail_clear31 s h
  · exact lanes_all tail_clear32 s h
  · exact lanes_all tail_clear33 s h
  · exact lanes_all tail_clear34 s h
  · exact lanes_all tail_clear35 s h
  · exact lanes_all tail_clear36 s h
  · exact lanes_all tail_clear37 s h
  · exact lanes_all tail_clear38 s h
  · exact lanes_all tail_clear39 s h
  · exact lanes_all tail_clear40 s h
  · exact lanes_all tail_clear41 s h
  · exact lanes_all tail_clear42 s h
  · exact lanes_all tail_clear43 s h
  · exact lanes_all tail_clear44 s h
  · exact lanes_all tail_clear45 s h
  · exact lanes_all tail_clear46 s h
  · exact lanes_all tail_clear47 s h
theorem tail_runs : ∀ s ∈ tailStrips, s.runs side (tailCode hard) = true := by
  have h : (tailStrips.all fun s => s.runs side (tailCode hard)) = true := by
    unfold tailStrips
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tail_runs0, tail_runs1⟩, tail_runs2⟩, tail_runs3⟩,
      tail_runs4⟩, tail_runs5⟩, tail_runs6⟩, tail_runs7⟩, tail_runs8⟩, tail_runs9⟩, tail_runs10⟩, tail_runs11⟩,
      tail_runs12⟩, tail_runs13⟩, tail_runs14⟩, tail_runs15⟩, tail_runs16⟩, tail_runs17⟩, tail_runs18⟩,
      tail_runs19⟩, tail_runs20⟩, tail_runs21⟩, tail_runs22⟩, tail_runs23⟩, tail_runs24⟩, tail_runs25⟩,
      tail_runs26⟩, tail_runs27⟩, tail_runs28⟩, tail_runs29⟩, tail_runs30⟩, tail_runs31⟩, tail_runs32⟩,
      tail_runs33⟩, tail_runs34⟩, tail_runs35⟩, tail_runs36⟩, tail_runs37⟩, tail_runs38⟩, tail_runs39⟩,
      tail_runs40⟩, tail_runs41⟩, tail_runs42⟩, tail_runs43⟩, tail_runs44⟩, tail_runs45⟩, tail_runs46⟩,
      tail_runs47⟩
  exact List.all_eq_true.mp h
theorem mid_clear : ∀ s ∈ midStrips, s.Clear side := by
  intro s h
  unfold midStrips at h
  simp only [List.mem_append] at h
  rcases h with (((((((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact blocks_all mid_clear0 s h
  · exact blocks_all mid_clear1 s h
  · exact blocks_all mid_clear2 s h
  · exact blocks_all mid_clear3 s h
  · exact blocks_all mid_clear4 s h
  · exact blocks_all mid_clear5 s h
  · exact blocks_all mid_clear6 s h
  · exact blocks_all mid_clear7 s h
  · exact blocks_all mid_clear8 s h
  · exact blocks_all mid_clear9 s h
  · exact blocks_all mid_clear10 s h
  · exact blocks_all mid_clear11 s h
  · exact blocks_all mid_clear12 s h
  · exact blocks_all mid_clear13 s h
  · exact blocks_all mid_clear14 s h
  · exact blocks_all mid_clear15 s h
  · exact blocks_all mid_clear16 s h
  · exact blocks_all mid_clear17 s h
  · exact blocks_all mid_clear18 s h
  · exact blocks_all mid_clear19 s h
  · exact blocks_all mid_clear20 s h
  · exact blocks_all mid_clear21 s h
  · exact blocks_all mid_clear22 s h
  · exact blocks_all mid_clear23 s h
  · exact lanes_all mid_clear24 s h
  · exact lanes_all mid_clear25 s h
  · exact lanes_all mid_clear26 s h
  · exact lanes_all mid_clear27 s h
  · exact lanes_all mid_clear28 s h
  · exact lanes_all mid_clear29 s h
  · exact lanes_all mid_clear30 s h
  · exact lanes_all mid_clear31 s h
  · exact lanes_all mid_clear32 s h
  · exact lanes_all mid_clear33 s h
  · exact lanes_all mid_clear34 s h
  · exact lanes_all mid_clear35 s h
  · exact lanes_all mid_clear36 s h
theorem mid_runs : ∀ s ∈ midStrips, s.runs side midCode = true := by
  have h : (midStrips.all fun s => s.runs side midCode) = true := by
    unfold midStrips
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mid_runs0, mid_runs1⟩, mid_runs2⟩, mid_runs3⟩, mid_runs4⟩,
      mid_runs5⟩, mid_runs6⟩, mid_runs7⟩, mid_runs8⟩, mid_runs9⟩, mid_runs10⟩, mid_runs11⟩, mid_runs12⟩,
      mid_runs13⟩, mid_runs14⟩, mid_runs15⟩, mid_runs16⟩, mid_runs17⟩, mid_runs18⟩, mid_runs19⟩, mid_runs20⟩,
      mid_runs21⟩, mid_runs22⟩, mid_runs23⟩, mid_runs24⟩, mid_runs25⟩, mid_runs26⟩, mid_runs27⟩, mid_runs28⟩,
      mid_runs29⟩, mid_runs30⟩, mid_runs31⟩, mid_runs32⟩, mid_runs33⟩, mid_runs34⟩, mid_runs35⟩, mid_runs36⟩
  exact List.all_eq_true.mp h

theorem tail_cover : adjacent 1092647649 tailStrips 1062222918 = true := by decide +kernel
theorem mid_cover : adjacent 1062222923 midStrips 847249408 = true := by decide +kernel

/-- Strips with an absolute error end before 1.52. The others start after 1.51. -/
theorem tail_kinds : (tailStrips.all fun s => cond (Nat.beq s.kind 1) (Nat.ble (2*(s.band.lo+s.band.n)*50) (76*2^s.g))
    (Nat.beq s.kind 0 && Nat.ble (151*2^s.g) ((2*s.band.lo+1)*100))) = true := by decide +kernel
theorem mid_kinds : (midStrips.all fun s => Nat.beq s.kind 2) = true := by decide +kernel

/-! ### Single results -/

/-- `erfcInv (1/4)` and `erfcInv (2^-149)`. -/
def quarter : Nat × Strip :=
  (8388608, ⟨25, 26, 25, 0, 0, ⟨13646919, 2, 25, 0, 0, 0, 0, 0, []⟩⟩)
def least : Nat × Strip :=
  (1, ⟨21, 321, 149, 7, 0, ⟨10506557, 2, 4, 0, 0, 0, 0, 0, []⟩⟩)
theorem quarter_exact : quarter.2.exact side quarter.1 = true := by decide +kernel
theorem least_exact : least.2.exact side least.1 = true := by decide +kernel

/-- The entries of the table. -/
def rows : List (Nat × Strip) := [
  (8112004, ⟨21, 294, 149, 7, 0, ⟨9643084, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (12626197, ⟨21, 291, 147, 7, 0, ⟨9538876, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (16525749, ⟨21, 291, 147, 7, 0, ⟨9523444, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (12908533, ⟨21, 286, 143, 7, 0, ⟨9377414, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (12186199, ⟨21, 285, 142, 7, 0, ⟨9340310, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (9677118, ⟨21, 272, 131, 7, 0, ⟨8897430, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (15998154, ⟨21, 269, 130, 7, 0, ⟨8823742, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (16043559, ⟨21, 261, 124, 7, 0, ⟨8562426, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (15082194, ⟨21, 257, 121, 7, 0, ⟨8432866, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (13869484, ⟨21, 256, 120, 7, 0, ⟨8393352, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (10527997, ⟨22, 251, 116, 6, 0, ⟨16458956, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (8756682, ⟨22, 240, 108, 6, 0, ⟨15732602, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (13375391, ⟨22, 239, 108, 6, 0, ⟨15673798, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (15446040, ⟨22, 214, 92, 6, 0, ⟨14026336, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (13694141, ⟨22, 208, 88, 6, 0, ⟨13608952, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (14515554, ⟨22, 202, 85, 6, 0, ⟨13263200, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (15919662, ⟨22, 186, 76, 6, 0, ⟨12183344, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (12778160, ⟨22, 179, 72, 5, 0, ⟨11720584, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (14120964, ⟨22, 177, 71, 5, 0, ⟨11573164, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (13509476, ⟨22, 175, 70, 5, 0, ⟨11451180, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (13650304, ⟨22, 162, 64, 5, 0, ⟨10635190, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (11756247, ⟨22, 161, 63, 5, 0, ⟨10524266, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (8955141, ⟨22, 143, 55, 5, 0, ⟨9383676, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (16655027, ⟨22, 141, 55, 5, 0, ⟨9240614, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (11390957, ⟨22, 140, 54, 5, 0, ⟨9167580, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (10416865, ⟨23, 119, 46, 4, 0, ⟨15585358, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (10779792, ⟨23, 119, 46, 4, 0, ⟨15566654, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (16462460, ⟨23, 108, 43, 4, 0, ⟨14137532, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (14127667, ⟨23, 67, 32, 3, 0, ⟨8717490, 2, 26, 0, 0, 0, 0, 0, []⟩⟩),
  (13570105, ⟨24, 51, 29, 2, 0, ⟨13269994, 2, 26, 0, 0, 0, 0, 0, []⟩⟩),
  (13877840, ⟨24, 50, 29, 2, 0, ⟨13218458, 2, 26, 0, 0, 0, 0, 0, []⟩⟩),
  (15435356, ⟨24, 36, 27, 1, 0, ⟨9348870, 2, 26, 0, 0, 0, 0, 0, []⟩⟩)]
theorem rows_exact : (rows.all fun r => r.2.exact side r.1) = true := by decide +kernel
/-- The input `x` with the result `t` is the row `r`. -/
def rowOk (x t : W) (r : Nat × Strip) : Bool :=
  Nat.blt x.toNat 0x3e800000 && decide (val x = ((r.1*2^(149-r.2.H) : Nat) : Int)) && Nat.beq t.toNat ((150-r.2.g)*2^23+r.2.band.lo+1)
theorem rows_ok : ∀ k < 32, rowOk (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32)
    (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 1#32) (rows.getD k quarter) = true := by decide +kernel

theorem hard_mem {k : Nat} (hk : k < 32) : at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32 ∈ hard := by
  have all : ∀ k < 32, hard.contains (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32) = true := by decide +kernel
  exact List.contains_iff_mem.mp (all k hk)

/-- An entry is found. -/
theorem table_hit {x : W} (h : x ∈ hard) : ∃ r ∈ rows, rowOk x (as_if_erfcinvf_cr x) r = true := by
  obtain ⟨k, hk, e⟩ : ∃ k < 32, x = at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32 := by
    have all : (hard.all fun x => (List.range 32).any fun k => x == at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32) = true := by
      decide +kernel
    obtain ⟨k, hk, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp all x h)
    exact ⟨k, List.mem_range.mp hk, eq_of_beq e⟩
  have len : rows.length = 32 := by decide +kernel
  have code : ∀ k < 32, cond ((at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32 &&& 0x7fffffff#32) == 0#32) true
      (cond (BitVec.ult 0x40000000#32 (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32)) true
      (cond (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32 == 0x40000000#32) true
      (cond (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32 == 0x3f800000#32) true
      (!cBloom (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32) ||
        !(cLookup (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32) == some (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 1#32)))))) = false := by
    decide +kernel
  refine ⟨rows.getD k quarter, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < rows.length by omega)]; exact List.getElem_mem _
  · have c := code k hk
    have r := rows_ok k hk
    rw [← e] at c r
    have a : as_if_erfcinvf_cr x = at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 1#32 := by
      rw [cShape]
      generalize at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 1#32 = t at *
      revert c
      cases (x &&& 0x7fffffff#32) == 0#32
      · cases BitVec.ult 0x40000000#32 x
        · cases x == 0x40000000#32
          · cases x == 0x3f800000#32
            · cases cBloom x
              · intro c; exact Bool.noConfusion c
              · intro c
                have c : cLookup x = some t := by simpa using c
                rw [c]; rfl
            · intro c; exact Bool.noConfusion c
          · intro c; exact Bool.noConfusion c
        · intro c; exact Bool.noConfusion c
      · intro c; exact Bool.noConfusion c
    rw [a]; exact r

/-- Other inputs are computed. -/
theorem table_miss {x : W} (h : x ∉ hard) (z : x.toNat % 2^31 ≠ 0) (top : x.toNat < 0x40000000) (one : x.toNat ≠ 0x3f800000) :
    as_if_erfcinvf_cr x = cSign x ||| cMain x := by
  have none : cLookup x = none := by
    refine search_none fun i hi => ?_
    have ne : x ≠ at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 i)) 0#32 := fun e => h (e ▸ hard_mem hi)
    rw [beq_eq_false_iff_ne.mpr ne]; rfl
  have c1 : ((x &&& 0x7fffffff#32) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    exact z ((Atan.mag_toNat x).symm.trans (congrArg BitVec.toNat e))
  have c2 : BitVec.ult 0x40000000#32 x = false := Atan.ult_f (by change _ ≤ 0x40000000; omega)
  have c3 : (x == 0x40000000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at top; exact absurd top (by decide)
  have c4 : (x == 0x3f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact one (by rw [e]; rfl)
  rw [cShape, c1, c2, c3, c4, none]
  cases cBloom x <;> rfl

end AsIf.ErfcInv
