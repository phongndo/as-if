import AsIf.MathCore.NormcdfInvSweep1
import AsIf.MathCore.NormcdfInvSweep2
import AsIf.MathCore.NormcdfInvSweep3
import AsIf.MathCore.NormcdfInvSweep4
import AsIf.MathCore.NormcdfInvSweep5
import AsIf.MathCore.NormcdfInvSweep6
import AsIf.MathCore.NormcdfInvSweep7
import AsIf.MathCore.NormcdfInvPoints1
import AsIf.MathCore.NormcdfInvPoints2
import AsIf.MathCore.NormcdfInvPoints3
import AsIf.MathCore.NormcdfInvPoints4
import AsIf.MathCore.NormcdfInvPoints5

/-! The checks of `normcdfinvf`. -/

namespace AsIf.NormcdfInv
open ErfInv MathCore EFT EFT.Lane Alg Packed Grid Mills

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem tail_clear : ∀ s ∈ tailStrips, s.Clear side := by
  intro s h
  unfold tailStrips at h
  simp only [List.mem_append] at h
  rcases h with ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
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
  · exact lanes_all tail_clear48 s h
  · exact lanes_all tail_clear49 s h
  · exact lanes_all tail_clear50 s h
  · exact lanes_all tail_clear51 s h
  · exact lanes_all tail_clear52 s h
  · exact lanes_all tail_clear53 s h
  · exact lanes_all tail_clear54 s h
  · exact lanes_all tail_clear55 s h
  · exact lanes_all tail_clear56 s h
  · exact lanes_all tail_clear57 s h
  · exact lanes_all tail_clear58 s h
  · exact lanes_all tail_clear59 s h
  · exact lanes_all tail_clear60 s h
  · exact lanes_all tail_clear61 s h
  · exact lanes_all tail_clear62 s h
  · exact lanes_all tail_clear63 s h
  · exact lanes_all tail_clear64 s h
  · exact lanes_all tail_clear65 s h
theorem tail_runs : ∀ s ∈ tailStrips, s.runs side (nTailCode hard) = true := by
  have h : (tailStrips.all fun s => s.runs side (nTailCode hard)) = true := by
    unfold tailStrips
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tail_runs0, tail_runs1⟩, tail_runs2⟩,
      tail_runs3⟩, tail_runs4⟩, tail_runs5⟩, tail_runs6⟩, tail_runs7⟩, tail_runs8⟩, tail_runs9⟩, tail_runs10⟩,
      tail_runs11⟩, tail_runs12⟩, tail_runs13⟩, tail_runs14⟩, tail_runs15⟩, tail_runs16⟩, tail_runs17⟩,
      tail_runs18⟩, tail_runs19⟩, tail_runs20⟩, tail_runs21⟩, tail_runs22⟩, tail_runs23⟩, tail_runs24⟩,
      tail_runs25⟩, tail_runs26⟩, tail_runs27⟩, tail_runs28⟩, tail_runs29⟩, tail_runs30⟩, tail_runs31⟩,
      tail_runs32⟩, tail_runs33⟩, tail_runs34⟩, tail_runs35⟩, tail_runs36⟩, tail_runs37⟩, tail_runs38⟩,
      tail_runs39⟩, tail_runs40⟩, tail_runs41⟩, tail_runs42⟩, tail_runs43⟩, tail_runs44⟩, tail_runs45⟩,
      tail_runs46⟩, tail_runs47⟩, tail_runs48⟩, tail_runs49⟩, tail_runs50⟩, tail_runs51⟩, tail_runs52⟩,
      tail_runs53⟩, tail_runs54⟩, tail_runs55⟩, tail_runs56⟩, tail_runs57⟩, tail_runs58⟩, tail_runs59⟩,
      tail_runs60⟩, tail_runs61⟩, tail_runs62⟩, tail_runs63⟩, tail_runs64⟩, tail_runs65⟩
  exact List.all_eq_true.mp h
theorem mid_clear : ∀ s ∈ midStrips, s.Clear side := by
  intro s h
  unfold midStrips at h
  simp only [List.mem_append] at h
  rcases h with ((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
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
  · exact lanes_all mid_clear23 s h
  · exact lanes_all mid_clear24 s h
  · exact lanes_all mid_clear25 s h
  · exact lanes_all mid_clear26 s h
  · exact lanes_all mid_clear27 s h
  · exact lanes_all mid_clear28 s h
  · exact lanes_all mid_clear29 s h
  · exact lanes_all mid_clear30 s h
  · exact lanes_all mid_clear31 s h
theorem mid_runs : ∀ s ∈ midStrips, s.runs side (nMidCode hard) = true := by
  have h : (midStrips.all fun s => s.runs side (nMidCode hard)) = true := by
    unfold midStrips
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mid_runs0, mid_runs1⟩, mid_runs2⟩, mid_runs3⟩, mid_runs4⟩, mid_runs5⟩,
      mid_runs6⟩, mid_runs7⟩, mid_runs8⟩, mid_runs9⟩, mid_runs10⟩, mid_runs11⟩, mid_runs12⟩, mid_runs13⟩,
      mid_runs14⟩, mid_runs15⟩, mid_runs16⟩, mid_runs17⟩, mid_runs18⟩, mid_runs19⟩, mid_runs20⟩, mid_runs21⟩,
      mid_runs22⟩, mid_runs23⟩, mid_runs24⟩, mid_runs25⟩, mid_runs26⟩, mid_runs27⟩, mid_runs28⟩, mid_runs29⟩,
      mid_runs30⟩, mid_runs31⟩
  exact List.all_eq_true.mp h

theorem tail_cover : adjacent 1096999239 tailStrips 1066614436 = true := by decide +kernel
theorem mid_cover : adjacent 1066614441 midStrips 864026624 = true := by decide +kernel

/-- Strips with an absolute error end before 2.141. The others start after 2.139. -/
theorem tail_kinds : (tailStrips.all fun s => cond (Nat.beq s.kind 1) (Nat.ble (2*(s.band.lo+s.band.n)*1000) (2141*2^s.g))
    (Nat.beq s.kind 0 && Nat.ble (2139*2^s.g) ((2*s.band.lo+1)*1000))) = true := by decide +kernel
theorem mid_kinds : (midStrips.all fun s => Nat.beq s.kind 2 && Nat.beq s.H 26) = true := by decide +kernel

/-! ### Single results -/

/-- The results for 1/8 and `2^-149`. -/
def eighth : Nat × Strip :=
  (8388608, ⟨24, 37, 26, 0, 0, ⟨9649829, 2, 26, 0, 0, 0, 0, 0, []⟩⟩)
def least : Nat × Strip :=
  (1, ⟨21, 452, 149, 7, 0, ⟨14807388, 2, 6, 0, 0, 0, 0, 0, []⟩⟩)
theorem eighth_exact : eighth.2.exact side eighth.1 = true := by decide +kernel
theorem least_exact : least.2.exact side least.1 = true := by decide +kernel

/-- The entries of the table. -/
def rows : List (Nat × Strip) := [
  (6211187, ⟨21, 415, 149, 7, 0, ⟨13603179, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (14135532, ⟨21, 413, 149, 7, 0, ⟨13536940, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (14192826, ⟨21, 394, 138, 7, 0, ⟨12906460, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (13514745, ⟨21, 383, 132, 7, 0, ⟨12553844, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (15742215, ⟨21, 377, 129, 7, 0, ⟨12358190, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (13431517, ⟨21, 372, 126, 7, 0, ⟨12187344, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (8736326, ⟨21, 360, 119, 6, 0, ⟨11784746, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (14998795, ⟨21, 354, 117, 6, 0, ⟨11605020, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (15168644, ⟨21, 334, 107, 6, 0, ⟨10933352, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (16558732, ⟨21, 325, 103, 6, 0, ⟨10644538, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (9543600, ⟨21, 288, 86, 6, 0, ⟨9426946, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (11475259, ⟨21, 285, 85, 6, 0, ⟨9325290, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (12661257, ⟨21, 274, 81, 6, 0, ⟨8984850, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (12126945, ⟨21, 261, 76, 6, 0, ⟨8561794, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (13589682, ⟨22, 244, 70, 5, 0, ⟨16006542, 2, 29, 0, 0, 0, 0, 0, []⟩⟩),
  (11660070, ⟨22, 239, 68, 5, 0, ⟨15669825, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (10986670, ⟨22, 230, 65, 5, 0, ⟨15102614, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (15146825, ⟨22, 210, 59, 5, 0, ⟨13764704, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (14176536, ⟨22, 193, 54, 5, 0, ⟨12659676, 2, 28, 0, 0, 0, 0, 0, []⟩⟩),
  (9285951, ⟨22, 143, 41, 4, 0, ⟨9339806, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (8797016, ⟨23, 123, 37, 3, 0, ⟨16065230, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (11452517, ⟨23, 115, 36, 3, 0, ⟨15048874, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (16752950, ⟨23, 69, 30, 2, 0, ⟨9036422, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (12757206, ⟨24, 63, 29, 1, 0, ⟨16622844, 2, 27, 0, 0, 0, 0, 0, []⟩⟩),
  (14249889, ⟨25, 26, 26, 0, 0, ⟨13393731, 2, 26, 0, 0, 0, 0, 0, []⟩⟩)]
theorem rows_exact : (rows.all fun r => r.2.exact side r.1) = true := by decide +kernel
/-- The input `x` with the result `t` is the row `r`. The results are negative. -/
def rowOk (x t : W) (r : Nat × Strip) : Bool :=
  Nat.blt x.toNat 0x3f000000 && decide (val x = ((r.1*2^(149-r.2.H) : Nat) : Int)) &&
    Nat.beq t.toNat (2^31+((150-r.2.g)*2^23+r.2.band.lo+1))
theorem rows_ok : ∀ k < 25, rowOk (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32)
    (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 1#32) (rows.getD k eighth) = true := by decide +kernel

theorem hard_mem {k : Nat} (hk : k < 25) : at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32 ∈ hard := by
  have all : ∀ k < 25, hard.contains (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32) = true := by decide +kernel
  exact List.contains_iff_mem.mp (all k hk)

/-- An entry is found. -/
theorem table_hit {x : W} (h : x ∈ hard) : ∃ r ∈ rows, rowOk x (as_if_normcdfinvf_cr x) r = true := by
  obtain ⟨k, hk, e⟩ : ∃ k < 25, x = at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32 := by
    have all : (hard.all fun x => (List.range 25).any fun k => x == at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32) = true := by
      decide +kernel
    obtain ⟨k, hk, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp all x h)
    exact ⟨k, List.mem_range.mp hk, eq_of_beq e⟩
  have len : rows.length = 25 := by decide +kernel
  have code : ∀ k < 25, cond ((at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32 &&& 0x7fffffff#32) == 0#32) true
      (cond (BitVec.ult 0x3f800000#32 (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32)) true
      (cond (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32 == 0x3f800000#32) true
      (cond (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32 == 0x3f000000#32) true
      (!nBloom (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32) ||
        !(nLookup (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32) == some (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 1#32)))))) = false := by
    decide +kernel
  refine ⟨rows.getD k eighth, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < rows.length by omega)]; exact List.getElem_mem _
  · have c := code k hk
    have r := rows_ok k hk
    rw [← e] at c r
    have a : as_if_normcdfinvf_cr x = at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 1#32 := by
      rw [nShape]
      generalize at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 1#32 = t at *
      revert c
      cases (x &&& 0x7fffffff#32) == 0#32
      · cases BitVec.ult 0x3f800000#32 x
        · cases x == 0x3f800000#32
          · cases x == 0x3f000000#32
            · cases nBloom x
              · intro c; exact Bool.noConfusion c
              · intro c
                have c : nLookup x = some t := by simpa using c
                rw [c]; rfl
            · intro c; exact Bool.noConfusion c
          · intro c; exact Bool.noConfusion c
        · intro c; exact Bool.noConfusion c
      · intro c; exact Bool.noConfusion c
    rw [a]; exact r

/-- Other inputs are computed. -/
theorem table_miss {x : W} (h : x ∉ hard) (z : x.toNat % 2^31 ≠ 0) (top : x.toNat < 0x3f800000) (half : x.toNat ≠ 0x3f000000) :
    as_if_normcdfinvf_cr x = nSign x ||| nMain x := by
  have none : nLookup x = none := by
    refine search_none fun i hi => ?_
    have ne : x ≠ at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 i)) 0#32 := fun e => h (e ▸ hard_mem hi)
    rw [beq_eq_false_iff_ne.mpr ne]; rfl
  have c1 : ((x &&& 0x7fffffff#32) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    exact z ((Atan.mag_toNat x).symm.trans (congrArg BitVec.toNat e))
  have c2 : BitVec.ult 0x3f800000#32 x = false := Atan.ult_f (by change _ ≤ 0x3f800000; omega)
  have c3 : (x == 0x3f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at top; exact absurd top (by decide)
  have c4 : (x == 0x3f000000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact half (by rw [e]; rfl)
  rw [nShape, c1, c2, c3, c4, none]
  cases nBloom x <;> rfl

end AsIf.NormcdfInv
