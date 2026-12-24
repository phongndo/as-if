import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.Round

/-! The rounding of a pair of doubles in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The code of `asif_m64_nearest`, with `t` for the count minus 64. -/
theorem Round.nearest_shift {h l : W64} {s t : W} (p : 0 ≤ s.toInt) (ht : t = s - 64#32) :
    (bif BitVec.slt s 128#32 then
      bif BitVec.slt s 64#32 then
        (bif BitVec.ult s 64#32 then l >>> (s.toNat % 64) else 0#64) |||
          bif BitVec.ult (64#32 - s) 64#32 then h <<< ((64#32 - s).toNat % 64) else 0#64
      else bif BitVec.ult t 64#32 then h >>> (t.toNat % 64) else 0#64
    else 0#64) = bif BitVec.slt s 128#32 then shrLo h l (s.toNat % 128) else 0#64 := by
  subst ht
  cases k : BitVec.slt s 128#32
  · rfl
  · have k : s.toInt < 128 := by simpa [BitVec.slt] using k
    have e := BitVec.toInt_eq_toNat_cond s
    rw [Bool.cond_true, Bool.cond_true, shrLo_code h l (by split at e <;> omega)]

ptx_lift asif_m64_nearest

theorem nearest {W : World} : Fulfils W Lib.asif_m64_nearest Specs.asif_m64_nearest := by
  ptx_start asif_m64_nearest [] [l, h, e]
  obtain ⟨n, he⟩ : h ≠ 0#64 ∧ (lo e).toInt + 1149 < 2^31 := hp
  simp only [machine_simp]
  have p := Math64.Round.nearestS_pos n he
  refine Eq.trans ?_ (Math64.Round.nearest_code l n he)
  refine congrArg (fun x => (x + _ + 1#64) >>> 1) (Round.nearest_shift p ?_)
  change _ = _ - _ - 64#32
  generalize _ + lo (clz64 h) = c
  bv_omega

ptx_lift asif_m64_dd_code

theorem dd_code {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_dd_code Specs.asif_m64_dd_code := by
  ptx_start asif_m64_dd_code [nearest] [h, l, k, b]
  obtain ⟨fh, fl, b0, b1, k0, k1⟩ : Float64.finite h ∧ Float64.finite l ∧ 0 < (lo b).toNat ∧
    (lo b).toNat < 128 ∧ -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30 := hp
  refine ⟨Places.sum (p := ⟨h, l⟩) ⟨fh, fl⟩, ?_⟩
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 w10
  have t : x4 = Math64.Round.fixT (dadd h l) (dsub l (dsub (dadd h l) h)) :=
    num_of_small.trans (Math64.Round.fixT_a (dadd h l) (dsub l (dsub (dadd h l) h)))
  obtain ⟨p1, p2, p3, p4⟩ := Math64.Round.dd_code_of (x3 := x4 + x3) (x4 := x5) (x7 := x7)
    (x8 := x6) (k := lo k) (w := w10) b0 b1 k0 k1 (by rw [← t]) (by rw [← t]) (shr_code64 _ _ b1)
    (shrLo_code64 _ _ _ b1) rfl
  exact ⟨p1, p2, p3, p4, word_lt _⟩

ptx_lift asif_m64_dd_near

theorem dd_near {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_dd_near Specs.asif_m64_dd_near := by
  ptx_start asif_m64_dd_near [dd_code h] [h, l, b]
  obtain ⟨fh, fl, b0, b1⟩ : Float64.finite h ∧ Float64.finite l ∧ 0 < (lo b).toNat ∧
    (lo b).toNat < 128 := hp
  intro x1 x2
  have n : isNaN64 x2 = false := (Math64.Round.near_num fh fl b1).1
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have g := Math64.Round.dd_near_same (b := lo b) e
    exact ⟨n, by rw [g]; rfl, by rw [g], word_lt _⟩
  · have g := Math64.Round.dd_near_other (b := lo b) e
    exact ⟨⟨fh, fl, b0, b1, by decide, by decide⟩, by rw [g]; rfl, by rw [g]; rfl, word_lt _⟩

end AsIf.GPU.PTX64.Machine64
