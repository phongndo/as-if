import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.PowerRound

/-! The rounding of a power in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64 AsIf.Machine.Math64.PowerRound

/-- The code of the midpoint with `or` for both sums. -/
theorem midM_ors (c : W64) :
    (bif BitVec.ult c 0x10000000000000#64 then c <<< 1 &&& 0x1ffffffffffffe#64
      else c <<< 1 &&& 0x1ffffffffffffe#64 ||| 0x20000000000000#64) ||| 1#64 = midM c := by
  have d : c <<< 1 = c + c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [midM_eq, d]
  generalize c + c = x
  cases BitVec.ult c 0x10000000000000#64
  · rw [Bool.cond_false, Bool.cond_false, or_eq_add (y := 1#64), or_eq_add]
    · rw [BitVec.and_assoc]; exact BitVec.and_zero
    · rw [BitVec.and_comm, BitVec.and_or_distrib_left, ← BitVec.and_assoc, BitVec.and_comm _ x,
        BitVec.and_assoc]
      simp
  · rw [Bool.cond_true, Bool.cond_true, or_eq_add]
    rw [BitVec.and_assoc]; exact BitVec.and_zero

ptx_lift asif_m64_power_near

theorem power_near {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.asif_m64_power_near Specs.asif_m64_power_near := by
  ptx_start asif_m64_power_near [] [c, y, mb, eb]
  extract_lets b1 x2 x3 x4 w5 x6 w7
  have m : x2 = midM c := midM_ors c
  obtain ⟨z, e⟩ := mid_code c
  obtain ⟨f, g⟩ := exponent_field y
  refine power_near_way (i := lo (bit64 (BitVec.slt y 0#64))) (m := x4) (s := w5) (z := x6)
    (e := w7) hp (by rw [top64]) (by rw [← f, ← fraction_or]) (by rw [← f, ← g])
    ?_ (by rw [e, ← m])
  rw [z, ← m]
  have n : BitVec.ult (clz64 x2) 64#64 = true := by
    rw [m, clz64_up (midM_ne c), BitVec.ult, decide_eq_true_iff, AsIf.Machine.toNat_up]
    exact clzll_lt _
  unfold x6
  rw [n]
  rfl

ptx_lift asif_m64_power_hard

theorem power_hard {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.asif_m64_power_hard Specs.asif_m64_power_hard := by
  ptx_start asif_m64_power_hard [nearest, power_near h s] [a, b, k, y, mb, eb]
  obtain ⟨ha, hb, k0, k1, hm, en⟩ := hp
  refine ⟨Places.sum (p := ⟨a, b⟩) ⟨ha, hb⟩, ?_⟩
  extract_lets x1 x2 x3 x4 x5 x6 w7 x8 x9
  obtain ⟨p, q, r⟩ := fix_pre (u := dadd a b) (l := dsub b (dsub (dadd a b) a)) k0 k1
  have way := power_hard_way en
  have t : x4 = fixT (dadd a b) (dsub b (dsub (dadd a b) a)) := num_of_small.trans (to_fix_a x1)
  have v : x5 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) := by
    unfold fixH
    rw [← t]
  have s : x4 + x3 = fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61 := by
    rw [← t]
  have w : w7 = lo (dadd a b >>> 52) - 0x470#32 + lo k := by
    unfold w7
    generalize lo (dadd a b >>> 52) = d
    generalize lo k = e
    bv_omega
  have u : x6 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) - bit64 (BitVec.ult
      (fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61)
      0x480000000000#64) := by
    rw [← v, ← s]
  have h8 : x8 = hardC a b (lo k) false := by
    unfold x8
    rw [u, w, s]
    rfl
  have h9 : x9 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) + bit64 (carryOut
      (fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61)
      0x480000000000#64 false) := by
    rw [← v, ← s, ← carry_above]
  have hd : asif_m64_nearest (x9 ++ (x4 + x3 + 0x480000000000#64)) w7 =
      hardC a b (lo k) true := by
    rw [h9, w, s]
    rfl
  rw [hd, h8, h9, u, w]
  exact ⟨⟨p, r⟩, ⟨q, r⟩, way.1, fun e => ⟨⟨hm, (way.2 e).1⟩, (way.2 e).2⟩⟩

ptx_lift asif_m64_power_round

theorem power_round {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.asif_m64_power_round Specs.asif_m64_power_round := by
  ptx_start asif_m64_power_round [power_hard h s] [a, b, k, y, mb, eb]
  obtain ⟨ha, hb, k0, k1, hm, en⟩ := hp
  obtain ⟨n1, -⟩ := Places.power_round (p := ⟨a, b⟩) ⟨ha, hb⟩
  have way := power_round_way en
  rw [Bool.and_eq_true, Bool.and_eq_false_iff] at way
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
    exact ⟨⟨ha, hb, k0, k1, hm, (way.2 h.symm).1⟩, (way.2 h.symm).2⟩
  · rw [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at h
    exact ⟨n1, (BitVec.add_comm _ _).trans (way.1 ⟨h.2, h.1⟩ (up (lo k)) (AsIf.Machine.lo_up _))⟩

end AsIf.GPU.PTX64.Machine64
