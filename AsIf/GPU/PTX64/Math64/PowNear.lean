import AsIf.GPU.PTX64.Math64.Log
import AsIf.Machine.Math64.PowNear

/-! The slow paths of `powf` and `pow` in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-! ### The shifts of the numbers -/

/-- A count that is less than 64 needs no test. -/
theorem shl_small {a : W64} {s : W} (h : s.toNat < 64) :
    (bif BitVec.ult s 64#32 then a <<< (s.toNat % 64) else 0#64) = a <<< (s.toNat % 64) := by
  rw [ult64, decide_eq_true h, Bool.cond_true]

/-- The shift of `lead`. -/
theorem lead_fits {m : W64} (h0 : m ≠ 0#64) (h : m.toNat < 2^58) :
    (bif BitVec.ult (lo (clz64 m) - 6#32) 64#32 then
      m <<< ((lo (clz64 m) - 6#32).toNat % 64) else 0#64) =
      m <<< ((clz64 m - 6#64).toNat % 64) := by
  obtain ⟨a, b⟩ := Math64.clz64_range h0 h
  have s : (lo (clz64 m) - 6#32).toNat = (clz64 m - 6#64).toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, lo_toNat, show (6#32).toNat = 6 from rfl,
      show (6#64).toNat = 6 from rfl]
    omega
  have t : (clz64 m - 6#64).toNat < 64 := by
    rw [BitVec.toNat_sub, show (6#64).toNat = 6 from rfl]
    omega
  rw [shl_small (by omega), s]

/-- The same with a mask of the count. -/
theorem lead_masked (m : W64) :
    (bif BitVec.ult (lo (clz64 m) + 58#32 &&& 63#32) 64#32 then
      m <<< ((lo (clz64 m) + 58#32 &&& 63#32).toNat % 64) else 0#64) =
      m <<< ((clz64 m - 6#64).toNat % 64) := by
  have s : (lo (clz64 m) + 58#32 &&& 63#32).toNat = (clz64 m - 6#64).toNat % 64 := by
    rw [BitVec.toNat_and, show (63#32).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_add, BitVec.toNat_sub, lo_toNat, show (58#32).toNat = 58 from rfl,
      show (6#64).toNat = 6 from rfl]
    omega
  have t := Nat.mod_lt (clz64 m - 6#64).toNat (show 0 < 64 by decide)
  rw [shl_small (by omega), s, Nat.mod_mod]

/-- The shift of `y` by its exponent, if this is positive. -/
theorem up_fits {m : W64} {e : W} (h : e.toInt < 64) :
    (bif BitVec.ult (bif BitVec.slt e 0#32 then 0#32 else e) 64#32 then
      m <<< ((bif BitVec.slt e 0#32 then 0#32 else e).toNat % 64) else 0#64) =
      m <<< ((bif BitVec.slt e 0#32 then 0#32 else e).toNat % 64) := by
  refine shl_small ?_
  have t := BitVec.toInt_eq_toNat_cond e
  rw [Math64.slt_zero]
  by_cases n : e.toInt < 0
  · rw [decide_eq_true n, Bool.cond_true]
    decide
  · rw [decide_eq_false n, Bool.cond_false]
    split at t <;> omega

/-- Twice the significand of a binary32 number, and 1, with `or`. -/
theorem double32_or (c : W64) (t : Bool) :
    2#64 * cond t (c &&& 0x7fffff#64) ((c &&& 0x7fffff#64) + 0x800000#64) + 1#64 =
      cond t 1#64 0x1000001#64 ||| up (lo c <<< 1 &&& 0xfffffe#32) := by
  have s : up (lo c <<< 1 &&& 0xfffffe#32) = up (lo c) <<< 1 &&& 0xfffffe#64 := by
    apply BitVec.eq_of_toNat_eq
    have := (lo c).isLt
    have m (k : Nat) : k % 2^32 &&& 0xfffffe = k &&& 0xfffffe := by
      rw [show (0xfffffe : Nat) = 0xffffffff &&& 0xfffffe from rfl, ← Nat.and_assoc,
        ← Nat.and_assoc, show (0xffffffff : Nat) = 2^32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    rw [AsIf.Machine.toNat_up, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_shiftLeft,
      BitVec.toNat_shiftLeft, AsIf.Machine.toNat_up, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : (lo c).toNat * 2^1 < 2^64)]
    exact m _
  rw [Math64.double32_arm, s, or_eq_add]
  · cases t <;> rfl
  · rw [BitVec.and_comm, BitVec.and_assoc]
    cases t <;> exact BitVec.and_zero

ptx_lift asif_m64_powf_near

theorem powf_near {W : World} (h : HasMath64 W)
    (t : Fulfils W Lib.asif_m64_powf_tie Specs.asif_m64_powf_tie)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.asif_m64_powf_near Specs.asif_m64_powf_near := by
  ptx_start asif_m64_powf_near [] [c, u, y]
  obtain ⟨hu, hy, en⟩ := hp
  rw [lo_bit64]
  extract_lets xm xe b ym ye zm ze d nm ne f lm le g m s
  have way := Math64.powf_near_way hu hy en (X := ⟨xm, xe⟩) (Y := ⟨ym, ye⟩) (Z := ⟨zm, ze⟩)
    (Math64.split32_x u) (Math64.split32_y y) (by
      rw [Math64.split32_x c]
      exact congr (congrArg Sbinary.mk (double32_or c _))
        (Math64.below _ _ _ _ _ (by decide) (by decide) _))
  obtain ⟨w0, w1⟩ := way
  refine ⟨fun h => ?_, fun h => ⟨w0 h, word_lt _⟩⟩
  obtain ⟨args, w2, w3⟩ := w1 h
  refine ⟨args, fun h => ?_, fun h => ⟨(BitVec.add_comm ..).trans (w2 h), word_lt _⟩⟩
  obtain ⟨⟨e0, e1, e⟩, v⟩ := w3 h
  have x1 : xm.toNat < 2^58 := by
    have := (Defined.split32_facts (lo u)).2.1
    rw [Math64.split32_x u] at this
    exact Nat.lt_trans this (by decide)
  have y1 : ye.toInt < 64 := by
    have := BitVec.slt_iff_toInt_lt.mp ‹BitVec.slt ye 41#32 = true›
    exact Int.lt_trans this (by decide)
  have r0 : nm = _ := lead_fits args.x0 x1
  have r1 : lm = _ := lead_masked zm
  have r2 : m = _ := up_fits y1
  have r3 : s = cond (BitVec.slt ye 0#32) (0#32 - ye) 0#32 := Math64.zero_sub_cond _ _
  rw [r0, r1, r2, r3]
  exact ⟨⟨e0, e1, e⟩, (BitVec.add_comm ..).trans v, word_lt _⟩

ptx_lift asif_m64_pow_near

theorem pow_near {W : World} (h : HasMath64 W)
    (t : Fulfils W Lib.asif_m64_pow_tie Specs.asif_m64_pow_tie)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.asif_m64_pow_near Specs.asif_m64_pow_near := by
  ptx_start asif_m64_pow_near [] [c, u, y]
  obtain ⟨hu, hy, hl, en⟩ := hp
  rw [lo_bit64]
  extract_lets xm xe b ym ye t zm ze d nm ne f lm le g m s
  have two : 2#64 * (asif_m64_split64 c).m + 1#64 = zm := by
    rw [Math64.split64_x c]
    exact ((Math64.double64 c _).trans (Math64.double64_arm c _)).trans
      ((Math64.PowerRound.midM_or c).trans (midM_ors c).symm)
  have way := Math64.pow_near_way hu hy hl en (X := ⟨xm, xe⟩) (Y := ⟨ym, ye⟩) (Z := ⟨zm, ze⟩)
    (Math64.split64_x u) (Math64.split64_y y) (by
      rw [two, Math64.split64_x c]
      exact congrArg (Sbinary.mk _) (Math64.below _ _ _ _ _ (by decide) (by decide) _))
  obtain ⟨args, w2, w3⟩ := way
  refine ⟨args, fun h => ?_, fun h => (BitVec.add_comm ..).trans (w2 h)⟩
  obtain ⟨⟨e0, e1, e⟩, v⟩ := w3 h
  have x1 : xm.toNat < 2^58 := by
    have := (Defined.split64_facts u).2.1
    rw [Math64.split64_x u] at this
    exact Nat.lt_trans this (by decide)
  obtain ⟨z0, z1⟩ := Math64.odd_midpoint (Defined.split64_facts c).2.1
  rw [two] at z0 z1
  have y1 : ye.toInt < 64 := by
    have := (Defined.split64_facts (y &&& 0x7fffffffffffffff#64)).2.2
    rw [Math64.split64_y y] at this
    change ye.toInt = _ at this
    omega
  have r0 : nm = _ := lead_fits args.x0 x1
  have r1 : lm = _ := lead_fits z0 z1
  have r2 : m = _ := up_fits y1
  have r3 : s = cond (BitVec.slt ye 0#32) (0#32 - ye) 0#32 := Math64.zero_sub_cond _ _
  rw [r0, r1, r2, r3]
  exact ⟨⟨e0, e1, e⟩, (BitVec.add_comm ..).trans v⟩

end AsIf.GPU.PTX64.Machine64
