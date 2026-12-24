import AsIf.GPU.PTX64.Math64.PowerRound
import AsIf.Machine.Math64.LogExact

/-! The functions behind the logarithms in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_ln

/-- The table of `ln` in the module. -/
theorem ln_cells {i : W64} (h : i.toNat < 128) :
    Lib.ASIF_M64_LN_CELLS.chunk.get 8 (i * 24#64) = get (get ASIF_M64_LN_CELLS i) 0#32 ∧
    Lib.ASIF_M64_LN_CELLS.chunk.get 8 (i * 24#64 + 8#64) = get (get ASIF_M64_LN_CELLS i) 1#32 ∧
    Lib.ASIF_M64_LN_CELLS.chunk.get 8 (i * 24#64 + 16#64) =
      get (get ASIF_M64_LN_CELLS i) 2#32 := by
  have key : ∀ k < 128, (fun i : W64 =>
      Lib.ASIF_M64_LN_CELLS.chunk.get 8 (i * 24#64) = get (get ASIF_M64_LN_CELLS i) 0#32 ∧
      Lib.ASIF_M64_LN_CELLS.chunk.get 8 (i * 24#64 + 8#64) = get (get ASIF_M64_LN_CELLS i) 1#32 ∧
      Lib.ASIF_M64_LN_CELLS.chunk.get 8 (i * 24#64 + 16#64) = get (get ASIF_M64_LN_CELLS i) 2#32)
      (BitVec.ofNat 64 k) := by decide +kernel
  have := key _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem ln {W : World} (h : HasMath64 W) : Fulfils W Lib.asif_m64_ln Specs.asif_m64_ln := by
  ptx_start asif_m64_ln [] [m, e]
  obtain ⟨h0, h1⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  obtain ⟨t0, t1, t2⟩ := ln_cells (Math64.ln_row h0 h1)
  extract_lets k i r w h s t
  refine ⟨by ptx_aligned, by num64_range, by ptx_aligned, by num64_range, by ptx_aligned,
    by num64_range, ?_⟩
  have red : asif_m64_ln_reduce ⟨m, e⟩ =
      ⟨w, dfma k 0x3d2ef35793c76730#64 (Lib.ASIF_M64_LN_CELLS.chunk.get 8 (i + 16#64)), r⟩ := by
    rw [show r = dfma _ _ _ from dfma_comm ..]
    exact Math64.ln_reduce h0 h1 t0 t1 t2
  have form := Math64.ln_form red
  dsimp only at form
  rw [form, show t = dfma _ _ _ from dfma_comm .., show s = dadd (dadd w r) h from rfl,
    dadd_comm w r]
  exact ⟨rfl, rfl⟩

ptx_lift asif_m64_log_special

theorem log_special {W : World} :
    Fulfils W Lib.asif_m64_log_special Specs.asif_m64_log_special := by
  ptx_start asif_m64_log_special [] [u]
  unfold asif_m64_log_special
  rw [Math64.shl_one_zero]
  cases u &&& 0x7fffffffffffffff#64 == 0#64
  · cases g : u == 0x7ff0000000000000#64
    · rfl
    · rw [eq_of_beq g]
  · rfl

/-- The midpoint is not 0, so that its shift is less than 64. -/
theorem mid_fits {m c : W64} (h : m = Math64.PowerRound.midM c) :
    (bif BitVec.ult (clz64 m) 64#64 then m <<< ((clz64 m).toNat % 64) else 0#64) =
      m <<< ((clz64 m).toNat % 64) := by
  have n : BitVec.ult (clz64 m) 64#64 = true := by
    rw [h, clz64_up (Math64.PowerRound.midM_ne c), BitVec.ult, decide_eq_true_iff,
      AsIf.Machine.toNat_up]
    exact clzll_lt _
  rw [n]
  rfl

ptx_lift asif_m64_log_exact

theorem log_exact {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.asif_m64_log_exact Specs.asif_m64_log_exact := by
  ptx_start asif_m64_log_exact [nearest] [a, b, m, e, mb, eb]
  obtain ⟨hm, hb, hp⟩ := hp
  extract_lets x1 x2 x3 x4 x5 w6 x7 x8 x9 x10 x11 x12 w13
  have o : x1 = dmul (b ^^^ a &&& 0x8000000000000000#64)
      (0x86f0000000000000#64 - (a &&& 0x7ff0000000000000#64)) :=
    congrArg (dmul · _) (BitVec.xor_comm ..)
  have t : x3 = Math64.exactT a b := (num_of_small.trans (to_fix_a x1)).trans (by rw [o]; rfl)
  have l : x4 = Math64.exactL a b := congrArg (· + a <<< 61) t
  have u : x5 = Math64.exactH a b := by
    unfold Math64.exactH
    rw [← t]
  have w : w6 = Math64.exactE a := rfl
  obtain ⟨p, q, r⟩ := Math64.exact_pre a b
  rw [← l, ← u, carryOut_comm] at q
  rw [← l, ← u] at p
  rw [← w] at r
  have c : x8 = Math64.exactC a b false := by
    unfold Math64.exactC
    rw [← l, ← u, ← w]
    rfl
  have d : asif_m64_nearest (x9 ++ (x5 + x4)) w6 = Math64.exactC a b true := by
    unfold Math64.exactC
    rw [← l, ← u, ← w, carryOut_comm, BitVec.add_comm x4]
    rfl
  have mid : x11 = Math64.PowerRound.midM x8 := midM_ors x8
  obtain ⟨y, z⟩ := Math64.mid_args x8
  rw [← mid] at y z
  have way := Math64.log_exact_way c (y := x12) (s := w13) ((mid_fits mid).trans y) z hm hb hp
  rw [d, lo_bit64]
  exact ⟨⟨p, r⟩, ⟨q, r⟩, way.1, way.2⟩

end AsIf.GPU.PTX64.Machine64
