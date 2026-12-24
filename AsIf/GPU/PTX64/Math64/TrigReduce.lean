import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.TrigReduce

/-! The reduction of an angle to a quarter turn in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

ptx_lift asif_m64_quarter_turns

/-- Four words of the table in the module, from the word `i` on. -/
theorem Trig.turn_table {i : W} (h : i.toNat < 18) :
    (Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64) ∧
      Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64 + 8#64) ∧
      Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64 + 16#64) ∧
      Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64 + 24#64)) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64) = get ASIF_M64_TWO_OVER_PI (i + 0#32) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64 + 8#64) =
      get ASIF_M64_TWO_OVER_PI (i + 1#32) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64 + 16#64) =
      get ASIF_M64_TWO_OVER_PI (i + 2#32) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64 + 24#64) =
      get ASIF_M64_TWO_OVER_PI (i + 3#32) := by
  refine Math64.Trig.row_below (n := 18) (P := fun i =>
    (Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64) ∧
      Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64 + 8#64) ∧
      Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64 + 16#64) ∧
      Lib.ASIF_M64_TWO_OVER_PI.chunk.Has 8 (up i * 8#64 + 24#64)) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64) = get ASIF_M64_TWO_OVER_PI (i + 0#32) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64 + 8#64) =
      get ASIF_M64_TWO_OVER_PI (i + 1#32) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64 + 16#64) =
      get ASIF_M64_TWO_OVER_PI (i + 2#32) ∧
    Lib.ASIF_M64_TWO_OVER_PI.chunk.get 8 (up i * 8#64 + 24#64) =
      get ASIF_M64_TWO_OVER_PI (i + 3#32)) ?_ h
  unfold Chunk.Has
  decide +kernel

/-- The two shift counts of a word of the table are less than 64. -/
theorem Trig.count_fits (p : W) : BitVec.ult (p &&& 63#32) 64#32 = true ∧
    BitVec.ult (p &&& 63#32 ^^^ 63#32) 64#32 = true := by
  have l : (p &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and, show (63#32).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have g : (p &&& 63#32 ^^^ 63#32).toNat < 64 := by
    rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (n := 6) l (by decide)
  exact ⟨decide_eq_true l, decide_eq_true g⟩

/-- `shl` by 32 of the low half. -/
theorem Trig.shl_lo (x : W64) : up (lo x) <<< 32 = x <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_up, lo_toNat, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  omega

theorem quarter_turns {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_quarter_turns Specs.asif_m64_quarter_turns := by
  ptx_start asif_m64_quarter_turns [] [s, u]
  obtain ⟨u0, u1⟩ : 0x3b50000000000000 ≤ u.toNat ∧ u.toNat < 0x7ff0000000000000 := hp
  have row := Math64.Trig.turn_row u0 u1
  have e := Math64.Trig.quarter_turns_words (lo s) u
  dsimp only at e
  rw [e]
  clear e
  dsimp only
  generalize lo (u >>> 52) - 949#32 = p at row ⊢
  simp only [(Trig.count_fits p).1, (Trig.count_fits p).2, Bool.cond_true, Math64.Trig.count_right,
    Math64.Trig.significand]
  generalize p >>> 6 = i at row ⊢
  -- The facts about the table come later: `ptx_aligned` would compare the goal with them.
  refine ⟨by ptx_aligned, ?_, by ptx_aligned, ?_, by ptx_aligned, ?_, by ptx_aligned, ?_, ?_⟩
  all_goals obtain ⟨⟨h0, h1, h2, h3⟩, w0, w1, w2, w3⟩ := Trig.turn_table row
  · exact h2
  · exact h3
  · exact h1
  · exact h0
  simp only [w0, w1, w2, w3, Math64.Trig.turnWord_fold]
  clear h0 h1 h2 h3 w0 w1 w2 w3 u0 u1 row
  generalize Math64.Trig.turnWord (Math64.get ASIF_M64_TWO_OVER_PI (_ + 0#32)) _ _ = T0
  generalize Math64.Trig.turnWord (Math64.get ASIF_M64_TWO_OVER_PI (_ + 1#32)) _ _ = T1
  generalize Math64.Trig.turnWord (Math64.get ASIF_M64_TWO_OVER_PI (_ + 2#32)) _ _ = T2
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m
  obtain ⟨p0, p1, p2⟩ := Math64.Trig.words_eq m T0 T1 T2
  rw [BitVec.add_assoc] at p2
  simp only [p2, p1, p0]
  clear p0 p1 p2
  generalize Math64.Trig.high m T0 T1 T2 = t
  generalize Math64.Trig.middle m T1 T2 = c
  generalize Math64.Trig.low m T2 = b
  rw [Math64.Trig.finish_parts, BitVec.add_comm (lo s)]
  dsimp only
  generalize lo (t >>> 62) + lo s = q
  generalize 0#64 - up (q &&& 1#32) = f
  rw [BitVec.xor_comm f c, BitVec.xor_comm f b, BitVec.or_comm ((b ^^^ f) >>> 32), Trig.shl_lo]
  simp only [Math64.Trig.i2d_eq, Math64.Trig.u2d_eq]
  generalize (t ^^^ f) &&& 0x3fffffffffffffff#64 = t2
  refine and_assoc.mp ⟨?_, trivial, word_lt _, trivial, word_lt _⟩
  generalize t2 - (t2 + 0x20000000000000#64 &&& 0x7fc0000000000000#64) = i
  generalize (c ^^^ f) <<< 32 ||| (b ^^^ f) >>> 32 = l
  generalize (c ^^^ f) >>> 32 = k
  simp only [Math64.Trig.radians_eq, asif_m64_two_prod]
  simp only [machine_simp, machine_float]

end AsIf.GPU.PTX64.Machine64
