import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Trig
import AsIf.Machine.Math64.TrigReduce

/-! The reduction of an angle to a quarter turn in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

namespace Trig

lift_program QuarterTurns (A64.cfg []) Calls64.asif_m64_quarter_turns 200

/-- Four words of the table in the image, from the word `i` on. -/
structure TurnTable (i : W) : Prop where
  has : (A64.rodata.Has 8 (up i <<< 3 + 0xb230#64) ∧ A64.rodata.Has 8 (up i <<< 3 + 0xb238#64)) ∧
    A64.rodata.Has 8 (up i <<< 3 + 0xb240#64) ∧ A64.rodata.Has 8 (up i <<< 3 + 0xb248#64)
  w0 : A64.rodata.get 8 (up i <<< 3 + 0xb230#64) = get ASIF_M64_TWO_OVER_PI (i + 0#32)
  w1 : A64.rodata.get 8 (up i <<< 3 + 0xb238#64) = get ASIF_M64_TWO_OVER_PI (i + 1#32)
  w2 : A64.rodata.get 8 (up i <<< 3 + 0xb240#64) = get ASIF_M64_TWO_OVER_PI (i + 2#32)
  w3 : A64.rodata.get 8 (up i <<< 3 + 0xb248#64) = get ASIF_M64_TWO_OVER_PI (i + 3#32)

theorem turn_table {i : W} (h : i.toNat < 18) : TurnTable i :=
  Math64.Trig.row_below (n := 18) (P := TurnTable)
    (fun i h => by
      have k : ∀ i < 18, (fun i : W =>
          ((A64.rodata.Has 8 (up i <<< 3 + 0xb230#64) ∧ A64.rodata.Has 8 (up i <<< 3 + 0xb238#64)) ∧
          A64.rodata.Has 8 (up i <<< 3 + 0xb240#64) ∧ A64.rodata.Has 8 (up i <<< 3 + 0xb248#64)) ∧
          A64.rodata.get 8 (up i <<< 3 + 0xb230#64) = get ASIF_M64_TWO_OVER_PI (i + 0#32) ∧
          A64.rodata.get 8 (up i <<< 3 + 0xb238#64) = get ASIF_M64_TWO_OVER_PI (i + 1#32) ∧
          A64.rodata.get 8 (up i <<< 3 + 0xb240#64) = get ASIF_M64_TWO_OVER_PI (i + 2#32) ∧
          A64.rodata.get 8 (up i <<< 3 + 0xb248#64) = get ASIF_M64_TWO_OVER_PI (i + 3#32))
          (BitVec.ofNat 32 i) := by
        unfold Chunk.Has
        decide +kernel
      obtain ⟨h0, h1, h2, h3, h4⟩ := k i h
      exact ⟨h0, h1, h2, h3, h4⟩) h

end Trig

theorem quarter_turns {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.quarter_turns Calls64.asif_m64_quarter_turns) := by
  refine A64.fn_of Trig.QuarterTurns.prog_eq Trig.QuarterTurns.checks nofun ?_
  machine_goal [s, u]
  obtain ⟨u0, u1⟩ : 0x3b50000000000000 ≤ u.toNat ∧ u.toNat < 0x7ff0000000000000 := hp
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, w0, w1, w2, w3⟩ := Trig.turn_table (Math64.Trig.turn_row u0 u1)
  simp only [h0, h1, h2, h3, w0, w1, w2, w3, true_and]
  have e := Math64.Trig.quarter_turns_words (lo s) u
  dsimp only at e
  rw [e]
  clear e
  simp only [Math64.Trig.count_left, Math64.Trig.count_right, Math64.Trig.significand,
    Math64.Trig.turnWord_fold]
  generalize Math64.Trig.turnWord (Math64.get ASIF_M64_TWO_OVER_PI (_ + 0#32)) _ _ = T0
  generalize Math64.Trig.turnWord (Math64.get ASIF_M64_TWO_OVER_PI (_ + 1#32)) _ _ = T1
  generalize Math64.Trig.turnWord (Math64.get ASIF_M64_TWO_OVER_PI (_ + 2#32)) _ _ = T2
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m
  clear h0 h1 h2 h3 w0 w1 w2 w3 u0 u1
  obtain ⟨p0, p1, p2⟩ := Math64.Trig.words_eq m T0 T1 T2
  simp only [p2, p1, p0]
  clear p0 p1 p2
  generalize Math64.Trig.high m T0 T1 T2 = t
  generalize Math64.Trig.middle m T1 T2 = c
  generalize Math64.Trig.low m T2 = b
  intro u9 hs
  obtain ⟨er, ej⟩ := Math64.Trig.finish_words (lo s) t c b
  simp only [Math64.Trig.low_bit hs, Math64.Trig.two_high hs]
  rw [er, ej]
  generalize 0#64 - up ((lo (t >>> 62) + lo s) &&& 1#32) = f
  rw [BitVec.xor_comm f c, BitVec.xor_comm f b, BitVec.or_comm ((b ^^^ f) >>> 32)]
  simp only [Math64.Trig.i2d_eq, Math64.Trig.u2d_eq]
  generalize (t ^^^ f) &&& 0x3fffffffffffffff#64 = t2
  generalize t2 - (t2 + 0x20000000000000#64 &&& 0x7fc0000000000000#64) = i
  generalize (c ^^^ f) <<< 32 ||| (b ^^^ f) >>> 32 = l
  generalize (c ^^^ f) >>> 32 = k
  simp only [Math64.Trig.radians_eq, asif_m64_two_prod]
  simp only [machine_simp, machine_float]

end AsIf.AArch64.Machine64
