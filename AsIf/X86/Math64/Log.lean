import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.LogExact

/-! The functions behind the logarithms in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The table of `ln` in the constants of the image. -/
theorem ln_cells {i : W64} (h : i.toNat < 128) :
    X64.rodata.get 8 (i * 24#64 + 0x9cb0#64) = get (get ASIF_M64_LN_CELLS i) 0#32 ∧
    X64.rodata.get 8 (i * 24#64 + 0x9cb8#64) = get (get ASIF_M64_LN_CELLS i) 1#32 ∧
    X64.rodata.get 8 (i * 24#64 + 0x9cc0#64) = get (get ASIF_M64_LN_CELLS i) 2#32 := by
  have key : ∀ k < 128, (fun i : W64 =>
      X64.rodata.get 8 (i * 24#64 + 0x9cb0#64) = get (get ASIF_M64_LN_CELLS i) 0#32 ∧
      X64.rodata.get 8 (i * 24#64 + 0x9cb8#64) = get (get ASIF_M64_LN_CELLS i) 1#32 ∧
      X64.rodata.get 8 (i * 24#64 + 0x9cc0#64) = get (get ASIF_M64_LN_CELLS i) 2#32)
      (BitVec.ofNat 64 k) := by decide +kernel
  have := key _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

lift_program Ln (X64.cfg []) Calls64.asif_m64_ln 100

theorem ln {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.ln Calls64.asif_m64_ln) := by
  refine X64.fn_of Ln.prog_eq Ln.checks nofun ?_
  machine_goal [m, e]
  obtain ⟨h0, h1⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  obtain ⟨t0, t1, t2⟩ := ln_cells (Math64.ln_row h0 h1)
  extract_lets i k r w h s t
  refine ⟨by num64_range, by num64_range, by num64_range, ?_⟩
  have red : asif_m64_ln_reduce ⟨m, e⟩ =
      ⟨w, dfma k 0x3d2ef35793c76730#64 (X64.rodata.get 8 (i * 24#64 + 0x9cc0#64)), r⟩ :=
    Math64.ln_reduce h0 h1 t0 t1 t2
  have form := Math64.ln_form red
  dsimp only at form
  rw [form]
  exact ⟨rfl, rfl⟩

lift_program LogSpecial (X64.cfg []) Calls64.asif_m64_log_special 100

theorem log_special {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.log_special Calls64.asif_m64_log_special) := by
  refine X64.fn_of LogSpecial.prog_eq LogSpecial.checks nofun ?_
  machine_goal [u]
  unfold asif_m64_log_special
  rw [Math64.shl_one_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]; rfl
  · rw [h]
    have nan : X64.rodata.get 8 (bit64 false <<< 3 + 0x93c0#64) = 0x7ff8000000000000#64 := by
      decide +kernel
    have inf : X64.rodata.get 8 (bit64 true <<< 3 + 0x93c0#64) = 0x7ff0000000000000#64 := by
      decide +kernel
    have row (b : Bool) : X64.rodata.Has 8 (bit64 b <<< 3 + 0x93c0#64) := by
      unfold Chunk.Has; revert b; decide +kernel
    cases g : u == 0x7ff0000000000000#64
    · exact ⟨row _, nan⟩
    · exact ⟨row _, inf.trans (eq_of_beq g).symm⟩

noncomputable abbrev exactCallees : Callees :=
  [Math64.nearest Calls64.asif_m64_nearest, Math64.ln_side Calls64.asif_m64_ln_side]

lift_program LogExact (X64.cfg [Math64.regs Calls64.asif_m64_nearest,
  Math64.regs Calls64.asif_m64_ln_side]) Calls64.asif_m64_log_exact 300

theorem log_exact {E : Env} {Ab : State → Prop} (h : ∀ d ∈ exactCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.log_exact Calls64.asif_m64_log_exact) := by
  refine X64.fn_of LogExact.prog_eq LogExact.checks (l := exactCallees) h ?_
  machine_goal [a, b, m, e, mb, eb]
  obtain ⟨hm, hb, hp⟩ := hp
  extract_lets x1 b2 x3 x4 x5 w6 x7 x8 x9 x10 x11 x12 x13 w14
  have t : x3 = Math64.exactT a b := by
    have := to_fix_x x1
    rw [← cond_not, ← Math64.PowerRound.not_above] at this
    exact this
  have l : x4 = Math64.exactL a b := congrArg (· + a <<< 61) t
  have u : x5 = Math64.exactH a b := by
    unfold Math64.exactH
    rw [← t]
  obtain ⟨p, q, r⟩ := Math64.exact_pre a b
  rw [← l, ← u] at p q
  have c : x8 = Math64.exactC a b false := by
    unfold Math64.exactC
    rw [← l, ← u]
    rfl
  have d : asif_m64_nearest (x9 ++ (x4 + x5)) w6 = Math64.exactC a b true := by
    unfold Math64.exactC
    rw [← l, ← u]
    rfl
  have mid : x11 + 1#64 = Math64.PowerRound.midM x8 := by
    rw [Math64.PowerRound.midM_eq, ← Math64.shl_one]
  obtain ⟨y, z⟩ := Math64.mid_args x8
  rw [← mid] at y z
  have way := Math64.log_exact_way c (y := x13) (s := w14) y z hm hb hp
  rw [d]
  exact ⟨⟨p, r⟩, ⟨q, r⟩, way.1, way.2⟩

end AsIf.X86.Machine64
