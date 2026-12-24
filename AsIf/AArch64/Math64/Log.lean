import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.LogExact

/-! The functions behind the logarithms in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The table of `ln` in the constants of the image. -/
theorem ln_cells {i : W64} (h : i.toNat < 128) :
    A64.rodata.get 8 (i * 24#64 + 0x9568#64) = get (get ASIF_M64_LN_CELLS i) 0#32 ∧
    A64.rodata.get 8 (i * 24#64 + 0x9570#64) = get (get ASIF_M64_LN_CELLS i) 1#32 ∧
    A64.rodata.get 8 (i * 24#64 + 0x9578#64) = get (get ASIF_M64_LN_CELLS i) 2#32 := by
  have key : ∀ k < 128, (fun i : W64 =>
      A64.rodata.get 8 (i * 24#64 + 0x9568#64) = get (get ASIF_M64_LN_CELLS i) 0#32 ∧
      A64.rodata.get 8 (i * 24#64 + 0x9570#64) = get (get ASIF_M64_LN_CELLS i) 1#32 ∧
      A64.rodata.get 8 (i * 24#64 + 0x9578#64) = get (get ASIF_M64_LN_CELLS i) 2#32)
      (BitVec.ofNat 64 k) := by decide +kernel
  have := key _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

lift_program Ln (A64.cfg []) Calls64.asif_m64_ln 100

theorem ln {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.ln Calls64.asif_m64_ln) := by
  refine A64.fn_of Ln.prog_eq Ln.checks nofun ?_
  machine_goal [m, e]
  obtain ⟨h0, h1⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  obtain ⟨t0, t1, t2⟩ := ln_cells (Math64.ln_row h0 h1)
  extract_lets i k r w h s t
  refine ⟨by num64_range, by num64_range, by num64_range, ?_⟩
  have red : asif_m64_ln_reduce ⟨m, e⟩ =
      ⟨w, dfma k 0x3d2ef35793c76730#64 (A64.rodata.get 8 (i + 0x9578#64)), r⟩ := by
    rw [show r = dfma _ _ _ from dfma_comm ..]
    exact Math64.ln_reduce h0 h1 t0 t1 t2
  have form := Math64.ln_form red
  dsimp only at form
  rw [form, show t = dfma _ _ _ from dfma_comm ..]
  exact ⟨rfl, rfl⟩

lift_program LogSpecial (A64.cfg []) Calls64.asif_m64_log_special 100

theorem log_special {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.log_special Calls64.asif_m64_log_special) := by
  refine A64.fn_of LogSpecial.prog_eq LogSpecial.checks nofun ?_
  machine_goal [u]
  unfold asif_m64_log_special
  rw [Math64.shl_one_zero]
  cases u &&& 0x7fffffffffffffff#64 == 0#64
  · cases g : u == 0x7ff0000000000000#64
    · rfl
    · rw [eq_of_beq g]
  · rfl

noncomputable abbrev exactCallees : Callees :=
  [Math64.nearest Calls64.asif_m64_nearest, Math64.ln_side Calls64.asif_m64_ln_side]

lift_program LogExact (A64.cfg [Math64.regs Calls64.asif_m64_nearest,
  Math64.regs Calls64.asif_m64_ln_side]) Calls64.asif_m64_log_exact 300

theorem log_exact {E : Env} {Ab : State → Prop} (h : ∀ d ∈ exactCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.log_exact Calls64.asif_m64_log_exact) := by
  refine A64.fn_of LogExact.prog_eq LogExact.checks (l := exactCallees) h ?_
  machine_goal [a, b, m, e, mb, eb]
  obtain ⟨hm, hb, hp⟩ := hp
  extract_lets x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 w11
  have o : x1 = dmul (b ^^^ a &&& 0x8000000000000000#64)
      (0x86f0000000000000#64 - (a &&& 0x7ff0000000000000#64)) :=
    congrArg (dmul · _) (BitVec.xor_comm ..)
  have t : x2 = Math64.exactT a b := (to_fix_a x1).trans (by rw [o]; rfl)
  have l : x3 = Math64.exactL a b := congrArg (· + a <<< 61) t
  have u : x4 = Math64.exactH a b := by
    unfold Math64.exactH
    rw [← t]
  have w : lo x5 - 0x470#32 = Math64.exactE a := congrArg (· - 0x470#32) (AsIf.Machine.lo_and ..)
  obtain ⟨p, q, r⟩ := Math64.exact_pre a b
  rw [← l, ← u, carryOut_comm] at q
  rw [← l, ← u] at p
  rw [← w] at r
  have c : x7 = Math64.exactC a b false := by
    unfold Math64.exactC
    rw [← l, ← u, ← w]
    rfl
  have d : asif_m64_nearest (x8 ++ (x4 + x3)) (lo x5 - 0x470#32) = Math64.exactC a b true := by
    unfold Math64.exactC
    rw [← l, ← u, ← w, carryOut_comm, BitVec.add_comm x3]
    rfl
  have mid : x9 = Math64.PowerRound.midM x7 := Math64.PowerRound.midM_or x7
  obtain ⟨y, z⟩ := Math64.mid_args x7
  rw [← mid] at y z
  have way := Math64.log_exact_way c (y := x10) (s := w11) y z hm hb hp
  rw [d]
  exact ⟨⟨p, r⟩, ⟨q, r⟩, way.1, way.2⟩

end AsIf.AArch64.Machine64
