import AsIf.Machine.ArithTables
import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.PowCore
import AsIf.X86.Math64.Exp
import AsIf.X86.Math64.Round

/-! The logarithm and the exponential of `pow` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program PowLn (X64.cfg []) Calls64.asif_m64_pow_ln 200

theorem pow_ln {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.pow_ln Calls64.asif_m64_pow_ln) := by
  refine X64.fn_of PowLn.prog_eq PowLn.checks nofun ?_
  machine_goal [m, e]
  obtain ⟨h0, h1⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 := hp
  have row := Math64.ln_row h0 h1
  generalize hi : (m - 0x10000000000000#64) >>> 45 = i at row
  have b0 : X64.rodata.Has 8 (i * 24#64 + 0x9cb0#64) :=
    X64.lnCellsTable.has i 0#32 (by word_nat) row
  have t0 : X64.rodata.get 8 (i * 24#64 + 0x9cb0#64) = _ :=
    X64.lnCellsTable.read i 0#32 (by word_nat) row
  have b1 : X64.rodata.Has 8 (i * 24#64 + 0x9cb8#64) :=
    X64.lnCellsTable.has i 1#32 (by word_nat) row
  have t1 : X64.rodata.get 8 (i * 24#64 + 0x9cb8#64) = _ :=
    X64.lnCellsTable.read i 1#32 (by word_nat) row
  have b2 : X64.rodata.Has 8 (i * 24#64 + 0x9cc0#64) :=
    X64.lnCellsTable.has i 2#32 (by word_nat) row
  have t2 : X64.rodata.get 8 (i * 24#64 + 0x9cc0#64) = _ :=
    X64.lnCellsTable.read i 2#32 (by word_nat) row
  subst hi
  extract_lets i k r w l g c h d t low hi
  refine ⟨b0, b1, b2, ?_⟩
  have red : asif_m64_ln_reduce ⟨m, e⟩ = ⟨w, _, r⟩ := Math64.ln_reduce h0 h1 t0 t1 t2
  rw [Math64.pow_ln_form red]
  clear red t0 t1 t2 b0 b1 b2 row h0 h1
  subst hi low t d h c g l
  generalize dfma k _ (_ : W64) = v
  clear_value r w
  simp only [machine_float, and_self]

abbrev powExpCallees : Callees := [Math64.exp_core Calls64.asif_m64_exp_core,
  Math64.dd_code Calls64.asif_m64_dd_code, Math64.dd_near Calls64.asif_m64_dd_near]
lift_program PowExp (X64.cfg powExpCallees) Calls64.asif_m64_pow_exp 200

theorem pow_exp_from {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powExpCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.pow_exp Calls64.asif_m64_pow_exp) := by
  refine X64.fn_of PowExp.prog_eq PowExp.checks h ?_
  clear h
  machine_goal [a, b]
  obtain ⟨ha, hb⟩ := hp
  obtain ⟨cut, fin⟩ := Math64.pow_exp_steps ha hb
  have i := cut.i32.1
  have index : lo ((Un.d2iX 32).eval (drint (dmul a 0x40671547652b82fe#64)) &&& 127#64) =
      d2i32 (drint (dmul a 0x40671547652b82fe#64)) &&& 127#32 := by
    rw [i, Machine.lo_and, Machine.lo_up]
    rfl
  dsimp only
  rw [index, i, Machine.lo_up, Math64.pow_exp_form]
  have f := fin (d2i32 (drint (dmul a 0x40671547652b82fe#64)) &&& 127#32)
  refine ⟨Math64.and_127 _, ?_⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Bool.cond_true]
    exact ⟨⟨f.hi, f.lo, Math64.sar_7 _⟩, rfl, rfl, BitVec.isLt _⟩
  · rw [h, Bool.cond_false]
    exact ⟨⟨f.hi, f.lo⟩, rfl, rfl, BitVec.isLt _⟩

theorem pow_exp {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.pow_exp Calls64.asif_m64_pow_exp) :=
  pow_exp_from (Math64.all_three exp_core dd_code dd_near)

end AsIf.X86.Machine64
