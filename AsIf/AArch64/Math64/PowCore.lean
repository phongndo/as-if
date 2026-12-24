import AsIf.Machine.ArithTables
import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.PowCore
import AsIf.AArch64.Math64.Exp
import AsIf.AArch64.Math64.Round

/-! The logarithm and the exponential of `pow` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program PowLn (A64.cfg []) Calls64.asif_m64_pow_ln 200

theorem pow_ln {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.pow_ln Calls64.asif_m64_pow_ln) := by
  refine A64.fn_of PowLn.prog_eq PowLn.checks nofun ?_
  machine_goal [m, e]
  obtain ⟨h0, h1⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 := hp
  have row := Math64.ln_row h0 h1
  generalize hi : (m - 0x10000000000000#64) >>> 45 = i at row
  have b0 : A64.rodata.Has 8 (i * 24#64 + 0x9568#64) :=
    A64.lnCellsTable.has i 0#32 (by word_nat) row
  have t0 : A64.rodata.get 8 (i * 24#64 + 0x9568#64) = _ :=
    A64.lnCellsTable.read i 0#32 (by word_nat) row
  have b1 : A64.rodata.Has 8 (i * 24#64 + 0x9570#64) :=
    A64.lnCellsTable.has i 1#32 (by word_nat) row
  have t1 : A64.rodata.get 8 (i * 24#64 + 0x9570#64) = _ :=
    A64.lnCellsTable.read i 1#32 (by word_nat) row
  have b2 : A64.rodata.Has 8 (i * 24#64 + 0x9578#64) :=
    A64.lnCellsTable.has i 2#32 (by word_nat) row
  have t2 : A64.rodata.get 8 (i * 24#64 + 0x9578#64) = _ :=
    A64.lnCellsTable.read i 2#32 (by word_nat) row
  subst hi
  extract_lets i r l c g k w h d t low hi
  refine ⟨b0, b1, b2, ?_⟩
  have red := Math64.ln_reduce (e := e) h0 h1 t0 t1 t2
  dsimp only at red
  rw [dfma_comm (_ + 0x3fe0000000000000#64)] at red
  replace red : asif_m64_ln_reduce ⟨m, e⟩ = ⟨w, _, r⟩ := red
  rw [Math64.pow_ln_form red]
  clear red t0 t1 t2 b0 b1 b2 row h0 h1
  subst hi low t d h c g l
  generalize dfma k _ (_ : W64) = v
  clear_value r w
  simp only [machine_float, and_self]

abbrev powExpCallees : Callees := [Math64.exp_core Calls64.asif_m64_exp_core,
  Math64.dd_code Calls64.asif_m64_dd_code, Math64.dd_near Calls64.asif_m64_dd_near]
lift_program PowExp (A64.cfg powExpCallees) Calls64.asif_m64_pow_exp 200

theorem pow_exp_from {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powExpCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.pow_exp Calls64.asif_m64_pow_exp) := by
  refine A64.fn_of PowExp.prog_eq PowExp.checks h ?_
  clear h
  machine_goal [a, b]
  obtain ⟨ha, hb⟩ := hp
  obtain ⟨cut, fin⟩ := Math64.pow_exp_steps ha hb
  have i := cut.i32.2
  have index : lo ((Un.d2iA 32).eval (drint (dmul a 0x40671547652b82fe#64)) &&& 127#64) =
      d2i32 (drint (dmul a 0x40671547652b82fe#64)) &&& 127#32 := by
    rw [i, Machine.lo_and, Machine.lo_up]
    rfl
  dsimp only
  rw [index, i, Machine.lo_up, Math64.pow_exp_form]
  have f := fin (d2i32 (drint (dmul a 0x40671547652b82fe#64)) &&& 127#32)
  refine ⟨Math64.and_127 _, ?_⟩
  rw [Math64.cmn_gt]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Math64.of_not_true h, Bool.cond_false, BitVec.add_comm (up _ <<< 52)]
    exact ⟨⟨f.hi, f.lo⟩, rfl, rfl, BitVec.isLt _⟩
  · rw [Math64.of_not_false h, Bool.cond_true]
    exact ⟨⟨f.hi, f.lo, Math64.sar_7 _⟩, rfl, rfl, BitVec.isLt _⟩

theorem pow_exp {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.pow_exp Calls64.asif_m64_pow_exp) :=
  pow_exp_from (Math64.all_three exp_core dd_code dd_near)

end AsIf.AArch64.Machine64
