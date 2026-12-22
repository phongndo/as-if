import AsIf.MathCore.Exp2Core
import AsIf.MathCore.Reduce

/-! The C definition of the core of `exp2f` computes the registers of `Exp2.program`. -/

namespace AsIf.Exp2
open MathCore Program EFT.Lane

def cell (x : W) : W := toInt (rintf (fmul x 0x42800000#32)) &&& 63#32

def rest (x : W) : W := fmaf (rintf (fmul x 0x42800000#32)) (fneg 0x3c800000#32) x

/-- All registers for a reduced argument and a table index. -/
def registers (r j : W) : List W := run program [r, at1 ASIF_EXP2_HI j, at1 ASIF_EXP2_LO j]

theorem core_eq (x : W) : asif_exp2_df_core x =
    (⟨get (registers (rest x) (cell x)) 83, get (registers (rest x) (cell x)) 85⟩,
      (toInt (rintf (fmul x 0x42800000#32)) - cell x).sshiftRight 6) := by
  unfold asif_exp2_df_core
  dsimp only
  rw [show toInt (rintf (fmul x 0x42800000#32)) &&& 63#32 = cell x from rfl,
    show fmaf (rintf (fmul x 0x42800000#32)) (fneg 0x3c800000#32) x = rest x from rfl]
  generalize (toInt (rintf (fmul x 0x42800000#32)) - cell x).sshiftRight 6 = k
  generalize cell x = j
  generalize rest x = r
  unfold registers
  generalize at1 ASIF_EXP2_HI j = hi
  generalize at1 ASIF_EXP2_LO j = lo
  have h := steps_run (p := program) (l := [r, hi, lo]) (by rw [show [r, hi, lo].length = 3 from rfl]; decide)
  have old (i : Nat) (lt : i < 3) : get [r, hi, lo] i = get (run program [r, hi, lo]) i :=
    (get_run program (l := [r, hi, lo]) lt).symm
  have h0 : r = get (run program [r, hi, lo]) 0 := old 0 (by decide)
  have h1 : hi = get (run program [r, hi, lo]) 1 := old 1 (by decide)
  have h2 : lo = get (run program [r, hi, lo]) 2 := old 2 (by decide)
  have c := consts_run (p := program) (l := [r, hi, lo])
  rw [show [r, hi, lo].length = 3 from rfl] at h c
  clear old
  generalize run program [r, hi, lo] = R at *
  subst h0 h1 h2
  simp only [program, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_mul_f, asif_df_add_f, asif_df_fast2sum,
    asif_df_2prod, h]

end AsIf.Exp2
