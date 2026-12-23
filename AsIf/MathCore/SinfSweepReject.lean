import AsIf.MathCore.SinfB74

/-!
Each check behind `sinf_correct` and `cosf_correct` from `π/4` on fails on a planted error: a missing exception of either sign,
wrong steps of the lattice, a box that is too large, a wrong word, and the C code without its table.
-/

namespace AsIf.Sinf.Reject
open AsIf.Sinf
open AsIf.Tanf (cellR)

set_option maxRecDepth 100000
set_option Elab.async false

def without (l : List Nat) (X : Nat) : List Nat := l.filter fun Y => !Nat.beq X Y

/-- The arc as it is checked. -/
theorem arc_ok : arcF 75 5120 20480 1113 36917 7 7 5 S75.sS S75.sC = true := by decide +kernel

/-- A sine exception left out: once the angle is that of `X`, once that of `-X`. -/
theorem arc_sin : arcF 75 5120 20480 1113 36917 7 7 5 (without S75.sS 10151754) S75.sC = false ∧
    arcF 75 5120 20480 1113 36917 7 7 5 (without S75.sS 8836985) S75.sC = false := by decide +kernel

theorem arc_cos : arcF 75 5120 20480 1113 36917 7 7 5 S75.sS (without S75.sC 10008696) = false ∧
    arcF 75 5120 20480 1113 36917 7 7 5 S75.sS (without S75.sC 13560872) = false := by decide +kernel

/-- Steps that do not generate the lattice leave inputs out. -/
theorem arc_steps : arcF 75 5120 20480 1114 36917 7 7 5 S75.sS S75.sC = false ∧
    arcF 75 5120 20480 1113 36918 7 7 5 S75.sS S75.sC = false := by decide +kernel

theorem tail_steps : tailF 75 false 10 555981 296450 S75.sS S75.sC = false ∧
    tailF 75 true 10 555982 296449 S75.sS S75.sC = false := by
  decide +kernel

/-- A box whose angles do not fit the lanes, and a scale that is too large. -/
theorem arc_box : arcF 75 5120 20480 1113 36917 8 7 5 S75.sS S75.sC = false ∧
    arcF 75 5120 20480 1113 36917 7 7 12 S75.sS S75.sC = false := by
  decide +kernel

/-- Angles next to a multiple of `π/2` are not accepted by the waves. -/
theorem wave_ends : both (2^300-1) (fun _ _ => true) = false ∧ both (Tanf.P-2^300+1) (fun _ _ => true) = false := by
  decide +kernel

/-- The exact value of an exception refuses the next and the previous word, the other sign, and the other function. -/
theorem word_next : (S75.sS.take 6).all (fun X => runOk false 75 X && exactR false 75 X fun neg Y =>
    runR false (BitVec.ofNat 32 (Tanf.codeOf 75 X)) fun p =>
      !cellR neg (Nat.shiftRight Y 10) (p + 2^(p.natAbs.log2-23)) &&
      !cellR neg (Nat.shiftRight Y 10) (p - 2^(p.natAbs.log2-23)) &&
      !cellR (!neg) (Nat.shiftRight Y 10) p && !cellR neg (Nat.shiftRight Y 10) (-p)) = true := by decide +kernel

theorem word_other : (S75.sS.take 6).all (fun X => !exactR false 75 X fun neg Y =>
    runR true (BitVec.ofNat 32 (Tanf.codeOf 75 X)) (cellR neg (Nat.shiftRight Y 10))) = true := by decide +kernel

/-- Without the tables, the C code is wrong: the check of single inputs refuses entries of both tables. -/
theorem table_needed : ((keys false).filter fun n => Nat.ble 0x3f800000 n && runOk false (n/2^23-115) (n%2^23+2^23)) = [] ∧
    ((keys true).filter fun n => Nat.ble 0x3f800000 n && runOk true (n/2^23-115) (n%2^23+2^23)) = [] := by decide +kernel

end AsIf.Sinf.Reject
