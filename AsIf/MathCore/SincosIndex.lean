import AsIf.Float.Fast32
import AsIf.MathCore.Compare
import AsIf.MathCore.Reduce
import AsIf.MathCore.SincosBounds

/-!
The choice of the table index in `asif_mc_sincos_reduced`: `n` is an integer next to `64/π * h`,
and the C function reads the entries of `n` and subtracts `n*π/64`.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane Real32 Model

def indexOps : List Op := [.const 0x41a2f983#32, .mul 0 1]

theorem index_check : analyze T indexOps [(0, 51*2^154)]
    [(.sub (v 2) (.mul (v 0) (.const (val 0x41a2f983#32 * 2^11))), (0, 9*2^137))] = true := by
  decide +kernel

/-- The word `k` holds `n`, and `h` lies in the cell of `n`. -/
structure Index (h k : W) (n : Int) : Prop where
  bound : n.natAbs ≤ 16
  fin : finite k
  value : val k = n*2^149
  int : toInt k = BitVec.ofInt 32 n
  cell : In (n*turn, halfCell) (rv h)

theorem in_iff {c : Int} {r : Nat} {w : W} :
    In (c, r) (rv w) ↔ -(r:Int) ≤ val w * 2^11 - c ∧ val w * 2^11 - c ≤ r := by
  have e : rv w * unit - (c:Rat) = ((val w * 2^11 - c : Int) : Rat) := by
    unfold rv unit; push_cast; grind
  unfold In Within
  dsimp only
  rw [e, ← Rat.intCast_natCast, ← Rat.intCast_neg, Rat.intCast_le_intCast, Rat.intCast_le_intCast]

theorem cell_arith {a h n : Int} (h1 : -(9*2^145:Int) ≤ 2^19*a - 10680707*h)
    (h2 : 2^19*a - 10680707*h ≤ 9*2^145) (lo : 2*a - 2^149 ≤ 2*(n*2^149))
    (hi : 2*(n*2^149) ≤ 2*a + 2^149) (b1 : -(51*2^154:Int) ≤ h*2^11) (b2 : h*2^11 ≤ 51*2^154) :
    n.natAbs ≤ 16 ∧ -(halfCell:Int) ≤ h*2^11 - n*turn ∧ h*2^11 - n*turn ≤ halfCell := by
  have : n.natAbs ≤ 16 := by omega
  refine ⟨this, ?_, ?_⟩ <;> unfold halfCell turn <;> omega

theorem nearest_spec {h : W} (fh : finite h) (small : In (0, 51*2^154) (rv h)) :
    ∃ n : Int, Index h (nearest h) n := by
  have fin : ∀ i, finite (get [h] i) := fun i => by
    match i with
    | 0 => exact fh
    | i+1 => exact show finite (0#32 : W) by unfold finite; decide
  have a := analyze_sound index_check (ws := [h]) fin ⟨small, trivial⟩
  have fa := a.1 2
  have near := a.2 _ (List.mem_singleton.mpr rfl)
  have e : get (run indexOps [h]) 2 = fmul h 0x41a2f983#32 := rfl
  simp only [Ex.value, e, show get (run indexOps [h]) 0 = h from rfl] at near
  rw [e] at fa
  have c : val 0x41a2f983#32 * 2^11 = 10680707*2^141 := by decide +kernel
  rw [c] at near
  have small := in_iff.mp small
  generalize ha : fmul h 0x41a2f983#32 = w at *
  have near : -(9*2^145:Int) ≤ 2^19*val w - 10680707*val h ∧
      2^19*val w - 10680707*val h ≤ 9*2^145 := by
    unfold In Within rv unit at near
    push_cast at near
    constructor <;> rw [← Rat.intCast_le_intCast] <;> push_cast <;> grind
  obtain ⟨n, fk, vk, ik, lo, hi⟩ := rint_spec fa (by omega)
  have := cell_arith near.1 near.2 lo hi (by omega) (by omega)
  refine ⟨n, this.1, ?_, ?_, ?_, in_iff.mpr this.2⟩ <;> unfold nearest <;> rw [ha] <;> assumption

/-- The numbers from -16 to 16. -/
def all (f : Int → Bool) : Bool := (List.range 33).all fun i => f (i-16)

theorem all_spec {f : Int → Bool} (ok : all f = true) {n : Int} (h : n.natAbs ≤ 16) :
    f n = true := by
  have := List.all_eq_true.mp ok (n+16).toNat (List.mem_range.mpr (by omega))
  rwa [show ((n+16).toNat : Int) - 16 = n by omega] at this

/-- The table entries for the integer `k`, as the C function reads them. -/
def entries (k : W) : DF × DF :=
  let j := cond (BitVec.slt k 0#32) (-k) k
  let j := cond (BitVec.slt 32#32 j) 32#32 j
  let s : DF := ⟨at1 ASIF_SIN64_HI j, at1 ASIF_SIN64_LO j⟩
  (cond (BitVec.slt k 0#32) (negate s) s, ⟨at1 ASIF_COS64_HI j, at1 ASIF_COS64_LO j⟩)

theorem entries_check : all (fun n => entries (BitVec.ofInt 32 n) ==
    ((⟨sinHi n, sinLo n⟩, ⟨cosHi n, cosLo n⟩) : DF × DF)) = true := by decide +kernel

end AsIf.Sincos
