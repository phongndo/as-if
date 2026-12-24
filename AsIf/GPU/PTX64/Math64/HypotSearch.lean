import AsIf.GPU.PTX64.Loop
import AsIf.GPU.PTX64.Math64.Bisect
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.Hypot
import AsIf.Machine.Math64.Rsqrt

/-!
**The PTX text of `asif_m64_hypot_search` computes the Lean definition**, for all arguments. The
mathematics of the loop is in `AsIf/Machine/Math64/Bisect.lean`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.Machine.Bisect

-- The shift, whether the rest is zero, the counter, the bit and the root.
ptx_lift_loops asif_m64_hypot_search [(0xf, {
    vars := [(133, .word, 32), (134, .word, 1), (192, .word, 64), (196, .word, 64),
      (200, .word, 64)]
    regs := [(64, .node 64), (132, .node 0), (136, .node 2), (475, .node 65)] })]

namespace HypotSearch

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [l, h, r, g], [s, z, n, b, y] => s = up (lo g) ∧ z = bit64 (r == 0#64) ∧
    Going (fun y => asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) y b n
  | _, _ => False

def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 2 0).toNat

/-- The two comparisons of the PTX code. -/
theorem less_eq (t l h : W64) :
    (mulhu t t == h && BitVec.ult (t * t) l || BitVec.ult (mulhu t t) h) =
      Math64.Hypot.below t l h := Bisect.below_words _ _ _

/-- The next number, if the square is not less. -/
theorem next {l h r g y b t : W64} (o : t = Math64.Hypot.odd (y + b) g)
    (e : Math64.Hypot.below t l h = false) :
    (bif t * t == l && mulhu t t == h then
        bif bit64 (r == 0#64) == 0#64 then b + y else bif b + y &&& 1#64 == 0#64 then b + y else y
      else y) = cond (asif_m64_hypot_above ⟨h ++ l, r, g⟩ (y + b) != 0) (y + b) y := by
  rw [Math64.Hypot.above_eq, ← o, e, Bool.false_or, beq_bit, BitVec.add_comm b y]
  unfold Math64.Hypot.same Math64.Hypot.even bne
  rw [Bool.and_comm (t * t == l)]
  generalize (mulhu t t == h && t * t == l) = a
  generalize (r == 0#64) = c
  generalize (y + b &&& 1#64 == 0#64) = d
  cases a <;> cases c <;> cases d <;> rfl

end HypotSearch

attribute [local irreducible] asif_m64_hypot_search in
theorem hypotSearch {W : World} :
    Fulfils W Lib.asif_m64_hypot_search Specs.asif_m64_hypot_search := by
  ptx_start_loops asif_m64_hypot_search [] HypotSearch.Inv HypotSearch.left
  · machine_goal [l, h, r, g]
    exact ⟨rfl, rfl, going_first _⟩
  loop_pieces
  machine_goal [l, h, r, g] [s, z, n, b, y]
  have hg : g.toNat ≤ 1 := hp
  obtain ⟨rfl, rfl, i⟩ := inv
  have eg : up (lo g) = g := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_up, lo_toNat]
    omega
  rw [eg]
  intro x1
  have o : x1 = Math64.Hypot.odd (y + b) g := by
    rw [show x1 = _ from Bisect.shl_word (by omega), Math64.Rsqrt.odd_below, BitVec.add_comm b y]
    rfl
  rw [HypotSearch.less_eq]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have e : b + y = cond (asif_m64_hypot_above ⟨h ++ l, r, g⟩ (y + b) != 0) (y + b) y := by
      rw [Math64.Hypot.above_eq, ← o, h1, Bool.true_or, Bool.cond_true, BitVec.add_comm]
    refine ⟨fun k => (Bisect.last i k e).trans (Math64.Hypot.search_done _), fun k => ?_⟩
    have k := Bisect.step i k e
    exact ⟨⟨rfl, rfl, k.1⟩, k.2⟩
  · have e := HypotSearch.next (r := r) o h1
    refine ⟨fun k => (Bisect.last i k e).trans (Math64.Hypot.search_done _), fun k => ?_⟩
    have k := Bisect.step i k e
    exact ⟨⟨rfl, rfl, k.1⟩, k.2⟩

end AsIf.GPU.PTX64.Machine64
