import AsIf.Machine.Lines.UniformPulse
import AsIf.Optimizations.LineShift

/-!
A two-color certificate for schedules of a reflected uniform filter.
The source and the output are overlapping views one row apart. Both
loops compute the same deterministic word function on any one line.
-/

namespace AsIf.Machine.Lines.UniformPulse

open AsIf.Math64 AsIf.Optimizations.LineBatch UniformLine AsIf.Observation.Carry

variable {size length before after : Nat} {A : Steps W64}

def color (b : Bool) (_ : Fin length) : W := if b then 0x3f800000#32 else 0#32

theorem distinguish (hl : 0 < length) (a b : Bool)
    (eq : color (length := length) a = color b) : a = b := by
  have same := congrFun eq ⟨0,hl⟩
  cases a <;> cases b <;> first | rfl | simp [color] at same

variable (D : Doubles A) (width : Nat) (hs : size = before + after + 1)
  (hl : 0 < length) (short : size ≤ 7) (out out' : Int → W64) (value : W64)

include D short

theorem fixed32 (b : Bool) :
    (uniform A width hs hl out out').onWords f2d d2f .reflect value (color b) =
      color b :=
  constant32 D width hs hl short out out' value (if b then 0x3f800000#32 else 0#32)
    (by cases b <;> simp)

/-- The two output images on one chosen input agree exactly when the
two complete memory functions agree. This tests a change of schedule,
under the stated loop semantics. It cannot validate a different filter. -/
theorem one_image32 (pad : W)
    (single grouped tail : Nat → Nat → Int → W64)
    {into from_ : Nat → List (Nat × Nat)}
    (inside : ∀ j, Once length width (into j)) (outside : ∀ j, Once length width (from_ j))
    {ns ms : List Nat} (total : ns.sum = ms.sum) :
    let K := uniform A width hs hl out out'
    let d := Shift.layout length
    let arrays := d.arrays pad
    let u := turns (fun t => lineTurn arrays f2d d2f .reflect value K (single t)) 0 ns 0
    let v := turns (fun t => groupTurn arrays f2d d2f .reflect value K
        (grouped t) (tail t) into from_) 0 ms 0
    let s := Shift.paint color (certificate (Shift.restart ns))
    Shift.output ns.sum (v s) = Shift.output ns.sum (u s) ↔ v = u := by
  intro K d arrays u v s
  exact Shift.one_image
    (d.scalar_snapshot pad f2d d2f .reflect value K hl single)
    (d.grouped_snapshot pad f2d d2f .reflect value K hl grouped tail inside outside)
    (fixed32 D width hs hl short out out' value) (distinguish hl) total

end AsIf.Machine.Lines.UniformPulse
