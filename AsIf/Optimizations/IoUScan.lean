import AsIf.Optimizations.IoUCheck
import AsIf.Optimizations.NMSPanel

/-!
The arithmetic controls in the CPU experiment and the loops that consume
their masks. `order` supplies the IDs returned by stable descending sort.
Storage in the reverse scan holds rectangles, separately from the IDs.
-/

namespace AsIf.NMS.IoU
open Grid Division Division.Promote

variable {f : Format} {nan ext c r : Nat}

/-- Doubling by an addition has the same strict comparison as a
quotient test against 1/2. The denominator may be +∞ or +0. -/
theorem twice (power : Power f 1 c r) (hn : f.inf < nan % f.sign)
    {i y : Nat} (hi : i < f.inf) (hy : y ≤ f.inf) :
    gt f (Sum.add f nan i i) y = gt f (divide f nan i y) c := by
  have ix := Nat.lt_trans hi f.room
  have iy := Nat.lt_of_le_of_lt hy f.room
  have eq : scale f 1 r nan (f.pack false i) = Sum.add f nan i i := by
    rw [scale, ite_eq_right (by decide), mul_pack false hi power.fits, power.reciprocal,
      sum_pos hi hi, Nat.pow_one, ← Nat.mul_assoc, Nat.mul_comm _ (2^f.q),
      Sum.rescale _ _ (Nat.pow_pos (by decide)), Nat.mul_two]
    rfl
  change _ = gt f (divide f nan (f.pack false i) (f.pack false y)) c
  rw [← eq, scale_valid power false ix iy hn,
    Division.source power.normal power.finite hn false false ix iy]
  simp only [Bool.false_xor, power_gt power]

inductive Policy where
  | promote | floor | double | fused

inductive Schedule where
  | scalar | forward | reverse

def allowed (nan : Nat) (u : Wide) (boxes : Nat → Rect) (ids : List Nat) : Policy → Bool
  | .promote => true
  | .floor => accept u
  | .double | .fused => ready nan u boxes ids

def compare (nan ext : Nat) (u : Wide) (a b : Rect) : Policy → Bool
  | .promote => original nan ext u a b
  | .floor => gt F (divide F nan (inter nan a b) (denominator nan a b)) (floor32 u).toNat
  | .double =>
    if (floor32 u).toNat = 0x3f000000 then
      gt F (Sum.add F nan (inter nan a b) (inter nan a b)) (denominator nan a b)
    else fast nan (floor32 u).toNat a b
  | .fused => fast nan (floor32 u).toNat a b

theorem compare_eq (hn : F.inf < nan % F.sign) (bn : nan < 2*F.sign)
    (he : G.inf < ext % G.sign) {u : Wide} {boxes : Nat → Rect} {ids : List Nat}
    {policy : Policy} (ok : allowed nan u boxes ids policy = true)
    (i : Nat) (hi : i ∈ ids) (j : Nat) (hj : j ∈ ids) :
    compare nan ext u (boxes i) (boxes j) policy = original nan ext u (boxes i) (boxes j) := by
  have floor (accepts : accept u = true) :
      gt F (divide F nan (inter nan (boxes i) (boxes j)) (denominator nan (boxes i) (boxes j)))
          (floor32 u).toNat = original nan ext u (boxes i) (boxes j) := by
    rw [original, floor_gt float_double ((accepted _).mp accepts) he (divide_bound bn ..),
      (cut_eq _ accepts).1]
  cases policy with
  | promote => rfl
  | floor => exact floor ok
  | fused =>
    simp only [allowed, ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    exact fast_eq hn bn he ok.1.1 rfl ok.1.2 (ok.2 i hi) (ok.2 j hj)
  | double =>
    simp only [allowed, ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    rw [compare]
    split
    · rename_i half
      have fin (k) (hk : k ∈ ids) := (decide_eq_true_eq.mp (ok.2 k hk)).2
      have ⟨_, _, hy⟩ := bounds hn (fin i hi) (fin j hj)
      have hx := (correlated hn (fin i hi) (fin j hj)).1
      have power : Power F 1 (floor32 u).toNat 0x40000000 := by
        rw [half]
        constructor <;> decide
      exact (twice power hn hx hy).trans (floor ok.1.1)
    · exact fast_eq hn bn he ok.1.1 rfl ok.1.2 (ok.2 i hi) (ok.2 j hj)

def scan (nan ext : Nat) (u : Wide) (boxes : Nat → Rect) (order : Nat → Nat)
    (n : Nat) (schedule : Schedule) (policy : Policy) :=
  let ids := (List.range n).map order
  if allowed nan u boxes ids policy then
    let test := fun a b => compare nan ext u a b policy
    match schedule with
    | .scalar => scalar (fun i j => test (boxes i) (boxes j)) ids (fun _ => false)
    | .forward => Panel.forward (fun i j => test (boxes i) (boxes j)) order 16 n
    | .reverse => Panel.reverse order boxes test 16 n
  else scalar (fun i j => original nan ext u (boxes i) (boxes j)) ids (fun _ => false)

/-- All three schedules times all four policies, with the same observable:
the ordered sequence of original IDs. Includes setup and fallback. -/
theorem scan_correct (hn : F.inf < nan % F.sign) (bn : nan < 2*F.sign)
    (he : G.inf < ext % G.sign) (u : Wide) (boxes : Nat → Rect)
    (order : Nat → Nat) (n : Nat) (schedule : Schedule) (policy : Policy) :
    scan nan ext u boxes order n schedule policy =
      scalar (fun i j => original nan ext u (boxes i) (boxes j))
        ((List.range n).map order) (fun _ => false) := by
  simp only [scan]
  split
  · rename_i ok
    have eq := compare_eq hn bn he ok
    cases schedule with
    | forward =>
      rw [Panel.forward_eq _ _ (by decide)]
      apply NMS.correct (by decide)
      intro i j lt hi
      exact eq _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
        _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hi, rfl⟩)
    | reverse =>
      rw [Panel.reverse_eq]
      exact backwards_correct (by decide) _ _ _ eq
    | scalar =>
      rw [← backwards_correct (w := 16) (by decide) _ _ _ eq]
      exact (backwards_correct (by decide) _ _ _ (fun _ _ _ _ => rfl)).symm
  · rfl

end AsIf.NMS.IoU
