import AsIf.Optimizations.IoUHalf
import AsIf.Optimizations.NMS

/-!
CPU suppression with binary32 boxes and a binary64 threshold.
Check the threshold once and inspect each rounded area once, then use
the same comparison in every lane of the packed scan. A failed guard
keeps the original ordered comparison. The result lists original IDs
in their order of selection.
-/

namespace AsIf.NMS.IoU
open Fused Division Division.Promote

variable {f : Format} {nan ext c k m r d t : Nat}

/-- The denominator and numerator are already nonnegative. No per-pair
sign manipulation or magnitude test on the fast path. -/
def residual (f : Format) (w nan c k i y : Nat) :=
  gt f (fma f .nearest nan (read f (f.pack true c)) (read f y) (read f i))
    (BitVec.ofNat (w+1) y - BitVec.ofNat (w+1) (f.n*k)).toNat

theorem residual_eq (hs : f.sign = 2^w) (h : Residual.Plan f c k m r d t)
    (hn : f.inf < nan % f.sign) {i y : Nat} (hi : i < f.sign) (hy : y < f.sign)
    (safe : t ≤ y) :
    residual f w nan c k i y = gt f (divide f nan i y) c := by
  let a := BitVec.ofNat (w+1) i
  let b := BitVec.ofNat (w+1) y
  have cap : 2^(w+1) = 2*f.sign := by rw [Nat.pow_succ', hs]
  have ea : a.toNat = i := by rw [BitVec.toNat_ofNat, cap, Nat.mod_eq_of_lt (by omega)]
  have eb : b.toNat = y := by rw [BitVec.toNat_ofNat, cap, Nat.mod_eq_of_lt (by omega)]
  have ⟨sx, sy⟩ := transfer_eq hs a b (s := false) (t := false) hi hy ea eb
  have abs := BitVec.eq_of_toNat_eq (sy.trans eb.symm)
  have ok := Residual.guarded hs h hn hn a b (by rw [sy]; exact safe)
  rw [sx, abs, ea, eb] at ok
  exact ok

theorem guarded (hs : f.sign = 2^w) (h : Residual.Plan f c k m r d t)
    (hn : f.inf < nan % f.sign) {a b : Box f}
    (ha : t ≤ area nan a ∧ area nan a < f.inf) (hb : t ≤ area nan b ∧ area nan b < f.inf) :
    residual f w nan c k (inter nan a b) (denominator nan a b) =
      gt f (divide f nan (inter nan a b) (denominator nan a b)) c := by
  have ⟨_, _, _⟩ := bounds hn ha.2 hb.2
  have := f.room
  exact residual_eq hs h hn (by omega) (by omega) (by omega)

abbrev Rect := Box F

def field (c : Nat) := c / F.n
def shiftBy (c : Nat) := 151 - field c
def cutoff (c : Nat) := F.n * (shiftBy c + 1)
def eligible (c : Nat) := 25 ≤ field c ∧ field c ≤ 151

theorem plan (hc : F.n ≤ c) (hf : c < F.inf) (ok : eligible c) :
    Residual.Plan F c (shiftBy c) (F.n*151 + c%F.n)
      (F.n*(127+shiftBy c)) (F.n*(127-shiftBy c)) (cutoff c) := by
  have eq : shiftBy c + AsIf.Dyadic.shift F.n c = F.q+1 := by
    change shiftBy c + (field c - 1) = 150
    unfold shiftBy
    unfold eligible at ok
    omega
  have le : shiftBy c ≤ 127-1 := by unfold shiftBy; unfold eligible at ok; omega
  have h := Residual.make Residual.single hc hf eq le (Nat.le_refl _) le
  have mant : AsIf.Dyadic.mant F.n c = F.n + c%F.n := by
    rw [AsIf.Dyadic.mant, ite_eq_right (Nat.ne_of_gt (Nat.div_pos hc F.nt))]
  rw [mant, ← Nat.add_assoc, ← Nat.mul_succ] at h
  exact h

def original (nan ext : Nat) (u : Wide) (a b : Rect) :=
  gt G (Odd.widen single.toExtension ext
    (divide F nan (inter nan a b) (denominator nan a b))) u.toNat

def fast (nan c : Nat) (a b : Rect) :=
  if c = 0x3f000000 then fused F nan 0x40400000 (inter nan a b) (total nan a b)
  else residual F 31 nan c (shiftBy c) (inter nan a b) (denominator nan a b)

def limit (c : Nat) := if c = 0x3f000000 then 0 else cutoff c

def safe (nan c : Nat) (a : Rect) :=
  decide (limit c ≤ area nan a ∧ area nan a < F.inf)

theorem fast_eq (hn : F.inf < nan % F.sign) (bn : nan < 2*F.sign)
    (he : G.inf < ext % G.sign) {u : Wide} (ok : accept u = true)
    (eq : (floor32 u).toNat = c) (range : eligible c) {a b : Rect}
    (ha : safe nan c a = true) (hb : safe nan c b = true) :
    fast nan c a b = original nan ext u a b := by
  have hu := (accepted u).mp ok
  have floor := (cut_eq u ok).1
  have cut := eq.symm.trans floor
  have bounds := between hu
  rw [original, floor_gt float_double hu he (divide_bound bn ..), ← cut, fast]
  rw [safe, decide_eq_true_eq, limit] at ha hb
  split
  · rename_i half
    rw [half]
    exact half32 hn ha.2 hb.2
  · rename_i ne
    rw [ite_eq_right ne] at ha hb
    have h := plan (c := c) (by rw [cut]; exact bounds.1) (by rw [cut]; exact bounds.2.1) range
    exact guarded (w := 31) (by decide) h hn ha hb

/-- Common preconditions for a complete call; no pair iteration. -/
def ready (nan : Nat) (u : Wide) (boxes : Nat → Rect) (ids : List Nat) :=
  let c := (floor32 u).toNat
  accept u && decide (25 ≤ field c ∧ field c ≤ 151) && ids.all (fun i => safe nan c (boxes i))

def run (nan ext : Nat) (u : Wide) (boxes : Nat → Rect) (order : Nat → Nat)
    (n : Nat) (reverse : Bool) :=
  let ids := (List.range n).map order
  if ready nan u boxes ids then
    let test := fun i j => fast nan (floor32 u).toNat (boxes i) (boxes j)
    if reverse then backwards 16 test ids [] else packed test order 0 n (fun _ => 0#16)
  else scalar (fun i j => original nan ext u (boxes i) (boxes j)) ids (fun _ => false)

/-- Every threshold word and every set of coordinate words. `order`
can include ties in any stable order, and has arbitrary padding. -/
theorem verified (hn : F.inf < nan % F.sign) (bn : nan < 2*F.sign)
    (he : G.inf < ext % G.sign) (u : Wide) (boxes : Nat → Rect)
    (order : Nat → Nat) (n : Nat) (reverse : Bool) :
    run nan ext u boxes order n reverse =
      scalar (fun i j => original nan ext u (boxes i) (boxes j))
        ((List.range n).map order) (fun _ => false) := by
  simp only [run, ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  split
  · rename_i ok
    have hit (i) (hi : i ∈ (List.range n).map order)
        (j) (hj : j ∈ (List.range n).map order) :=
      fast_eq hn bn he ok.1.1 rfl ok.1.2 (ok.2 i hi) (ok.2 j hj)
    split
    · exact backwards_correct (by decide) _ _ _ hit
    · apply NMS.correct (by decide)
      intro i j lt hi
      exact hit _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
        _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hi, rfl⟩)
  · rfl

theorem seven_tenths :
    let u := 0x3fe6666666666666#64
    let c := (floor32 u).toNat
    accept u = true ∧ c = 0x3f333333 ∧ shiftBy c = 25 ∧ limit c = 0x0d000000 := by
  decide +kernel

private def origin (x y : Word) : Rect :=
  ⟨⟨⟨0, by decide⟩, x.toFin⟩, ⟨⟨0, by decide⟩, y.toFin⟩⟩

section Counterexamples
open Grid
local notation "N" => (0x7fc00000 : Nat)
local notation "E" => (0x7ff8000000000000 : Nat)
local notation "T" => (0x3fe6666666666666#64)

/-- A rounded 3I loses a strict hit even on boxes with a common corner. -/
theorem half_boxes :
    let a := origin 0x3f800003 0x3f800000
    let b := origin 0x3f800003 0x3fffffff
    inter N a b = 0x3f800003 ∧ total N a b = 0x40400004 ∧
    original N E 0x3fe0000000000000 a b = true ∧
    mul F N 0x40400000 (inter N a b) = total N a b := by decide +kernel

/-- Rounding the subtraction is observable even with an exact threshold
midpoint 23488103 / 2^25. Here using exact S-I would lose a strict hit. -/
theorem round_denominator :
    let a := origin 0x3fc00026 0x3f800000
    let b := origin 0x3fc00025 0x3fb6db6d
    let i := value F.n (inter N a b)
    let s := value F.n (total N a b)
    inter N a b = 0x3fc00025 ∧ total N a b = 0x406924bf ∧
    denominator N a b = 0x400924ac ∧ original N E T a b = true ∧
    i*2^25 < (s-i)*23488103 := by decide +kernel

/-- Testing the real inequality for 7/10 can give a false positive. -/
theorem rational_seven :
    let a := origin 0x3f800001 0x3f800000
    let b := origin 0x3f800001 0x3fb6db6e
    inter N a b = 0x3f800001 ∧ total N a b = 0x401b6db8 ∧
    original N E T a b = false ∧
    7*value F.n (total N a b) < 17*value F.n (inter N a b) := by decide +kernel

end Counterexamples
end AsIf.NMS.IoU
