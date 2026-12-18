import AsIf.Optimizations.RootFMA

/-!
The ordinary nearest-even implementation, expressed with width-bounded
integer operations, a rounded subtraction for `>`, and an FMA. Use an
unsigned compare after adding the sign mask (flipping the sign bit)
for the `>` residual. Arguments and intermediate values are lane-local.
-/

namespace AsIf.RootFMA
open Fused

def adjacent (f : Format) (gt : Bool) (y : BitVec w) : BitVec w :=
  if gt then
    let last := BitVec.ofNat w f.last
    let a := y+1
    if a ≤ last then a else last
  else (if y.slt 0 then 0 else y) - 1

def lane (f : Format) (gt : Bool) (x y nan : BitVec w) : Bool :=
  let a := adjacent f gt y
  let c := operand f nan.toNat gt x.toNat
  let d := BitVec.ofNat w (fma f .nearest nan.toNat (read f a.toNat) (read f y.toNat) c)
  let d' := if gt then d + BitVec.ofNat w f.sign else d
  valid f x.toNat && d'.ule (BitVec.ofNat w f.inf)

theorem adjacent_eq {f : Format} (hw : 2^w = 2*f.sign) (gt : Bool) (y : BitVec w) :
    (adjacent f gt y).toNat = neighbor f gt y.toNat := by
  have := f.room
  have := f.pos
  have := f.endpoint
  have pos : 0 < w := by
    cases w
    · simp only [Nat.pow_zero] at hw; omega
    · omega
  have one : (1 : BitVec w).toNat = 1 := BitVec.toNat_one pos
  have hy := y.isLt
  cases gt
  · have signed : y.slt 0 = true ↔ f.sign ≤ y.toNat := by
      change y.slt 0#w = true ↔ _
      rw [BitVec.slt_zero_iff_msb_cond, BitVec.msb_eq_true_iff_two_mul_ge]
      omega
    change ((if y.slt 0 then 0 else y) - (1 : BitVec w)).toNat = previous f y.toNat
    simp only [signed, previous]
    by_cases a : f.sign ≤ y.toNat
    · rw [ite_eq_left a, ite_eq_right (by omega),
        BitVec.toNat_sub_of_lt (by rw [BitVec.lt_def, one]; simp), one, hw]
      simp
    rw [ite_eq_right a]
    by_cases b : 0 < y.toNat
    · rw [ite_eq_left ⟨b, by omega⟩,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, one]; omega), one]
    · rw [ite_eq_right (by omega),
        BitVec.toNat_sub_of_lt (by rw [BitVec.lt_def, one]; omega), one, hw]
      omega
  · have next : (y + 1).toNat =
        if y.toNat + 1 = 2*f.sign then 0 else y.toNat + 1 := by
      rw [BitVec.toNat_add, one, hw]
      split
      next h => rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have bound : (BitVec.ofNat w f.last).toNat = f.last :=
      Nat.mod_eq_of_lt (by omega)
    simp only [adjacent, neighbor, following, ↓reduceIte, BitVec.le_def, bound]
    split <;> rw [next] at * <;> first | omega | rw [bound]; omega

theorem inspect_bits {f : Format} (hw : 2^w = 2*f.sign) (gt : Bool)
    {r : Nat} (hr : r < 2*f.sign) :
    (if gt then BitVec.ofNat w r + BitVec.ofNat w f.sign else BitVec.ofNat w r).ule
      (BitVec.ofNat w f.inf) = (inspect f .nearest r == some gt) := by
  have := f.room
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ule_iff_toNat_le, beq_iff_eq]
  have r' : (BitVec.ofNat w r).toNat = r := Nat.mod_eq_of_lt (by omega)
  have s : (BitVec.ofNat w f.sign).toNat = f.sign := Nat.mod_eq_of_lt (by omega)
  have i : (BitVec.ofNat w f.inf).toNat = f.inf := Nat.mod_eq_of_lt (by omega)
  cases gt
  · simp only [inspect, Bool.false_eq_true, ite_false, r', i]
    split
    · simp_all
    · split <;> simp_all
  · rw [ite_eq_left rfl, BitVec.toNat_add, r', s, i, hw]
    by_cases h : r < f.sign
    · rw [Nat.mod_eq_of_lt (by omega)]
      unfold inspect
      split <;> simp [show ¬(f.sign ≤ r) by omega] <;> omega
    · rw [show r + f.sign = 2*f.sign + (r-f.sign) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      simp [inspect, show ¬(r ≤ f.inf) by omega, show f.sign ≤ r by omega]
      omega

theorem lane_correct {f : Format} (hw : 2^w = 2*f.sign) (gt : Bool)
    (x y nan : BitVec w) (hn : f.inf < nan.toNat % f.sign) :
    lane f gt x y nan = decide (RootCompare.source f x.toNat y.toNat =
      if gt then .gt else .lt) := by
  have bound (b : BitVec w) : b.toNat < 2*f.sign := hw ▸ b.isLt
  rw [← correct .nearest gt hn (bound y)]
  simp only [lane, test, residual, adjacent_eq hw]
  by_cases h : valid f x.toNat
  · rw [operand_exact h]
    unfold fma
    rw [inspect_bits hw gt (write_bound (bound nan) _ _)]
  · simp [h]

theorem binary32 (gt : Bool) (x y nan : BitVec 32)
    (hn : 0x7f800000 < nan.toNat % 0x80000000) :
    lane Format.binary32 gt x y nan = decide (RootCompare.source Format.binary32
      x.toNat y.toNat = if gt then .gt else .lt) :=
  lane_correct (by decide) gt x y nan hn

theorem binary64 (gt : Bool) (x y nan : BitVec 64)
    (hn : 0x7ff0000000000000 < nan.toNat % 0x8000000000000000) :
    lane Format.binary64 gt x y nan = decide (RootCompare.source Format.binary64
      x.toNat y.toNat = if gt then .gt else .lt) :=
  lane_correct (by decide) gt x y nan hn

/-- Comparison masks encoded in LLVM's bit order. Inclusive comparisons
exclude unordered inputs before complementing the opposite strict test.
`invert` complements the entire predicate, including unordered inputs. -/
def mask (gt inclusive invert : Bool) : BitVec 4 :=
  let p := if gt then (if inclusive then 5 else 2) else (if inclusive then 3 else 4)
  if invert then ~~~p else p

def filter (f : Format) (gt inclusive invert : Bool) (x y nan : BitVec w) : Bool :=
  let strict := lane f gt x y nan
  let ordered := valid f x.toNat && f.classify y.toNat != .nan
  let answer := if inclusive then ordered && !strict else strict
  if invert then !answer else answer

theorem ordered_iff (f : Format) (x y : Nat) :
    (valid f x && f.classify y != .nan) = (RootCompare.source f x y != .uno) := by
  unfold valid RootCompare.source
  cases f.classify x <;> cases f.classify y <;> try rfl
  simp only
  split
  · rfl
  · split <;> rfl

theorem filter_correct {f : Format} (hw : 2^w = 2*f.sign) (gt inclusive invert : Bool)
    (x y nan : BitVec w) (hn : f.inf < nan.toNat % f.sign) :
    filter f gt inclusive invert x y nan =
      Relation.test (mask gt inclusive invert) (RootCompare.source f x.toNat y.toNat) := by
  simp only [filter, ordered_iff, lane_correct hw gt x y nan hn]
  cases RootCompare.source f x.toNat y.toNat <;> cases gt <;> cases inclusive <;>
    cases invert <;> rfl

end AsIf.RootFMA
