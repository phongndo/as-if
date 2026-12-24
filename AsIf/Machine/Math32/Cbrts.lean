import AsIf.Machine.Math32.Cube
import AsIf.Machine.Link32

/-!
A rule for `as_if_cbrtf_cr`: its polynomial, which guesses the cube root of the mantissa, is between
0.75 and 2. One interval for the mantissa is too wide for it, so the interval is cut into parts.
-/

namespace AsIf.Machine.Cbrts

open AsIf.MathCore

open Lean Meta Elab Tactic in
/-- Proves `Span.Is e S`, with the set of a word in `e` cut into parts. -/
local elab "in_parts" : tactic => withMainContext do
  let g ← getMainGoal
  let (``Span.Is, #[e, S]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "no set"
  let some p ← Cases.spanIn e (← Cases.setOf S) | throwError "the parts do not suffice"
  g.assign p
  replaceMainGoal []

theorem poly_range (z : W) (h : Span.Is z [(0x3f800000, 0x3fffffff)]) :
    Span.Is (fmaf (fmaf (fmul z z) 0xbb312a6b#32 (fmaf z 0x3cf1a313#32 0xbe0e972b#32))
      (fmul (fmul z z) (fmul z z)) (fmaf (fmul z z) (fmaf z 0x3ec01356#32 0xbf27b293#32)
        (fmaf z 0x3f71988a#32 0x3ee5b47d#32))) [(0x3f400000, 0x40000000)] := by
  in_parts

theorem mantissa (m : W) :
    Span.Is ((m &&& 0x7fffff#32) + 0x3f800000#32) [(0x3f800000, 0x3fffffff)] := by
  have e : (m &&& 0x7fffff#32).toNat = m.toNat % 2^23 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 23
  unfold Span.Is Span.mem Span.mem
  rw [Bool.or_false, Span.within_iff, BitVec.toNat_add, e]
  change 0x3f800000 ≤ (m.toNat % 2^23 + 0x3f800000) % 2^32 ∧
    (m.toNat % 2^23 + 0x3f800000) % 2^32 ≤ 0x3fffffff
  omega

/-- The polynomial for the mantissa of `m`, as `word_cases` writes it. -/
theorem poly (m : W) : Span.Is
    (fmaf (fmaf (fmul ((m &&& 0x7fffff#32) + 0x3f800000#32) ((m &&& 0x7fffff#32) + 0x3f800000#32))
        0xbb312a6b#32 (fmaf ((m &&& 0x7fffff#32) + 0x3f800000#32) 0x3cf1a313#32 0xbe0e972b#32))
      (fmul (fmul ((m &&& 0x7fffff#32) + 0x3f800000#32) ((m &&& 0x7fffff#32) + 0x3f800000#32))
        (fmul ((m &&& 0x7fffff#32) + 0x3f800000#32) ((m &&& 0x7fffff#32) + 0x3f800000#32)))
      (fmaf (fmul ((m &&& 0x7fffff#32) + 0x3f800000#32) ((m &&& 0x7fffff#32) + 0x3f800000#32))
        (fmaf ((m &&& 0x7fffff#32) + 0x3f800000#32) 0x3ec01356#32 0xbf27b293#32)
        (fmaf ((m &&& 0x7fffff#32) + 0x3f800000#32) 0x3f71988a#32 0x3ee5b47d#32)))
    [(0x3f400000, 0x40000000)] := poly_range _ (mantissa m)

/-! ### The mantissa times 1, 2 or 4 -/

theorem scaled_nat (m a b : W) (r : Nat) (hr : r ≤ 2)
    (h : (a <<< 23 + b).toNat = r * 2^23 + 0x3f800000) :
    Span.Is ((m &&& 0x7fffff#32) + a <<< 23 + b) [(0x3f800000, 0x40ffffff)] := by
  have e : (m &&& 0x7fffff#32).toNat = m.toNat % 2^23 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 23
  unfold Span.Is Span.mem Span.mem
  rw [Bool.or_false, Span.within_iff, BitVec.add_assoc, BitVec.toNat_add, e, h]
  change 0x3f800000 ≤ (m.toNat % 2^23 + (r * 2^23 + 0x3f800000)) % 2^32 ∧
    (m.toNat % 2^23 + (r * 2^23 + 0x3f800000)) % 2^32 ≤ 0x40ffffff
  omega

theorem rest_table : ∀ n < 256,
    ((BitVec.ofNat 32 n - ((BitVec.ofNat 32 n + 23#32) * 0xaaab#32) >>> 17 * 3#32) <<< 23 +
      0x4b000000#32).toNat = (n + 23) % 3 * 2^23 + 0x3f800000 := by decide +kernel

theorem rest_table_low : ∀ n < 33,
    ((0xffffff8a#32 - BitVec.ofNat 32 n -
      ((32#32 - BitVec.ofNat 32 n) * 0xaaab#32) >>> 17 * 3#32) <<< 23 + 0x8a800000#32).toNat =
        (32 - n) % 3 * 2^23 + 0x3f800000 ∧
    ((32#32 - BitVec.ofNat 32 n -
      ((32#32 - BitVec.ofNat 32 n) * 0xaaab#32) >>> 17 * 3#32) <<< 23 + 0x3f800000#32).toNat =
        (32 - n) % 3 * 2^23 + 0x3f800000 := by decide +kernel

/-- For a normal number. -/
theorem scaled (x : W) : Span.Is ((x &&& 0x7fffff#32) + ((x >>> 23 &&& 255#32) -
    (((x >>> 23 &&& 255#32) + 23#32) * 0xaaab#32) >>> 17 * 3#32) <<< 23 + 0x4b000000#32)
    [(0x3f800000, 0x40ffffff)] := by
  have b : (x >>> 23 &&& 255#32).toNat < 256 := by
    rw [BitVec.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right
  have t := rest_table _ b
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at t
  exact scaled_nat _ _ _ _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) t

theorem clz_le (y : W) : (clz y).toNat < 33 := by
  unfold clz
  rw [BitVec.toNat_ofNat]
  omega

/-- For a subnormal number, as AArch64 and x86-64 compute it. -/
theorem scaled_low (m y : W) :
    Span.Is ((m &&& 0x7fffff#32) + (0xffffff8a#32 - clz y -
      ((32#32 - clz y) * 0xaaab#32) >>> 17 * 3#32) <<< 23 + 0x8a800000#32)
      [(0x3f800000, 0x40ffffff)] ∧
    Span.Is ((m &&& 0x7fffff#32) + (32#32 - clz y -
      ((32#32 - clz y) * 0xaaab#32) >>> 17 * 3#32) <<< 23 + 0x3f800000#32)
      [(0x3f800000, 0x40ffffff)] := by
  have t := rest_table_low _ (clz_le y)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at t
  have r := Nat.le_of_lt_succ (Nat.mod_lt (32 - (clz y).toNat) (show 3 > 0 by decide))
  exact ⟨scaled_nat _ _ _ _ r t.1, scaled_nat _ _ _ _ r t.2⟩

/-! ### The two constants that x86-64 reads -/

theorem pick_has (b : Bool) : X64.rodata32.Has 4 (bit64 b <<< 2 + 0x176d4#64) := by
  unfold Sym.Chunk.Has
  cases b <;> decide +kernel
theorem pick (b : Bool) : X64.rodata32.get 4 (bit64 b <<< 2 + 0x176d4#64) =
    bif b then 0x3fa14518#64 else 0x3fcb2ff5#64 := by
  cases b <;> decide +kernel

end AsIf.Machine.Cbrts
