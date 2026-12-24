import AsIf.Float.Exact32
import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Range
import AsIf.Machine.Step
import AsIf.Optimizations.LaneRange

/-!
`as_if_nearest_int` for the proofs about its bytes. It is `nearest_int` of llama.cpp without its
`assert`: add 1.5 * 2^23, and take the low 23 bits of the sum minus 2^22.

For a binary32 number up to 4194303 of either sign the result is the nearest integer, and the even one
of two (`callee`). `level_word` puts that into `LaneRange.level_eq`, whose hypothesis `exact_in_range`
it replaces. Numbers above the limit, infinities and NaN are outside of the contract.
-/

namespace AsIf.Machine.Quant

open AsIf.Math64 AsIf.Machine.Sym AsIf.MathCore AsIf.Optimizations
open Grid Format Fused EFT EFT.Lane Range

/-- `a` is a number of at most 4194303, of either sign. -/
def Small (a : W) : Prop := finite a ∧ (val a).natAbs ≤ 4194303 * 2^149

def Nearest.pre : List W64 → Heap → Prop
  | [a], _ => Small (lo a)
  | _, _ => False

/-- The C `int` in the low 32 bits is the nearest integer, ties to even. `val` counts units of
`2^-149`. -/
def Nearest.post : List W64 → Heap → List W64 → Heap → Prop
  | [a], h, [r], K => (lo r).toInt = nearestInt (val (lo a)) (2^149) ∧ K = h
  | _, _, _, _ => False

def Nearest.callee (call : Call) : HCallee :=
  ⟨{ call with heap := true }, Nearest.pre, Nearest.post⟩

/-! ## The sum -/

/-- 12582912, which is 1.5 * 2^23. -/
abbrev shift : W := 0x4b400000#32

theorem shift_val : finite shift ∧ val shift = 12582912 * 2^149 :=
  ⟨show _ < _ by decide +kernel, by decide +kernel⟩

theorem nearest_small {x : Int} (h : x.natAbs ≤ 4194303 * 2^149) :
    -4194303 ≤ nearestInt x (2^149) ∧ nearestInt x (2^149) ≤ 4194303 := by
  have ⟨a, b⟩ := nearestInt_near (x := x) (show 0 < 2^149 by decide)
  omega

/-- The code of the sum is the code of 1.5 * 2^23 plus the nearest integer. -/
theorem sum_code {a : W} (s : Small a) :
    ((fadd a shift).toNat : Int) = 0x4b400000 + nearestInt (val a) (2^149) := by
  obtain ⟨fa, small⟩ := s
  have ⟨fs, vs⟩ := shift_val
  have ⟨k0, k1⟩ := nearest_small small
  obtain ⟨c, hc⟩ : ∃ c : Nat, (c : Int) = 0x4b400000 + nearestInt (val a) (2^149) :=
    ⟨(0x4b400000 + nearestInt (val a) (2^149)).toNat, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z : Nat, (z : Int) = val a + 12582912 * 2^149 :=
    ⟨(val a + 12582912 * 2^149).toNat, by omega⟩
  have v1 : value F.n c = (2^23 + c % 2^23) * 2^149 := by
    rw [value_fields (by omega), show c/2^23 - 1 = 149 by omega]
  have v0 : value F.n (c-1) = (2^23 + (c-1) % 2^23) * 2^149 := by
    rw [value_fields (by omega), show (c-1)/2^23 - 1 = 149 by omega]
  have v2 : value F.n (c+1) = (2^23 + c % 2^23) * 2^149 + 2^149 := by
    rw [step (by decide), v1, spacing, F_n, show c/2^23 - 1 = 149 by omega]
  have r : round F 1 z = c := by
    have near : nearestInt (val a) (2^149) = c - 0x4b400000 := by omega
    unfold nearestInt at near
    dsimp only at near
    refine round_eq_of_bracket F (by decide) (by rw [F_inf]; omega) (.inr ?_) ?_
    · rw [v0, v1]
      unfold Above
      split at near <;> omega
    · rw [v1, v2]
      unfold Above
      split at near <;> omega
  show ((EFT.Lane.add a shift).toNat : Int) = _
  rw [add_val fa fs, vs, stored, ← hz, Int.natAbs_natCast, r, ← hc,
    show negative (z : Int) _ = false by
      unfold negative
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl]
  rfl

/-- What the addition of the machines gives. -/
theorem sadd_shift (a : W64) : Bi.sadd.eval a 1262485504#64 = up (fadd (lo a) shift) := rfl

theorem zext_small (a : W64) : ((Un.zext 32).eval a).toNat < 2^32 := by
  rw [Sym.zext_toNat]; exact Nat.mod_lt _ (by decide)

theorem sum_number {a : W} (s : Small a) : isNaN32 (fadd a shift) = false := by
  have h := sum_code s
  have ⟨k0, k1⟩ := nearest_small s.2
  exact decide_eq_false (by omega)

/-- The low 23 bits, minus 2^22. The machines write `-2^22` in different ways. -/
theorem result {a : W} (s : Small a) {c : W64} (hc : c.toNat % 2^32 = 0xffc00000) :
    (lo ((Un.zext 32).eval (Bi.and.eval ((Un.zext 32).eval (up (fadd a shift))) 8388607#64 + c))).toInt
      = nearestInt (val a) (2^149) := by
  have h := sum_code s
  have ⟨k0, k1⟩ := nearest_small s.2
  have e : (lo ((Un.zext 32).eval
      (Bi.and.eval ((Un.zext 32).eval (up (fadd a shift))) 8388607#64 + c))).toNat =
      ((fadd a shift).toNat % 2^23 + c.toNat) % 2^32 := by
    unfold lo
    rw [BitVec.toNat_setWidth, Sym.zext_toNat, BitVec.toNat_add,
      show ∀ x y : W64, Bi.and.eval x y = x &&& y from fun _ _ => rfl, BitVec.toNat_and,
      Sym.zext_toNat, show (8388607#64).toNat = 2^23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold up
    rw [BitVec.toNat_setWidth]
    omega
  rw [BitVec.toInt_eq_toNat_cond, e]
  split <;> omega

/-- The limit is needed: for 4194304 the same steps give -4194304. -/
theorem above_limit : val 0x4a800000#32 = 4194304 * 2^149 ∧ (lo ((Un.zext 32).eval (Bi.and.eval
    ((Un.zext 32).eval (up (fadd 0x4a800000#32 shift))) 8388607#64 + 4290772992#64))).toInt =
      -4194304 := by decide +kernel

/-! ## The rounding on rational numbers -/

/-- The number that a word stands for. -/
def number (a : W) : Rat := mkRat (val a) (2^149)

/-- The nearest integer, and the even one of two. -/
def roundEven (v : Rat) : Int := nearestInt v.num v.den

theorem nearest_scale (v : Int) {D c : Nat} (hc : 0 < c) :
    nearestInt (v*c) (D*c) = nearestInt v D := by
  have q : v*c/((D*c : Nat) : Int) = v/D := by
    rw [Int.natCast_mul]; exact Int.mul_ediv_mul_of_pos_left _ _ (by omega)
  have r : v*c%((D*c : Nat) : Int) = v%D*c := by
    rw [Int.natCast_mul, Int.mul_comm v, Int.mul_comm (D:Int),
      Int.mul_emod_mul_of_pos _ _ (by omega : (0:Int) < c), Int.mul_comm]
  unfold nearestInt
  dsimp only
  rw [q, r]
  have cond : (((D*c : Nat) : Int) < 2*(v%D*c) ↔ (D:Int) < 2*(v%D)) ∧
      (2*(v%D*c) = ((D*c : Nat) : Int) ↔ 2*(v%D) = (D:Int)) := by
    rw [Int.natCast_mul, ← Int.mul_assoc]
    exact ⟨Int.mul_lt_mul_right (by omega), Int.mul_eq_mul_right_iff (by omega)⟩
  simp only [cond.1, cond.2]

theorem roundEven_number (a : W) : roundEven (number a) = nearestInt (val a) (2^149) := by
  obtain ⟨m, ne, hn, hd⟩ := Rat.mkRat_num_den (n := val a) (d := 2^149)
    (n' := (number a).num) (d' := (number a).den) (z' := (number a).den_nz) (c := (number a).reduced)
    (by decide) rfl
  unfold roundEven
  rw [hn, hd, nearest_scale _ (Nat.pos_of_ne_zero ne)]

theorem roundEven_mono (a b : Rat) (h : a ≤ b) : roundEven a ≤ roundEven b := by
  unfold roundEven
  rw [← nearest_scale a.num b.den_pos, ← nearest_scale b.num a.den_pos, Nat.mul_comm b.den]
  exact nearestInt_mono (Nat.mul_pos a.den_pos b.den_pos) _ _ ((Rat.le_iff a b).1 h)

theorem roundEven_int (n : Int) : roundEven n = n := by
  unfold roundEven nearestInt
  rw [Rat.num_intCast, Rat.den_intCast]
  dsimp only
  split <;> omega

/-- **The level of the lanes is that of the scalar search with the result `r` of the machine code.**
This is `LaneRange.level_eq` without its hypothesis about `nearest_int`. `a` is the binary32 word that
the scalar search passes to the function, and its number is the product. The rounded operations `sub`
and `mul` still keep the order of their arguments by hypothesis. -/
theorem level_word (sub mul : Rat → Rat → Rat) (iscale min : Rat) {nmax : Int} (pos : 0 ≤ nmax)
    (sub_mono : ∀ a b, a ≤ b → sub a min ≤ sub b min)
    (mul_mono : (∀ a b, a ≤ b → mul iscale a ≤ mul iscale b) ∨
      ∀ a b, a ≤ b → mul iscale b ≤ mul iscale a) {lo' x hi : Rat} (h1 : lo' ≤ x) (h2 : x ≤ hi)
    (low : -4194303 ≤ mul iscale (sub lo' min) ∧ mul iscale (sub lo' min) ≤ 4194303)
    (high : -4194303 ≤ mul iscale (sub hi min) ∧ mul iscale (sub hi min) ≤ 4194303)
    {a : W} (ha : number a = mul iscale (sub x min)) {r : W}
    (hr : r.toInt = nearestInt (val a) (2^149)) :
    let v := mul iscale (sub x min)
    roundEven (if v ≤ (0 : Int) then (0 : Int) else if (nmax : Rat) ≤ v then nmax else v) =
      max 0 (Min.min nmax r.toInt) := by
  rw [hr, ← roundEven_number, ha]
  exact LaneRange.level_eq sub mul iscale min 4194303 roundEven roundEven pos sub_mono mul_mono
    roundEven_mono (roundEven_int 0) (roundEven_int nmax) (fun _ _ _ => rfl) h1 h2 low high

end AsIf.Machine.Quant
