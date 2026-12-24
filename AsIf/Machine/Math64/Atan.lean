import AsIf.Machine.Arith
import AsIf.Machine.Divisions
import AsIf.Machine.Float
import AsIf.Machine.InRom
import AsIf.Machine.Math64.AtanMid
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Shared
import AsIf.Math64.Source.Atan
import AsIf.Math64.Source.Atan2
import AsIf.Math64.Source.Atan2f
import AsIf.Math64.Source.Atanpi
import AsIf.Math64.Wide

/-!
The contracts of the functions behind the arc tangents, for any registers, and what their proofs on
both machines share. Those of `atan`, `atanpi` and `atan2` are in `Public`.
-/

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace AsIf.Machine.Math64

/-- The quotient of two pairs that `atan_core` gives to `atan_unit`. -/
def Atan.atanQuotient (y x : Sdd) : Sdd :=
  cond (dlt x.hi y.hi) (asif_m64_dd_div x y) (asif_m64_dd_div y x)

/-- `asif_m64_atan_unit(q)` for a finite pair. -/
def atan_unit (c : Call) : Callee where
  call := c
  pre
    | [h, l] => Places.FiniteDD ⟨h, l⟩
    | _ => False
  f
    | 0, [h, l] => (asif_m64_atan_unit ⟨h, l⟩).hi
    | 1, [h, l] => (asif_m64_atan_unit ⟨h, l⟩).lo
    | _, _ => 0#64

/-- `asif_m64_atan_core(y, x, left)` when the quotient is finite: see `Places.dd_div`. -/
def atan_core (c : Call) : Callee where
  call := c
  pre
    | [yh, yl, xh, xl, _] => Places.FiniteDD (Atan.atanQuotient ⟨yh, yl⟩ ⟨xh, xl⟩)
    | _ => False
  f
    | 0, [yh, yl, xh, xl, left] => (asif_m64_atan_core ⟨yh, yl⟩ ⟨xh, xl⟩ (lo left)).hi
    | 1, [yh, yl, xh, xl, left] => (asif_m64_atan_core ⟨yh, yl⟩ ⟨xh, xl⟩ (lo left)).lo
    | _, _ => 0#64

/-- `asif_m64_atan_word(v)` for a number from 0 up to `2^56`. -/
def atan_word (c : Call) : Callee where
  call := c
  pre
    | [v] => v.toNat < 0x4370000000000000
    | _ => False
  f
    | 0, [v] => (asif_m64_atan_word v).hi
    | 1, [v] => (asif_m64_atan_word v).lo
    | _, _ => 0#64

/-- `asif_m64_atan_leg(v)`. -/
def atan_leg (c : Call) : Callee where
  call := c
  f
    | 0, [v] => (asif_m64_atan_leg v).hi
    | 1, [v] => (asif_m64_atan_leg v).lo
    | _, _ => 0#64

/-- `asif_m64_atan_half_turns(a)`. -/
def atan_half_turns (c : Call) : Callee where
  call := c
  f
    | 0, [h, l] => (asif_m64_atan_half_turns ⟨h, l⟩).hi
    | 1, [h, l] => (asif_m64_atan_half_turns ⟨h, l⟩).lo
    | _, _ => 0#64

/-- `asif_m64_atanpi_tiny(u)` for the bits of a positive finite number. -/
def atanpi_tiny (c : Call) : Callee where
  call := c
  pre
    | [u] => 0 < u.toNat ∧ u.toNat < 0x7ff0000000000000
    | _ => False
  f
    | 0, [u] => (asif_m64_atanpi_tiny u).c
    | 1, [u] => up (asif_m64_atanpi_tiny u).sure
    | _, _ => 0#64

/-- `asif_m64_atan2_near(m, d, k, left, c)`. -/
noncomputable def atan2_near (c : Call) : Callee where
  call := c
  pre
    | [m, d, k, left, c] => Ends fun n => asif_m64_atan2_near n m d (lo k) (lo left) c
    | _ => False
  f
    | 0, [m, d, k, left, c] => limit fun n => asif_m64_atan2_near n m d (lo k) (lo left) c
    | _, _ => 0#64

/-- Two significands. -/
def Atan.Significands (m d : W64) : Prop :=
  2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ 2^52 ≤ d.toNat ∧ d.toNat < 2^53

/-- `asif_m64_atan2_tiny(m, d, k)` for two significands and an exponent far from the ends of
`int`. -/
def atan2_tiny (c : Call) : Callee where
  call := c
  pre
    | [m, d, k] => Atan.Significands m d ∧ -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30
    | _ => False
  f
    | 0, [m, d, k] => asif_m64_atan2_tiny m d (lo k)
    | _, _ => 0#64

/-- `asif_m64_atan2_angle(m, d, k, left)` for two significands. -/
noncomputable def atan2_angle (c : Call) : Callee where
  call := c
  pre
    | [m, d, k, left] => Atan.Significands m d ∧ (-2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30) ∧
        (lo left).toNat ≤ 1 ∧ Ends fun n => asif_m64_atan2_angle n m d (lo k) (lo left)
    | _ => False
  f
    | 0, [m, d, k, left] => limit fun n => asif_m64_atan2_angle n m d (lo k) (lo left)
    | _, _ => 0#64

/-- `asif_m64_atan2_fast(b, a, left)`. -/
def atan2_fast (c : Call) : Callee where
  call := c
  pre
    | [_, _, left] => (lo left).toNat ≤ 1
    | _ => False
  f
    | 0, [b, a, left] => asif_m64_atan2_fast b a (lo left)
    | _, _ => 0#64

/-- `asif_m64_atan2_slow(b, a, left, c)`. -/
noncomputable def atan2_slow (c : Call) : Callee where
  call := c
  pre
    | [b, a, left, c] => Ends fun n => asif_m64_atan2_slow n b a (lo left) (lo c)
    | _ => False
  f
    | 0, [b, a, left, c] => up (limit fun n => asif_m64_atan2_slow n b a (lo left) (lo c))
    | _, _ => 0#64

/-- `asif_m64_atanpi_near(u, c)`. -/
noncomputable def atanpi_near (c : Call) : Callee where
  call := c
  pre
    | [u, c] => Ends fun n => asif_m64_atanpi_near n u c
    | _ => False
  f
    | 0, [u, c] => limit fun n => asif_m64_atanpi_near n u c
    | _, _ => 0#64

/-- `as_if_atan2f_cr(y, x)`. -/
noncomputable def atan2f_cr (c : Call) : Callee where
  call := c
  pre
    | [y, x] => Ends fun n => as_if_atan2f_cr n (lo y) (lo x)
    | _ => False
  f
    | 0, [y, x] => up (limit fun n => as_if_atan2f_cr n (lo y) (lo x))
    | _, _ => 0#64

end AsIf.Machine.Math64

namespace AsIf.Machine.Math64.Atan

open Range in
/-- A shift of 32 bits by a constant, for `num64_range`. -/
instance shlRange {x : W} {A : Abs} {n : Nat} [h : In (up x) A] : In (up (x <<< n))
    (Un.range (.zext 32) (Abs.fixed n (Bi.range .shl A (.word n n)))) :=
  ⟨up_of (inferInstance : In (up x <<< n) _).has (by rw [lo_shl, lo_up])⟩

/-! ### The table index of `atan_unit` -/

/-- The index: the low byte of `h`, at most 128. -/
def atanIndex (h : W64) : W := cond (BitVec.ult (lo h &&& 255#32) 128#32) (lo h &&& 255#32) 128#32

theorem atanIndex_le (h : W64) : (atanIndex h).toNat ≤ 128 := by
  unfold atanIndex
  cases c : BitVec.ult (lo h &&& 255#32) 128#32
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (BitVec.ult_iff_lt.mp c)

/-- The comparison of 64 bits, as x86 has it. -/
theorem atanIndex_word (h : W64) :
    cond (BitVec.ult (h &&& 255#64) 128#64) (lo h &&& 255#32) 128#32 = atanIndex h := by
  rw [← up_lo_and_lit h 255 (by decide), show 128#64 = up 128#32 from rfl, up_ult]
  rfl

/-- The test of the bit 7, as AArch64 has it. -/
theorem atanIndex_bit (h : W64) :
    cond (h &&& 128#64 == 0#64) (h &&& 255#64) 128#64 = up (atanIndex h) := by
  have key : ∀ i < 256, cond (BitVec.ofNat 64 i &&& 128#64 == 0#64) (BitVec.ofNat 64 i) 128#64 =
      up (cond (BitVec.ult (lo (BitVec.ofNat 64 i)) 128#32) (lo (BitVec.ofNat 64 i)) 128#32) := by
    decide +kernel
  have l : (h &&& 255#64).toNat < 256 := by
    rw [BitVec.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right
  have k := key _ l
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_assoc,
    show 255#64 &&& 128#64 = 128#64 from rfl, lo_and] at k
  exact k

/-- A fact about a small index, from its cases. -/
theorem index_cases {P : W → Prop} {i : W} (n : Nat) (h : i.toNat ≤ n)
    (key : ∀ k < n+1, P (BitVec.ofNat 32 k)) : P i := by
  have := key i.toNat (Nat.lt_succ_of_le h)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- `asif_m64_atan_unit` with the two words of its table entry. -/
def atanUnit (q : Sdd) (u v : W64) : Sdd :=
  let c : W64 := dmul (dsub (dfma q.hi 0x4060000000000000#64 0x4338000000000000#64)
    0x4338000000000000#64) 0x3f80000000000000#64
  let n : W64 := dsub q.hi c
  let p : Sdd := asif_m64_two_prod c n
  let s : Sdd := asif_m64_fast_two_sum (dfma c c 0x3ff0000000000000#64) p.hi
  let d : Sdd := ⟨s.hi, dadd s.lo (dfma c q.lo p.lo)⟩
  let t : Sdd := asif_m64_dd_div ⟨n, q.lo⟩ d
  let z : W64 := dmul t.hi t.hi
  let e : W64 := dfma z (dfma z 0x3fbc71c71c71c71c#64 (dneg 0x3fc2492492492492#64))
    0x3fc999999999999a#64
  let w : W64 := dmul z (dfma t.hi (dfma z e (dneg 0x3fd5555555555555#64)) (dneg t.lo))
  let r : Sdd := asif_m64_fast_two_sum u t.hi
  ⟨r.hi, dadd r.lo (dadd v (dadd t.lo w))⟩

theorem atan_unit_eq (h l : W64) : asif_m64_atan_unit ⟨h, l⟩ = atanUnit ⟨h, l⟩
    (get (get ASIF_M64_ATAN (atanIndex (dfma h 0x4060000000000000#64 0x4338000000000000#64))) 0#32)
    (get (get ASIF_M64_ATAN (atanIndex (dfma h 0x4060000000000000#64 0x4338000000000000#64)))
      1#32) :=
  rfl

/-! ### Comparisons -/

theorem atan_lt (a b : W64) : dlt a b = decide (0 < Ordered.word Float64.F a.toNat ∧
    Ordered.word Float64.F a.toNat < Ordered.word Float64.F b.toNat) := rfl

/-- `a > b` after `ucomisd`. -/
theorem atan_above (a b : W64) : (!dle b a || !(dlt a b || dlt b a)) = !dlt b a := by
  rw [atan_lt, atan_lt, show dle b a = decide (0 < Ordered.word Float64.F b.toNat ∧
    Ordered.word Float64.F b.toNat ≤ Ordered.word Float64.F a.toNat) from rfl]
  generalize Ordered.word Float64.F a.toNat = x
  generalize Ordered.word Float64.F b.toNat = y
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_false_iff]
  omega

theorem atan_nan (a : W64) : isNaN64 a = decide (Ordered.word Float64.F a.toNat = 0) := by
  cases h : isNaN64 a with
  | true => exact (decide_eq_true (Range.order_nan h)).symm
  | false => exact (decide_eq_false (Nat.ne_of_gt (Range.order_pos h))).symm

/-- `a > b` after `fcmp`. -/
theorem atan_gt (a b : W64) :
    (!deq a b && dlt a b == (isNaN64 a || isNaN64 b)) = dlt b a := by
  rw [atan_lt, atan_lt, atan_nan, atan_nan,
    show deq a b = decide (0 < Ordered.word Float64.F a.toNat ∧
      Ordered.word Float64.F a.toNat = Ordered.word Float64.F b.toNat) from rfl]
  generalize Ordered.word Float64.F a.toNat = x
  generalize Ordered.word Float64.F b.toNat = y
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
    ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq]
  omega

/-- The top bit of the mask of `cmpsd`. -/
theorem atan_mask (b : Bool) : BitVec.slt (0#64 - bit64 b) 0#64 = b := by cases b <;> rfl

/-! ### The quarter turn -/

/-- `asif_m64_atan_turn` with the two words of its table entry. -/
def atanTurn (a : Sdd) (same : Bool) (u v : W64) : Sdd :=
  let s : Sdd := asif_m64_fast_two_sum u (cond same a.hi (dneg a.hi))
  asif_m64_fast_two_sum s.hi (dadd s.lo (dadd v (cond same a.lo (dneg a.lo))))

/-- The index of the quarter turn. -/
def atanQuarter (steep : Bool) (left : W) : W := ((2#32 * bit steep) + left) &&& 3#32

theorem atanQuarter_le (steep : Bool) (left : W) : (atanQuarter steep left).toNat ≤ 3 := by
  unfold atanQuarter; rw [BitVec.toNat_and]; exact Nat.and_le_right

/-- The index times 16, as x86 has it for a quotient at most 1. -/
theorem quarter_shift (w : W) : w <<< 4 &&& 48#32 = atanQuarter false w <<< 4 := by
  unfold atanQuarter
  rw [BitVec.shiftLeft_and_distrib]
  show _ = (0#32 + w) <<< 4 &&& 48#32
  rw [BitVec.zero_add]
theorem quarter_steep (w : W) : w + 2#32 &&& 3#32 = atanQuarter true w := by
  unfold atanQuarter; rw [BitVec.add_comm]; rfl
/-- The index as AArch64 has it. -/
theorem quarter_sel (s : Bool) (w : W) :
    (bif s then 2#32 else 0#32) + w &&& 3#32 = atanQuarter s w := by cases s <;> rfl

theorem atan_core_eq (y x : Sdd) (left : W) : asif_m64_atan_core y x left =
    atanTurn (asif_m64_atan_unit (atanQuotient y x)) (bit (dlt x.hi y.hi) == left)
      (get (get ASIF_M64_ATAN_TURN (atanQuarter (dlt x.hi y.hi) left)) 0#32)
      (get (get ASIF_M64_ATAN_TURN (atanQuarter (dlt x.hi y.hi) left)) 1#32) := by
  unfold atanQuotient asif_m64_atan_core
  dsimp only
  rw [bit_ne_zero]
  rfl

/-- The quotient that `atan_word` gives to `atan_unit`. -/
def wordQuotient (v : W64) : Sdd :=
  cond (dlt 0x3ff0000000000000#64 v) (asif_m64_dd_div ⟨0x3ff0000000000000#64, 0#64⟩ ⟨v, 0#64⟩)
    ⟨v, 0#64⟩

theorem atan_word_eq (v : W64) : asif_m64_atan_word v =
    atanTurn (asif_m64_atan_unit (wordQuotient v)) (!dlt 0x3ff0000000000000#64 v)
      (cond (dlt 0x3ff0000000000000#64 v) 0x3ff921fb54442d18#64 0#64)
      (cond (dlt 0x3ff0000000000000#64 v) 0x3c91a62633145c07#64 0#64) := by
  unfold wordQuotient asif_m64_atan_word
  dsimp only
  cases dlt 0x3ff0000000000000#64 v <;> rfl

theorem wordQuotient_finite {v : W64} (h : v.toNat < 0x4370000000000000) :
    Places.FiniteDD (wordQuotient v) := by
  unfold wordQuotient
  have k := Range.key_eq v
  cases c : dlt 0x3ff0000000000000#64 v with
  | false =>
    have := In.of_nat (Nat.zero_le _) (Nat.le_of_lt h)
    constructor <;> num64_range [Bool.cond_false]
  | true =>
    obtain ⟨-, n, l⟩ := Range.dlt_key.mp c
    rw [show Range.key 0x3ff0000000000000#64 = 0x3ff0000000000000 from rfl] at l
    have : In v (.num 0x3ff0000000000000 0x4370000000000000) := .of_key n (by omega) (by omega)
    constructor <;> num64_range [Bool.cond_true, asif_m64_dd_div]

/-! ### Exponents -/

/-- The difference of two exponents from `normalize`. -/
theorem exponent_diff {a b : W} (ha : a.toNat ≤ 2097) (hb : b.toNat ≤ 2097) :
    (a - b).toInt = a.toNat - b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  omega

theorem lo_toNat {e : W64} (h : e.toNat ≤ 2097) : (lo e).toNat = e.toNat := by
  unfold lo; rw [BitVec.toNat_setWidth]; omega

theorem tiny_exponent {e : W64} (h : e.toNat ≤ 2097) :
    -2^30 ≤ (lo e - 0x466#32).toInt ∧ (lo e - 0x466#32).toInt < 2^30 := by
  rw [exponent_diff (by rw [lo_toNat h]; exact h) (by decide), lo_toNat h,
    show (0x466#32).toNat = 1126 from rfl]
  omega

theorem branch_true {G H : Prop} : (if* true then G else H) ↔ G :=
  ⟨fun h => h.yes rfl, fun h => ⟨fun _ => h, nofun⟩⟩
theorem branch_false {G H : Prop} : (if* false then G else H) ↔ H :=
  ⟨fun h => h.no rfl, fun h => ⟨nofun, fun _ => h⟩⟩

/-- The test of `steep == left`. -/
theorem same_steep (s : Bool) (w : W) : (up w == bit64 s) = (bit s == w) := by
  rw [← up_bit, up_beq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]

theorem i2d_word (m : W64) : (Un.i2d 64).eval m = i64d m := by
  unfold Un.eval; dsimp only; rw [BitVec.setWidth_eq]; rfl

/-- The parts of `|k|` as x86 and AArch64 compute them. -/
theorem neg_x86 (k : W) : (0#32 - bif BitVec.slt k 0#32 then k else 0#32) =
    cond (BitVec.slt k 0#32) (-k) 0#32 := by
  cases BitVec.slt k 0#32
  · exact BitVec.sub_zero _
  · exact BitVec.zero_sub k
theorem neg_arm (k : W) : (bif BitVec.slt k 0#32 then 0#32 - k else 0#32) =
    cond (BitVec.slt k 0#32) (-k) 0#32 := by rw [BitVec.zero_sub]

/-! ### The last steps: the searches and what follows them -/

theorem atan2_near_eq (m d : W64) (k left : W) (c : W64) (n : Nat) :
    asif_m64_atan2_near n m d k left c =
      (asif_m64_atan2_above n m (cond (BitVec.slt k 0#32) (-k) 0#32) d
        (cond (BitVec.slt k 0#32) 0#32 k) left (midArg c) (midBits (-10#32) c)).bind
        fun side => some (c + up side) := by
  rw [← mid_arg, ← mid_bits]
  unfold asif_m64_atan2_near
  dsimp only
  cases asif_m64_atan2_above n .. <;> rfl

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atan2_near_mono (m d : W64) (k left : W) (c : W64) :
    Mono fun n => asif_m64_atan2_near n m d k left c :=
  Atan.near_mono (Atan.atan2_near_eq m d k left c) (atan2_above_mono ..)

end AsIf.Machine.Math64

namespace AsIf.Machine.Math64.Atan

theorem atanpi_near_eq (u c : W64) (n : Nat) :
    asif_m64_atanpi_near n u c =
      (asif_m64_atanpi_above n (atanSig u)
        (cond (BitVec.ult (atanField u) 0x434#64) (0x433#32 - lo (atanField u)) 0#32) 1#64
        (cond (BitVec.ult (atanField u) 0x433#64) 0#32 (lo (atanField u) - 0x433#32))
        (midArg c) (midBits (-10#32) c)).bind
        fun side => some (c + up side) := by
  rw [← mid_arg, ← mid_bits, ← atanpi_down, ← atanpi_up, atanSig, ← atan_subnormal,
    ← atanSig_normal]
  unfold asif_m64_atanpi_near atanExp lo
  dsimp only
  cases asif_m64_atanpi_above n .. <;> rfl

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atanpi_near_mono (u c : W64) : Mono fun n => asif_m64_atanpi_near n u c :=
  Atan.near_mono (Atan.atanpi_near_eq u c) (atanpi_above_mono ..)

end AsIf.Machine.Math64
