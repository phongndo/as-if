import AsIf.Machine.Divisions
import AsIf.Machine.Math64.Exp
import AsIf.Machine.Math64.PowerRound
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.TrigFloat
import AsIf.Math64.Source.Cosh
import AsIf.Math64.Source.Expm1
import AsIf.Math64.Source.Sinh
import AsIf.Math64.Source.Tanh

/-!
The contracts of the functions behind `expm1`, `cosh`, `sinh` and `tanh`, for any registers, and
what their proofs on both machines share. A range `within k` is about the code of the magnitude:
`0x4087500000000000` is 746, and there the number of steps fits in an `int`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range Places

/-- `asif_m64_exp_parts(x)` for `|x| <= 746`. -/
def exp_parts (c : Call) : Callee where
  call := c
  pre
    | [x] => In x (within 0x4087500000000000)
    | _ => False
  f
    | 0, [x] => (asif_m64_exp_parts x).p.hi
    | 1, [x] => (asif_m64_exp_parts x).p.lo
    | 2, [x] => up (asif_m64_exp_parts x).k
    | _, _ => 0#64

/-- A function of a double with a pair as its result, for arguments up to the code `k`. -/
def pairOf (f : W64 → Sdd) (k : Nat) (c : Call) : Callee where
  call := c
  pre
    | [x] => In x (within k)
    | _ => False
  f
    | 0, [x] => (f x).hi
    | 1, [x] => (f x).lo
    | _, _ => 0#64

/-- `asif_m64_exp_dd(x)` for `|x| <= 746`. -/
abbrev exp_dd : Call → Callee := pairOf asif_m64_exp_dd 0x4087500000000000

/-- `asif_m64_expm1_ratio(x)`, for all words. -/
def expm1_ratio (c : Call) : Callee where
  call := c
  f
    | 0, [x] => (asif_m64_expm1_ratio x).hi
    | 1, [x] => (asif_m64_expm1_ratio x).lo
    | _, _ => 0#64

/-- `asif_m64_expm1_core(x)` for `|x| <= 746`. -/
abbrev expm1_core : Call → Callee := pairOf asif_m64_expm1_core 0x4087500000000000

/-- `asif_m64_cosh_dd(a)` for `|a| <= 746`. -/
abbrev cosh_dd : Call → Callee := pairOf asif_m64_cosh_dd 0x4087500000000000

/-- `asif_m64_sinh_dd(a)` for `|a| <= 746`. -/
abbrev sinh_dd : Call → Callee := pairOf asif_m64_sinh_dd 0x4087500000000000

/-- `asif_m64_tanh_dd(a)` for `|a| <= 373`, since it takes `a + a`. -/
abbrev tanh_dd : Call → Callee := pairOf asif_m64_tanh_dd 0x4077500000000000

/-- `asif_m64_exp_far(x, d)` for `|x| <= 746` and `d <= 1`. -/
def exp_far (c : Call) : Callee where
  call := c
  pre
    | [x, d] => In x (within 0x4087500000000000) ∧ (lo d).toNat ≤ 1
    | _ => False
  f
    | 0, [x, d] => (asif_m64_exp_far x (lo d)).c
    | 1, [x, d] => up (asif_m64_exp_far x (lo d)).sure
    | _, _ => 0#64

/-- `asif_m64_expm1_guess(x)` between the ends of `as_if_expm1_cr`, -39 and 709.78. -/
def expm1_guess (c : Call) : Callee where
  call := c
  pre
    | [x] => In x (.num (-0x4043800000000000) 0x40862e42fefa39ef)
    | _ => False
  f
    | 0, [x] => (asif_m64_expm1_guess x).c
    | 1, [x] => up (asif_m64_expm1_guess x).sure
    | _, _ => 0#64

/-- `asif_m64_hyper_near(kind, u, c)`. -/
noncomputable def hyper_near (c : Call) : Callee where
  call := c
  pre
    | [kind, u, v] => Ends fun n => asif_m64_hyper_near n (lo kind) u v
    | _ => False
  f
    | 0, [kind, u, v] => limit fun n => asif_m64_hyper_near n (lo kind) u v
    | _, _ => 0#64

/-! More steps do not change a result. -/

theorem hyper_near_eq (n : Nat) (kind : W) (u c : W64) : asif_m64_hyper_near n kind u c =
    (asif_m64_hyper_above n kind ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
      (0x433#32 - BitVec.setWidth 32 (u >>> 52)) (asif_m64_mid c).m (asif_m64_mid c).e).bind
      fun side => some (c + BitVec.setWidth 64 side) := by
  unfold asif_m64_hyper_near
  dsimp only
  cases asif_m64_hyper_above n _ _ _ _ _ <;> rfl

theorem hyper_near_mono (kind : W) (u c : W64) : Mono fun n => asif_m64_hyper_near n kind u c := by
  simp only [hyper_near_eq]
  exact Mono.bind (hyper_above_mono ..) fun _ => Mono.some _

/-! ### The source in the form of the machine code -/

namespace Hyper

open PowerRound Trig

variable {x : W64}

/-- A shift by 52 forgets how a number of 32 bits was widened. -/
theorem scale_eq (k : W) : up k <<< 52 = BitVec.signExtend 64 k <<< 52 := shl_lo (by
  change BitVec.setWidth 32 (BitVec.setWidth 64 k) = BitVec.setWidth 32 (BitVec.signExtend 64 k)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega,
    decide_true, Bool.true_and, ite_true])

/-- `1 - (s - b)`, as both machines compute it. -/
theorem flip_const {b : W64} (s a : W64) (h : b.toNat < 2^63 := by decide) :
    dsub b (dsub s a) = dadd (dsub a s) b := by
  rw [flip_sub (ne_minus0 h), dadd_comm]

open Grid Format Fused in
/-- A square is not negative, and no `-0`. -/
theorem square_plus (x : W64) : (dmul x x).toNat < 2^63 := by
  refine word_plus (e := (see x).mul (see x)) ?_
  cases see x with
  | nan => trivial
  | infinity s => cases s <;> rfl
  | finite v z =>
    show negative (v * v) (negative v z ^^ negative v z) = false
    have : 0 ≤ v * v := by
      rcases Int.le_total 0 v with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    unfold negative
    simp only [Bool.xor_self, Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
    omega

/-- `exp_parts` for any word `e` whose low half is the converted number of steps. -/
theorem exp_parts_eq {e : W64} (h : lo e = d2i32 (drint (dmul x 0x40671547652b82fe#64))) :
    asif_m64_exp_parts x =
      (let k := drint (dmul x 0x40671547652b82fe#64)
      let a := dadd x (dmul k 0xbf762e42fefa0000#64)
      let s := dadd (dmul k 0xbd0cf79abc9e3b3a#64) a
      ⟨asif_m64_exp_core s (dsub (dmul k 0xbd0cf79abc9e3b3a#64) (dsub s a)) (lo (e &&& 127#64)),
        (lo e).sshiftRight 7⟩) := by
  have w : lo (e &&& 127#64) = d2i32 (drint (dmul x 0x40671547652b82fe#64)) &&& 127#32 := by
    rw [lo_and, h]; rfl
  dsimp only
  rw [w, h, dadd_comm (dmul _ 0xbd0cf79abc9e3b3a#64)]
  unfold asif_m64_exp_parts asif_m64_fast_two_sum
  dsimp only
  rw [show dneg 0x3d0cf79abc9e3b3a#64 = 0xbd0cf79abc9e3b3a#64 from by decide +kernel,
    show dsub x (dmul (drint (dmul x 0x40671547652b82fe#64)) 0x3f762e42fefa0000#64) =
      dadd x (dmul (drint (dmul x 0x40671547652b82fe#64)) 0xbf762e42fefa0000#64) from by
        rw [show 0xbf762e42fefa0000#64 = dneg 0x3f762e42fefa0000#64 from by decide +kernel,
          dmul_dneg_right, dadd_product_2]]

theorem minus_one : dneg 0x3ff0000000000000#64 = 0xbff0000000000000#64 := by decide +kernel

theorem index_lt {e : W64} : (lo (e &&& 127#64)).toNat < 128 := by
  rw [lo_and]; exact Defined.exp_index _

/-! ### `exp_far` -/

/-- The two sums of `exp_far`, with the error added and subtracted. -/
def farU (x : W64) : W64 := dadd (asif_m64_exp_parts x).p.hi
  (dadd (asif_m64_exp_parts x).p.lo 0x3ba5000000000000#64)
def farV (x : W64) : W64 := dadd (asif_m64_exp_parts x).p.hi
  (dadd (asif_m64_exp_parts x).p.lo 0xbba5000000000000#64)

theorem exp_far_eq (x : W64) (d : W) : asif_m64_exp_far x d =
    cond (deq (farU x) (farV x) && BitVec.slt ((asif_m64_exp_parts x).k - d) 1023#32)
      ⟨up ((asif_m64_exp_parts x).k - d) <<< 52 + farU x, 1#32⟩
      (asif_m64_dd_code (asif_m64_exp_parts x).p ((asif_m64_exp_parts x).k - d) 69#32) := by
  have c (k : W) : BitVec.sle k 1022#32 = BitVec.slt k 1023#32 := by
    rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, BitVec.slt_iff_toInt_lt]
    exact Int.le_iff_lt_add_one
  unfold asif_m64_exp_far farU farV
  dsimp only
  rw [c, scale_eq, BitVec.add_comm (BitVec.signExtend 64 _ <<< 52)]
  rfl

theorem exp_far_numbers (h : In x (within 0x4087500000000000)) :
    isNaN64 (farU x) = false ∧ isNaN64 (farV x) = false := by
  have := (Places.exp_parts h).hi
  have := (Places.exp_parts h).lo
  unfold farU farV
  constructor <;> num64_range

theorem exp_far_pre (h : In x (within 0x4087500000000000)) {d : W} (hd : d.toNat ≤ 1) :
    Float64.finite (asif_m64_exp_parts x).p.hi ∧ Float64.finite (asif_m64_exp_parts x).p.lo ∧
      -1073741824 ≤ ((asif_m64_exp_parts x).k - d).toInt ∧
      ((asif_m64_exp_parts x).k - d).toInt < 1073741824 := by
  have p := (Places.exp_parts h).finite (by decide)
  obtain ⟨k0, k1⟩ : -2^24 ≤ (asif_m64_exp_parts x).k.toInt ∧
    (asif_m64_exp_parts x).k.toInt < 2^24 := Defined.exp_shift _
  have e : d.toInt = d.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  refine ⟨p.hi, p.lo, ?_⟩
  rw [BitVec.toInt_sub, e, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-! ### `expm1_guess` -/

theorem guess_far (c : dle 0x4050000000000000#64 x = true) :
    asif_m64_expm1_guess x = asif_m64_exp_far x 0#32 := by
  unfold asif_m64_expm1_guess
  rw [c, Bool.cond_true]

theorem guess_near (c : dle 0x4050000000000000#64 x = false) :
    asif_m64_expm1_guess x = asif_m64_dd_near
      ⟨cond (dlt x 0#64) (dneg (asif_m64_expm1_core x).hi) (asif_m64_expm1_core x).hi,
        cond (dlt x 0#64) (dneg (asif_m64_expm1_core x).lo) (asif_m64_expm1_core x).lo⟩ 65#32 := by
  unfold asif_m64_expm1_guess
  rw [c, Bool.cond_false]

/-- Below 64 the pair is finite, with either sign. -/
theorem guess_pre (h : In x (.num (-0x4043800000000000) 0x40862e42fefa39ef))
    (c : dle 0x4050000000000000#64 x = false) (s : Bool) :
    Float64.finite (cond s (dneg (asif_m64_expm1_core x).hi) (asif_m64_expm1_core x).hi) ∧
      Float64.finite (cond s (dneg (asif_m64_expm1_core x).lo) (asif_m64_expm1_core x).lo) := by
  have n := h.has.1
  have l : key x ≤ 0x4054000000000000 := by
    by_cases l : key x < 0x4050000000000000
    · omega
    · have l := Int.not_lt.mp l
      rw [dle_key.mpr ⟨by decide, n, by
        rw [show key 0x4050000000000000#64 = 0x4050000000000000 from by decide +kernel]; exact l⟩]
        at c
      cases c
  have p := expm1_core_pair (x := x) ⟨n, h.has.2.1, l⟩
  have := p.hi
  have := p.lo
  constructor <;> num64_range

/-- The condition "greater or equal, or no order" of AArch64 after `fcmp`. -/
theorem guess_test (n : isNaN64 x = false) :
    (dlt x 0x4050000000000000#64 == (isNaN64 x || isNaN64 0x4050000000000000#64)) =
      dle 0x4050000000000000#64 x := by
  have c : isNaN64 0x4050000000000000#64 = false := by decide
  rw [n, c, Bool.or_false, beq_false, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    dlt_key, dle_key]
  simp only [n, c, true_and]
  omega

/-- `tanh_dd` doubles its argument. -/
theorem twice (h : In x (within 0x4077500000000000)) :
    In (dadd x x) (within 0x4087500000000000) := by
  num64_range

/-! ### `hyper_near` -/

/-- The midpoint and its exponent. -/
theorem mid_parts (c : W64) :
    (asif_m64_mid c).m = midM c <<< ((clz64 (midM c)).toNat % 64) ∧
    (asif_m64_mid c).e = (bif BitVec.ult c 0x10000000000000#64 then 0xfffffbcd#32
      else lo (c >>> 52) - 0x434#32) - lo (clz64 (midM c)) := by
  rw [mid_eq, clz64_up (midM_ne c), up_mod_64, lo_up, Nat.mod_eq_of_lt (clzll_lt _), exponent_zero]
  refine ⟨rfl, ?_⟩
  dsimp only
  cases BitVec.ult c 0x10000000000000#64 <;> rfl

/-- The comparison that `hyper_near` asks for, and its answer. The code gives the arguments. -/
theorem hyper_near_way {kind s e : W} {u c m z : W64}
    (h : Ends fun n => asif_m64_hyper_near n kind u c)
    (hm : m = (u &&& 0xfffffffffffff#64) + 0x10000000000000#64)
    (hs : s = 0x433#32 - lo (u >>> 52)) (hz : z = (asif_m64_mid c).m)
    (he : e = (asif_m64_mid c).e) :
    (Ends fun n => asif_m64_hyper_above n kind m s z e) ∧
      up (limit fun n => asif_m64_hyper_above n kind m s z e) + c =
        limit fun n => asif_m64_hyper_near n kind u c := by
  rw [fraction_or] at hm
  subst hm hs hz he
  simp only [hyper_near_eq] at h ⊢
  refine ⟨h.of_bind, ?_⟩
  rw [(limit_bind (hyper_above_mono ..) (fun _ => Mono.some _) h).2, BitVec.add_comm]
  exact (limit_some fun _ => rfl).symm

end Hyper

end AsIf.Machine.Math64
