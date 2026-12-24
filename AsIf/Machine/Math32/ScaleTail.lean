import AsIf.MathCore.Source
import AsIf.Machine.Lift
import AsIf.Machine.Math32.Word

/-!
The last part of `asif_mc_scale_df_pow2` takes the rounded sum `h`, what is left of it in `l`, and
the exponent `e` of `h`, and scales by `2^k`. Both compilers write this part once for each way to
it, and not always in the same form. The theorems here say that each form of the code gives
`tail`, for all words `h`, `l` and `k` and an exponent from -64 to 256. So a proof about the
function does not go through this part again. `scale_ways` is the definition with `tail` and with
its ways apart. What `tail` means for real numbers is not proved here.
-/

namespace AsIf.Machine.Math32

open AsIf.MathCore Sym Word32

/-- `next1` in `asif_mc_scale_df_pow2`. -/
def tail (h l e k : W) : W :=
  let sign : W := h &&& 0x80000000#32
  cond (BitVec.sle (255#32 - e) k) (sign ||| 0x7f800000#32) <|
  cond (BitVec.sle k (-24#32 - e)) sign <|
  let e := e + k
  let frac : W := h &&& 0x7fffff#32
  cond (BitVec.slt 0#32 e) (sign ||| e <<< 23 ||| frac) <|
  let m : W := 0x800000#32 ||| frac
  let shift : W := 1#32 - e
  let q : W := m >>> shift.toNat
  let rem : W := m - q <<< shift.toNat
  let mid : W := 1#32 <<< (shift - 1#32).toNat
  let up : W := cond (l &&& 0x7fffffff#32 == 0#32) (q &&& 1#32) (1#32 ^^^ (l ^^^ h) >>> 31)
  let q := cond (BitVec.ult mid rem || (rem == mid && up != 0)) (q + 1#32) q
  sign ||| q

section
variable (up64 : W → W) (sum : W → W → DF) (add : W → W → W) (last : W → W → W → W)

/-- The definition with the functions that it calls, and its last part, as variables. -/
def shape (v : DF) : W :=
  let h : W := v.hi
  let l : W := v.lo
  let (l, h) := cond (BitVec.ult (h &&& 0x7fffffff#32) (l &&& 0x7fffffff#32)) (h, l) (l, h)
  let e : W := (h &&& 0x7fffffff#32) >>> 23
  cond (e == 255#32) (add v.hi v.lo) <|
  cond (h &&& 0x7fffffff#32 == 0#32) (h &&& l) <|
  cond (BitVec.slt e 50#32 || BitVec.ule 25#32 ((l &&& 0x7fffffff#32) >>> 23))
    (let (off, h, l) := cond (BitVec.slt e 50#32) (64#32, up64 h, up64 l)
        (cond (e == 254#32) (-1#32, h - 1#32 <<< 23, l - 1#32 <<< 23) (0#32, h, l))
     let v := sum h l
     cond (v.hi &&& 0x7fffffff#32 == 0#32) v.hi
      (last v.hi v.lo ((v.hi &&& 0x7fffffff#32) >>> 23 - off)))
    (last h l e)

/-- The rounded sum `v.hi` of two words, what is left, and then the last part. -/
def summed (v : DF) (off : W) : W :=
  cond (v.hi &&& 0x7fffffff#32 == 0#32) v.hi
    (last v.hi v.lo ((v.hi &&& 0x7fffffff#32) >>> 23 - off))

/-- The ways of the function for `|l| ≤ |h|`. `s` is the sum of both. -/
def ordered (h l s : W) : W :=
  cond ((h &&& 0x7fffffff#32) >>> 23 == 255#32) s <|
  cond (h &&& 0x7fffffff#32 == 0#32) (h &&& l) <|
  cond (BitVec.slt ((h &&& 0x7fffffff#32) >>> 23) 50#32)
    (summed last (sum (up64 h) (up64 l)) 64#32) <|
  cond (BitVec.ule 25#32 ((l &&& 0x7fffffff#32) >>> 23))
    (cond ((h &&& 0x7fffffff#32) >>> 23 == 254#32)
      (summed last (sum (h - 1#32 <<< 23) (l - 1#32 <<< 23)) (-1#32)) (summed last (sum h l) 0#32))
    (last h l ((h &&& 0x7fffffff#32) >>> 23))

theorem shape_ways (v : DF) : shape up64 sum add last v =
    cond (BitVec.ult (v.hi &&& 0x7fffffff#32) (v.lo &&& 0x7fffffff#32))
      (ordered up64 sum last v.lo v.hi (add v.hi v.lo))
      (ordered up64 sum last v.hi v.lo (add v.hi v.lo)) := by
  unfold shape ordered summed
  dsimp only
  generalize BitVec.ult (v.hi &&& 0x7fffffff#32) (v.lo &&& 0x7fffffff#32) = b
  cases b
  · dsimp only [Bool.cond_false]
    generalize BitVec.slt ((v.hi &&& 0x7fffffff#32) >>> 23) 50#32 = p
    generalize ((v.hi &&& 0x7fffffff#32) >>> 23 == 254#32) = q
    generalize BitVec.ule 25#32 ((v.lo &&& 0x7fffffff#32) >>> 23) = r
    cases p <;> cases q <;> cases r <;>
      simp only [Bool.or_false, Bool.or_true, Bool.cond_false, Bool.cond_true]
  · dsimp only [Bool.cond_true]
    generalize BitVec.slt ((v.lo &&& 0x7fffffff#32) >>> 23) 50#32 = p
    generalize ((v.lo &&& 0x7fffffff#32) >>> 23 == 254#32) = q
    generalize BitVec.ule 25#32 ((v.hi &&& 0x7fffffff#32) >>> 23) = r
    cases p <;> cases q <;> cases r <;>
      simp only [Bool.or_false, Bool.or_true, Bool.cond_false, Bool.cond_true]
end

/-- The definition with its ways apart. -/
theorem scale_ways (v : DF) (k : W) : asif_mc_scale_df_pow2 v k =
    cond (BitVec.ult (v.hi &&& 0x7fffffff#32) (v.lo &&& 0x7fffffff#32))
      (ordered asif_mc_up64 asif_df_fast2sum (tail · · · k) v.lo v.hi (fadd v.hi v.lo))
      (ordered asif_mc_up64 asif_df_fast2sum (tail · · · k) v.hi v.lo (fadd v.hi v.lo)) :=
  (show asif_mc_scale_df_pow2 v k =
    shape asif_mc_up64 asif_df_fast2sum fadd (tail · · · k) v from rfl).trans (shape_ways ..)

section
variable {h l e k t : W}

/-! ### The tests -/

theorem pos_not (a : W) : BitVec.slt 0#32 a = !BitVec.slt a 1#32 := by
  unfold BitVec.slt
  rw [show (0#32).toInt = 0 from rfl, show (1#32).toInt = 1 from rfl]
  by_cases c : a.toInt < 1
  · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl

theorem tail_over (c : BitVec.slt k (255#32 - e) = false) :
    tail h l e k = h &&& 0x80000000#32 ||| 0x7f800000#32 := by
  unfold tail
  dsimp only
  rw [sle_not, c, Bool.not_false, Bool.cond_true]
theorem tail_under (c : BitVec.slt k (255#32 - e) = true)
    (d : BitVec.slt (0xffffffe8#32 - e) k = false) : tail h l e k = h &&& 0x80000000#32 := by
  unfold tail
  dsimp only
  rw [sle_not, c, Bool.not_true, Bool.cond_false, sle_not, show -24#32 = 0xffffffe8#32 from rfl, d,
    Bool.not_false, Bool.cond_true]
theorem tail_normal (c : BitVec.slt k (255#32 - e) = true)
    (d : BitVec.slt (0xffffffe8#32 - e) k = true) (f : BitVec.slt (e + k) 1#32 = false) :
    tail h l e k = h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32 := by
  unfold tail
  dsimp only
  rw [sle_not, c, Bool.not_true, Bool.cond_false, sle_not, show -24#32 = 0xffffffe8#32 from rfl, d,
    Bool.not_true, Bool.cond_false, pos_not, f, Bool.not_false, Bool.cond_true]

/-! ### The shift -/

/-- The word with the bit that the format leaves out. -/
abbrev whole (h : W) : W := h &&& 0x7fffff#32 ||| 0x800000#32

/-- `q` after a shift by `n + 1`, rounded, and the sign. -/
def rounded (h l : W) (n : Nat) : W :=
  let q := whole h >>> (n+1)
  let rem := whole h - q <<< (n+1)
  h &&& 0x80000000#32 ||| cond (BitVec.ult (1#32 <<< n) rem ||
    (rem == 1#32 <<< n && cond (l &&& 0x7fffffff#32 == 0#32) (q &&& 1#32)
      (bit !BitVec.slt (h ^^^ l) 0#32) != 0#32)) (q + 1#32) q

/-- The two tests as inequalities. Neither difference overflows. -/
theorem between (he : Signed (-64) 256 e) (c : BitVec.slt k (255#32 - e) = true)
    (d : BitVec.slt (0xffffffe8#32 - e) k = true) :
    k.toInt < 255 - e.toInt ∧ -24 - e.toInt < k.toInt := by
  have x : (255#32 - e).toInt = 255 - e.toInt := by
    unfold Signed at he
    rw [BitVec.toInt_sub, show (255#32).toInt = 255 from rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
  have y : (0xffffffe8#32 - e).toInt = -24 - e.toInt := by
    unfold Signed at he
    rw [BitVec.toInt_sub, show (0xffffffe8#32).toInt = -24 from rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
  exact ⟨x ▸ of_decide_eq_true c, y ▸ of_decide_eq_true d⟩

/-- The number of places is from 1 to 24. -/
theorem places_in (he : Signed (-64) 256 e) (c : BitVec.slt k (255#32 - e) = true)
    (d : BitVec.slt (0xffffffe8#32 - e) k = true) (f : BitVec.slt (e + k) 1#32 = true) :
    ∃ n, n < 24 ∧ e + k = 0#32 - BitVec.ofNat 32 n := by
  obtain ⟨c, d⟩ := between he c d
  have z : (e + k).toInt = e.toInt + k.toInt := by
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  have f : (e + k).toInt < 1 := of_decide_eq_true f
  refine ⟨(-(e + k).toInt).toNat, by omega, ?_⟩
  generalize e + k = t at *
  apply BitVec.eq_of_toNat_eq
  have := BitVec.toInt_eq_toNat_cond t
  have := t.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (0#32).toNat = 0 from rfl]
  split at * <;> omega

theorem and_31 (a : W) : (a &&& 31#32).toNat = a.toNat % 32 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5

section
variable {n : Nat} (hn : n < 24)
include hn

theorem shift_def : (1#32 - (0#32 - BitVec.ofNat 32 n)).toNat = n+1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega
theorem shift_mid : (1#32 - (0#32 - BitVec.ofNat 32 n) - 1#32).toNat = n := by
  rw [BitVec.toNat_sub, shift_def hn]
  simp only [BitVec.toNat_ofNat]
  omega
theorem shift_and : (1#32 - (0#32 - BitVec.ofNat 32 n) &&& 31#32).toNat = n+1 := by
  rw [and_31, shift_def hn]; omega
theorem mid_and : (0#32 - (0#32 - BitVec.ofNat 32 n) &&& 31#32).toNat = n := by
  rw [and_31, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega
end

theorem tail_places {n : Nat} (hn : n < 24) (c : BitVec.slt k (255#32 - e) = true)
    (d : BitVec.slt (0xffffffe8#32 - e) k = true) (f : BitVec.slt (e + k) 1#32 = true)
    (g : e + k = 0#32 - BitVec.ofNat 32 n) : tail h l e k = rounded h l n := by
  unfold tail rounded
  dsimp only
  rw [sle_not, c, Bool.not_true, Bool.cond_false, sle_not, show -24#32 = 0xffffffe8#32 from rfl, d,
    Bool.not_true, Bool.cond_false, pos_not, f, Bool.not_true, Bool.cond_false, g, shift_def hn,
    shift_mid hn, BitVec.or_comm (0x800000#32), top32, BitVec.xor_comm l h]
  have x : (1#32 ^^^ bit (BitVec.slt (h ^^^ l) 0#32)) = bit !BitVec.slt (h ^^^ l) 0#32 := by
    cases BitVec.slt (h ^^^ l) 0#32 <;> rfl
  rw [x]
  rfl

theorem one_and (q : W) : (q &&& 1#32 = 0#32) ∨ (q &&& 1#32 = 1#32) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases q.getLsbD 0
  · exact .inl rfl
  · exact .inr rfl

/-- What AArch64 adds to `q`. -/
theorem round_a64 (q s : W) (c b z p : Bool) :
    ((q + bif c then 1#32 else bit b &&& bif z then q else bit p) ||| s) =
      (s ||| cond (c || (b && cond z (q &&& 1#32) (bit p) != 0#32)) (q + 1#32) q) := by
  rw [BitVec.or_comm s]
  congr 1
  cases c
  · cases b
    · rw [show bit false = 0#32 from rfl, BitVec.zero_and]; exact BitVec.add_zero q
    · cases z
      · rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, Bool.false_or, Bool.true_and]
        cases p
        · exact BitVec.add_zero q
        · rfl
      · rw [show bit true = 1#32 from rfl, Bool.cond_true, Bool.cond_true, Bool.cond_false,
          BitVec.and_comm 1#32 q, Bool.false_or, Bool.true_and]
        rcases one_and q with g | g <;> rw [g]
        · exact BitVec.add_zero q
        · rfl
  · rfl

theorem whole_sum (h : W) : (h &&& 0x7fffff#32) + 0x800000#32 = whole h :=
  BitVec.add_eq_or_of_and_eq_zero _ _ (by
    rw [BitVec.and_assoc, show 0x7fffff#32 &&& 0x800000#32 = 0#32 from rfl, BitVec.and_zero])
theorem inf_sum (h : W) :
    (h &&& 0x80000000#32) + 0x7f800000#32 = h &&& 0x80000000#32 ||| 0x7f800000#32 :=
  BitVec.add_eq_or_of_and_eq_zero _ _ (by
    rw [BitVec.and_assoc, show 0x80000000#32 &&& 0x7f800000#32 = 0#32 from rfl, BitVec.and_zero])

/-! ### The code for AArch64 -/

/-- The code after a sum with a word from `small64`. -/
theorem tail_a64 (h l k : W) (he : Signed (-64) 256 e) :
    if* BitVec.slt k (255#32 - e) then
      if* BitVec.slt (0xffffffe8#32 - e) k then
        if* BitVec.slt (e + k) 1#32 then
          let i := 1#32 - (e + k)
          let q := (h &&& 0x7fffff#32 ||| 0x800000#32) >>> (i &&& 31#32).toNat
          let mid := 1#32 <<< (0#32 - (e + k) &&& 31#32).toNat
          let rem := (h &&& 0x7fffff#32 ||| 0x800000#32) - q <<< (i &&& 31#32).toNat
          ((q + bif BitVec.ult mid rem then 1#32 else bit (rem == mid) &&&
            bif l &&& 0x7fffffff#32 == 0#32 then q else bit !BitVec.slt (h ^^^ l) 0#32) |||
              h &&& 0x80000000#32) = tail h l e k
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = tail h l e k
      else (h &&& 0x80000000#32) = tail h l e k
    else (h &&& 0x80000000#32 ||| 0x7f800000#32) = tail h l e k := by
  refine ⟨fun c => ⟨fun d => ⟨fun f => ?_, fun f => (tail_normal c d f).symm⟩,
    fun d => (tail_under c d).symm⟩, fun c => (tail_over c).symm⟩
  obtain ⟨n, hn, g⟩ := places_in he c d f
  rw [tail_places hn c d f g]
  dsimp only
  rw [g, shift_and hn, mid_and hn, round_a64]
  rfl

/-- The code after a sum of two normal numbers, and the code without a sum. -/
theorem tail_a64_sum (h l k : W) (he : Signed (-64) 256 e) :
    if* BitVec.slt k (255#32 - e) then
      if* BitVec.slt (0xffffffe8#32 - e) k then
        if* BitVec.slt (e + k) 1#32 then
          let m := (h &&& 0x7fffff#32) + 0x800000#32
          let i := 1#32 - (e + k)
          let q := m >>> (i &&& 31#32).toNat
          let mid := 1#32 <<< (0#32 - (e + k) &&& 31#32).toNat
          let rem := m - q <<< (i &&& 31#32).toNat
          ((q + bif BitVec.ult mid rem then 1#32 else bit (rem == mid) &&&
            bif l &&& 0x7fffffff#32 == 0#32 then q else bit !BitVec.slt (h ^^^ l) 0#32) |||
              h &&& 0x80000000#32) = tail h l e k
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = tail h l e k
      else (h &&& 0x80000000#32) = tail h l e k
    else (h &&& 0x80000000#32) + 0x7f800000#32 = tail h l e k := by
  dsimp only
  rw [whole_sum, inf_sum]
  exact tail_a64 h l k he

/-! ### The code for x86-64 -/

/-- The last bits of the register with `1 - (e + k)`, whose other bits are those of `k`. -/
theorem shift_x64 {n : Nat} (hn : n < 24) (u : W64) (g : t = 0#32 - BitVec.ofNat 32 n) :
    (lo (((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
      (1#64 - up (t &&& 255#32) &&& 255#64)) &&& 31#32).toNat = n+1 := by
  subst g
  have a (x : W64) : (x &&& 0xffffffffffffff00#64).toNat % 32 = 0 := by
    rw [BitVec.toNat_and, show (32 : Nat) = 2^5 from rfl, Nat.and_mod_two_pow]
    exact Nat.and_zero _
  have b (x : W64) : (x &&& 255#64).toNat = x.toNat % 256 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have c (x : W) : (x &&& 255#32).toNat = x.toNat % 256 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [and_31]
  unfold lo up
  have := a ((u &&& 0xffffffffffffff00#64) + 1#64)
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, b, BitVec.toNat_sub, BitVec.toNat_setWidth, c,
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega
theorem mid_x64 {n : Nat} (hn : n < 24) (g : t = 0#32 - BitVec.ofNat 32 n) :
    ((t &&& 0xffffff00#32) + (0#32 - (t &&& 255#32) &&& 255#32) &&& 31#32).toNat = n := by
  subst g
  have a (x : W) : (x &&& 0xffffff00#32).toNat % 32 = 0 := by
    rw [BitVec.toNat_and]
    exact (Nat.and_mod_two_pow (n := 5) ..).trans (Nat.and_zero _)
  have c (x : W) : (x &&& 255#32).toNat = x.toNat % 256 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have := a (0#32 - BitVec.ofNat 32 n)
  rw [and_31, BitVec.toNat_add, c, BitVec.toNat_sub, c, BitVec.toNat_sub, BitVec.toNat_ofNat]
  generalize (0#32 - BitVec.ofNat 32 n &&& 0xffffff00#32).toNat = y at *
  simp only [BitVec.toNat_ofNat]
  omega

theorem low_flag (l : W) (b : Bool) :
    lo (up (l &&& 0xffffff00#32) ||| bit64 b) &&& 255#32 = bit b := by
  have e : lo (up (l &&& 0xffffff00#32) ||| bit64 b) = l &&& 0xffffff00#32 ||| bit b := by
    unfold lo up
    rw [BitVec.setWidth_or, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    cases b <;> rfl
  rw [e, BitVec.and_or_distrib_right, BitVec.and_assoc,
    show 0xffffff00#32 &&& 255#32 = 0#32 from rfl, BitVec.and_zero, BitVec.zero_or]
  cases b <;> rfl

/-- What x86-64 adds to `q`. -/
theorem round_x64 (q s l : W) (c b z p : Bool) :
    ((lo (up (l &&& 0xffffff00#32) ||| bit64 b) &&& 255#32 &&&
      ((bif z then q else bit p) &&& 255#32) &&& 255#32 ||| bit c) + q ||| s) =
      (s ||| cond (c || (b && cond z (q &&& 1#32) (bit p) != 0#32)) (q + 1#32) q) := by
  rw [low_flag, BitVec.or_comm s]
  congr 1
  have m (x : W) : bit true &&& (x &&& 255#32) &&& 255#32 = x &&& 1#32 := by
    rw [show bit true = 1#32 from rfl, BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm]
    rw [BitVec.and_assoc]
    rfl
  cases b
  · rw [show bit false = 0#32 from rfl, BitVec.zero_and, BitVec.zero_and, BitVec.zero_or,
      Bool.false_and, Bool.or_false]
    cases c
    · exact BitVec.zero_add q
    · exact BitVec.add_comm _ _
  · rw [m, Bool.true_and]
    have k : (cond z q (bit p)) &&& 1#32 = cond z (q &&& 1#32) (bit p) := by
      cases z
      · rw [Bool.cond_false, Bool.cond_false]; cases p <;> rfl
      · rfl
    have o : cond z (q &&& 1#32) (bit p) = 0#32 ∨ cond z (q &&& 1#32) (bit p) = 1#32 := by
      cases z
      · cases p
        · exact .inl rfl
        · exact .inr rfl
      · exact one_and q
    rw [k]
    rcases o with o | o <;> rw [o] <;> cases c
    · exact BitVec.zero_add q
    · exact BitVec.add_comm _ _
    · exact BitVec.add_comm _ _
    · exact BitVec.add_comm _ _

theorem over_x64 (a b : W) : (BitVec.slt (a - b) 0#32 == subOver a b (a - b)) = !BitVec.slt a b :=
  slt_arm32 a b _ rfl
theorem under_x64 (a b : W) :
    (a == b || !(BitVec.slt (a - b) 0#32 == subOver a b (a - b))) = !BitVec.slt b a := by
  rw [over_x64, Bool.not_not, ← sle_not, Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq]
  unfold BitVec.sle BitVec.slt
  rw [decide_eq_true_eq, decide_eq_true_eq, ← BitVec.toInt_inj]
  omega
theorem last_x64 (he : Signed (-64) 256 e) (c : BitVec.slt k (255#32 - e) = true)
    (d : BitVec.slt (0xffffffe8#32 - e) k = true) :
    (e + k == 0#32 || !(BitVec.slt (e + k) 0#32 == addOver e k (e + k))) =
      BitVec.slt (e + k) 1#32 := by
  obtain ⟨c, d⟩ := between he c d
  have o : addOver e k (e + k) = false := by
    unfold Signed at he
    exact addOver_no he (u := -280) (v := 319) ⟨by omega, by omega⟩ (by decide) (by decide) rfl
  rw [o, beq_false, Bool.not_not, Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq]
  unfold BitVec.slt
  rw [decide_eq_true_eq, decide_eq_true_eq, ← BitVec.toInt_inj, show (0#32).toInt = 0 from rfl,
    show (1#32).toInt = 1 from rfl]
  omega

/-- The end of the code for a subnormal result. `m` is `whole h` in one of its two forms. -/
theorem places_x64 (h l k : W) (he : Signed (-64) 256 e) (c : BitVec.slt k (255#32 - e) = true)
    (d : BitVec.slt (0xffffffe8#32 - e) k = true) (f : BitVec.slt (e + k) 1#32 = true) (u : W64) :
    let i := ((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
      (1#64 - up (e + k &&& 255#32) &&& 255#64)
    let q := (h &&& 0x7fffff#32 ||| 0x800000#32) >>> (lo i &&& 31#32).toNat
    let rem := (h &&& 0x7fffff#32 ||| 0x800000#32) - q <<< (lo i &&& 31#32).toNat
    let mid := 1#32 <<<
      ((e + k &&& 0xffffff00#32) + (0#32 - (e + k &&& 255#32) &&& 255#32) &&& 31#32).toNat
    let x := up (l &&& 0xffffff00#32) ||| bit64 (rem == mid)
    ((lo x &&& 255#32 &&& ((bif l &&& 0x7fffffff#32 == 0#32 then q else
      bit !BitVec.slt (h ^^^ l) 0#32) &&& 255#32) &&& 255#32 ||| bit (BitVec.ult mid rem)) + q |||
        h &&& 0x80000000#32) = tail h l e k := by
  obtain ⟨n, hn, g⟩ := places_in he c d f
  rw [tail_places hn c d f g]
  dsimp only
  rw [shift_x64 hn u g, mid_x64 hn g, round_x64]
  rfl

/-- The code after a sum with a word from `small64`. -/
theorem tail_x64 (h l k : W) (he : Signed (-64) 256 e) :
    let i := k - (255#32 - e)
    if* BitVec.slt i 0#32 == subOver k (255#32 - e) i then
      (h &&& 0x80000000#32 ||| 0x7f800000#32) = tail h l e k
    else
      let i := k - (0xffffffe8#32 - e)
      if* k == 0xffffffe8#32 - e || !(BitVec.slt i 0#32 == subOver k (0xffffffe8#32 - e) i) then
        (h &&& 0x80000000#32) = tail h l e k
      else
        if* e + k == 0#32 || !(BitVec.slt (e + k) 0#32 == addOver e k (e + k)) then
          ∀ u : W64, lo u = k →
            let i := ((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
              (1#64 - up (e + k &&& 255#32) &&& 255#64)
            let q := (h &&& 0x7fffff#32 ||| 0x800000#32) >>> (lo i &&& 31#32).toNat
            let rem := (h &&& 0x7fffff#32 ||| 0x800000#32) - q <<< (lo i &&& 31#32).toNat
            let mid := 1#32 <<<
              ((e + k &&& 0xffffff00#32) + (0#32 - (e + k &&& 255#32) &&& 255#32) &&& 31#32).toNat
            let x := up (l &&& 0xffffff00#32) ||| bit64 (rem == mid)
            ((lo x &&& 255#32 &&& ((bif l &&& 0x7fffffff#32 == 0#32 then q else
              bit !BitVec.slt (h ^^^ l) 0#32) &&& 255#32) &&& 255#32 |||
                bit (BitVec.ult mid rem)) + q ||| h &&& 0x80000000#32) = tail h l e k
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = tail h l e k := by
  dsimp only
  rw [over_x64, under_x64]
  refine ⟨fun c => (tail_over (by simpa using c)).symm, fun c => ?_⟩
  have c : BitVec.slt k (255#32 - e) = true := by simpa using c
  refine ⟨fun d => (tail_under c (by simpa using d)).symm, fun d => ?_⟩
  have d : BitVec.slt (0xffffffe8#32 - e) k = true := by simpa using d
  rw [last_x64 he c d]
  exact ⟨fun f u _ => places_x64 h l k he c d f u, fun f => (tail_normal c d f).symm⟩

/-- The code after a sum of two normal numbers, and the code without a sum. -/
theorem tail_x64_sum (h l k : W) (he : Signed (-64) 256 e) :
    let i := k - (255#32 - e)
    if* BitVec.slt i 0#32 == subOver k (255#32 - e) i then
      (h &&& 0x80000000#32) + 0x7f800000#32 = tail h l e k
    else
      let i := k - (0xffffffe8#32 - e)
      if* k == 0xffffffe8#32 - e || !(BitVec.slt i 0#32 == subOver k (0xffffffe8#32 - e) i) then
        (h &&& 0x80000000#32) = tail h l e k
      else
        if* e + k == 0#32 || !(BitVec.slt (e + k) 0#32 == addOver e k (e + k)) then
          let m := (h &&& 0x7fffff#32) + 0x800000#32
          ∀ u : W64, lo u = k →
            let i := ((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
              (1#64 - up (e + k &&& 255#32) &&& 255#64)
            let q := m >>> (lo i &&& 31#32).toNat
            let rem := m - q <<< (lo i &&& 31#32).toNat
            let mid := 1#32 <<<
              ((e + k &&& 0xffffff00#32) + (0#32 - (e + k &&& 255#32) &&& 255#32) &&& 31#32).toNat
            let x := up (l &&& 0xffffff00#32) ||| bit64 (rem == mid)
            ((lo x &&& 255#32 &&& ((bif l &&& 0x7fffffff#32 == 0#32 then q else
              bit !BitVec.slt (h ^^^ l) 0#32) &&& 255#32) &&& 255#32 |||
                bit (BitVec.ult mid rem)) + q ||| h &&& 0x80000000#32) = tail h l e k
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = tail h l e k := by
  dsimp only
  rw [whole_sum, inf_sum]
  exact tail_x64 h l k he

/-- The code after a sum of the operands as they are: other tests first. -/
theorem tail_x64_plain (h l k : W) (he : Signed (-64) 256 e) :
    if* BitVec.slt k (255#32 - e) then
      if* BitVec.slt (0xffffffe8#32 - e) k then
        if* e + k == 0#32 || !(BitVec.slt (e + k) 0#32 == addOver e k (e + k)) then
          ∀ u : W64, lo u = k →
            let i := ((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
              (1#64 - up (e + k &&& 255#32) &&& 255#64)
            let q := (h &&& 0x7fffff#32 ||| 0x800000#32) >>> (lo i &&& 31#32).toNat
            let rem := (h &&& 0x7fffff#32 ||| 0x800000#32) - q <<< (lo i &&& 31#32).toNat
            let mid := 1#32 <<<
              ((e + k &&& 0xffffff00#32) + (0#32 - (e + k &&& 255#32) &&& 255#32) &&& 31#32).toNat
            let x := up (l &&& 0xffffff00#32) ||| bit64 (rem == mid)
            ((lo x &&& 255#32 &&& ((bif l &&& 0x7fffffff#32 == 0#32 then q else
              bit !BitVec.slt (h ^^^ l) 0#32) &&& 255#32) &&& 255#32 |||
                bit (BitVec.ult mid rem)) + q ||| h &&& 0x80000000#32) = tail h l e k
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = tail h l e k
      else (h &&& 0x80000000#32) = tail h l e k
    else (h &&& 0x80000000#32 ||| 0x7f800000#32) = tail h l e k := by
  refine ⟨fun c => ⟨fun d => ?_, fun d => (tail_under c d).symm⟩, fun c => (tail_over c).symm⟩
  rw [last_x64 he c d]
  exact ⟨fun f u _ => places_x64 h l k he c d f u, fun f => (tail_normal c d f).symm⟩

/-! ### The same for `word_cases`

`S` is what the function has to give, so that the rest to prove is `tail h l e k = S`. -/

section
variable {S : W} (he : Signed (-64) 256 e) (s : tail h l e k = S)
include he s

theorem tail_a64_of :
    if* BitVec.slt k (255#32 - e) then
      if* BitVec.slt (0xffffffe8#32 - e) k then
        if* BitVec.slt (e + k) 1#32 then
          let i := 1#32 - (e + k)
          let q := (h &&& 0x7fffff#32 ||| 0x800000#32) >>> (i &&& 31#32).toNat
          let mid := 1#32 <<< (0#32 - (e + k) &&& 31#32).toNat
          let rem := (h &&& 0x7fffff#32 ||| 0x800000#32) - q <<< (i &&& 31#32).toNat
          ((q + bif BitVec.ult mid rem then 1#32 else bit (rem == mid) &&&
            bif l &&& 0x7fffffff#32 == 0#32 then q else bit !BitVec.slt (h ^^^ l) 0#32) |||
              h &&& 0x80000000#32) = S
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = S
      else (h &&& 0x80000000#32) = S
    else (h &&& 0x80000000#32 ||| 0x7f800000#32) = S := by
  subst s
  exact tail_a64 h l k he

theorem tail_a64_sum_of :
    if* BitVec.slt k (255#32 - e) then
      if* BitVec.slt (0xffffffe8#32 - e) k then
        if* BitVec.slt (e + k) 1#32 then
          let m := (h &&& 0x7fffff#32) + 0x800000#32
          let i := 1#32 - (e + k)
          let q := m >>> (i &&& 31#32).toNat
          let mid := 1#32 <<< (0#32 - (e + k) &&& 31#32).toNat
          let rem := m - q <<< (i &&& 31#32).toNat
          ((q + bif BitVec.ult mid rem then 1#32 else bit (rem == mid) &&&
            bif l &&& 0x7fffffff#32 == 0#32 then q else bit !BitVec.slt (h ^^^ l) 0#32) |||
              h &&& 0x80000000#32) = S
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = S
      else (h &&& 0x80000000#32) = S
    else (h &&& 0x80000000#32) + 0x7f800000#32 = S := by
  subst s
  exact tail_a64_sum h l k he

theorem tail_x64_of :
    let i := k - (255#32 - e)
    if* BitVec.slt i 0#32 == subOver k (255#32 - e) i then
      (h &&& 0x80000000#32 ||| 0x7f800000#32) = S
    else
      let i := k - (0xffffffe8#32 - e)
      if* k == 0xffffffe8#32 - e || !(BitVec.slt i 0#32 == subOver k (0xffffffe8#32 - e) i) then
        (h &&& 0x80000000#32) = S
      else
        if* e + k == 0#32 || !(BitVec.slt (e + k) 0#32 == addOver e k (e + k)) then
          ∀ u : W64, lo u = k →
            let i := ((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
              (1#64 - up (e + k &&& 255#32) &&& 255#64)
            let q := (h &&& 0x7fffff#32 ||| 0x800000#32) >>> (lo i &&& 31#32).toNat
            let rem := (h &&& 0x7fffff#32 ||| 0x800000#32) - q <<< (lo i &&& 31#32).toNat
            let mid := 1#32 <<<
              ((e + k &&& 0xffffff00#32) + (0#32 - (e + k &&& 255#32) &&& 255#32) &&& 31#32).toNat
            let x := up (l &&& 0xffffff00#32) ||| bit64 (rem == mid)
            ((lo x &&& 255#32 &&& ((bif l &&& 0x7fffffff#32 == 0#32 then q else
              bit !BitVec.slt (h ^^^ l) 0#32) &&& 255#32) &&& 255#32 |||
                bit (BitVec.ult mid rem)) + q ||| h &&& 0x80000000#32) = S
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = S := by
  subst s
  exact tail_x64 h l k he

theorem tail_x64_sum_of :
    let i := k - (255#32 - e)
    if* BitVec.slt i 0#32 == subOver k (255#32 - e) i then
      (h &&& 0x80000000#32) + 0x7f800000#32 = S
    else
      let i := k - (0xffffffe8#32 - e)
      if* k == 0xffffffe8#32 - e || !(BitVec.slt i 0#32 == subOver k (0xffffffe8#32 - e) i) then
        (h &&& 0x80000000#32) = S
      else
        if* e + k == 0#32 || !(BitVec.slt (e + k) 0#32 == addOver e k (e + k)) then
          let m := (h &&& 0x7fffff#32) + 0x800000#32
          ∀ u : W64, lo u = k →
            let i := ((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
              (1#64 - up (e + k &&& 255#32) &&& 255#64)
            let q := m >>> (lo i &&& 31#32).toNat
            let rem := m - q <<< (lo i &&& 31#32).toNat
            let mid := 1#32 <<<
              ((e + k &&& 0xffffff00#32) + (0#32 - (e + k &&& 255#32) &&& 255#32) &&& 31#32).toNat
            let x := up (l &&& 0xffffff00#32) ||| bit64 (rem == mid)
            ((lo x &&& 255#32 &&& ((bif l &&& 0x7fffffff#32 == 0#32 then q else
              bit !BitVec.slt (h ^^^ l) 0#32) &&& 255#32) &&& 255#32 |||
                bit (BitVec.ult mid rem)) + q ||| h &&& 0x80000000#32) = S
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = S := by
  subst s
  exact tail_x64_sum h l k he

theorem tail_x64_plain_of :
    if* BitVec.slt k (255#32 - e) then
      if* BitVec.slt (0xffffffe8#32 - e) k then
        if* e + k == 0#32 || !(BitVec.slt (e + k) 0#32 == addOver e k (e + k)) then
          ∀ u : W64, lo u = k →
            let i := ((u &&& 0xffffffffffffff00#64) + 1#64 &&& 0xffffffffffffff00#64) +
              (1#64 - up (e + k &&& 255#32) &&& 255#64)
            let q := (h &&& 0x7fffff#32 ||| 0x800000#32) >>> (lo i &&& 31#32).toNat
            let rem := (h &&& 0x7fffff#32 ||| 0x800000#32) - q <<< (lo i &&& 31#32).toNat
            let mid := 1#32 <<<
              ((e + k &&& 0xffffff00#32) + (0#32 - (e + k &&& 255#32) &&& 255#32) &&& 31#32).toNat
            let x := up (l &&& 0xffffff00#32) ||| bit64 (rem == mid)
            ((lo x &&& 255#32 &&& ((bif l &&& 0x7fffffff#32 == 0#32 then q else
              bit !BitVec.slt (h ^^^ l) 0#32) &&& 255#32) &&& 255#32 |||
                bit (BitVec.ult mid rem)) + q ||| h &&& 0x80000000#32) = S
        else (h &&& 0x80000000#32 ||| (e + k) <<< 23 ||| h &&& 0x7fffff#32) = S
      else (h &&& 0x80000000#32) = S
    else (h &&& 0x80000000#32 ||| 0x7f800000#32) = S := by
  subst s
  exact tail_x64_plain h l k he
end

end

end AsIf.Machine.Math32
