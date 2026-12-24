import AsIf.Machine.Math64.Log
import AsIf.Machine.Math64.PowerRound

/-!
`asif_m64_log_exact` in machine code: the sum of the two doubles without their common sign in two
words, the two roundings around it, and the comparison with the midpoint between them.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range PowerRound

/-! ### The number without its sign -/

theorem xor_sign (a : W64) :
    a ^^^ (a &&& 0x8000000000000000#64) = a &&& 0x7fffffffffffffff#64 := by
  have key : ∀ i < 64, (0x7fffffffffffffff#64).getLsbD i = !(0x8000000000000000#64).getLsbD i := by
    decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, key i hi]
  cases a.getLsbD i <;> cases (0x8000000000000000#64).getLsbD i <;> rfl

theorem sign_shr (a : W64) :
    lo ((a &&& 0x8000000000000000#64) >>> 63) = bit (BitVec.slt a 0#64) := by
  rw [show (a &&& 0x8000000000000000#64) >>> 63 = a >>> 63 by
    rw [BitVec.ushiftRight_and_distrib]
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show ((0x8000000000000000#64) >>> 63).toNat = 2^1 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega, top64, lo_bit64]

/-- The low double in units of the last place of the sum, as an integer. -/
def exactT (a b : W64) : W64 :=
  let x := dmul (b ^^^ a &&& 0x8000000000000000#64)
    (0x86f0000000000000#64 - (a &&& 0x7ff0000000000000#64))
  cond (dlt (dabs x) 0x43e0000000000000#64) (d2i64 x) 0#64

/-- The two words of the sum, and its exponent. -/
def exactL (a b : W64) : W64 := exactT a b + a <<< 61
def exactH (a b : W64) : W64 :=
  (exactT a b).sshiftRight 63 + (a >>> 3 &&& 0x1ffffffffffff#64) +
    bit64 (carryOut (exactT a b) (a <<< 61) false) + 0x2000000000000#64
def exactE (a : W64) : W := (lo (a >>> 52) &&& 0x7ff#32) - 0x470#32

theorem to_fix_abs (a b : W64) :
    asif_m64_to_fix (a ^^^ (a &&& 0x8000000000000000#64)) (b ^^^ (a &&& 0x8000000000000000#64)) =
      ⟨wide (exactH a b) (exactL a b), exactE a⟩ := by
  have t : fixT (a &&& 0x7fffffffffffffff#64) (b ^^^ (a &&& 0x8000000000000000#64)) =
      exactT a b := by
    unfold fixT exactT
    rw [BitVec.and_assoc]
    rfl
  have l : (a &&& 0x7fffffffffffffff#64) <<< 61 = a <<< 61 := by
    apply BitVec.eq_of_toNat_eq
    have := abs_toNat a
    unfold dabs at this
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, this]
    omega
  have h : (a &&& 0x7fffffffffffffff#64) >>> 3 &&& 0x1ffffffffffff#64 =
      a >>> 3 &&& 0x1ffffffffffff#64 := by
    rw [BitVec.ushiftRight_and_distrib, BitVec.and_assoc]
    rfl
  have e : lo ((a &&& 0x7fffffffffffffff#64) >>> 52) = lo (a >>> 52) &&& 0x7ff#32 := by
    rw [BitVec.ushiftRight_and_distrib, lo_and]
    rfl
  rw [xor_sign, to_fix_wide]
  unfold fixH
  rw [t, l, h, e]
  rfl

/-- What `nearest` asks for. -/
theorem exact_pre (a b : W64) :
    exactH a b - bit64 (BitVec.ult (exactL a b) (exactH a b)) ≠ 0#64 ∧
    exactH a b + bit64 (carryOut (exactL a b) (exactH a b) false) ≠ 0#64 ∧
    (exactE a).toInt + 1149 < 2147483648 := by
  obtain ⟨v0, v1, e0, e1⟩ := Defined.to_fix_range (a ^^^ (a &&& 0x8000000000000000#64))
    (b ^^^ (a &&& 0x8000000000000000#64))
  rw [to_fix_abs] at v0 v1 e0 e1
  dsimp only at v0 v1 e0 e1
  rw [wide_toNat] at v0 v1
  have := (exactL a b).isLt
  have k (p : Bool) : (bit64 p).toNat ≤ 1 := by cases p <;> decide
  have k0 := k (BitVec.ult (exactL a b) (exactH a b))
  have k1 := k (carryOut (exactL a b) (exactH a b) false)
  generalize bit64 (BitVec.ult (exactL a b) (exactH a b)) = p at *
  generalize bit64 (carryOut (exactL a b) (exactH a b) false) = q at *
  generalize exactH a b = h at *
  refine ⟨fun g => ?_, fun g => ?_, by omega⟩
  · have := congrArg BitVec.toNat g
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  · have := congrArg BitVec.toNat g
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega

/-! ### The two roundings -/

/-- The sum less (`up = false`) or more its own part `2^-64`, rounded. -/
def exactC (a b : W64) (up : Bool) : W64 :=
  bif up then asif_m64_nearest ((exactH a b + bit64 (carryOut (exactL a b) (exactH a b) false)) ++
    (exactL a b + exactH a b)) (exactE a)
  else asif_m64_nearest ((exactH a b - bit64 (BitVec.ult (exactL a b) (exactH a b))) ++
    (exactL a b - exactH a b)) (exactE a)

theorem log_exact_eq (n : Nat) (a b m e mb : W64) (eb : W) :
    asif_m64_log_exact n a b ⟨m, e⟩ mb eb =
    cond (exactC a b false == exactC a b true)
      (some ((a &&& 0x8000000000000000#64) + exactC a b false))
      ((asif_m64_ln_side n (bit (BitVec.slt a 0#64)) (asif_m64_mid (exactC a b false)).m
        (0#32 - (asif_m64_mid (exactC a b false)).e) mb eb (m <<< 5) (lo e - 0x432#32)).bind
        fun above => some ((a &&& 0x8000000000000000#64) +
          cond (above == bit (BitVec.slt a 0#64)) (exactC a b false + 1#64)
            (exactC a b false))) := by
  have d (h l : W64) : wide h l >>> 64 = wide 0#64 h := by
    apply BitVec.eq_of_toNat_eq
    have := l.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, wide_toNat, wide_toNat,
      BitVec.toNat_ofNat]
    omega
  have k (o : Option W) (g : W → W64) :
      (match o with | none => none | some above => some (g above)) =
        o.bind fun above => some (g above) := by cases o <;> rfl
  unfold asif_m64_log_exact
  dsimp only
  rw [to_fix_abs]
  dsimp only
  rw [d, wide_sub, wide_add, BitVec.sub_zero, BitVec.add_zero, setWidth_eq_lo, sign_shr]
  rw [show asif_m64_nearest (wide (exactH a b - bit64 (BitVec.ult (exactL a b) (exactH a b)))
      (exactL a b - exactH a b)) (exactE a) = exactC a b false from rfl,
    show asif_m64_nearest (wide (exactH a b + bit64 (carryOut (exactL a b) (exactH a b) false))
      (exactL a b + exactH a b)) (exactE a) = exactC a b true from rfl]
  cases exactC a b false == exactC a b true
  · exact k _ _
  · rfl

/-- The shape of `log_exact_eq`, for any functions: the kernel must not open the roundings. -/
theorem two_ways {f : Nat → Option W64} {g : Nat → Option W} {p : Bool} {x : W64} {F : W → W64}
    (eq : ∀ n, f n = cond p (some x) ((g n).bind fun above => some (F above))) (mono : Mono g) :
    Mono f ∧ (Ends f →
      (p = true → x = limit f) ∧ (p = false → Ends g ∧ F (limit g) = limit f)) := by
  obtain rfl : f = fun n => cond p (some x) ((g n).bind fun above => some (F above)) := funext eq
  refine ⟨Mono.cond (Mono.some _) (Mono.bind mono fun _ => Mono.some _), fun h => ?_⟩
  cases p
  · refine ⟨nofun, fun _ => ⟨Ends.of_bind h, ?_⟩⟩
    exact ((limit_bind mono (fun _ => Mono.some _) h).2.trans (limit_some fun _ => rfl)).symm
  · exact ⟨fun _ => (limit_some fun _ => rfl).symm, nofun⟩

theorem log_exact_mono (a b : W64) (n : Sscaled) (mb : W64) (eb : W) :
    Mono fun k => asif_m64_log_exact k a b n mb eb :=
  (two_ways (fun k => log_exact_eq k a b n.m n.e mb eb) (ln_side_mono ..)).1

/-- The significand in the form that `ln_side` takes. -/
theorem significand_shl {m : W64} (h : 2^52 ≤ m.toNat ∧ m.toNat < 2^53) : Mantissa (m <<< 5) := by
  unfold Mantissa
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The last sum, in the order of the code. -/
theorem add_above (c s : W64) (q : W) (p : Bool) :
    c + bit64 (up q == bit64 p) + s = s + cond (q == bit p) (c + 1#64) c := by
  rw [show bit64 p = up (bit p) from (up_bit _).symm, up_beq, BitVec.add_comm]
  cases q == bit p
  · exact congrArg _ (BitVec.add_zero c)
  · rfl

/-- The two ways through the function. The code gives `c`, `y` and `s`. -/
theorem log_exact_way {a b m e mb c y : W64} {eb s : W} (hc : c = exactC a b false)
    (hy : y = (asif_m64_mid c).m) (hs : s = 0#32 - (asif_m64_mid c).e)
    (hm : 2^52 ≤ m.toNat ∧ m.toNat < 2^53) (hb : mb = 0#64 ∨ Mantissa mb)
    (h : Ends fun n => asif_m64_log_exact n a b ⟨m, e⟩ mb eb) :
    ((c == exactC a b true) = true → c + (a &&& 0x8000000000000000#64) =
      limit fun n => asif_m64_log_exact n a b ⟨m, e⟩ mb eb) ∧
    ((c == exactC a b true) = false →
      ((mb = 0#64 ∨ Mantissa mb) ∧ Mantissa (m <<< 5) ∧
        Ends fun n => asif_m64_ln_side n (bit (BitVec.slt a 0#64)) y s mb eb (m <<< 5)
          (lo e - 0x432#32)) ∧
      c + bit64 (up (limit fun n => asif_m64_ln_side n (bit (BitVec.slt a 0#64)) y s mb eb (m <<< 5)
        (lo e - 0x432#32)) == bit64 (BitVec.slt a 0#64)) + (a &&& 0x8000000000000000#64) =
        limit fun n => asif_m64_log_exact n a b ⟨m, e⟩ mb eb) := by
  subst hy hs hc
  obtain ⟨one, two⟩ := (two_ways (fun k => log_exact_eq k a b m e mb eb) (ln_side_mono ..)).2 h
  refine ⟨fun g => (BitVec.add_comm ..).trans (one g), fun g => ?_⟩
  obtain ⟨ends, val⟩ := two g
  exact ⟨⟨hb, significand_shl hm, ends⟩, (add_above ..).trans val⟩

/-! ### The midpoint -/

theorem shl_one (c : W64) : c <<< 1 = c + c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- Its bits and its scale, as both machines compute them from `midM`. -/
theorem mid_args (c : W64) :
    midM c <<< ((clz64 (midM c)).toNat % 64) = (asif_m64_mid c).m ∧
    lo (clz64 (midM c)) - (bif BitVec.ult c 0x10000000000000#64 then 0xfffffbcd#32
      else lo (c >>> 52) - 0x434#32) = 0#32 - (asif_m64_mid c).e := by
  rw [mid_eq, clz64_up (midM_ne c), up_mod_64, lo_up, Nat.mod_eq_of_lt (clzll_lt _), exponent_zero]
  refine ⟨rfl, ?_⟩
  dsimp only
  generalize clzll (midM c) = z
  generalize lo (c >>> 52) = b
  cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    bv_omega

end AsIf.Machine.Math64
