import AsIf.Machine.Math64.Atan

/-!
The ways through `as_if_atan_cr`, one theorem for each, with the fields of the word that the
machines compare.
-/

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace AsIf.Machine.Math64.Atan

/-! ### The word without its sign, and the fields of it that the machines compare -/

section
variable (x : W64)

theorem mag_toNat : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2^63 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem field_52 : (x >>> 52 &&& 0x7ff#64).toNat = x.toNat / 2^52 % 2^11 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 11

theorem field_54 : (x >>> 54 &&& 511#64).toNat = x.toNat / 2^54 % 2^9 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 9

theorem mag_exponent : (x &&& 0x7fffffffffffffff#64) >>> 52 = x >>> 52 &&& 0x7ff#64 := by
  rw [BitVec.ushiftRight_and_distrib]; rfl

/-- The significand of a normal number, with a sum in place of a union. -/
theorem mag_significand :
    (x &&& 0x7fffffffffffffff#64) &&& 0xfffffffffffff#64 ||| 0x10000000000000#64 =
      (x &&& 0xfffffffffffff#64) + 0x10000000000000#64 := by
  rw [BitVec.and_assoc, show 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64 = 0xfffffffffffff#64
    from rfl, or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero)]
end

theorem ult_true {w : Nat} {a b : BitVec w} : BitVec.ult a b = true ↔ a.toNat < b.toNat :=
  BitVec.ult_iff_lt
theorem ult_false {w : Nat} {a b : BitVec w} : BitVec.ult a b = false ↔ b.toNat ≤ a.toNat := by
  rw [← Bool.not_eq_true, ult_true, Nat.not_lt]
theorem ule_true {w : Nat} {a b : BitVec w} : BitVec.ule a b = true ↔ a.toNat ≤ b.toNat :=
  BitVec.ule_iff_le
theorem ule_false {w : Nat} {a b : BitVec w} : BitVec.ule a b = false ↔ b.toNat < a.toNat := by
  rw [← Bool.not_eq_true, ule_true, Nat.not_le]

theorem below_437 {x u : W64} (hu : x &&& 0x7fffffffffffffff#64 = u) :
    BitVec.ult (x >>> 52 &&& 0x7ff#64) 0x437#64 = true ↔ u.toNat < 0x4370000000000000 := by
  rw [ult_true, field_52, ← hu, mag_toNat, show (0x437#64).toNat = 0x437 from rfl]
  omega

theorem below_3e4 {x u : W64} (hu : x &&& 0x7fffffffffffffff#64 = u) :
    BitVec.ult (x >>> 54 &&& 511#64) 249#64 = true ↔ u.toNat < 0x3e40000000000000 := by
  rw [ult_true, field_54, ← hu, mag_toNat, show (249#64).toNat = 249 from rfl]
  omega

/-- A compare of the exponent field is a compare of the number without its sign. -/
theorem below_field {x u : W64} (hu : x &&& 0x7fffffffffffffff#64 = u) (k : W64) :
    BitVec.ult (x >>> 52 &&& 0x7ff#64) k = true ↔ u.toNat < k.toNat * 2^52 := by
  rw [ult_true, field_52, ← hu, mag_toNat, ← Nat.div_lt_iff_lt_mul (by decide)]
  omega

theorem above_field {x u k : W64} (hu : x &&& 0x7fffffffffffffff#64 = u)
    (h : BitVec.ult (x >>> 52 &&& 0x7ff#64) k = false) : k.toNat * 2^52 ≤ u.toNat :=
  Nat.not_lt.mp (mt (below_field hu k).mpr (Bool.eq_false_iff.mp h))

/-- The sign of `x` on a positive constant, as x86 and AArch64 set it. -/
theorem sign_x86 (x c : W64) (h : 0x8000000000000000#64 &&& c = 0#64) :
    (x &&& 0x8000000000000000#64) + c = x &&& 0x8000000000000000#64 ||| c :=
  (or_eq_add (by rw [BitVec.and_assoc, h]; exact BitVec.and_zero)).symm

theorem sign_arm (x c : W64) (h : 0x7fffffffffffffff#64 &&& c = c) :
    dneg 0xffffffffffffffff#64 &&& c ||| x &&& ~~~dneg 0xffffffffffffffff#64 =
      x &&& 0x8000000000000000#64 ||| c := by
  rw [show dneg 0xffffffffffffffff#64 = 0x7fffffffffffffff#64 from by decide, h, BitVec.or_comm]
  rfl

theorem sign_bit (x : W64) : x &&& 0x8000000000000000#64 =
    cond (BitVec.slt x 0#64) 0x8000000000000000#64 0#64 := by
  rw [show 0x8000000000000000#64 = BitVec.twoPow 64 63 from rfl, BitVec.and_twoPow,
    show BitVec.slt x 0#64 = x.getLsbD 63 from BitVec.slt_zero_eq_msb.trans rfl]
  cases x.getLsbD 63 <;> rfl

/-- The sign as x86 has it from `movmskpd`. The second bit comes from the upper half of the
register and is shifted out. -/
theorem sign_mask (x : W64) (b : Bool) : (bit64 (BitVec.slt x 0#64) ||| bit64 b <<< 1) <<< 63 =
    x &&& 0x8000000000000000#64 := by
  rw [sign_bit]; cases BitVec.slt x 0#64 <;> cases b <;> rfl

theorem left_bit (x : W64) : lo (x >>> 63) = bit (BitVec.slt x 0#64) := by
  have l := x.isLt
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]
  apply BitVec.eq_of_toNat_eq
  unfold lo
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : 2^63 ≤ x.toNat
  · rw [show decide (2^(64-1) ≤ x.toNat) = true from decide_eq_true h]
    show _ = 1; omega
  · rw [show decide (2^(64-1) ≤ x.toNat) = false from decide_eq_false h]
    show _ = 0; omega

/-- The test `x > -1` of AArch64, `cmn x, #1` and the flags. -/
theorem not_left (x : W64) : (!x == 0xffffffffffffffff#64 && BitVec.slt (x + 1#64) 0#64 ==
    BitVec.slt ((x ^^^ x + 1#64) &&& (x + 1#64 ^^^ 1#64)) 0#64) = !BitVec.slt x 0#64 := by
  simp only [BitVec.slt_zero_eq_msb, BitVec.msb_and, BitVec.msb_xor]
  rw [show (1#64).msb = false from rfl, Bool.xor_false]
  have l := x.isLt
  have a : (x + 1#64).toNat = (x.toNat + 1) % 2^64 := BitVec.toNat_add ..
  cases p : x.msb <;> cases q : (x + 1#64).msb <;> cases r : x == 0xffffffffffffffff#64 <;>
    first
    | rfl
    | (exfalso
       rw [BitVec.msb_eq_decide] at p q
       first
       | rw [beq_iff_eq] at r
         rw [r] at p
         simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat] at p q
         omega
       | rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj] at r
         simp only [decide_eq_true_eq, decide_eq_false_iff_not, a, BitVec.toNat_ofNat] at p q r
         omega)

/-! ### The last step of the public functions -/

/-- Take the rounded pair when it is sure, and search otherwise. -/
def finish (r : Sguess) (near : W64 → Nat → Option W64) (g : W64 → W64) (n : Nat) : Option W64 :=
  cond (r.sure == 0#32) ((near r.c n).bind fun c => some (g c)) (some (g r.c))

section
variable {f : Nat → Option W64} {r : Sguess} {near : W64 → Nat → Option W64} {g : W64 → W64}

theorem finish_mono (m : ∀ c, Mono (near c)) : Mono (finish r near g) :=
  .cond (.bind (m _) fun _ => .some _) (.some _)

theorem finish_sure (e : ∀ n, f n = finish r near g n) (s : (r.sure == 0#32) = false) :
    limit f = g r.c := limit_some fun n => by rw [e, finish, s]; rfl

theorem finish_near (e : ∀ n, f n = finish r near g n) (m : Mono (near r.c))
    (s : (r.sure == 0#32) = true) (h : Ends f) :
    Ends (near r.c) ∧ limit f = g (limit (near r.c)) :=
  near_limit (fun n => by rw [e, finish, s]; rfl) m h
end

/-- The last step as the machines have it: `g'` is the end of the source with its operands in
another order. -/
theorem finish_goal {f : Nat → Option W64} {r : Sguess} {near : W64 → Nat → Option W64}
    {g g' : W64 → W64} (e : ∀ n, f n = finish r near g n) (m : ∀ c, Mono (near c)) (h : Ends f)
    (c : ∀ w, g' w = g w) : if* r.sure == 0#32 then
      Ends (near r.c) ∧ g' (limit (near r.c)) = limit f else g' r.c = limit f :=
  ⟨fun s => ⟨(finish_near e (m _) s h).1, (c _).trans (finish_near e (m _) s h).2.symm⟩,
    fun s => (c _).trans (finish_sure e s).symm⟩

/-- A choice between two results. -/
theorem branch_cond {b : Bool} {v w l : W64} :
    (if* b then v = l else w = l) ↔ cond b v w = l := by
  cases b
  · exact branch_false
  · exact branch_true

/-! ### `as_if_atan_cr` -/

section
variable {u : W64}
theorem big_true (h : 0x4370000000000000 ≤ u.toNat) :
    BitVec.ule 0x4370000000000000#64 u = true := ule_true.mpr h
theorem big_false (h : u.toNat < 0x4370000000000000) :
    BitVec.ule 0x4370000000000000#64 u = false := ule_false.mpr h
theorem nan_true (h : 0x7ff0000000000000 < u.toNat) :
    BitVec.ult 0x7ff0000000000000#64 u = true := ult_true.mpr h
theorem nan_false (h : u.toNat ≤ 0x7ff0000000000000) :
    BitVec.ult 0x7ff0000000000000#64 u = false := ult_false.mpr h
theorem tiny_true (h : u.toNat < 0x3e40000000000000) :
    BitVec.ult u 0x3e40000000000000#64 = true := ult_true.mpr h
theorem tiny_false (h : 0x3e40000000000000 ≤ u.toNat) :
    BitVec.ult u 0x3e40000000000000#64 = false := ult_false.mpr h
end

/-- The rounded pair. -/
def atanGuess (u : W64) : Sguess := asif_m64_dd_near (asif_m64_atan_word u) 67#32

theorem atan_cr_eq (x : W64) (n : Nat) : as_if_atan_cr n x =
    cond (BitVec.ule 0x4370000000000000#64 (x &&& 0x7fffffffffffffff#64))
      (cond (BitVec.ult 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64)) (some (dadd x x))
        (some (x &&& 0x8000000000000000#64 ||| 0x3ff921fb54442d18#64)))
      (cond (BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3e40000000000000#64) (some x)
        (cond ((atanGuess (x &&& 0x7fffffffffffffff#64)).sure != 0#32)
          (some (x &&& 0x8000000000000000#64 ||| (atanGuess (x &&& 0x7fffffffffffffff#64)).c))
          ((asif_m64_atan2_near n ((x &&& 0xfffffffffffff#64) + 0x10000000000000#64)
            0x10000000000000#64 (lo (x >>> 52 &&& 0x7ff#64) - 1023#32) 0#32
            (atanGuess (x &&& 0x7fffffffffffffff#64)).c).bind
            fun c => some (x &&& 0x8000000000000000#64 ||| c)))) := by
  rw [← mag_exponent, ← mag_significand]
  unfold as_if_atan_cr atanGuess lo
  dsimp only
  cases asif_m64_atan2_near n .. <;> rfl

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atan_mono (x : W64) : Mono (as_if_atan_cr · x) := by
  simp only [Atan.atan_cr_eq]
  exact .cond (.cond (.some _) (.some _)) (.cond (.some _) (.cond (.some _)
    (.bind (atan2_near_mono ..) fun _ => .some _)))

end AsIf.Machine.Math64

namespace AsIf.Machine.Math64.Atan

section
variable {x u : W64}

theorem atan_nan_way (hu : x &&& 0x7fffffffffffffff#64 = u) (h : 0x7ff0000000000000 < u.toNat) :
    limit (as_if_atan_cr · x) = dadd x x := limit_some fun n => by
  rw [atan_cr_eq, hu, big_true (Nat.le_of_lt (Nat.lt_trans (by decide) h)), nan_true h]; rfl

theorem atan_big_way (hu : x &&& 0x7fffffffffffffff#64 = u) (h0 : 0x4370000000000000 ≤ u.toNat)
    (h : u.toNat ≤ 0x7ff0000000000000) : limit (as_if_atan_cr · x) =
      x &&& 0x8000000000000000#64 ||| 0x3ff921fb54442d18#64 := limit_some fun n => by
  rw [atan_cr_eq, hu, big_true h0, nan_false h]; rfl

theorem atan_tiny_way (hu : x &&& 0x7fffffffffffffff#64 = u) (h : u.toNat < 0x3e40000000000000) :
    limit (as_if_atan_cr · x) = x := limit_some fun n => by
  rw [atan_cr_eq, hu, big_false (Nat.lt_trans h (by decide)), tiny_true h]; rfl

theorem atan_sure_way (hu : x &&& 0x7fffffffffffffff#64 = u) (h0 : 0x3e40000000000000 ≤ u.toNat)
    (h1 : u.toNat < 0x4370000000000000) (s : ((atanGuess u).sure == 0#32) = false) :
    limit (as_if_atan_cr · x) = x &&& 0x8000000000000000#64 ||| (atanGuess u).c :=
  limit_some fun n => by
    rw [atan_cr_eq, hu, big_false h1, tiny_false h0, bne, s]; rfl

theorem atan_near_way (hu : x &&& 0x7fffffffffffffff#64 = u) (h0 : 0x3e40000000000000 ≤ u.toNat)
    (h1 : u.toNat < 0x4370000000000000) (s : ((atanGuess u).sure == 0#32) = true)
    (h : Ends (as_if_atan_cr · x)) :
    (Ends fun n => asif_m64_atan2_near n ((x &&& 0xfffffffffffff#64) + 0x10000000000000#64)
      0x10000000000000#64 (lo (x >>> 52 &&& 0x7ff#64) - 1023#32) 0#32 (atanGuess u).c) ∧
    limit (as_if_atan_cr · x) = x &&& 0x8000000000000000#64 |||
      limit fun n => asif_m64_atan2_near n ((x &&& 0xfffffffffffff#64) + 0x10000000000000#64)
        0x10000000000000#64 (lo (x >>> 52 &&& 0x7ff#64) - 1023#32) 0#32 (atanGuess u).c :=
  near_limit (fun n => by
    rw [atan_cr_eq, hu, big_false h1, tiny_false h0, bne, s]; rfl) (atan2_near_mono ..) h
end

/-! ### `as_if_atanpi_cr` -/

/-- The rounded pair. -/
def atanpiGuess (u : W64) : Sguess :=
  asif_m64_dd_near (asif_m64_atan_half_turns (asif_m64_atan_word u)) 67#32

theorem atanpi_cr_eq {x u : W64} (hu : x &&& 0x7fffffffffffffff#64 = u) (n : Nat) :
    as_if_atanpi_cr n x =
    cond (BitVec.ule 0x4370000000000000#64 u)
      (cond (BitVec.ult 0x7ff0000000000000#64 u) (some (dadd x x))
        (some (x &&& 0x8000000000000000#64 ||| 0x3fe0000000000000#64)))
      (cond (u == 0#64) (some x)
        (cond (u == 0x3ff0000000000000#64)
          (some (x &&& 0x8000000000000000#64 ||| 0x3fd0000000000000#64))
          (finish (cond (BitVec.ult u 0x3db0000000000000#64) (asif_m64_atanpi_tiny u)
              (atanpiGuess u))
            (fun c n => asif_m64_atanpi_near n u c) (x &&& 0x8000000000000000#64 ||| ·) n))) := by
  rw [← hu]
  unfold as_if_atanpi_cr finish atanpiGuess
  dsimp only
  rw [bne, Bool.cond_not]
  cases asif_m64_atanpi_near n .. <;> rfl

theorem pos_of_ne {u : W64} (h : (u == 0#64) = false) : 0 < u.toNat := by
  rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj] at h
  exact Nat.pos_of_ne_zero h

/-- What is left of `as_if_atanpi_cr` on both machines. -/
theorem atanpi_goal (P : Places) {x u : W64} (hu : x &&& 0x7fffffffffffffff#64 = u)
    (hp : Ends (as_if_atanpi_cr · x)) :
    if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 0x437#64 then
      if* u == 0#64 then x = limit (as_if_atanpi_cr · x) else
      if* u == 0x3ff0000000000000#64 then
        x &&& 0x8000000000000000#64 ||| 0x3fd0000000000000#64 = limit (as_if_atanpi_cr · x) else
      if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 987#64 then
        (0 < u.toNat ∧ u.toNat < 0x7ff0000000000000) ∧
          if* (asif_m64_atanpi_tiny u).sure == 0#32 then
            (Ends fun n => asif_m64_atanpi_near n u (asif_m64_atanpi_tiny u).c) ∧
              (limit fun n => asif_m64_atanpi_near n u (asif_m64_atanpi_tiny u).c) |||
                x &&& 0x8000000000000000#64 = limit (as_if_atanpi_cr · x) else
          (asif_m64_atanpi_tiny u).c ||| x &&& 0x8000000000000000#64 =
            limit (as_if_atanpi_cr · x) else
        u.toNat < 0x4370000000000000 ∧
          (Float64.finite (asif_m64_atan_half_turns (asif_m64_atan_word u)).hi ∧
            Float64.finite (asif_m64_atan_half_turns (asif_m64_atan_word u)).lo) ∧
          if* (atanpiGuess u).sure == 0#32 then
            (Ends fun n => asif_m64_atanpi_near n u (atanpiGuess u).c) ∧
              (limit fun n => asif_m64_atanpi_near n u (atanpiGuess u).c) |||
                x &&& 0x8000000000000000#64 = limit (as_if_atanpi_cr · x) else
          (atanpiGuess u).c ||| x &&& 0x8000000000000000#64 = limit (as_if_atanpi_cr · x)
    else if* BitVec.ult u 0x7ff0000000000001#64 then
      x &&& 0x8000000000000000#64 ||| 0x3fe0000000000000#64 = limit (as_if_atanpi_cr · x)
    else dadd x x = limit (as_if_atanpi_cr · x) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h1 := (below_field hu _).mp h1
    have b1 := big_false h1
    refine ⟨fun z => (limit_some fun n => by rw [atanpi_cr_eq hu, b1, z]; rfl).symm, fun z => ?_⟩
    refine ⟨fun o => (limit_some fun n => by rw [atanpi_cr_eq hu, b1, z, o]; rfl).symm, fun o => ?_⟩
    refine ⟨fun h0 => ⟨⟨pos_of_ne z, Nat.lt_trans h1 (by decide)⟩, ?_⟩, fun h0 => ?_⟩
    · have b0 : BitVec.ult u 0x3db0000000000000#64 = true := ult_true.mpr ((below_field hu _).mp h0)
      exact finish_goal (fun n => by rw [atanpi_cr_eq hu, b1, z, o, b0]; rfl)
        (Math64.atanpi_near_mono u) hp fun w => BitVec.or_comm ..
    · have h0 := above_field hu h0
      have b0 : BitVec.ult u 0x3db0000000000000#64 = false := ult_false.mpr h0
      have fin := Places.atan_half_turns (P.atan u h0 h1)
      exact ⟨h1, ⟨fin.hi, fin.lo⟩, finish_goal (fun n => by
        rw [atanpi_cr_eq hu, b1, z, o, b0]; rfl) (Math64.atanpi_near_mono u) hp
          fun w => BitVec.or_comm ..⟩
  · have b1 := big_true (above_field hu h1)
    exact ⟨fun h => (limit_some fun n => by
        rw [atanpi_cr_eq hu, b1, nan_false (Nat.le_of_lt_succ (ult_true.mp h))]; rfl).symm,
      fun h => (limit_some fun n => by
        rw [atanpi_cr_eq hu, b1, nan_true (ult_false.mp h)]; rfl).symm⟩

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atanpi_mono (x : W64) : Mono (as_if_atanpi_cr · x) := by
  simp only [Atan.atanpi_cr_eq rfl]
  exact .cond (.cond (.some _) (.some _)) (.cond (.some _) (.cond (.some _)
    (Atan.finish_mono (atanpi_near_mono _))))

end AsIf.Machine.Math64
