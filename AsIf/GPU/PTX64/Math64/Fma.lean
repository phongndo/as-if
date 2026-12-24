import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.Exact
import AsIf.Machine.Math64.Fma

/-!
**The PTX text of `as_if_fma_cr` computes the Lean definition**, for all words. The ways through the
signs and the order are those of AsIf/Machine/Math64/Fma.lean. New here are the shifts of two words,
where a shift by 64 or more gives 0, and the tests that Clang writes for a GPU.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Fma

open Math64.Fma

/-! ### Shifts of two words, for a count below 128 -/

theorem low_count {d : W64} (n : BitVec.ult d 127#64 = true) : (lo d).toNat = d.toNat := by
  have : d.toNat < 127 := of_decide_eq_true n
  rw [lo_toNat]; omega

/-- A shift to the left by `d`, which is 0 from 64 on. -/
theorem shl_code (l d : W64) (n : BitVec.ult d 127#64 = true) :
    (bif BitVec.ult (lo d) 64#32 then l <<< (d.toNat % 64) else 0#64) = l <<< (d.toNat % 128) := by
  rw [ult64, low_count n, ← shl_fold, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (of_decide_eq_true n : d.toNat < 127) (by decide) : d.toNat < 128)]

/-- The upper word of a pair after a shift to the left, as NVPTX computes it. -/
theorem shlHi_code (h l d : W64) (n : BitVec.ult d 127#64 = true) :
    (bif BitVec.slt (lo d) 64#32 then
        (bif BitVec.ult (lo d) 64#32 then h <<< (d.toNat % 64) else 0#64) |||
          bif BitVec.ult (64#32 - lo d) 64#32 then l >>> ((64#64 - d).toNat % 64) else 0#64
      else bif BitVec.ult (lo d - 64#32) 64#32 then l <<< ((d - 64#64).toNat % 64) else 0#64) =
      shlHi h l (d.toNat % 128) := by
  have key : ∀ k < 127, BitVec.slt (lo (BitVec.ofNat 64 k)) 64#32 = decide (k < 64) ∧
      BitVec.ult (lo (BitVec.ofNat 64 k)) 64#32 = decide (k < 64) ∧
      BitVec.ult (64#32 - lo (BitVec.ofNat 64 k)) 64#32 = decide (0 < k ∧ k ≤ 64) ∧
      BitVec.ult (lo (BitVec.ofNat 64 k) - 64#32) 64#32 = decide (64 ≤ k) ∧
      (64#64 - BitVec.ofNat 64 k).toNat % 64 = (64 - k % 64) % 64 ∧
      (BitVec.ofNat 64 k - 64#64).toNat % 64 = k % 64 := by decide +kernel
  have lt : d.toNat < 127 := of_decide_eq_true n
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := key d.toNat lt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at c1 c2 c3 c4 c5 c6
  rw [c1, c2, c3, c4, c5, c6, Nat.mod_eq_of_lt (by omega : d.toNat < 128), shlHi_eq]
  by_cases c : d.toNat < 64
  · rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, Bool.cond_true, Nat.mod_eq_of_lt c]
    by_cases z : d.toNat = 0
    · rw [z, BitVec.ushiftRight_eq_zero (show 64 ≤ 64 - 0 by decide)]; simp
    · rw [decide_eq_true ⟨Nat.pos_of_ne_zero z, by omega⟩, Bool.cond_true,
        Nat.mod_eq_of_lt (by omega : 64 - d.toNat < 64)]
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, decide_eq_true (by omega),
      Bool.cond_true, show d.toNat % 64 = d.toNat - 64 by omega]

/-! ### The shift of one term -/

/-- The shifted term with the bits that it loses, for less than 127 places. -/
theorem near {h l d : W64} (n : BitVec.ult d 127#64 = true) :
    let k := bif BitVec.slt (lo d) 64#32 then
        (bif BitVec.ult (lo d) 64#32 then l >>> (d.toNat % 64) else 0#64) |||
          bif BitVec.ult (64#32 - lo d) 64#32 then h <<< ((64#64 - d).toNat % 64) else 0#64
      else bif BitVec.ult (lo d - 64#32) 64#32 then h >>> ((d - 64#64).toNat % 64) else 0#64
    let t := bif BitVec.ult (lo d) 64#32 then h >>> (d.toNat % 64) else 0#64
    asif_m64_shift_odd (Machine.wide h l) d = Machine.wide t (k |||
      bit64 !((bif BitVec.ult (lo d) 64#32 then k <<< (d.toNat % 64) else 0#64) == l &&
        (bif BitVec.slt (lo d) 64#32 then
            (bif BitVec.ult (lo d) 64#32 then t <<< (d.toNat % 64) else 0#64) |||
              bif BitVec.ult (64#32 - lo d) 64#32 then k >>> ((64#64 - d).toNat % 64) else 0#64
          else bif BitVec.ult (lo d - 64#32) 64#32 then k <<< ((d - 64#64).toNat % 64)
            else 0#64) == h)) := by
  intro k t
  have lt : (lo d).toNat < 128 := by
    rw [low_count n]; exact Nat.lt_of_lt_of_le (of_decide_eq_true n : d.toNat < 127) (by decide)
  have hk : k = shrLo h l (d.toNat % 128) := (shrLo_code64 h l d lt).trans (by rw [low_count n])
  have ht : t = h >>> (d.toNat % 128) := (shr_code64 h d lt).trans (by rw [low_count n])
  rw [shift_near n hk, shl_code k d n, shlHi_code t k d n, ht]

/-- The same for the third operand, whose lower word is 0. -/
theorem near_zero {h d : W64} (n : BitVec.ult d 127#64 = true) :
    let k := bif BitVec.slt (lo d) 64#32 then
        bif BitVec.ult (64#32 - lo d) 64#32 then h <<< ((64#64 - d).toNat % 64) else 0#64
      else bif BitVec.ult (lo d - 64#32) 64#32 then h >>> ((d - 64#64).toNat % 64) else 0#64
    let t := bif BitVec.ult (lo d) 64#32 then h >>> (d.toNat % 64) else 0#64
    asif_m64_shift_odd (Machine.wide h 0#64) d = Machine.wide t (k |||
      bit64 !((bif BitVec.ult (lo d) 64#32 then k <<< (d.toNat % 64) else 0#64) == 0#64 &&
        (bif BitVec.slt (lo d) 64#32 then
            (bif BitVec.ult (lo d) 64#32 then t <<< (d.toNat % 64) else 0#64) |||
              bif BitVec.ult (64#32 - lo d) 64#32 then k >>> ((64#64 - d).toNat % 64) else 0#64
          else bif BitVec.ult (lo d - 64#32) 64#32 then k <<< ((d - 64#64).toNat % 64)
            else 0#64) == h)) := by
  have r := near (h := h) (l := 0#64) n
  rw [BitVec.zero_ushiftRight, Bool.cond_self, BitVec.zero_or] at r
  exact r

/-! ### The end -/

/-- From the sum `h, l` to the result: 0, or the last call after a shift by all zeros but one. -/
theorem exit {h l e s out b c : W64} {t u : Bool} (r : Math64.Fma.Ends h l e s out)
    (ht : t = (l == 0#64 && h == 0#64)) (hu : u = (h == 0#64))
    (hq : ∀ n, b - n + c = e - (n - 1#64)) : Branch t (0#64 = out) (
    let n := bif u then clz64 l + 64#64 else clz64 h
    let i := bif BitVec.slt (lo n - 1#32) 64#32 then
        (bif BitVec.ult (lo n - 1#32) 64#32 then h <<< ((n - 1#64).toNat % 64) else 0#64) |||
          bif (65#32 - lo n).ult 64#32 then l >>> ((65#64 - n).toNat % 64) else 0#64
      else bif BitVec.ult (lo n - 65#32) 64#32 then l <<< ((n - 65#64).toNat % 64) else 0#64
    let j := bif BitVec.ult (lo n - 1#32) 64#32 then l <<< ((n - 1#64).toNat % 64) else 0#64
    let q := b - n + c
    True ∧ asif_m64_round_even (i ++ j) q + s = out) := by
  refine ⟨fun z => ends_zero r (ht ▸ z), fun z => ?_⟩
  intro n i j q
  have z := ht ▸ z
  have hn : n = bif h == 0#64 then clz64 l + 64#64 else clz64 h := by rw [← hu]
  -- The sum is below `2^127`, so it has a zero in front, and it is not 0.
  have pos : 0 < (Machine.wide h l).toNat := Nat.pos_of_ne_zero fun c => by
    have q := wide_zero h l
    rw [z, BitVec.eq_of_toNat_eq (c.trans rfl : (Machine.wide h l).toNat = (0#128).toNat)] at q
    cases q
  have lt : (n - 1#64).toNat < 127 := by
    have a := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr r.1
    have b := (AsIf.Math64.Fma.zeros_eq pos).1
    rw [zeros_wide z, ← hn] at b
    rw [BitVec.toNat_sub, b, show (1#64).toNat = 1 from rfl]
    omega
  have lt : BitVec.ult (n - 1#64) 127#64 = true := decide_eq_true lt
  have e1 : lo n - 1#32 = lo (n - 1#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, lo_toNat, lo_toNat, BitVec.toNat_sub, show (1#32).toNat = 1 from rfl,
      show (1#64).toNat = 1 from rfl]
    omega
  have e2 : (65#32 - lo n) = 64#32 - lo (n - 1#64) := by
    rw [← e1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : lo n - 65#32 = lo (n - 1#64) - 64#32 := by
    rw [← e1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e4 : 65#64 - n = 64#64 - (n - 1#64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e5 : n - 65#64 = n - 1#64 - 64#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨trivial, ends_call r z hn ?_ ?_ (hq n)⟩
  · rw [← shlHi_code h l _ lt, ← e2, ← e3, ← e4, ← e5, ← e1]
  · rw [← shl_code l _ lt, ← e1]

/-! ### The tests -/

/-- One comparison finds an argument that is 0, not finite or a NaN. -/
theorem product_test {a b : W64} (ha : a.toNat < 2^63) (hb : b.toNat < 2^63) :
    BitVec.ult (bif BitVec.ult (a - 0x7ff0000000000000#64) (b - 0x7ff0000000000000#64) then
      a - 0x7ff0000000000000#64 else b - 0x7ff0000000000000#64) 0x8010000000000001#64 = false ↔
    Number a ∧ Number b := by
  unfold Number
  have ea := BitVec.toNat_sub a 0x7ff0000000000000#64
  have eb := BitVec.toNat_sub b 0x7ff0000000000000#64
  rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at ea eb
  cases c : BitVec.ult (a - 0x7ff0000000000000#64) (b - 0x7ff0000000000000#64)
  · have c := of_decide_eq_false c
    rw [Bool.cond_false, BitVec.ult, decide_eq_false_iff_not,
      show (0x8010000000000001#64).toNat = 0x8010000000000001 from rfl]
    omega
  · have c := of_decide_eq_true c
    rw [Bool.cond_true, BitVec.ult, decide_eq_false_iff_not,
      show (0x8010000000000001#64).toNat = 0x8010000000000001 from rfl]
    omega

theorem magnitude (x : W64) : (x &&& 0x7fffffffffffffff#64).toNat < 2^63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2^63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem finite_test (z : W64) :
    BitVec.ult (z &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64 = true ↔
    (z &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 := decide_eq_true_iff

theorem less_test (a b : W64) (c : Bool) :
    ((b == a && c) || BitVec.ult a b) = borrowOut a b c := by
  rw [Bool.beq_comm, Bisect.below_words]

/-- The upper word of a product after a shift by 20, from two shifts of 32 bits. -/
theorem funnel (a b : W64) : up (lo a <<< 20 ||| lo (b >>> 44)) |||
    up (lo (a >>> 32) <<< 20 ||| lo a >>> 12) <<< 32 = a <<< 20 ||| b >>> 44 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, up_bits,
    lo_bits]
  by_cases h1 : i < 32
  · by_cases h2 : i < 20
    · simp [h1, h2]
    · simp [h1, h2, hi, show i - 20 < 32 by omega]
  · have h2 : ¬ i < 20 := by omega
    have h4 : b.getLsbD (44 + i) = false := BitVec.getLsbD_of_ge b _ (by omega)
    by_cases h3 : i - 32 < 20
    · simp [h1, h2, h3, h4, hi, show i - 32 < 32 by omega, show i - 20 < 32 by omega,
        show 12 + (i - 32) = i - 20 by omega]
    · simp [h1, h2, h3, h4, hi, show i - 32 < 32 by omega, show i - 32 - 20 < 32 by omega,
        show ¬ 12 + (i - 32) < 32 by omega, show 32 + (i - 32 - 20) = i - 20 by omega]

end Fma

ptx_lift as_if_fma_cr

open Math64.Fma in
/-- **The PTX text of `as_if_fma_cr` is right**, for all words. -/
theorem fma {W : World} (h : HasMath64 W) : Fulfils W Lib.as_if_fma_cr Specs.as_if_fma_cr := by
  ptx_start as_if_fma_cr [normalize, roundEven] [x, y, z]
  refine ⟨fun a => (special_product fun c => ?_).symm, fun a => ?_⟩
  case refine_1 =>
    rw [(Fma.product_test (Fma.magnitude x) (Fma.magnitude y)).mpr c] at a; cases a
  obtain ⟨hx, hy⟩ := (Fma.product_test (Fma.magnitude x) (Fma.magnitude y)).mp a
  refine ⟨fun a => ?_, fun a => (special_third hx hy fun c => ?_).symm⟩
  case refine_2 => rw [(Fma.finite_test z).mpr c] at a; cases a
  have lt := (Fma.finite_test z).mp a
  refine ⟨fun a => (special_zero hx hy a).symm, fun a => ?_⟩
  have hz := number_third lt a
  refine ⟨Number.call hx, ?_⟩
  intro m1
  refine ⟨Number.call hy, ?_⟩
  intro m2
  refine ⟨Number.call hz, ?_⟩
  intro f ph pl e s qh
  have st : Start ph pl qh (e + 52#64) (f + 0x466#64) s (z &&& 0x8000000000000000#64)
      (as_if_fma_cr x y z) := by
    have h := start hx hy hz
    dsimp only at h
    rw [← Fma.funnel] at h
    exact h
  clear_value s qh ph pl e f
  generalize as_if_fma_cr x y z = out at st ⊢
  generalize z &&& 0x8000000000000000#64 = t at st ⊢
  refine ⟨fun c => ?_, fun c => ?_⟩
  · intro d
    have hd : d = f + 0x466#64 - (e + 52#64) := count_third e f
    clear_value d
    refine ⟨fun n => ?_, fun n => ?_⟩
    · intro k mh ml
      have m : asif_m64_shift_odd (Machine.wide ph pl) d = Machine.wide mh ml := Fma.near n
      clear_value ml mh
      clear k
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · exact Fma.exit (third_same st c hd m g) rfl rfl (exponent_third f)
      · rw [Fma.less_test] at o
        exact Fma.exit (third_less st c hd m g o) (by rw [sub_beq]) (sub_beq ..).symm
          (exponent_third f)
      · rw [Fma.less_test] at o
        exact Fma.exit (third_more st c hd m g o) (by rw [zero_sub_beq]) rfl (exponent_third f)
    · have m := shift_far (m := Machine.wide ph pl) n
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · have r := third_same st c hd m g
        rw [BitVec.zero_add] at r
        exact (Fma.exit r rfl rfl (exponent_third f)).2 rfl
      · have r := third_less st c hd m g ((far_third qh).trans o)
        exact (Fma.exit r rfl (zero_sub_beq qh).symm (exponent_third f)).2 rfl
      · have r := third_more st c hd m g ((far_third qh).trans o)
        rw [BitVec.sub_zero] at r
        exact (Fma.exit r rfl (sub_beq qh 1#64).symm (exponent_third f)).2 rfl
  · intro d
    have hd : d = e + 52#64 - (f + 0x466#64) := count_product e f
    clear_value d
    refine ⟨fun n => ?_, fun n => ?_⟩
    · intro k mh ml
      have m : asif_m64_shift_odd (Machine.wide qh 0#64) d = Machine.wide mh ml := Fma.near_zero n
      clear_value ml mh
      clear k
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · exact Fma.exit (product_same st c hd m g) rfl rfl (exponent_product e)
      · rw [Fma.less_test] at o
        exact Fma.exit (product_less st c hd m g o) (by rw [sub_beq ml pl]) rfl (exponent_product e)
      · rw [Fma.less_test] at o
        exact Fma.exit (product_more st c hd m g o) (by rw [sub_beq pl ml]) rfl (exponent_product e)
    · have m := shift_far (m := Machine.wide qh 0#64) n
      refine ⟨fun g => ?_, fun g => ⟨fun o => ?_, fun o => ?_⟩⟩
      · have r := product_same st c hd m g
        rw [BitVec.zero_add, BitVec.add_comm 1#64] at r
        exact Fma.exit r (by rw [ones_beq]) rfl (exponent_product e)
      · have r := product_less st c hd m g ((far_product ph pl).trans o)
        rw [one_ult] at r
        exact Fma.exit r (by rw [sub_beq 1#64 pl, one_beq]) rfl (exponent_product e)
      · have r := product_more st c hd m g ((far_product ph pl).trans o)
        rw [BitVec.sub_zero, ult_one] at r
        exact Fma.exit r (by rw [sub_beq pl 1#64]) rfl (exponent_product e)

end AsIf.GPU.PTX64.Machine64
