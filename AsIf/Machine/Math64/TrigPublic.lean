import AsIf.Machine.Math64.AtanMid
import AsIf.Machine.Math64.Trig
import AsIf.Machine.Math64.TrigReduce

/-!
What the proofs about `as_if_sin_cr`, `as_if_cos_cr` and the functions like them share: the tests of
the exponent, the word with `j` and `q`, and the end with a guess or a search.
-/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64 AsIf.Machine.Range AsIf.Machine.Places

/-- The number without its sign. -/
abbrev mag (x : W64) : W64 := x &&& 0x7fffffffffffffff#64

/-! ### Tests of the exponent -/

theorem mag_toNat (x : W64) : (mag x).toNat = x.toNat % 2^63 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem field_toNat (x : W64) : (x >>> 52 &&& 0x7ff#64).toNat = x.toNat % 2^63 / 2^52 := by
  rw [BitVec.toNat_and, show (0x7ff#64).toNat = 2^11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem field_arm (x : W64) :
    BitVec.setWidth 64 (BitVec.setWidth 11 (x >>> 52)) = x >>> 52 &&& 0x7ff#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (0x7ff#64).toNat = 2^11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem test_finite (x : W64) : BitVec.ult (x >>> 52 &&& 0x7ff#64) 0x7ff#64 =
    !BitVec.ule 0x7ff0000000000000#64 (mag x) := by
  unfold BitVec.ult BitVec.ule
  rw [field_toNat, mag_toNat, show (0x7ff#64).toNat = 0x7ff from rfl,
    show (0x7ff0000000000000#64).toNat = 0x7ff * 2^52 from rfl, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem test_997 (x : W64) : BitVec.ult (x >>> 52 &&& 0x7ff#64) 997#64 =
    BitVec.ult (mag x) 0x3e50000000000000#64 := by
  unfold BitVec.ult
  rw [field_toNat, mag_toNat, show (997#64).toNat = 997 from rfl,
    show (0x3e50000000000000#64).toNat = 997 * 2^52 from rfl]
  exact decide_eq_decide.mpr (by omega)

theorem test_249 (x : W64) : BitVec.ult (x >>> 54 &&& 511#64) 249#64 =
    BitVec.ult (mag x) 0x3e40000000000000#64 := by
  unfold BitVec.ult
  rw [BitVec.toNat_and, show (511#64).toNat = 2^9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, mag_toNat,
    show (249#64).toNat = 249 from rfl,
    show (0x3e40000000000000#64).toNat = 249 * 2^54 from rfl]
  exact decide_eq_decide.mpr (by omega)

/-! ### The word with `j` and `q` -/

/-- `j + q * 2^32`, as `quarter_turns` returns it. -/
abbrev pack (t : Sangle) : W64 := up t.j ||| up t.q <<< 32

theorem lo_pack (t : Sangle) : lo (pack t) = t.j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold lo pack up
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  simp [hi, show i < 64 by omega]

/-- The other half, for a machine that returns `j` and `q` in two places. -/
theorem hi_pack (t : Sangle) : pack t >>> 32 = up t.q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold pack up
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases l : i < 32
  · simp [hi, show 32 + i < 64 by omega]
  · simp [BitVec.getLsbD_of_ge t.q i (by omega), show ¬ 32 + i < 64 by omega]

/-- Only the top bit of a word is left. -/
theorem top_congr {a b : W64} (h : a.getLsbD 63 = b.getLsbD 63) :
    a &&& 0x8000000000000000#64 = b &&& 0x8000000000000000#64 := by
  have m : ∀ i < 64, (0x8000000000000000#64).getLsbD i = decide (i = 63) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, m i hi]
  by_cases e : i = 63
  · subst e; rw [h]
  · rw [decide_eq_false e, Bool.and_false, Bool.and_false]

/-- The bit `k` of `q` at the top of a word. -/
theorem pack_bit (t : Sangle) (k : Nat) (h : k ≤ 1) :
    (pack t <<< (31 - k)).getLsbD 63 = (up t.q <<< (63 - k)).getLsbD 63 := by
  unfold pack up
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

theorem sin_sign (x : W64) (t : Sangle) :
    (x ^^^ pack t <<< 30) &&& 0x8000000000000000#64 =
      (x ^^^ up t.q <<< 62) &&& 0x8000000000000000#64 :=
  top_congr (by rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, pack_bit t 1 (by decide)])

theorem cos_sign (t : Sangle) :
    pack t <<< 30 &&& 0x8000000000000000#64 = up t.q <<< 62 &&& 0x8000000000000000#64 :=
  top_congr (pack_bit t 1 (by decide))

/-! ### The end with a guess or a search -/

/-- The `match` of the source on the result of a search. -/
theorem match_bind (o : Option W64) (s : W64) :
    (match o with | none => none | some c => some (s ||| c)) = o.bind fun c => some (s ||| c) := by
  cases o <;> rfl

/-- `f` gives the guess `r` if it is sure, and otherwise the result of the search `g`, both with a
sign. -/
theorem ending {f g : Nat → Option W64} {r : Sguess} {sign : W64}
    (e : ∀ n, f n = cond (r.sure != 0#32) (some (sign ||| r.c))
      ((g n).bind fun c => some (sign ||| c))) (m : Mono g) (h : Ends f) :
    ((r.sure == 0#32) = true → Ends g ∧ limit f = sign ||| limit g) ∧
      ((r.sure == 0#32) = false → limit f = sign ||| r.c) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · exact Atan.near_limit (k := fun c => sign ||| c)
      (fun n => by rw [e n, bne, s]; rfl) m h
  · exact limit_some fun n => by rw [e n, bne, s]; rfl

/-! ### The sine and the cosine -/

/-- The pair before the rounding is finite. -/
theorem core_finite (s : W) (u : W64) : FiniteDD (asif_m64_sine_core
    (asif_m64_quarter_turns s u).r.hi (asif_m64_quarter_turns s u).r.lo
    (asif_m64_quarter_turns s u).j) :=
  (Places.sine_core _ (Places.quarter_turns s u).hi (Places.quarter_turns s u).lo).finite
    (by decide)

/-- The guess for the angle `u`. -/
abbrev guess (s : W) (u : W64) : Sguess :=
  let t := asif_m64_quarter_turns s u
  asif_m64_sine_round (asif_m64_sine_core t.r.hi t.r.lo t.j)

theorem sin_special {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = true) :
    limit (as_if_sin_cr · x) = dsub x x :=
  limit_some fun n => by unfold as_if_sin_cr; dsimp only; rw [h]; rfl

theorem sin_small {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (l : BitVec.ult (mag x) 0x3e50000000000000#64 = true) : limit (as_if_sin_cr · x) = x :=
  limit_some fun n => by unfold as_if_sin_cr; dsimp only; rw [h, l]; rfl

theorem sin_ending {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (l : BitVec.ult (mag x) 0x3e50000000000000#64 = false) (e : Ends (as_if_sin_cr · x)) :
    let r := guess 0#32 (mag x)
    let sign := (x ^^^ up (asif_m64_quarter_turns 0#32 (mag x)).q <<< 62) &&& 0x8000000000000000#64
    ((r.sure == 0#32) = true → Ends (asif_m64_trig_near · 0#32 (mag x) r.c) ∧
        limit (as_if_sin_cr · x) = sign ||| limit (asif_m64_trig_near · 0#32 (mag x) r.c)) ∧
      ((r.sure == 0#32) = false → limit (as_if_sin_cr · x) = sign ||| r.c) :=
  ending (fun n => by
    unfold as_if_sin_cr
    dsimp only
    rw [h, l]
    rw [Bool.cond_false, Bool.cond_false]
    exact congrArg (cond _ _) (match_bind _ _)) (trig_near_mono ..) e

theorem cos_special {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = true) :
    limit (as_if_cos_cr · x) = dsub x x :=
  limit_some fun n => by unfold as_if_cos_cr; dsimp only; rw [h]; rfl

theorem cos_small {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (l : BitVec.ult (mag x) 0x3e40000000000000#64 = true) :
    limit (as_if_cos_cr · x) = 0x3ff0000000000000#64 :=
  limit_some fun n => by unfold as_if_cos_cr; dsimp only; rw [h, l]; rfl

theorem cos_ending {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (l : BitVec.ult (mag x) 0x3e40000000000000#64 = false) (e : Ends (as_if_cos_cr · x)) :
    let r := guess 1#32 (mag x)
    let sign := up (asif_m64_quarter_turns 1#32 (mag x)).q <<< 62 &&& 0x8000000000000000#64
    ((r.sure == 0#32) = true → Ends (asif_m64_trig_near · 1#32 (mag x) r.c) ∧
        limit (as_if_cos_cr · x) = sign ||| limit (asif_m64_trig_near · 1#32 (mag x) r.c)) ∧
      ((r.sure == 0#32) = false → limit (as_if_cos_cr · x) = sign ||| r.c) :=
  ending (fun n => by
    unfold as_if_cos_cr
    dsimp only
    rw [h, l]
    rw [Bool.cond_false, Bool.cond_false]
    exact congrArg (cond _ _) (match_bind _ _)) (trig_near_mono ..) e

/-- What `quarter_turns` needs, from the two tests. -/
theorem turns_range {x k : W64} (hk : 0x3b50000000000000 ≤ k.toNat)
    (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false) (l : BitVec.ult (mag x) k = false) :
    4273916046374600704 ≤ (mag x).toNat ∧ (mag x).toNat < 9218868437227405312 := by
  have h := of_decide_eq_false h
  have l := of_decide_eq_false l
  rw [show (0x7ff0000000000000#64).toNat = 9218868437227405312 from rfl] at h
  omega

end AsIf.Machine.Math64.Trig
