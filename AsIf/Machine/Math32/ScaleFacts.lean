import AsIf.Machine.Math32.Bound
import AsIf.Machine.Math32.Scales

/-!
The size of the result of `asif_mc_scale_df_pow2` for a pair up to 4 and an exponent that is not
positive. The callers multiply the result, and infinity times 0 would be a NaN.
-/

namespace AsIf.Machine.Math32.Exps

open AsIf.MathCore Range32

/-- `w` is up to `2^65` in size. -/
def Size (w : W) : Prop := w.toNat % 2^31 ≤ 0x60000000

theorem size_cond {c : Bool} {a b : W} (h : c = true → Size a) (g : c = false → Size b) :
    Size (cond c a b) := by
  cases c
  · exact g rfl
  · exact h rfl

theorem size_sign (h : W) {q : W} (le : q.toNat ≤ 0x60000000) :
    Size ((h &&& 0x80000000#32) ||| q) := by
  unfold Size
  have z : (h &&& 0x80000000#32).toNat % 2^31 = 0 := by
    rw [BitVec.toNat_and, Nat.and_mod_two_pow]
    exact Nat.and_zero _
  rw [BitVec.toNat_or, Nat.or_mod_two_pow, z, Nat.zero_or]
  omega

theorem last_size (h l : W) {k e : W} (k0 : k.toInt ≤ 0) (e0 : -64 ≤ e.toInt)
    (e1 : e.toInt ≤ 191) : Size (last h l k e) := by
  have fr : (h &&& 0x7fffff#32).toNat < 2^23 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have lk := k.isLt
  have le := e.isLt
  rw [BitVec.toInt_eq_toNat_cond] at k0 e0 e1
  unfold last
  refine size_cond (fun top => ?_) fun _ => ?_
  · exfalso
    rw [BitVec.sle_eq_decide] at top
    replace top := of_decide_eq_true top
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub,
      BitVec.toNat_ofNat] at top
    omega
  refine size_cond (fun _ => ?_) fun low => ?_
  · have := size_sign h (q := 0#32) (Nat.zero_le _)
    rwa [BitVec.or_zero] at this
  have sum : -24 < (e + k).toInt ∧ (e + k).toInt ≤ 191 := by
    rw [BitVec.sle_eq_decide] at low
    replace low := of_decide_eq_false low
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub,
      show (-24#32 : W).toNat = 4294967272 from rfl] at low
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add]
    omega
  refine size_cond (fun pos => ?_) fun neg => ?_
  · have pos := of_decide_eq_true pos
    rw [show (0#32 : W).toInt = 0 from rfl] at pos
    have small : (e + k).toNat ≤ 191 := by
      have := (e + k).isLt
      rw [BitVec.toInt_eq_toNat_cond] at pos sum
      omega
    rw [BitVec.or_assoc]
    refine size_sign h ?_
    have up : (e + k).toNat <<< 23 % 2^32 = (e + k).toNat <<< 23 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, up, ← Nat.shiftLeft_add_eq_or_of_lt fr,
      Nat.shiftLeft_eq]
    omega
  · have neg := of_decide_eq_false neg
    rw [show (0#32 : W).toInt = 0 from rfl] at neg
    have shift : 1 ≤ (1#32 - (e + k)).toNat := by
      have := (e + k).isLt
      rw [BitVec.toInt_eq_toNat_cond] at neg sum
      rw [BitVec.toNat_sub, show (1#32 : W).toNat = 1 from rfl]
      omega
    have m : (0x800000#32 ||| h &&& 0x7fffff#32).toNat < 2^24 := by
      rw [BitVec.toNat_or]
      exact Nat.or_lt_two_pow (by decide) (Nat.lt_trans fr (by decide))
    have q : ((0x800000#32 ||| h &&& 0x7fffff#32) >>> (1#32 - (e + k)).toNat).toNat < 2^23 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      refine Nat.lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) shift)
        (by decide)) ?_
      omega
    refine size_sign h ?_
    generalize (0x800000#32 ||| h &&& 0x7fffff#32) >>> (1#32 - (e + k)).toNat = w at q ⊢
    dsimp only
    cases (BitVec.ult _ _ || _ : Bool)
    · exact Nat.le_of_lt (Nat.lt_trans q (by decide))
    · change (w + 1#32).toNat ≤ _
      rw [BitVec.toNat_add, show (1#32 : W).toNat = 1 from rfl]
      omega

/-- The interval is inside of `[-n, n]`. -/
def inside (n : Int) : Abs → Bool
  | .num a b => decide (-n ≤ a) && decide (b ≤ n)
  | .any => false

theorem size_of {A : Abs} {w : W} {n : Nat} (h : A.Has w) (c : inside n A = true) :
    w.toNat % 2^31 ≤ n := by
  cases A with
  | any => cases c
  | num a b =>
    unfold inside at c
    rw [Bool.and_eq_true] at c
    have c0 := of_decide_eq_true c.1
    have c1 := of_decide_eq_true c.2
    obtain ⟨-, h0, h1⟩ := h
    rw [key_eq] at h0 h1
    split at h0 <;> omega

theorem up_to_4 {w : W} (h : w.toNat % 2^31 ≤ 0x40800000) :
    (Abs.num (-0x40800000) 0x40800000).Has w := by
  have k := key_eq w
  have b : -0x40800000 ≤ key w ∧ key w ≤ 0x40800000 := by
    rw [k]
    split <;> omega
  exact ⟨nan_iff.mpr (by unfold top; omega), b.1, b.2⟩

theorem field_small {h : W} {n : Nat} (b : h.toNat % 2^31 ≤ n) :
    ((h &&& 0x7fffffff#32) >>> 23).toNat ≤ n / 2^23 := by
  rw [field]
  exact Nat.div_le_div_right b

theorem less_0 {x : W} (h : x.toNat ≤ 191) :
    -64 ≤ (x - 0#32).toInt ∧ (x - 0#32).toInt ≤ 191 := by
  rw [BitVec.sub_zero, BitVec.toInt_eq_toNat_cond]
  omega
theorem less_64 {x : W} (h : x.toNat ≤ 255) :
    -64 ≤ (x - 64#32).toInt ∧ (x - 64#32).toInt ≤ 191 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, show (64#32 : W).toNat = 64 from rfl]
  omega

/-- The exponent of a word up to 4 is not `n`. -/
theorem field_not {h : W} (b : h.toNat % 2^31 ≤ 0x40800000) {n : Nat} (n0 : 130 ≤ n)
    (n1 : n ≤ 255) : ((h &&& 0x7fffffff#32) >>> 23 == BitVec.ofNat 32 n) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro e
  have f := field_small b
  rw [e, BitVec.toNat_ofNat] at f
  omega

theorem field_plain {h : W} (b : h.toNat % 2^31 ≤ 0x40800000) :
    -64 ≤ ((h &&& 0x7fffffff#32) >>> 23).toInt ∧
      ((h &&& 0x7fffffff#32) >>> 23).toInt ≤ 191 := by
  have := less_0 (Nat.le_trans (field_small b) (by decide))
  rwa [BitVec.sub_zero] at this

theorem field_sum {a b : W} (ha : a.toNat % 2^31 ≤ 0x40800000)
    (hb : b.toNat % 2^31 ≤ 0x40800000) :
    ((fadd a b &&& 0x7fffffff#32) >>> 23).toNat ≤ 191 :=
  Nat.le_trans (field_small (size_of (n := 0x5fffffff)
    (addRange_has (up_to_4 ha) (up_to_4 hb)) (by decide +kernel))) (by decide)

theorem field_any (h : W) : ((h &&& 0x7fffffff#32) >>> 23).toNat ≤ 255 :=
  field_small (n := 2^31 - 1) (by omega)

theorem scale_size {v : DF} {k : W} (hi : v.hi.toNat % 2^31 ≤ 0x40800000)
    (lo : v.lo.toNat % 2^31 ≤ 0x40800000) (k0 : k.toInt ≤ 0) :
    Size (asif_mc_scale_df_pow2 v k) := by
  have far (h l e : W) (e0 : -64 ≤ e.toInt) (e1 : e.toInt ≤ 191) := last_size h l k0 e0 e1
  unfold last at far
  dsimp only at far
  -- after the sum of both parts, with the exponent of the sum
  have near (h l e : W) (e0 : -64 ≤ e.toInt) (e1 : e.toInt ≤ 191) :=
    size_cond (c := (h &&& 0x7fffffff#32) == 0#32) (a := h)
      (fun z => by have := magnitude_zero z; unfold Size; omega) fun _ => far h l e e0 e1
  unfold asif_mc_scale_df_pow2
  dsimp only
  cases BitVec.ult (v.hi &&& 0x7fffffff#32) (v.lo &&& 0x7fffffff#32) <;>
    dsimp only [Bool.cond_true, Bool.cond_false]
  · refine size_cond (fun t => ?_) fun _ => ?_
    · rw [field_not hi (n := 255) (by decide) (by decide)] at t
      cases t
    refine size_cond (fun z => ?_) fun _ => ?_
    · unfold Size
      rw [BitVec.toNat_and, Nat.and_mod_two_pow, magnitude_zero z, Nat.zero_and]
      omega
    refine size_cond (fun _ => ?_) fun _ => far _ _ _ (field_plain hi).1 (field_plain hi).2
    rw [field_not hi (n := 254) (by decide) (by decide)]
    cases BitVec.slt ((v.hi &&& 0x7fffffff#32) >>> 23) 50#32 <;>
      dsimp only [Bool.cond_true, Bool.cond_false]
    · refine near _ _ _ ?_ ?_
      · exact (less_0 (field_sum hi lo)).1
      · exact (less_0 (field_sum hi lo)).2
    · refine near _ _ _ ?_ ?_
      · exact (less_64 (field_any _)).1
      · exact (less_64 (field_any _)).2
  · refine size_cond (fun t => ?_) fun _ => ?_
    · rw [field_not lo (n := 255) (by decide) (by decide)] at t
      cases t
    refine size_cond (fun z => ?_) fun _ => ?_
    · unfold Size
      rw [BitVec.toNat_and, Nat.and_mod_two_pow, magnitude_zero z, Nat.zero_and]
      omega
    refine size_cond (fun _ => ?_) fun _ => far _ _ _ (field_plain lo).1 (field_plain lo).2
    rw [field_not lo (n := 254) (by decide) (by decide)]
    cases BitVec.slt ((v.lo &&& 0x7fffffff#32) >>> 23) 50#32 <;>
      dsimp only [Bool.cond_true, Bool.cond_false]
    · refine near _ _ _ ?_ ?_
      · exact (less_0 (field_sum lo hi)).1
      · exact (less_0 (field_sum lo hi)).2
    · refine near _ _ _ ?_ ?_
      · exact (less_64 (field_any _)).1
      · exact (less_64 (field_any _)).2

abbrev four : Span := [(0, 0x40800000), (0x80000000, 0xc0800000)]

theorem four_size {w : W} (h : Span.Is w four) : w.toNat % 2^31 ≤ 0x40800000 := by
  unfold Span.Is four at h
  rw [Span.mem, Span.mem, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff,
    Span.within_iff] at h
  omega

@[machine_range] theorem scale_range {h l k : W} (hh : Span.Is h four) (hl : Span.Is l four)
    (hk : Span.Is k [(0, 0), (0x80000000, 0xffffffff)]) :
    Span.Is (asif_mc_scale_df_pow2 ⟨h, l⟩ k) [(0, 0x60000000), (0x80000000, 0xe0000000)] := by
  have k0 : k.toInt ≤ 0 := by
    unfold Span.Is at hk
    rw [Span.mem, Span.mem, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff,
      Span.within_iff] at hk
    rw [BitVec.toInt_eq_toNat_cond]
    omega
  have s := scale_size (v := ⟨h, l⟩) (four_size hh) (four_size hl) k0
  unfold Size at s
  have lt := (asif_mc_scale_df_pow2 ⟨h, l⟩ k).isLt
  unfold Span.Is
  rw [Span.mem, Span.mem, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff,
    Span.within_iff]
  omega

end AsIf.Machine.Math32.Exps
