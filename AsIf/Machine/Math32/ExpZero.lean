import AsIf.MathCore.Source
import AsIf.MathCore.Compare
import AsIf.Machine.Math32.Range
import AsIf.Machine.Math32.Exps

/-!
The sign of a low part that is zero does not change the result of `asif_exp_df_scaled`.

The AArch64 code of `exp_neg_sqf` has one `fnmadd` for `-fma(x, x, -p)`. If `x*x` is exactly `p`,
it gives `+0`, and the definition gives `-0`.
-/

namespace AsIf.Machine.Math32.ExpZero

open AsIf.MathCore Grid Format Fused EFT EFT.Lane Range32

/-- One of the two zeros. -/
def Zero (w : W) : Prop := w = 0#32 ∨ w = 0x80000000#32

theorem word_zero (z : Bool) :
    Zero (BitVec.ofNat 32 (write F .nearest 0x7fc00000 (.finite 0 z))) := by
  cases z
  · exact .inl (by decide +kernel)
  · exact .inr (by decide +kernel)

/-- The sign of a zero does not matter for another number. -/
theorem word_sign {v : Int} (h : v ≠ 0) (y z : Bool) :
    BitVec.ofNat 32 (write F .nearest 0x7fc00000 (.finite v y)) =
      BitVec.ofNat 32 (write F .nearest 0x7fc00000 (.finite v z)) := by
  have n : negative v y = negative v z := by
    unfold negative
    rw [decide_eq_false h, Bool.false_and, Bool.false_and]
  show BitVec.ofNat 32 (F.pack (negative v y) (magnitude _ .nearest (negative v y) _)) =
    BitVec.ofNat 32 (F.pack (negative v z) (magnitude _ .nearest (negative v z) _))
  rw [n]

theorem fused_eq {a b c : W} (ha : finite a) (hb : finite b) (hc : finite c) :
    ∃ z, fmaf a b c = BitVec.ofNat 32 (write F .nearest 0x7fc00000
      (.finite (val a * val b + val c * 2^149) z)) ∧
      (val a * val b ≠ 0 → val a * val b + val c * 2^149 = 0 → z = false) := by
  have e : fmaf a b c = BitVec.ofNat 32 (write F .nearest 0x7fc00000
    (((see32 a).mul (see32 b)).add .nearest ((see32 c).scale F.q))) := rfl
  rw [show see32 a = _ from read_val ha, show see32 b = _ from read_val hb,
    show see32 c = _ from read_val hc] at e
  refine ⟨_, e, fun n s => ?_⟩
  show (negative (val a * val b) _ && negative (val c * _) _) = false
  have q : ((2^F.q : Nat) : Int) = 2^149 := by decide +kernel
  unfold negative
  rw [q, decide_eq_false n, Bool.false_and, Bool.or_false]
  generalize val a * val b = u at *
  generalize val c * 2^149 = v at *
  by_cases p : u < 0
  · rw [decide_eq_true p, decide_eq_false (show ¬ v < 0 by omega),
      decide_eq_false (show ¬ v = 0 by omega)]
    rfl
  · rw [decide_eq_false p]
    rfl

/-- `-fma(a, b, c)` in one instruction: equal, or both are a zero. -/
theorem neg_fused {a b c : W} (ha : finite a) (hb : finite b) (hc : finite c)
    (n : isNaN32 (fmaf a b (fneg c)) = false) :
    fnmaf a b c = fneg (fmaf a b (fneg c)) ∨
      Zero (fnmaf a b c) ∧ Zero (fneg (fmaf a b (fneg c))) := by
  obtain ⟨y, e, -⟩ := fused_eq ha hb (finite_neg hc)
  obtain ⟨z, e', -⟩ := fused_eq (finite_neg ha) hb hc
  have e' : fnmaf a b c = _ := e'
  have e : fmaf a b (fneg c) = _ := e
  rw [e] at n
  have w := Exps.write_neg n
  rw [← e] at w
  rw [neg_val c, Int.neg_mul] at w
  rw [neg_val a, Int.neg_mul] at e'
  rw [e', ← w]
  show BitVec.ofNat 32 (write F .nearest 0x7fc00000 (.finite _ z)) =
    BitVec.ofNat 32 (write F .nearest 0x7fc00000 (.finite (-_) (!y))) ∨ _ ∧ Zero (BitVec.ofNat 32
      (write F .nearest 0x7fc00000 (.finite (-_) (!y))))
  rw [show -(val a * val b + -(val c * 2^149)) = -(val a * val b) + val c * 2^149 by omega]
  by_cases t : -(val a * val b) + val c * 2^149 = 0
  · rw [t]
    exact .inr ⟨word_zero _, word_zero _⟩
  · exact .inl (word_sign t _ _)

/-- A product with a zero does not change what is added, unless that is `-0`. -/
theorem fma_zero {a z q : W} (ha : finite a) (hz : Zero z) (hq : finite q) (n : q ≠ 0x80000000#32)
    (c : ∀ z, Zero z → fmaf a z 0#32 = 0#32) : fmaf a z q = q := by
  have fz : finite z ∧ val z = 0 := by
    rcases hz with rfl | rfl <;> exact ⟨show _ < _ by decide +kernel, by decide +kernel⟩
  by_cases v : val q = 0
  · have m := (val_code q).1
    rw [v] at m
    have : q.toNat % 2^31 = 0 := value_inj (m.symm.trans (by decide +kernel))
    have q0 : q = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      have := q.isLt
      have : q.toNat ≠ 2^31 := fun t => n (BitVec.eq_of_toNat_eq t)
      show q.toNat = 0
      omega
    rw [q0]
    exact c z hz
  · have fit : Fits F (val q) := ⟨_, hq, (val_code q).1.symm⟩
    have r := fused_exact (y := val q) ha fz.1 hq (by rw [fz.2]; omega) fit
    exact word_eq r.1 hq r.2 (by rw [show val (fmaf a z q) = val q from r.2]; exact v)

/-- The number of a word of at least `2^-77` is a multiple of `2^-100`. -/
theorem multiple {h : W} (big : 50*2^23 ≤ h.toNat % 2^31) : ∃ t : Int, val h = t * 2^49 := by
  have m := (val_code h).1
  rw [value_fields (by omega)] at m
  have e : 2^((h.toNat % 2^31) / 2^23 - 1) = 2^((h.toNat % 2^31) / 2^23 - 50) * 2^49 := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.mul_assoc] at m
  generalize (2^23 + h.toNat % 2^31 % 2^23) * 2^(h.toNat % 2^31 / 2^23 - 50) = k at m
  rcases Int.natAbs_eq (val h) with s | s
  · exact ⟨k, by rw [s, m]; omega⟩
  · exact ⟨-k, by rw [s, m]; omega⟩

/-- `fma(c, h, e)` is not `-0` for the low part `c` of `1/ln 2`: the sum is a multiple of
`2^-149`. -/
theorem not_minus {h e : W} (fh : finite h) (fe : finite e) (big : 50*2^23 ≤ h.toNat % 2^31) :
    fmaf 0x32a57060#32 h e ≠ 0x80000000#32 := by
  have fc : finite 0x32a57060#32 := show _ < _ by decide +kernel
  have vc : val 0x32a57060#32 = 10842208 * 2^100 := by decide +kernel
  obtain ⟨t, vh⟩ := multiple big
  obtain ⟨z, q, plus⟩ := fused_eq fc fh fe
  have r := fused_result fc fh fe
  intro minus
  have h0 : val h ≠ 0 := fun v => by
    have m := (val_code h).1
    rw [v] at m
    have : h.toNat % 2^31 = 0 := value_inj (m.symm.trans (by decide +kernel))
    omega
  have sum : val 0x32a57060#32 * val h + val e * 2^149 = (10842208 * t + val e) * 2^149 := by
    rw [vc, vh]; omega
  by_cases s : 10842208 * t + val e = 0
  · have p : val 0x32a57060#32 * val h ≠ 0 := Int.mul_ne_zero (by rw [vc]; decide) h0
    rw [plus p (by rw [sum, s, Int.zero_mul]), sum, s, Int.zero_mul, minus] at q
    exact absurd q (by decide +kernel)
  · have r : RoundedWord _ (fmaf 0x32a57060#32 h e) := r
    rw [minus] at r
    have m := (r.spec (show _ < _ by decide +kernel)).mag
    have sc : ((Product.scale F : Nat) : Int) = 2^149 := by decide +kernel
    rw [sc, sum, Int.natAbs_mul, show val 0x80000000#32 = 0 by decide +kernel] at m
    have one : round F (Product.scale F) (1 * 2^149) = 1 := by decide +kernel
    have up := round_mono F (Product.positive F) (Product.positive F) (a := 1 * 2^149)
      (b := (10842208 * t + val e).natAbs * (2^149 : Int).natAbs)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by decide)))
    rw [one] at up
    have := value_strict up
    rw [m] at this
    exact absurd this (Nat.not_lt_zero _)

theorem finite_of {A : Abs} {w : W} (h : A.Has w) (e : A.inner.isSome = true) : finite w := by
  cases i : A.inner with
  | none => rw [i] at e; cases e
  | some p => exact (h.inner i).1

/-- **The sign of a low part that is zero does not reach the result**, for `2^-31 <= |h| <= 128`. -/
theorem low_zero {h d e : W} (hd : Zero d) (he : Zero e) (big : 0x30000000 ≤ h.toNat % 2^31)
    (top : h.toNat % 2^31 ≤ 0x43000000) :
    asif_exp_df_scaled ⟨h, d⟩ = asif_exp_df_scaled ⟨h, e⟩ := by
  have hh : (Abs.num (-0x43000000) 0x43000000).Has h := by
    have k := key_abs h
    exact ⟨decide_eq_false (by omega), by omega, by omega⟩
  have fh : finite h := show h.toNat % 2^31 < 0x7f800000 by omega
  have c1 : (Abs.num 0x3fb8aa3b 0x3fb8aa3b).Has 0x3fb8aa3b#32 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have c2 : (Abs.num 0x32a57060 0x32a57060).Has 0x32a57060#32 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hp := mulRange_has c1 hh
  have he1 := fmaRange_has c1 hh (negRange_has hp)
  have fe1 := finite_of he1 (by decide +kernel)
  have fq := finite_of (fmaRange_has c2 hh he1) (by decide +kernel)
  have n := not_minus fh fe1 (by omega)
  have c : ∀ z, Zero z → fmaf 0x3fb8aa3b#32 z 0#32 = 0#32 := by
    rintro z (rfl | rfl) <;> decide +kernel
  have key {d : W} (hd : Zero d) :=
    fma_zero (show finite _ from show _ < _ by decide +kernel) hd fq n c
  have mul : asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨h, d⟩ =
      asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨h, e⟩ := by
    unfold asif_df_mul asif_df_2prod
    dsimp only
    rw [key hd, key he]
  unfold asif_exp_df_scaled
  dsimp only
  rw [mul]

/-- The two forms of `-x^2` in `exp_neg_sqf`, for `2^-13 <= |x| <= 11`. -/
theorem neg_square {x : W} (hx : Span.Is (x &&& 0x7fffffff#32) [(0x39000000, 0x41300000)]) :
    asif_exp_df_scaled ⟨fneg (fmul x x), fnmaf x x (fmul x x)⟩ =
      asif_exp_df_scaled ⟨fneg (fmul x x), fneg (fmaf x x (fneg (fmul x x)))⟩ := by
  have ha : (Abs.num 0x39000000 0x41300000).Has (x &&& 0x7fffffff#32) := hull_has hx
  have hp := mulRange_has ha ha
  rw [fmul_abs] at hp
  have he := fmaRange_has ha ha (negRange_has hp)
  rw [fmaf_abs] at he
  have fp := finite_of hp (by decide +kernel)
  have fx : finite x := by
    have m := Exps.magnitude' x
    have := finite_of ha (by decide +kernel)
    have : (x &&& 0x7fffffff#32).toNat % 2^31 < 0x7f800000 := this
    show x.toNat % 2^31 < 0x7f800000
    omega
  have num {A : Abs} {w : W} (h : A.Has w) (f : finite w) : isNaN32 w = false :=
    decide_eq_false (by have : w.toNat % 2^31 < 0x7f800000 := f; omega)
  rcases neg_fused fx fx fp (num he (finite_of he (by decide +kernel))) with e | ⟨a, b⟩
  · rw [e]
  · refine low_zero a b ?_ ?_ <;>
    · rw [Exps.neg_toNat]
      have k := key_abs (fmul x x)
      have b : (0x32000000 : Int) ≤ key (fmul x x) ∧ key (fmul x x) ≤ 0x43000000 := by
        have s : mulRange (.num 0x39000000 0x41300000) (.num 0x39000000 0x41300000) =
          .num 0x32800000 0x42f20000 := by decide +kernel
        rw [s] at hp
        have := hp.2
        omega
      omega

end AsIf.Machine.Math32.ExpZero
