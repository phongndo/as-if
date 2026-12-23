import AsIf.MathCore.LogcoshMain
import AsIf.MathCore.LogfMain
import AsIf.MathCore.LambertWPoints

/-!
`asif_lgamma_log_df_pos` of a word up to 1, subnormal words included. The part that depends on the table entry `j` and
the exponent `-n` takes 9750 values, and the kernel evaluates all of them.
-/

namespace AsIf.E1
open MathCore EFT EFT.Lane Grid Alg
open Lam (Is Two code code_is wordOk frc frc_eq dfAddWK dfAddWK_sound dfMulK dfMulK_sound fmaK fmaK_sound B B2 S)
open Log2 (Decoded significand)
open Logcosh (logBody reduced)

set_option maxRecDepth 10000

/-- `(T + e)*ln 2` for the entry `j` and the exponent `w`. -/
def lead (j : Nat) (w : W) : DF :=
  let base : DF := asif_df_add_f ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ w
  let p : DF := asif_df_mul base ⟨0x3f317218#32, 0xb102e308#32⟩
  ⟨p.hi, fmaf base.hi 0xa4ca86c4#32 p.lo⟩

theorem low_parts {y : DF} (hn : BitVec.ult y.hi 0x800000#32 = true) : asif_lgamma_log_df_pos y =
    (let h : W := 0x3f800000#32 ||| ((y.hi <<< ((clz y.hi) - 8#32).toNat) &&& 0x7fffff#32)
     let j : W := ((h &&& 0x7fffff#32) + 0x10000#32) >>> 17
     let base : DF := asif_df_add_f ⟨at1 ASIF_LOG2_HI j, at1 ASIF_LOG2_LO j⟩ (ofInt ((-126#32) - ((clz y.hi) - 8#32)))
     let p : DF := asif_df_mul base ⟨0x3f317218#32, 0xb102e308#32⟩
     asif_df_add ⟨p.hi, fmaf base.hi 0xa4ca86c4#32 p.lo⟩ (logBody (reduced ⟨h, 0x00000000#32⟩ (at1 ASIF_LOG2_INVC j)))) := by
  unfold asif_lgamma_log_df_pos
  dsimp only
  rw [hn]
  rfl

/-- The exponents as words. -/
theorem int_words : ∀ n : Nat, n < 151 → finite (ofInt (BitVec.ofInt 32 (-(n:Int)))) ∧
    val (ofInt (BitVec.ofInt 32 (-(n:Int)))) = -(n:Int)*2^149 := by
  unfold finite; decide +kernel

/-- The factors that scale a normal word. -/
theorem scale_words : ∀ n : Nat, n < 127 → (127#32 - BitVec.ofInt 32 (-(n:Int))) <<< 23 = BitVec.ofNat 32 ((127+n)*2^23) ∧
    fmul 0x00000000#32 (BitVec.ofNat 32 ((127+n)*2^23)) = 0x00000000#32 := by decide +kernel

theorem significand_val {m : Nat} (h : m < 2^23) : (significand m).toNat = 0x3f800000+m ∧ finite (significand m) ∧
    val (significand m) = (((2^23+m)*2^126 : Nat) : Int) := by
  have s : (significand m).toNat = 0x3f800000+m := toNat_small (by omega)
  refine ⟨s, by unfold finite; rw [s, F_sign, F_inf]; omega, ?_⟩
  rw [Log2.val_pos (by omega), s, value_fields (by omega), show (0x3f800000+m)/2^23 - 1 = 126 by omega,
    show (0x3f800000+m) % 2^23 = m by omega]

theorem cast_ne {n : Nat} (h : 0 < n) : (n:Int) ≠ 0 := by omega
theorem first_normal : (0x800000#32).toNat = 2^23 := by decide +kernel

/-- The word divided by its power of two. -/
theorem scaled_word {x : W} {n m : Nat} (d : Decoded x (-(n:Int)) m) (h : 2^23 ≤ x.toNat) (fx : x.toNat < 0x7f800000) :
    n < 127 ∧ fmul x (BitVec.ofNat 32 ((127+n)*2^23)) = significand m := by
  have m23 := d.bound
  have v := Log2.val_pos (x := x) (by omega)
  have big : 2^23 ≤ value F.n x.toNat := by
    have := (value_le (i := 2^23) (j := x.toNat)).mpr h
    rwa [value_low (by omega)] at this
  have eq := d.value
  have n127 : n < 127 := by
    apply Nat.lt_of_not_le
    intro c
    rw [show (-(n:Int)+126).toNat = 0 by omega, v, Nat.pow_zero, Int.natCast_one, Int.mul_one, ← Int.natCast_mul] at eq
    have eq := Int.ofNat.inj eq
    have := Nat.mul_le_mul big (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ (-126 - -(n:Int)).toNat by omega))
    omega
  refine ⟨n127, ?_⟩
  rw [show (-126 - -(n:Int)).toNat = 0 by omega, show (-(n:Int)+126).toNat = 126-n by omega, Nat.pow_zero,
    Int.natCast_one, Int.mul_one, ← Int.natCast_mul] at eq
  obtain ⟨-, fs, vs⟩ := significand_val m23
  have sc : (BitVec.ofNat 32 ((127+n)*2^23)).toNat = (127+n)*2^23 := toNat_small (by omega)
  have fsc : finite (BitVec.ofNat 32 ((127+n)*2^23)) := by unfold finite; rw [sc, F_sign, F_inf]; omega
  have vsc : val (BitVec.ofNat 32 ((127+n)*2^23)) = ((2^(149+n) : Nat) : Int) := by
    rw [Log2.val_pos (by omega), sc, value_fields (by omega), show (127+n)*2^23/2^23 - 1 = 126+n by omega,
      show (127+n)*2^23 % 2^23 = 0 by omega, Nat.add_zero, ← Nat.pow_add]
    congr 2; omega
  have r := mul_exact (a := x) (y := (((2^23+m)*2^126 : Nat) : Int))
    (by unfold finite; rw [F_sign, F_inf]; omega) fsc (by
      rw [eq, vsc, show (2:Int)^149 = ((2^149 : Nat) : Int) by decide +kernel, ← Int.natCast_mul, ← Int.natCast_mul]
      congr 1
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; omega)
    (fits_of (2^23+m) 126 (Int.natAbs_natCast _) (by omega) (by decide))
  refine word_eq r.1 fs (r.2.trans vs.symm) ?_
  have e2 : val (mul x (BitVec.ofNat 32 ((127+n)*2^23))) = _ := r.2
  change val (mul x (BitVec.ofNat 32 ((127+n)*2^23))) ≠ 0
  rw [e2]
  have : 0 < (2^23+m)*2^126 := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  exact cast_ne this

/-- **The two parts of the logarithm.** -/
theorem log_word {x : W} {n m : Nat} (d : Decoded x (-(n:Int)) m) (fx : x.toNat < 0x7f800000) :
    asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩ = asif_df_add (lead ((m+2^16)/2^17) (ofInt (BitVec.ofInt 32 (-(n:Int)))))
      (logBody (reduced ⟨significand m, 0x00000000#32⟩ (ASIF_LOG2_INVC.getD ((m+2^16)/2^17) 0))) := by
  have m23 := d.bound
  have idx : (((significand m &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, frac_eq, (significand_val m23).1]
    simp only [BitVec.toNat_ofNat]
    omega
  have f := Logf.fields_eq d
  by_cases h : x.toNat < 2^23
  · have hn : BitVec.ult x 0x800000#32 = true := by rw [BitVec.ult, decide_eq_true_eq, first_normal]; exact h
    unfold Logf.fields at f
    rw [hn, cond_t] at f
    dsimp only at f
    have f1 : 0x3f800000#32 ||| ((x <<< ((clz x) - 8#32).toNat) &&& 0x7fffff#32) = significand m := (Prod.mk.inj f).1
    have f2 : (-126#32) - ((clz x) - 8#32) = BitVec.ofInt 32 (-(n:Int)) := (Prod.mk.inj f).2
    rw [low_parts hn]
    dsimp only
    rw [f1, f2]
    unfold at1 lead
    rw [idx]
  · have hn : BitVec.ult x 0x800000#32 = false := by rw [BitVec.ult, decide_eq_false_iff_not, first_normal]; exact h
    unfold Logf.fields at f
    rw [hn, cond_f] at f
    have f2 : (x >>> 23) - 127#32 = BitVec.ofInt 32 (-(n:Int)) := (Prod.mk.inj f).2
    obtain ⟨n1, s⟩ := scaled_word d (by omega) fx
    obtain ⟨w1, w2⟩ := scale_words n n1
    rw [Logcosh.log_parts (y := ⟨x, 0x00000000#32⟩) f2 hn]
    dsimp only
    rw [w1, s, w2]
    unfold at1 lead
    rw [idx]

/-! ### The table part -/

/-- `ln 2` in units of `2^-100`. -/
def ln2 : Nat := 878668439483319573618263538048
theorem ln2_eq : (ln2:Int) = Logf.ln2 := by decide +kernel

/-- The sum of `ph` and `pl` against `c - n*ln 2`, and the size of the low word. -/
def leadOk (c n ph pl : Nat) : Bool :=
  Nat.ble (2*((Nat.sub (ph + pl + n*ln2*2^49) (B2 + c*2^49)) + (Nat.sub (B2 + c*2^49) (ph + pl + n*ln2*2^49))))
    (13*((Nat.sub (n*ln2) c) + (Nat.sub c (n*ln2))) + 2^100) &&
  Nat.ble (((Nat.sub pl B) + (Nat.sub B pl))*2^23) ((Nat.sub ph B) + (Nat.sub B ph) + 2^140)

/-- The entry for the exponent `-n`. The other arguments are the words of the table and the constants. -/
noncomputable def leadK (h l a b t c n : Nat) : Bool :=
  frc (Nat.sub B (Nat.mul n S)) fun w => dfAddWK h l w fun bh bl => dfMulK bh bl a b fun ph pl =>
  fmaK bh t pl fun pl => leadOk c n ph pl

noncomputable def rowK (j : Nat) : Bool :=
  wordOk (ASIF_LOG2_HI.getD j 0) && (wordOk (ASIF_LOG2_LO.getD j 0) && (decide (0 ≤ Logf.centers.getD j 0) &&
  frc (code (ASIF_LOG2_HI.getD j 0)) fun h => frc (code (ASIF_LOG2_LO.getD j 0)) fun l =>
  frc (code 0x3f317218#32) fun a => frc (code 0xb102e308#32) fun b => frc (code 0xa4ca86c4#32) fun t =>
  frc (Logf.centers.getD j 0).toNat fun c => (List.range 150).all (leadK h l a b t c)))

theorem leadK_sound {h l a b t c n : Nat} {H L A C T w : W} (ih : Is h H) (il : Is l L) (ia : Is a A) (ib : Is b C)
    (it : Is t T) (iw : Is (B - n*S) w) (ok : leadK h l a b t c n = true) : ∃ ph pl,
      Two ph pl ⟨(asif_df_mul (asif_df_add_f ⟨H, L⟩ w) ⟨A, C⟩).hi,
        fmaf (asif_df_add_f ⟨H, L⟩ w).hi T (asif_df_mul (asif_df_add_f ⟨H, L⟩ w) ⟨A, C⟩).lo⟩ ∧ leadOk c n ph pl = true := by
  unfold leadK at ok
  rw [frc_eq] at ok
  obtain ⟨bh, bl, ib1, ok⟩ := dfAddWK_sound (u := ⟨H, L⟩) ⟨ih, il⟩ iw ok
  obtain ⟨ph, pl, ip, ok⟩ := dfMulK_sound ib1 (v := ⟨A, C⟩) ⟨ia, ib⟩ ok
  obtain ⟨q, iq, ok⟩ := fmaK_sound ib1.hi it ip.lo ok
  exact ⟨ph, q, ⟨ip.hi, iq⟩, ok⟩

theorem low_size {h l b p c : Nat} {H L : Int} (e1 : (h:Int) = H + b) (e2 : (l:Int) = L + b)
    (ok : (l - b + (b - l))*c ≤ h - b + (b - h) + p) : L.natAbs*c ≤ H.natAbs + p := by
  rw [show l - b + (b - l) = L.natAbs by omega, show h - b + (b - h) = H.natAbs by omega] at ok
  exact ok

/-- What the table check gives, in units of `2^-149`. -/
structure Lead (j n : Nat) (r : DF) : Prop where
  hi : finite r.hi
  lo : finite r.lo
  near : 2*(val r.hi + val r.lo - (Logf.centers.getD j 0 - n*Logf.ln2)*2^49).natAbs ≤
    13*(Logf.centers.getD j 0 - n*Logf.ln2).natAbs + 2^100
  small : (val r.lo).natAbs*2^23 ≤ (val r.hi).natAbs + 2^140

theorem const_words : wordOk 0x3f317218#32 = true ∧ wordOk 0xb102e308#32 = true ∧ wordOk 0xa4ca86c4#32 = true := by decide +kernel

theorem row_sound {j : Nat} (ok : rowK j = true) {n : Nat} (hn : n < 150) :
    Lead j n (lead j (ofInt (BitVec.ofInt 32 (-(n:Int))))) := by
  simp only [rowK, frc_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨o1, o2, c0, all⟩ := ok
  have ok := List.all_eq_true.mp all n (List.mem_range.mpr hn)
  obtain ⟨k1, k2, k3⟩ := const_words
  obtain ⟨fw, vw⟩ := int_words n (by omega)
  have iw : Is (B - n*S) (ofInt (BitVec.ofInt 32 (-(n:Int)))) := by
    have s1 : S = 2^149 := Lam.S_eq
    have small : n*S ≤ 2^157 := by
      rw [s1]
      calc n*2^149 ≤ 2^8*2^149 := Nat.mul_le_mul_right _ (by omega)
        _ = 2^157 := by rw [← Nat.pow_add]
    have big := Lam.B_big
    have p : (2:Nat)^157 < 2^278 := by decide +kernel
    have p' : (2:Nat)^157 ≤ 2^275 := by decide +kernel
    have v2 : val (ofInt (BitVec.ofInt 32 (-(n:Int)))) = -((n*S : Nat) : Int) := by
      rw [vw, s1, Int.natCast_mul, Int.neg_mul, show ((2^149 : Nat) : Int) = 2^149 by decide +kernel]
    refine ⟨fw, ?_, ?_⟩
    · rw [v2]
      generalize n*S = q at *
      generalize (2:Nat)^157 = p5 at *
      generalize (2:Nat)^278 = p8 at *
      omega
    · rw [v2, Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.le_trans small p'
  obtain ⟨ph, pl, two, ok⟩ := leadK_sound (code_is o1) (code_is o2) (code_is k1) (code_is k2) (code_is k3) iw ok
  change Two ph pl (lead j (ofInt (BitVec.ofInt 32 (-(n:Int))))) at two
  generalize lead j (ofInt (BitVec.ofInt 32 (-(n:Int)))) = r at *
  simp only [leadOk, Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, -Nat.reducePow] at ok
  have e1 := two.hi.eq
  have e2 := two.lo.eq
  have b2 : B2 = B + B := Lam.B2_eq
  have cn : ((Logf.centers.getD j 0).toNat : Int) = Logf.centers.getD j 0 := Int.toNat_of_nonneg c0
  have l2 := ln2_eq
  refine ⟨two.hi.fin, two.lo.fin, ?_, ?_⟩
  · rw [← cn, ← l2, ← Int.natCast_mul]
    replace ok := ok.1
    rw [b2] at ok
    generalize (Logf.centers.getD j 0).toNat = c at *
    generalize n*ln2 = q at *
    generalize (2:Nat)^100 = p at *
    generalize B = b at *
    clear all c0 cn l2 two iw
    omega
  · exact low_size e1 e2 ok.2

end AsIf.E1
