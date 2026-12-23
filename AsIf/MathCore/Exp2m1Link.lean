import AsIf.MathCore.Exp2m1Main
import AsIf.MathCore.Exp2Link
import AsIf.MathCore.ExpPoints
import AsIf.MathCore.Expm1Main

/-! The branch of `as_if_exp2m1f_cr` with the table: its registers, and the exact argument reduction. -/

namespace AsIf.Exp2m1
open MathCore EFT EFT.Lane Grid Alg Hyp Power Program
open AsIf.Exp (storeFast storeFast_eq get_table wordOf)
open AsIf.Exp2 (registers)

theorem core_eq (x : W) : core x = ⟨get (registers (rest x) (toInt (whole x) &&& 63#32)) 83,
    get (registers (rest x) (toInt (whole x) &&& 63#32)) 85⟩ := by
  unfold core
  dsimp only
  generalize toInt (whole x) &&& 63#32 = j
  generalize rest x = r
  unfold registers
  generalize at1 ASIF_EXP2_HI j = hi
  generalize at1 ASIF_EXP2_LO j = lo
  have h := steps_run (p := Exp2.program) (l := [r, hi, lo]) (by rw [show [r, hi, lo].length = 3 from rfl]; decide)
  have old (i : Nat) (lt : i < 3) : get [r, hi, lo] i = get (run Exp2.program [r, hi, lo]) i :=
    (get_run Exp2.program (l := [r, hi, lo]) lt).symm
  have h0 : r = get (run Exp2.program [r, hi, lo]) 0 := old 0 (by decide)
  have h1 : hi = get (run Exp2.program [r, hi, lo]) 1 := old 1 (by decide)
  have h2 : lo = get (run Exp2.program [r, hi, lo]) 2 := old 2 (by decide)
  have c := consts_run (p := Exp2.program) (l := [r, hi, lo])
  rw [show [r, hi, lo].length = 3 from rfl] at h c
  clear old
  generalize run Exp2.program [r, hi, lo] = R at *
  subst h0 h1 h2
  simp only [Exp2.program, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [Exp2.program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_mul_f, asif_df_add_f, asif_df_fast2sum,
    asif_df_2prod, h]

/-- The exponent of the result. -/
theorem shift_part {n : Int} (h : n.natAbs ≤ 2^20) : ((BitVec.ofInt 32 n).sshiftRight 6).toInt = n / 64 := by
  rw [BitVec.toInt_sshiftRight, toInt_ofInt (by omega) (by omega), Int.shiftRight_eq_div_pow]
  rfl

/-- **The reduction is exact**: `x = n/64 + r` with `|r| ≤ 1/128`. -/
theorem reduced {x : W} (fx : finite x) (hx : (val x).natAbs ≤ 2^157) :
    ∃ n : Int, toInt (whole x) = BitVec.ofInt 32 n ∧ finite (rest x) ∧ val (rest x) = val x - n*2^143 ∧
      2*(val (rest x)).natAbs ≤ 2^143 ∧ n.natAbs ≤ 2^15 := by
  obtain ⟨n, red⟩ := reduce fx hx
  obtain ⟨m, s, e, hm, -, hs⟩ := mantissa fx
  have six : val 0x42800000#32 = 2^155 := by decide +kernel
  have f6 : finite (0x42800000#32 : W) := by unfold finite; decide
  have y : finite (fmul x 0x42800000#32) ∧ val (fmul x 0x42800000#32) = 64*val x := by
    have fit := fits red.fin
    by_cases big : s + 6 ≤ 230
    · refine mul_exact fx f6 (by rw [six]; omega) (fits_of m (s+6) ?_ (Nat.le_of_lt hm) (by omega))
      rw [Int.natAbs_mul, e, Nat.pow_add]
      change 64*(m*2^s) = m*(2^s*64)
      rw [← Nat.mul_assoc m, Nat.mul_comm]
    · have z : m = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro p
        have a := Nat.le_mul_of_pos_left (2^s) p
        have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 158 ≤ s by omega)
        omega
      have v : val x = 0 := by rw [z, Nat.zero_mul] at e; omega
      refine mul_exact fx f6 (by rw [six]; omega) (fits_of 0 0 (by rw [v]; rfl) (by decide) (by decide))
  obtain ⟨n', fk, vk, ik, lo, hi⟩ := rint_spec y.1 (by rw [y.2]; omega)
  rw [y.2] at lo hi
  have same : n' = n := by
    have a := red.int
    rw [ik] at a
    have a := congrArg BitVec.toInt a
    have := red.bound
    rwa [toInt_ofInt (by omega) (by omega), toInt_ofInt (by omega) (by omega)] at a
  subst same
  have q : finite (fmul (whole x) 0x3c800000#32) ∧ val (fmul (whole x) 0x3c800000#32) = n'*2^143 := by
    refine mul_exact fk (by unfold finite; decide) ?_ (fits_of n'.natAbs 143 (by rw [Int.natAbs_mul]; rfl)
      (by have := red.bound; omega) (by decide))
    rw [show val (whole x) = n'*2^149 from vk, show val 0x3c800000#32 = 2^143 by decide +kernel]
    omega
  have fit : Fits F (val x - val (fmul (whole x) 0x3c800000#32)) := by
    rw [q.2, ← red.rest]; exact fits red.fin
  have r := fsub_exact fx q.1 fit
  have e : val (rest x) = val x - n'*2^143 := by
    unfold rest; rw [r.2, q.2]
  exact ⟨n', ik, r.1, e, by rw [e, ← red.rest]; exact red.small, red.bound⟩

/-! The same branch for the kernel. -/

noncomputable def farF (x : W) (f : W → Bool) : Bool :=
  mulF x 0x42800000#32 fun m => Nat.blt (m.toNat % F.sign) F.inf &&
  forceInt (nearestInt (val m) (2^149)) fun n => Nat.ble n.natAbs 32768 &&
  forceWord (storeFast (n*2^149) (decide (F.sign ≤ m.toNat))) fun kf => mulF kf 0x3c800000#32 fun q =>
  subF x q fun r => Program.forceNat (n%64).toNat fun j =>
  runFast 83 85 Exp2.program [ASIF_EXP2_LO.getD j 0, ASIF_EXP2_HI.getD j 0, r] 3 fun h l =>
  endingF ⟨h, l⟩ (n/64) f

theorem farF_sound {x : W} {f : W → Bool} (h : farF x f = true) : f (far x) = true := by
  unfold farF at h
  simp only [mulF_eq, forceInt_eq, forceWord_eq, storeFast_eq, subF_eq, Program.forceNat_eq,
    Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨fm, small, h⟩ := h
  have fm : finite (fmul x 0x42800000#32) := fm
  have shape : whole x = store (nearestInt (val (fmul x 0x42800000#32)) (2^149)*2^149)
      (decide (F.sign ≤ (fmul x 0x42800000#32).toNat)) := by
    unfold whole rintf integral ofInteger
    exact ite_eq_left fm
  rw [← shape] at h
  generalize nearestInt (val (fmul x 0x42800000#32)) (2^149) = n at *
  have fit : Fits F (n*2^149) := fits_of n.natAbs 149 (by rw [Int.natAbs_mul]; rfl) (by omega) (by decide)
  have v := (store_result (n*2^149) (decide (F.sign ≤ (fmul x 0x42800000#32).toNat))).exact fit
  rw [← shape] at v
  have int : toInt (whole x) = BitVec.ofInt 32 n := by
    unfold toInt; rw [v.2, Int.mul_tdiv_cancel _ (by decide)]
  have count : (Exp2.program.map width).sum = 83 := by decide +kernel
  rw [runFast_eq (n := 3) Exp2.program _ rfl (by decide +kernel) (by simp [run_length, count])
    (by simp [run_length, count])] at h
  unfold far
  apply endingF_sound
  rw [core_eq, int, shift_part (by omega)]
  unfold registers
  rw [get_table, get_table]
  exact h

noncomputable def fast (x : W) (f : W → Bool) : Bool :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32) (tinyF ln2 x f) <|
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e800000#32) (nearF ln2 x f) (farF x f)

theorem fast_sound {x : W} {f : W → Bool} (h : fast x f = true) : f (outcome x) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32 with
  | true => rw [c, cond_t] at h; rw [cond_t]; exact tinyF_sound h
  | false =>
    rw [c, cond_f] at h; rw [cond_f]
    cases d : BitVec.ule (x &&& 0x7fffffff#32) 0x3e800000#32 with
    | true => rw [d, cond_t, nearF_eq] at h; rw [cond_t]; exact h
    | false => rw [d, cond_f] at h; rw [cond_f]; exact farF_sound h

/-! The comparisons for single inputs. The sign of the input selects `2^x - 1` or `1 - 2^x`. -/

/-- `ln 2` in units of `2^-100`. -/
def rate : Nat := 878668439483319573618263538048

def checkNear (g : Nat) (s : Int) (y : Nat) : Bool := betweenNear rate (Expm1.mixOf (decide (s < 0))) g s y
def checkFar (g : Nat) (s : Int) (y : Nat) : Bool := between rate (Expm1.mixOf (decide (s < 0))) g s y

/-- The inputs that the point checks of the spans excuse: the table, and `x = 25`, where `2^25 - 1` is a
midpoint. -/
def skipWords : List W := 0x41c80000#32 :: hardWords

/-- **What a point check proves.** -/
theorem point_sound {ok : Nat → Int → Nat → Bool} {hard : List W} {g : Nat} {s : Int} {x : W}
    (hx : wordOf g s = x) (soft : x ∉ hard) (h : Power.pointOk ok hard fast g s = true) :
    ok g s ((outcome x).toNat % 2^31) = true := by
  unfold Power.pointOk at h
  rw [forceWord_eq, hx, Bool.or_eq_true] at h
  exact fast_sound (h.resolve_left fun m => soft (List.contains_iff_mem.mp m))

/-! The table. -/

/-- `y` is the rounded value at the word `x`. -/
def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let neg := decide (2^31 ≤ x.toNat)
  let s : Int := cond neg (-m) m
  decide (val x = s*2^(149-g)) && decide (17 ≤ g) && decide (g ≤ 149) && (decide (2^31 ≤ y.toNat) == neg) &&
    cond (Nat.ble 26 g) (checkNear g s (y.toNat % 2^31)) (checkFar g s (y.toNat % 2^31))

theorem entries_ok : (hardWords.all fun x => hardOk x (as_if_exp2m1f_cr x)) = true := by decide +kernel

end AsIf.Exp2m1
