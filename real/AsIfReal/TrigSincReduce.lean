import AsIf.MathCore.SinpiMain
import AsIf.MathCore.TrigSincDeep
import Mathlib.Tactic

/-!
The main branch of `sincf` on the word `x = M/2^t`: `n = rint(x)` and `r = M - n*2^t` are exact.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Fused AsIf.Sincos
open AsIf.TrigSinc

set_option maxRecDepth 10000

theorem word_spec {t M : Nat} (t1 : 1 ≤ t) (t2 : t ≤ 148) (m1 : 2^23 ≤ M) (m2 : M < 2^24) :
    (word t M).toNat = (149-t)*2^23 + M ∧ finite (word t M) ∧ (word t M).toNat < 2^31 ∧
      val (word t M) = M*2^(149-t) := by
  have e : (word t M).toNat = (149-t)*2^23 + M := toNat_small (by omega)
  have v : value F.n ((149-t)*2^23 + M) = M*2^(149-t) := by
    rw [value_fields (by omega), show ((149-t)*2^23 + M) % 2^23 = M - 2^23 by omega,
      show ((149-t)*2^23 + M)/2^23 - 1 = 149-t by omega, show 2^23 + (M - 2^23) = M by omega]
  refine ⟨e, ?_, by omega, ?_⟩
  · unfold finite; rw [e, F_sign, F_inf]; omega
  · rw [val_signed, e, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), v]; push_cast; rfl

/-- `codeOf k g m` is the word of `m/2^g` when `k` doublings make `m` normal. -/
theorem codeOf_spec : ∀ (k g m : Nat), 0 < m → m < 2^24 → 2^23 ≤ m*2^k → g + k ≤ 148 →
    2^23 ≤ codeOf k g m ∧ codeOf k g m < 0x7f800000 ∧ value F.n (codeOf k g m) = m*2^(149-g)
  | 0, g, m, _, m2, m3, hg => by
    simp only [codeOf]
    have : 2^23 ≤ m := by simpa using m3
    refine ⟨by omega, by omega, ?_⟩
    rw [value_fields (by omega), show ((149-g)*2^23 + m) % 2^23 = m - 2^23 by omega,
      show ((149-g)*2^23 + m)/2^23 - 1 = 149-g by omega, show 2^23 + (m - 2^23) = m by omega]
  | k+1, g, m, m1, m2, m3, hg => by
    simp only [codeOf]
    by_cases c : m < 2^23
    · rw [Nat.blt_eq.mpr c, Bool.cond_true]
      have := codeOf_spec k (g+1) (2*m) (by omega) (by omega) (by rw [pow_succ 2 k] at m3; linarith) (by omega)
      refine ⟨this.1, this.2.1, ?_⟩
      rw [this.2.2, show 149-g = (149-(g+1))+1 by omega, pow_succ 2 (149-(g+1))]; ring
    · have : Nat.blt m (2^23) = false := Bool.eq_false_iff.mpr fun h => c (Nat.blt_eq.mp h)
      rw [this, Bool.cond_false]
      refine ⟨by omega, by omega, ?_⟩
      rw [value_fields (by omega), show ((149-g)*2^23 + m) % 2^23 = m - 2^23 by omega,
        show ((149-g)*2^23 + m)/2^23 - 1 = 149-g by omega, show 2^23 + (m - 2^23) = m by omega]

/-- The word of `a/2^t`, `0 < a < 2^24`, `t ≤ 125`. -/
theorem code_word {t a : Nat} (a0 : 0 < a) (a1 : a < 2^24) (ht : t ≤ 125) :
    finite (BitVec.ofNat 32 (codeOf 23 t a)) ∧ (BitVec.ofNat 32 (codeOf 23 t a)).toNat < 2^31 ∧
      val (BitVec.ofNat 32 (codeOf 23 t a)) = a*2^(149-t) := by
  have s := codeOf_spec 23 t a a0 a1 (by
    calc 2^23 = 1*2^23 := by norm_num
      _ ≤ a*2^23 := Nat.mul_le_mul_right _ a0) (by omega)
  have e : (BitVec.ofNat 32 (codeOf 23 t a)).toNat = codeOf 23 t a := toNat_small (by omega)
  refine ⟨?_, by omega, ?_⟩
  · unfold finite; rw [e, F_sign, F_inf]; omega
  · rw [val_signed, e, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), s.2.2]; push_cast; rfl

/-- `rint` of a finite word, with the integer named. -/
theorem rint_exact {a : W} (fa : finite a) (small : (val a).natAbs ≤ 2^173) :
    finite (rintf a) ∧ val (rintf a) = nearestInt (val a) (2^149) * 2^149 ∧
      toInt (rintf a) = BitVec.ofInt 32 (nearestInt (val a) (2^149)) ∧
      2*val a - 2^149 ≤ 2*(nearestInt (val a) (2^149)*2^149) ∧ 2*(nearestInt (val a) (2^149)*2^149) ≤ 2*val a + 2^149 := by
  have b := nearestInt_bounds (val a) (d := 2^149) (Nat.pow_pos (by decide))
  have shape : rintf a = store (nearestInt (val a) (2^149)*2^149) (decide (F.sign ≤ a.toNat)) := by
    unfold rintf integral ofInteger
    exact ite_eq_left fa
  rw [shape]
  generalize nearestInt (val a) (2^149) = n at *
  have cast : ((2^149 : Nat) : Int) = 2^149 := by norm_num
  rw [cast] at b
  have fit : EFT.Fits F (n*2^149) := by
    refine fits_of n.natAbs 149 ?_ ?_ (by decide)
    · rw [Int.natAbs_mul]; rfl
    · omega
  have r := (store_result (n*2^149) (decide (F.sign ≤ a.toNat))).exact fit
  refine ⟨r.1, r.2, ?_, b.1, b.2⟩
  unfold toInt
  rw [r.2, Int.mul_tdiv_cancel _ (by decide)]

/-- The reduction of `M/2^t`. -/
structure Reduced (t M : Nat) : Prop where
  n0 : 0 ≤ nOf t M
  n1 : nOf t M ≤ 2^23
  int : toInt (rintf (word t M)) = BitVec.ofInt 32 (nOf t M)
  fin : finite (fsub (word t M) (rintf (word t M)))
  rest : val (fsub (word t M) (rintf (word t M))) = ((M:Int) - nOf t M*2^t)*2^(149-t)
  half : 2*((M:Int) - nOf t M*2^t).natAbs ≤ 2^t
  fits : ((M:Int) - nOf t M*2^t).natAbs < 2^24

/-- The bounds of `rint` divided by `P`. -/
theorem rint_arith {M n U P : Int} (P0 : 0 < P) (U2 : 2 ≤ U) (m1 : 2^23 ≤ M) (m2 : M < 2^24)
    (lo : 2*(M*P) - U*P ≤ 2*(n*(U*P))) (up : 2*(n*(U*P)) ≤ 2*(M*P) + U*P) :
    0 ≤ n ∧ n ≤ 2^23 ∧ 2*(M - n*U).natAbs ≤ U ∧ (M - n*U).natAbs < 2^24 := by
  have lo' : 2*M - U ≤ 2*(n*U) := by
    have : (2*M - U)*P ≤ (2*(n*U))*P := by linarith
    exact le_of_mul_le_mul_right this P0
  have up' : 2*(n*U) ≤ 2*M + U := by
    have : (2*(n*U))*P ≤ (2*M + U)*P := by linarith
    exact le_of_mul_le_mul_right this P0
  have n0 : 0 ≤ n := by
    by_contra c
    have : n*U ≤ -U := by nlinarith
    linarith
  have n1 : n ≤ 2^23 := by
    by_contra c
    have : (2^23+1)*U ≤ n*U := by nlinarith
    linarith
  refine ⟨n0, n1, by omega, ?_⟩
  rcases (show n = 0 ∨ 1 ≤ n by omega) with z | p
  · subst z; omega
  · have : U ≤ n*U := by nlinarith
    omega

theorem reduced {t M : Nat} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24) : Reduced t M := by
  obtain ⟨_, fx, _, vx⟩ := word_spec (by omega) (by omega) m1 m2
  have big : (val (word t M)).natAbs ≤ 2^173 := by
    rw [vx, Int.natAbs_mul, Int.natAbs_pow]
    calc M * 2^(149-t) ≤ 2^24*2^148 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ 2^173 := by norm_num
  obtain ⟨fk, vk, ik, lo, up⟩ := rint_exact fx big
  have hn : nearestInt (val (word t M)) (2^149) = nOf t M := by rw [vx]; rfl
  rw [hn] at vk ik lo up
  have T : (2:Int)^149 = 2^t*2^(149-t) := by rw [← pow_add]; congr 1; omega
  have T2 : (2:Int) ≤ 2^t := by
    calc (2:Int) = 2^1 := by norm_num
      _ ≤ 2^t := pow_le_pow_right₀ (by norm_num) t1
  rw [vx, T] at lo up
  obtain ⟨n0, n1, half, fits⟩ := rint_arith (M := M) (n := nOf t M) (U := 2^t) (P := 2^(149-t)) (by positivity) T2
    (by exact_mod_cast m1) (by exact_mod_cast m2) (by linarith) (by linarith)
  have e : val (word t M) - val (rintf (word t M)) = ((M:Int) - nOf t M*2^t)*2^(149-t) := by
    rw [vx, vk, T]; ring
  have fit : EFT.Fits F (((M:Int) - nOf t M*2^t)*2^(149-t)) := by
    refine fits_of ((M:Int) - nOf t M*2^t).natAbs (149-t) ?_ (by omega) (by omega)
    rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  rw [← e] at fit
  have sub := (sub_result fx fk).exact fit
  exact ⟨n0, n1, ik, sub.1, sub.2.trans e, by exact_mod_cast half, fits⟩

/-! ### The main branch, written out -/

/-- What the main branch computes for `r ≠ 0`. -/
def mainOf (t M : Nat) : W :=
  let n := (nOf t M).toNat
  let r : Int := (M:Int) - (n:Int)*2^t
  let sv := asif_lgamma_sinpi_half_df (BitVec.ofNat 32 (codeOf 23 t r.natAbs))
  let sv := cond ((n % 2 == 1) != decide (r < 0)) (⟨fneg sv.hi, fneg sv.lo⟩ : DF) sv
  let q := asif_df_div sv (asif_df_mul_f piDF (word t M))
  fadd q.hi q.lo

theorem parity (n : Nat) : (BitVec.ofInt 32 (n:Int) &&& 1#32) <<< 31 = signWord (n % 2 == 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofInt_natCast, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
  have : (n % 2^32) &&& (1#32 : W).toNat = n % 2 := by
    rw [show (1#32 : W).toNat = 2^1-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, signWord]

theorem xor_sign (a b : Bool) : (signWord a ^^^ signWord b != 0) = (a != b) := by
  cases a <;> cases b <;> decide

theorem neg_of_val {w : W} (h : val w ≠ 0) : neg? w = decide (val w < 0) := by
  have c := val_code w
  unfold neg?
  by_cases s : 2^31 ≤ w.toNat
  · rw [decide_eq_true s, decide_eq_true (by have := c.2.2 s; omega)]
  · rw [decide_eq_false s, decide_eq_false (by have := c.2.1 (by omega); omega)]

/-- **The main branch of `sincf` on `M/2^t`**: `+0` for an integer, else `mainOf`. -/
theorem main_word {t M : Nat} (t1 : 1 ≤ t) (t2 : t ≤ 28) (m1 : 2^23 ≤ M) (m2 : M < 2^24) :
    mainBody (word t M) = if (M:Int) - nOf t M*2^t = 0 then 0#32 else mainOf t M := by
  have R := reduced t1 t2 m1 m2
  have z : finite (0#32 : W) := by unfold finite; decide
  have v0 : val (0#32 : W) = 0 := by decide +kernel
  have P : (0:Int) < 2^(149-t) := by positivity
  unfold mainBody signedSin mainOf
  dsimp only
  have ik := R.int
  generalize hr : fsub (word t M) (rintf (word t M)) = rw at R ⊢
  have rest := R.rest
  have fin := R.fin
  rw [hr] at rest fin
  by_cases r0 : (M:Int) - nOf t M*2^t = 0
  · rw [ite_eq_left r0, (feq_iff fin z).mpr (by rw [rest, r0, v0]; ring), Bool.cond_true]
  · rw [ite_eq_right r0]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, nOf t M = n := ⟨(nOf t M).toNat, (Int.toNat_of_nonneg R.n0).symm⟩
    have fits := R.fits
    rw [hn] at ik rest r0 fits
    simp only [hn, Int.toNat_natCast]
    have ne : val rw ≠ 0 := by rw [rest]; exact mul_ne_zero r0 P.ne'
    have nf : feq rw 0#32 = false := Bool.eq_false_iff.mpr fun h => ne (((feq_iff fin z).mp h).trans v0)
    rw [nf, Bool.cond_false, ik, parity, sign_word, xor_sign, neg_of_val ne, rest]
    have sg : decide (((M:Int) - n*2^t)*2^(149-t) < 0) = decide ((M:Int) - n*2^t < 0) :=
      decide_eq_decide.mpr ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rw [sg]
    -- `|r|` as a word
    have cw := code_word (t := t) (a := ((M:Int) - n*2^t).natAbs) (by omega) fits (by omega)
    have mag_eq' : fabsf rw = BitVec.ofNat 32 (codeOf 23 t ((M:Int) - n*2^t).natAbs) := by
      apply word_eq (mag_fin fin) cw.1
      · rw [mag_val, rest, cw.2.2, Int.natAbs_mul, Int.natAbs_pow]; push_cast; ring
      · rw [mag_val]; omega
    rw [mag_eq']

end AsIfReal.TrigSinc
