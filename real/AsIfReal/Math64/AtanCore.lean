import AsIfReal.Math64.AtanTable
import AsIfReal.Math64.Program
import AsIfReal.Math64.DdRound

/-!
The arctangent of a double-double, `asif_m64_atan_unit`, with a relative error below `0.54 * 2^-67`:
`unit_spec`. The nearest table number `c = i/128` leaves `arctan q = arctan c + arctan t` with
`t = (q - c)/(1 + c q)`. For `i ≥ 1` the kernel has bounded all rounding errors. For `i = 0` the
pair `t` is `q` within `2^-99` of it, and every error is a part of `q`: `small_total`.
-/

namespace AsIfReal.Math64.AtanCore
open AsIf AsIf.Grid AsIf.Math64 AsIf.Math64.AtanCore AsIf.Float64 AsIf.Float64.Program Atan2 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! ## The table index -/

/-- `1.5*2^52 + i`. -/
def mark (i : ℕ) : W64 := BitVec.ofNat 64 (0x4338000000000000 + i)

def Mark (i : ℕ) : Prop := finite (mark i) ∧ val (mark i) = (6755399441055744 + i) * 2^1074

instance (i : ℕ) : Decidable (Mark i) := by unfold Mark finite; infer_instance

theorem mark_val : ∀ i < 131, Mark i := by decide +kernel

/-- A constant that is a power of two. -/
theorem power_word {w : W64} {k : ℕ} (f : w.toNat % 2^63 < 0x7ff0000000000000) (v : val w = 2^k) :
    finite w ∧ real64 w = 2^k/2^1074 := by
  refine ⟨f, ?_⟩
  unfold real64
  rw [v]
  push_cast
  rfl

theorem mark_real {i : ℕ} (h : i < 131) :
    finite (mark i) ∧ real64 (mark i) = 6755399441055744 + i := by
  obtain ⟨f, v⟩ := mark_val i h
  refine ⟨f, ?_⟩
  unfold real64
  rw [v, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _
    (pow_ne_zero _ two_ne_zero)]
  push_cast
  rfl

theorem mark_nat {i : ℕ} (h : i < 131) : (mark i).toNat = 0x4338000000000000 + i := by
  unfold mark
  rw [BitVec.toNat_ofNat]
  omega

/-- A positive word between two marks is one of them. -/
theorem between_marks {h : W64} {a : ℕ} (ha : a < 130) (pos : h.toNat < 2^63)
    (lo : real64 (mark a) ≤ real64 h) (hi : real64 h ≤ real64 (mark (a+1))) :
    h = mark a ∨ h = mark (a+1) := by
  have n0 := mark_nat (show a < 131 by omega)
  have n1 := mark_nat (show a+1 < 131 by omega)
  have e (w : W64) (p : w.toNat < 2^63) : real64 w = point .binary64 w.toNat := by
    obtain ⟨m, s, -⟩ := real64_code w
    rw [abs_of_nonneg (s p), Nat.mod_eq_of_lt p] at m
    exact m
  rw [e _ (by omega), e _ pos, point_le_iff] at lo
  rw [e _ pos, e _ (by omega), point_le_iff] at hi
  rcases (show h.toNat = (mark a).toNat ∨ h.toNat = (mark (a+1)).toNat by omega) with c | c
  · exact .inl (BitVec.eq_of_toNat_eq c)
  · exact .inr (BitVec.eq_of_toNat_eq c)

theorem one_word : finite 0x3ff0000000000000#64 ∧ real64 0x3ff0000000000000#64 = 1 := by
  have := power_word (w := 0x3ff0000000000000#64) (k := 1074) (by decide) (by decide +kernel)
  rwa [div_self (pow_ne_zero _ (by norm_num))] at this

theorem index_spec {x : W64} (fx : finite x) (x0 : 0 ≤ real64 x) (x1 : real64 x ≤ 1 + 1/2^10) :
    ∃ i ≤ 128, dfma x 0x4060000000000000#64 0x4338000000000000#64 = mark i ∧
      |128 * real64 x - i| ≤ 1/2 := by
  have c1 := power_word (w := 0x4060000000000000#64) (k := 1081) (by decide) (by decide +kernel)
  rw [show (2:ℝ)^1081/2^1074 = 128 by
    rw [show 1081 = 1074 + 7 from rfl, pow_add, mul_div_cancel_left₀ _
      (pow_ne_zero _ (by norm_num))]; norm_num] at c1
  have c2 := mark_real (i := 0) (by norm_num)
  rw [show mark 0 = 0x4338000000000000#64 from rfl, Nat.cast_zero, add_zero] at c2
  have r := dfma_rounded fx c1.1 c2.1
  rw [c1.2, c2.2] at r
  generalize dfma x 0x4060000000000000#64 0x4338000000000000#64 = h at r ⊢
  generalize real64 x = X at *
  obtain ⟨a, ha⟩ : ∃ a, a = ⌊128*X⌋₊ := ⟨_, rfl⟩
  have a0 : (a:ℝ) ≤ 128*X := by rw [ha]; exact Nat.floor_le (by positivity)
  have a1 : 128*X < a + 1 := by rw [ha]; exact Nat.lt_floor_add_one _
  have small : a < 129 := by
    have : (a:ℝ) < 129 := by linarith
    exact_mod_cast this
  obtain ⟨f0, e0⟩ := mark_real (show a < 131 by omega)
  obtain ⟨f1, e1⟩ := mark_real (show a+1 < 131 by omega)
  push_cast at e1
  have pos := r.pos (by linarith)
  have fh := r.finite (by
    rw [abs_of_nonneg (by linarith)]
    exact (show X*128 + 6755399441055744 ≤ 2^53 by linarith).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have b0 := r.best fh f0
  have b1 := r.best fh f1
  rw [e0, abs_of_nonpos (by linarith : (6755399441055744 + (a:ℝ)) - (X*128 + 6755399441055744) ≤ 0)]
    at b0
  rw [e1, abs_of_nonneg
    (by linarith : 0 ≤ (6755399441055744 + ((a:ℝ) + 1)) - (X*128 + 6755399441055744))] at b1
  rcases between_marks (by omega) pos (r.word_le f0 (by rw [e0]; linarith))
    (r.le_word f1 (by rw [e1]; linarith)) with c | c
  · refine ⟨a, by omega, c, ?_⟩
    rw [c, e0, abs_le] at b1
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2]
  · rw [c, e1, abs_le] at b0
    refine ⟨a+1, ?_, c, ?_⟩
    · have : (a:ℝ) < 128 := by linarith [b0.1, b0.2]
      have : a < 128 := by exact_mod_cast this
      omega
    · push_cast
      rw [abs_le]
      constructor <;> linarith [b0.1, b0.2]

/-- The numbers that the C code makes from the index. -/
theorem parts {x : W64} (fx : finite x) {i : ℕ} (hi : i ≤ 128)
    (near : |128 * real64 x - i| ≤ 1/2) :
    let c := dmul (dsub (mark i) 0x4338000000000000#64) 0x3f80000000000000#64
    (finite c ∧ real64 c = i/128) ∧
      (finite (dsub x c) ∧ real64 (dsub x c) = real64 x - i/128) ∧
      finite (dfma c c 0x3ff0000000000000#64) ∧
        real64 (dfma c c 0x3ff0000000000000#64) = (16384 + i*i)/16384 := by
  intro c
  have ir : (i:ℝ) ≤ 128 := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨f1, e1⟩ := mark_real (show i < 131 by omega)
  have c2 := mark_real (i := 0) (by norm_num)
  rw [show mark 0 = 0x4338000000000000#64 from rfl, Nat.cast_zero, add_zero] at c2
  have big : (2:ℝ)^8 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, ed⟩ := (dsub_rounded f1 c2.1).exact_of (m := i) (e := 0)
    (by rw [e1, c2.2]; push_cast; ring) (by rw [abs_of_nonneg (by positivity)]; omega) (by norm_num)
    (by
      rw [e1, c2.2, add_sub_cancel_left, abs_of_nonneg i0]
      exact (by linarith : (i:ℝ) ≤ 2^8).trans big)
  rw [e1, c2.2, add_sub_cancel_left] at ed
  have k := power_word (w := 0x3f80000000000000#64) (k := 1067) (by decide) (by decide +kernel)
  rw [show (2:ℝ)^1067/2^1074 = 1/128 by
    rw [show 1074 = 1067 + 7 from rfl, pow_add, ← div_div, div_self
      (pow_ne_zero _ (by norm_num))]; norm_num] at k
  have one := one_word
  obtain ⟨fc, ec⟩ := (dmul_rounded fd k.1).exact_of (m := i) (e := -7)
    (by rw [ed, k.2]; norm_num) (by rw [abs_of_nonneg (by positivity)]; omega) (by norm_num)
    (by
      rw [ed, k.2, abs_of_nonneg (by positivity)]
      exact (by linarith : (i:ℝ) * (1/128) ≤ 2^8).trans big)
  rw [ed, k.2] at ec
  have ec : real64 c = i/128 := by rw [show real64 c = _ from ec]; ring
  have fc : finite c := fc
  refine ⟨⟨fc, ec⟩, ?_, ?_⟩
  · have n := abs_le.mp near
    rcases Nat.eq_zero_or_pos i with z | p
    · have e : real64 x - real64 c = real64 x := by rw [ec, z]; simp
      have := (dsub_rounded fx fc).exact fx e
      rwa [ec] at this
    · have p : (1:ℝ) ≤ i := by exact_mod_cast p
      have := sterbenz fx fc (by rw [ec]; linarith [n.1, n.2]) (by rw [ec]; linarith [n.1, n.2])
      rwa [ec] at this
  · have := (dfma_rounded fc fc one.1).exact_of (m := 16384 + i*i) (e := -14)
      (by rw [ec, one.2]; push_cast; rw [zpow_neg]; norm_num; ring)
      (by
        rw [abs_of_nonneg (by positivity)]
        have : (i:ℤ)*i ≤ 128*128 := by nlinarith [show (i:ℤ) ≤ 128 by exact_mod_cast hi]
        omega) (by norm_num) (by
        rw [ec, one.2, abs_of_nonneg (by positivity)]
        refine le_trans ?_ big
        have : (i:ℝ)/128 ≤ 1 := by linarith
        have : (i:ℝ)/128 * (i/128) ≤ 1 := by nlinarith [show (0:ℝ) ≤ i/128 by positivity]
        linarith)
    refine ⟨this.1, ?_⟩
    rw [this.2, ec, one.2]
    ring

/-- `asif_m64_atan_unit` in the words of the proof. -/
theorem unit_eq {q : Sdd} {i : ℕ} (hi : i ≤ 128)
    (h : dfma q.hi 0x4060000000000000#64 0x4338000000000000#64 = mark i) :
    asif_m64_atan_unit q =
      (let c := dmul (dsub (mark i) 0x4338000000000000#64) 0x3f80000000000000#64
      step q.lo (dsub q.hi c) c (dfma c c 0x3ff0000000000000#64)
        ⟨AsIf.Math64.AtanCore.hi i, lo i⟩) := by
  have n := mark_nat (show i < 131 by omega)
  have j : ((BitVec.setWidth 32 (mark i)) &&& 255#32).toNat = i := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, n, show (255#32).toNat = 2^8-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have k : cond (BitVec.ult ((BitVec.setWidth 32 (mark i)) &&& 255#32) 128#32)
      ((BitVec.setWidth 32 (mark i)) &&& 255#32) 128#32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    cases c : BitVec.ult ((BitVec.setWidth 32 (mark i)) &&& 255#32) 128#32 with
    | true => rw [Bool.cond_true]; exact j
    | false =>
      have : ¬ (((BitVec.setWidth 32 (mark i)) &&& 255#32).toNat < 128) := by
        simpa [BitVec.ult] using c
      rw [Bool.cond_false, show (128#32).toNat = 128 from rfl]
      omega
  have g : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  unfold asif_m64_atan_unit
  dsimp only
  rw [h, k, AtanTable.get_hi, AtanTable.get_lo, g]
  rfl

/-! ## The table numbers from `1/128` on -/

/-- The polynomial of the program is the series. -/
theorem poly_near {t : ℝ} (h : |t| ≤ 1/2^7) :
    |hornerReal coefficients t - ser 5 t| ≤ 1/2^300 := by
  have e : hornerReal coefficients t - ser 5 t = t^3 * (-((2^320/3 : ℤ) : ℝ)/2^320 + 1/3) +
      t^5 * (((2^320/5 : ℤ) : ℝ)/2^320 - 1/5) + t^7 * (-((2^320/7 : ℤ) : ℝ)/2^320 + 1/7) +
      t^9 * (((2^320/9 : ℤ) : ℝ)/2^320 - 1/9) := by
    simp only [coefficients, hornerReal, ser, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have b (k : ℕ) {c : ℝ} (hc : |c| ≤ 1/2^320) : |t^k * c| ≤ 1/2^320 := by
    rw [abs_mul, abs_pow]
    calc |t|^k * |c| ≤ 1 * (1/2^320) :=
          mul_le_mul (pow_le_one₀ (abs_nonneg t) (h.trans (by norm_num))) hc (abs_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  have b3 := b 3 (c := -((2^320/3 : ℤ) : ℝ)/2^320 + 1/3) (by
    norm_num [abs_le])
  have b5 := b 5 (c := ((2^320/5 : ℤ) : ℝ)/2^320 - 1/5) (by
    norm_num [abs_le])
  have b7 := b 7 (c := -((2^320/7 : ℤ) : ℝ)/2^320 + 1/7) (by
    norm_num [abs_le])
  have b9 := b 9 (c := ((2^320/9 : ℤ) : ℝ)/2^320 - 1/9) (by
    norm_num [abs_le])
  rw [e]
  have k : (1:ℝ)/2^320 + 1/2^320 + 1/2^320 + 1/2^320 ≤ 1/2^300 := by norm_num
  rw [abs_le] at *
  constructor <;> linarith [b3.1, b3.2, b5.1, b5.2, b7.1, b7.2, b9.1, b9.2]

/-- A part of a unit of the checker. -/
theorem units {k : ℕ} (h : k ≤ 320) : ((2^(320-k) : ℕ) : ℝ)/2^320 = 1/2^k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), one_mul,
    ← pow_add, Nat.sub_add_cancel h]

/-- An exact input: `a/2^k` as units of `2^-320`. -/
theorem exact_units {k : ℕ} (h : k ≤ 320) (a : ℤ) :
    ((a * 2^(320-k) : ℤ) : ℝ)/2^320 = a/2^k := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, div_eq_div_iff (by positivity) (by positivity),
    mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- The sum of the errors: `T` is the quotient of the program, `K` the entry and `r` the result. -/
theorem far_real {c Q T K r : ℝ} (c0 : 1/128 ≤ c) (hq : |Q - c| ≤ 1/2^8 + 1/2^49)
    (A : |T * (1 + c*Q) - (Q - c)| ≤ 1/2^97) (hK : |K - arctan c| ≤ 1/2^98)
    (B : |r - (K + hornerReal coefficients T)| ≤ 17 * (1/2^80)) : |r - arctan Q| ≤ 17.1/2^80 := by
  have q := abs_le.mp hq
  have Q0 : 0 < Q := by
    have : (1:ℝ)/2^8 + 1/2^49 < 1/128 := by norm_num
    linarith [q.1]
  have cQ : 0 < c*Q := mul_pos (by linarith) Q0
  have D : 0 < 1 + c*Q := by linarith
  have s := sub_eq (a := Q) (b := c) (by rw [mul_comm]; linarith)
  rw [mul_comm Q c] at s
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (Q - c)/(1 + c*Q) := ⟨_, rfl⟩
  rw [← hτ] at s
  have near : |T - τ| ≤ 1/2^97 := by
    have : T - τ = (T * (1 + c*Q) - (Q - c))/(1 + c*Q) := by
      rw [hτ, eq_div_iff D.ne', sub_mul, div_mul_cancel₀ _ D.ne']
    rw [this, abs_div, abs_of_pos D, div_le_iff₀ D]
    refine A.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have size : |τ| ≤ 1/2^8 + 1/2^49 := by
    rw [hτ, abs_div, abs_of_pos D, div_le_iff₀ D]
    refine hq.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have T1 : |T| ≤ 1/250 := size_of near size (by norm_num)
  have h1 := (lipschitz T τ).trans near
  have h2 : |arctan T - ser 5 T| ≤ 1/2^90 := by
    refine (series (T1.trans_lt (by norm_num)) 5).trans ?_
    calc |T|^(2*5+1)/(2*(5:ℕ)+1) ≤ (1/250)^(2*5+1)/(2*(5:ℕ)+1) := by gcongr
      _ ≤ _ := by norm_num
  have h3 := poly_near (T1.trans (by norm_num))
  have k : 17 * ((1:ℝ)/2^80) + 1/2^98 + 1/2^97 + 1/2^90 + 1/2^300 ≤ 17.1/2^80 := by norm_num
  rw [abs_le] at *
  constructor <;> linarith [B.1, B.2, hK.1, hK.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem far_spec {l n c e : W64} {i : ℕ} {Q : ℝ} (i0 : 0 < i) (hi : i ≤ 128) (fl : finite l)
    (fn : finite n) (fc : finite c) (fe : finite e) (hl : |real64 l| ≤ 1/2^49)
    (hn : |real64 n| ≤ 1/2^8) (hc : real64 c = i/128) (he : real64 e = (16384 + i*i)/16384)
    (hQ : Q = i/128 + real64 n + real64 l) :
    let r := step l n c e ⟨AsIf.Math64.AtanCore.hi i, lo i⟩
    finiteDD r ∧ |realDD r - arctan Q| ≤ 17.1/2^80 ∧ |real64 r.lo| ≤ 1/2^25 := by
  obtain ⟨fh, fo, dh, dl⟩ := AtanTable.words i (by omega)
  have inputs : Inputs (row i).1 [l, n, c, e, AsIf.Math64.AtanCore.hi i, lo i] := by
    have tail : Inputs [((val (AsIf.Math64.AtanCore.hi i)).tdiv (2^754), 0),
        ((val (lo i)).tdiv (2^754), 0)] [AsIf.Math64.AtanCore.hi i, lo i] :=
      (Inputs.none.word fo dl).word fh dh
    have third : Inputs (((16384 + (i:ℤ)*i) * 2^(320-14), 0) :: [((val
        (AsIf.Math64.AtanCore.hi i)).tdiv (2^754), 0), ((val (lo i)).tdiv (2^754), 0)])
        [e, AsIf.Math64.AtanCore.hi i, lo i] := by
      refine .cons ⟨fe, le_of_eq ?_⟩ tail
      dsimp only
      rw [exact_units (by norm_num), he]
      push_cast
      norm_num
    have second : Inputs (((i:ℤ) * 2^(320-7), 0) :: ((16384 + (i:ℤ)*i) * 2^(320-14), 0) ::
        [((val (AsIf.Math64.AtanCore.hi i)).tdiv (2^754), 0), ((val (lo i)).tdiv (2^754), 0)])
        [c, e, AsIf.Math64.AtanCore.hi i, lo i] := by
      refine .cons ⟨fc, le_of_eq ?_⟩ third
      dsimp only
      rw [exact_units (by norm_num), hc]
      push_cast
      norm_num
    exact (second.small 8 (by norm_num) fn hn).small 49 (by norm_num) fl hl
  have mem : row i ∈ rows := by
    unfold rows
    exact List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel i0]⟩
  obtain ⟨f, claims⟩ := table_real rows_accepted mem inputs
  have r0 (k : ℕ) (hk : k < 6) := reg_run program
    (l := [l, n, c, e, AsIf.Math64.AtanCore.hi i, lo i]) (i := k) (by simpa using hk)
  have r1 := r0 0 (by norm_num)
  have r2 := r0 1 (by norm_num)
  have r3 := r0 2 (by norm_num)
  have r5 := r0 4 (by norm_num)
  have r6 := r0 5 (by norm_num)
  clear r0
  rw [AsIf.Math64.AtanCore.step_run]
  generalize run program [l, n, c, e, AsIf.Math64.AtanCore.hi i, lo i] = R at *
  have A := claims _ (List.mem_cons_self)
  have B := claims _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  have C := claims _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  dsimp only [exReal] at A B C
  rw [r1, r2, r3] at A
  rw [r5, r6] at B
  simp only [reg, List.getD_cons_zero, List.getD_cons_succ] at A B
  rw [Int.cast_zero, zero_div, sub_zero, units (by norm_num)] at A C
  rw [Int.cast_zero, zero_div, sub_zero, Nat.cast_mul, mul_div_assoc, units (by norm_num)] at B
  have ir : (1:ℝ) ≤ i := by exact_mod_cast i0
  have i1 : (i:ℝ) ≤ 128 := by exact_mod_cast hi
  refine ⟨⟨f 31, f 35⟩, ?_, C⟩
  refine far_real (c := i/128) (T := real64 (reg R 12) + real64 (reg R 17))
    (K := real64 (AsIf.Math64.AtanCore.hi i) + real64 (lo i)) ?_ ?_ ?_ ?_ ?_
  · rw [div_le_div_iff_of_pos_right (by norm_num)]; exact ir
  · have a := abs_le.mp hl
    have b := abs_le.mp hn
    rw [hQ, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · rw [hQ]
    have one : ((2^320 : ℤ) : ℝ)/2^320 = 1 := by
      rw [Int.cast_pow, Int.cast_ofNat, div_self (by positivity)]
    rw [hc, one] at A
    convert A using 2
    ring
  · refine (AtanTable.entry_near hi).trans ?_
    calc (i:ℝ)/2^105 ≤ 128/2^105 := by gcongr
      _ = _ := by norm_num
  · unfold realDD
    exact_mod_cast B

/-! ## The table number 0 -/

/-- Powers of a number next to 1. -/
theorem pow_near {B : ℝ} (h : |B| ≤ 1/2^49) {n : ℕ} (hn : n ≤ 9) : |(1+B)^n - 1| ≤ 1/2^45 := by
  have b := abs_le.mp h
  have h1 : (1 - 1/2^49 : ℝ)^9 ≤ (1+B)^n := by
    calc (1 - 1/2^49 : ℝ)^9 ≤ (1 - 1/2^49)^n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [b.1]) n
  have h2 : (1+B)^n ≤ (1 + 1/2^49 : ℝ)^9 := by
    calc (1+B)^n ≤ (1 + 1/2^49)^n :=
          pow_le_pow_left₀ (by linarith [b.1, show (1:ℝ)/2^49 ≤ 1 by norm_num])
            (by linarith [b.2]) n
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have k1 : 1 - 1/2^45 ≤ (1 - 1/2^49 : ℝ)^9 := by norm_num
  have k2 : (1 + 1/2^49 : ℝ)^9 ≤ 1 + 1/2^45 := by norm_num
  rw [abs_le]
  constructor <;> linarith

/-- The exact factor. -/
noncomputable def cubic (A : ℝ) : ℝ := -(1/3) + A/5 - A^2/7 + A^3/9

/-- The low word `b = a B` enters the series as `b - a^2 b`. -/
theorem low_part {A B : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 1/2^15) (hB : |B| ≤ 1/2^49) :
    |((1+B) - A*(1+B)^3/3 + A^2*(1+B)^5/5 - A^3*(1+B)^7/7 + A^4*(1+B)^9/9) -
      (1 + B + A*(cubic A - B))| ≤ A/2^59 := by
  have p5 := pow_near hB (n := 5) (by norm_num)
  have p7 := pow_near hB (n := 7) (by norm_num)
  have p9 := pow_near hB (n := 9) (by norm_num)
  have b2 : B^2 ≤ 1/2^98 := by
    rw [← sq_abs]
    calc |B|^2 ≤ (1/2^49)^2 := by gcongr
      _ = _ := by norm_num
  have b3 : |B^2*(1+B/3)| ≤ 1/2^97 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg B)]
    have : |1 + B/3| ≤ 2 := by
      have := abs_le.mp hB
      rw [abs_le]
      constructor <;> linarith [this.1, this.2, show (1:ℝ)/2^49 ≤ 1 by norm_num]
    calc B^2 * |1 + B/3| ≤ 1/2^98 * 2 := by gcongr
      _ = _ := by norm_num
  have e : ((1+B) - A*(1+B)^3/3 + A^2*(1+B)^5/5 - A^3*(1+B)^7/7 + A^4*(1+B)^9/9) -
      (1 + B + A*(cubic A - B)) = A * (-(B^2*(1+B/3)) + A*(((1+B)^5 - 1)/5 -
        A*(((1+B)^7 - 1)/7 - A*(((1+B)^9 - 1)/9)))) := by
    unfold cubic; ring
  have step {x y C D : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ D) (D0 : 0 ≤ D) : |x - A*y| ≤ C + D/2^15 := by
    have : |A*y| ≤ 1/2^15 * D := by
      rw [abs_mul, abs_of_nonneg A0]; gcongr
    have h1 := abs_le.mp this
    have h2 := abs_le.mp hx
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have part {x k : ℝ} (hx : |x| ≤ 1/2^45) (hk : 1 ≤ k) : |x/k| ≤ 1/2^45 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < k)]
    exact (div_le_self (abs_nonneg x) hk).trans hx
  have h1 := step (part p7 (by norm_num : (1:ℝ) ≤ 7)) (part p9 (by norm_num : (1:ℝ) ≤ 9))
    (by norm_num)
  have h2 := step (part p5 (by norm_num : (1:ℝ) ≤ 5)) h1 (by norm_num)
  have h3 := step (x := B^2*(1+B/3)) b3 h2 (by norm_num)
  rw [e, abs_mul, abs_of_nonneg A0, show A/2^59 = A * (1/2^59) by ring]
  refine mul_le_mul_of_nonneg_left ?_ A0
  rw [show -(B^2*(1+B/3)) + A*(((1+B)^5 - 1)/5 - A*(((1+B)^7 - 1)/7 - A*(((1+B)^9 - 1)/9))) =
    -(B^2*(1+B/3) - A*(((1+B)^5 - 1)/5 - A*(((1+B)^7 - 1)/7 - A*(((1+B)^9 - 1)/9)))) by ring,
    abs_neg]
  exact h3.trans (by norm_num)

/-- The errors of the last operations as parts of the argument: `A = a^2` and `b = a B`, and `Z`,
`F`, `W` and `G` are the results `z`, `f`, `w` and `g` over `A`, `a`, `a^3` and `a`. -/
theorem small_parts {A B Z P F W G : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 1/2^16 + 1/2^40)
    (hB : |B| ≤ 1/2^49) (hZ : |Z - 1| ≤ 1/2^53 + 1/2^90) (hP : |P - cubic A| ≤ 15.25/2^58)
    (hF : |F - (P - B)| ≤ |P - B|/2^53 + 1/2^90) (hW : |W - Z*F| ≤ |Z*F|/2^53 + 1/2^90)
    (hG : |G - (B + A*W)| ≤ |B + A*W|/2^53) :
    |G - (B + A*(cubic A - B))| ≤ 1.82*A/2^53 + 1/2^101 ∧ |G| ≤ 1/2^17 := by
  have b := abs_le.mp hB
  have pp := abs_le.mp hP
  have a2 : A^2 ≤ 1/2^30 := by
    calc A^2 ≤ (1/2^15)^2 := by gcongr; exact A1.trans (by norm_num)
      _ = _ := by norm_num
  have a3 : A^3 ≤ 1/2^30 := by
    calc A^3 ≤ (1/2^15)^3 := by gcongr; exact A1.trans (by norm_num)
      _ ≤ _ := by norm_num
  have a20 : 0 ≤ A^2 := by positivity
  have a30 : 0 ≤ A^3 := by positivity
  have c1 : -(1/3) - 1/2^30 ≤ cubic A := by unfold cubic; linarith
  have c2 : cubic A ≤ 0 := by unfold cubic; linarith [show (1:ℝ)/2^16 + 1/2^40 ≤ 1/100 by norm_num]
  have PB : |P - B| ≤ 0.3334 := by
    rw [abs_le]
    constructor <;> linarith [b.1, b.2, pp.1, pp.2,
      show (15.25:ℝ)/2^58 + 1/2^49 + 1/2^30 ≤ 0.00001 by norm_num]
  have hF : |F - (P - B)| ≤ 0.33341/2^53 := hF.trans (by
    calc |P - B|/2^53 + 1/2^90 ≤ 0.3334/2^53 + 1/2^90 := by gcongr
      _ ≤ _ := by norm_num)
  have F1 : |F| ≤ 0.33341 := size_of hF PB (by norm_num)
  have ZF : |Z*F - F| ≤ 0.33342/2^53 := by
    rw [show Z*F - F = (Z-1)*F by ring, abs_mul]
    calc |Z-1| * |F| ≤ (1/2^53 + 1/2^90) * 0.33341 := by gcongr
      _ ≤ _ := by norm_num
  have ZF1 : |Z*F| ≤ 0.33342 := size_of ZF F1 (by norm_num)
  have hW : |W - Z*F| ≤ 0.33343/2^53 := hW.trans (by
    calc |Z*F|/2^53 + 1/2^90 ≤ 0.33342/2^53 + 1/2^90 := by gcongr
      _ ≤ _ := by norm_num)
  have W1 : |W| ≤ 0.33343 := size_of hW ZF1 (by norm_num)
  have near : |W - (cubic A - B)| ≤ 1.4785/2^53 := by
    have h1 := near_trans (near_trans hW ZF le_rfl) hF le_rfl
    have h2 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, pp.1, pp.2,
      show 0.33343/2^53 + 0.33342/2^53 + 0.33341/2^53 + (15.25:ℝ)/2^58 ≤ 1.4785/2^53 by norm_num]
  have AW : |A*W| ≤ A * 0.33343 := by
    rw [abs_mul, abs_of_nonneg A0]; gcongr
  have BW : |B + A*W| ≤ 1/2^49 + A * 0.33343 := (abs_add_le _ _).trans (add_le_add hB AW)
  have hG : |G - (B + A*W)| ≤ 0.33343*A/2^53 + 1/2^102 := hG.trans (by
    calc |B + A*W|/2^53 ≤ (1/2^49 + A * 0.33343)/2^53 := by gcongr
      _ = _ := by ring)
  have An : |A*W - A*(cubic A - B)| ≤ 1.4785*A/2^53 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg A0]
    calc A * |W - (cubic A - B)| ≤ A * (1.4785/2^53) := by gcongr
      _ = _ := by ring
  constructor
  · have h1 := abs_le.mp hG
    have h2 := abs_le.mp An
    have k : 0.33343*A/2^53 + 1.4785*A/2^53 ≤ 1.82*A/2^53 := by
      rw [← add_div]; gcongr; linarith
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, show (1:ℝ)/2^102 ≤ 1/2^101 by norm_num]
  · refine size_of hG BW ?_
    have k : 0.33343*A/2^53 ≤ 1/2^53 := by
      gcongr; linarith [show (1:ℝ)/2^16 + 1/2^40 ≤ 1/100 by norm_num]
    calc 1/2^49 + A * 0.33343 + (0.33343*A/2^53 + 1/2^102) ≤
          1/2^49 + (1/2^16 + 1/2^40) * 0.33343 + (1/2^53 + 1/2^102) := by gcongr
      _ ≤ _ := by norm_num

theorem factors_near {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/2^15) :
    |hornerReal factors z - cubic z| ≤ 1/2^300 := by
  have e : hornerReal factors z - cubic z = (-((2^320/3 : ℤ) : ℝ)/2^320 + 1/3) +
      z * (((2^320/5 : ℤ) : ℝ)/2^320 - 1/5) + z^2 * (-((2^320/7 : ℤ) : ℝ)/2^320 + 1/7) +
      z^3 * (((2^320/9 : ℤ) : ℝ)/2^320 - 1/9) := by
    simp only [factors, hornerReal, cubic]
    push_cast
    ring
  have z2 : z ≤ 1 := z1.trans (by norm_num)
  have b (k : ℕ) {c : ℝ} (hc : |c| ≤ 1/2^320) : |z^k * c| ≤ 1/2^320 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg z0 k)]
    calc z^k * |c| ≤ 1 * (1/2^320) :=
          mul_le_mul (pow_le_one₀ z0 z2) hc (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have b0 := b 0 (c := -((2^320/3 : ℤ) : ℝ)/2^320 + 1/3) (by norm_num [abs_le])
  have b1 := b 1 (c := ((2^320/5 : ℤ) : ℝ)/2^320 - 1/5) (by norm_num [abs_le])
  have b2 := b 2 (c := -((2^320/7 : ℤ) : ℝ)/2^320 + 1/7) (by norm_num [abs_le])
  have b3 := b 3 (c := ((2^320/9 : ℤ) : ℝ)/2^320 - 1/9) (by norm_num [abs_le])
  rw [pow_zero, one_mul] at b0
  rw [pow_one] at b1
  rw [e]
  have k : (1:ℝ)/2^320 + 1/2^320 + 1/2^320 + 1/2^320 ≤ 1/2^300 := by norm_num
  rw [abs_le] at *
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- A small change of the argument of the factor. -/
theorem cubic_near {A z : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 1/2^15) (z0 : 0 ≤ z) (z1 : z ≤ 1/2^15)
    (h : |z - A| ≤ 1/2^67) : |cubic z - cubic A| ≤ 1/2^66 := by
  have e : cubic z - cubic A = (z - A) * (1/5 - (z + A)/7 + (z^2 + z*A + A^2)/9) := by
    unfold cubic; ring
  have k : (1:ℝ)/2^15 ≤ 1/1000 := by norm_num
  have s : |1/5 - (z + A)/7 + (z^2 + z*A + A^2)/9| ≤ 1 := by
    have h1 : z^2 ≤ 1 := by nlinarith
    have h2 : A^2 ≤ 1 := by nlinarith
    have h3 : z*A ≤ 1 := by nlinarith
    have h4 := mul_nonneg z0 A0
    rw [abs_le]
    constructor <;> linarith [sq_nonneg z, sq_nonneg A]
  rw [e, abs_mul]
  calc |z - A| * |1/5 - (z + A)/7 + (z^2 + z*A + A^2)/9| ≤ 1/2^67 * 1 := by gcongr
    _ ≤ _ := by norm_num

/-- **The table number 0**, with every error as a part of the argument `a + b`. -/
theorem small_total {a b z P f w g η : ℝ} (a0 : 0 < a) (a1 : a ≤ 1/2^8 + 1/2^40)
    (hb : |b| ≤ a/2^49) (η0 : 0 ≤ η) (hη : η ≤ a^3/2^100)
    (hz : |z - a*a| ≤ |a*a|/2^53 + η) (hP : |P - hornerReal factors z| ≤ 15 * (1/2^58))
    (hf : |f - (a*P + -b)| ≤ |a*P + -b|/2^53 + η) (hw : |w - z*f| ≤ |z*f|/2^53 + η)
    (hg : |g - (b + w)| ≤ |b + w|/2^53) :
    |a + g - arctan (a + b)| ≤ 0.47*a/2^67 ∧ |g| ≤ a/2^17 := by
  have ne := a0.ne'
  have a2 : a ≤ 1/250 := a1.trans (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, A = a^2 := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have A1 : A ≤ 1/2^16 + 1/2^40 := by
    rw [hA]
    calc a^2 ≤ (1/2^8 + 1/2^40)^2 := by gcongr
      _ ≤ _ := by norm_num
  have A2 : A ≤ 1/2^15 := A1.trans (by norm_num)
  -- The allowance for underflow as a part of `a^3`, `a^2` and `a`.
  have η3 : η/a^3 ≤ 1/2^100 := by
    rw [div_le_iff₀ (by positivity)]
    exact hη.trans (le_of_eq (by ring))
  have η2 : η/a^2 ≤ 1/2^100 := by
    refine le_trans ?_ η3
    exact div_le_div_of_nonneg_left η0 (by positivity)
      (pow_le_pow_of_le_one a0.le (by linarith) (by norm_num))
  have η1 : η/a ≤ 1/2^100 := by
    refine le_trans ?_ η3
    refine div_le_div_of_nonneg_left η0 (by positivity) ?_
    calc a^3 ≤ a^1 := pow_le_pow_of_le_one a0.le (by linarith) (by norm_num)
      _ = a := pow_one a
  have small : (1:ℝ)/2^100 ≤ 1/2^90 := by norm_num
  -- `|x - y| ≤ |y|/2^53 + η` over a positive number.
  have over {x y d : ℝ} (d0 : 0 < d) (h : |x - y| ≤ |y|/2^53 + η) (k : η/d ≤ 1/2^100) :
      |x/d - y/d| ≤ |y/d|/2^53 + 1/2^90 := by
    rw [← sub_div, abs_div, abs_div, abs_of_pos d0]
    calc |x - y|/d ≤ (|y|/2^53 + η)/d := by gcongr
      _ = |y|/d/2^53 + η/d := by ring
      _ ≤ _ := by linarith
  have hB : |b/a| ≤ 1/2^49 := by
    rw [abs_div, abs_of_pos a0, div_le_iff₀ a0]
    exact hb.trans (le_of_eq (by ring))
  have hZ := over (d := a^2) (by positivity) hz η2
  rw [show a*a/a^2 = 1 by field_simp, abs_one] at hZ
  have hF := over a0 hf η1
  rw [show (a*P + -b)/a = P - b/a by field_simp; ring] at hF
  have hW := over (d := a^3) (by positivity) hw η3
  rw [show z*f/a^3 = z/a^2 * (f/a) by field_simp] at hW
  have hG : |g/a - (b/a + A * (w/a^3))| ≤ |b/a + A * (w/a^3)|/2^53 := by
    rw [show b/a + A * (w/a^3) = (b + w)/a by rw [hA]; field_simp, ← sub_div, abs_div, abs_div,
      abs_of_pos a0, div_right_comm]
    gcongr
  have zA : |z - A| ≤ 1/2^67 := by
    have e : |z - A| = A * |z/a^2 - 1| := by
      rw [← abs_of_pos A0, ← abs_mul, abs_of_pos A0, hA]
      congr 1
      field_simp
    rw [e]
    calc A * |z/a^2 - 1| ≤ (1/2^16 + 1/2^40) * (1/2^53 + 1/2^90) := by
          refine mul_le_mul A1 hZ (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have zb := abs_le.mp zA
  have z0 : 0 ≤ z := by
    have h1 := (abs_le.mp hZ).1
    have h2 : 0 ≤ z/a^2 := by linarith [show (1:ℝ)/2^53 + 1/2^90 ≤ 1 by norm_num]
    have h3 := mul_nonneg h2 (sq_nonneg a)
    rwa [div_mul_cancel₀ _ (by positivity)] at h3
  have z1 : z ≤ 1/2^15 := by
    linarith [zb.2, show (1:ℝ)/2^16 + 1/2^40 + 1/2^67 ≤ 1/2^15 by norm_num]
  have hP : |P - cubic A| ≤ 15.25/2^58 :=
    near_trans (near_trans hP (factors_near z0 z1) le_rfl) (cubic_near A0.le A2 z0 z1 zA)
      (by norm_num)
  obtain ⟨main, size⟩ := small_parts A0.le A1 hB hZ hP hF hW hG
  have low := low_part A0.le A2 hB
  constructor
  · -- The series at `a + b = a (1 + b/a)`.
    obtain ⟨B, eB⟩ : ∃ B, B = b/a := ⟨_, rfl⟩
    have ab : a + b = a*(1+B) := by rw [eB]; field_simp
    rw [← eB] at main low hB
    have bb := abs_le.mp hB
    have near1 : |1 + B| ≤ 1.0001 := by
      rw [abs_le]
      constructor <;> linarith [bb.1, bb.2, show (1:ℝ)/2^49 ≤ 0.0001 by norm_num]
    have T : |a*(1+B)| ≤ 1.0001 * a := by
      rw [abs_mul, abs_of_pos a0, mul_comm]; gcongr
    have tail : |arctan (a*(1+B)) - ser 5 (a*(1+B))| ≤ a/2^75 := by
      refine (series (T.trans_lt (by linarith)) 5).trans ?_
      calc |a*(1+B)|^(2*5+1)/(2*(5:ℕ)+1) ≤ (1.0001 * a)^(2*5+1)/(2*(5:ℕ)+1) := by gcongr
        _ = a * (1.0001^11 * a^10/11) := by push_cast; ring
        _ ≤ a * (1.0001^11 * (1/250)^10/11) := by gcongr
        _ ≤ a * (1/2^75) := by
          refine mul_le_mul_of_nonneg_left ?_ a0.le
          norm_num
        _ = _ := by ring
    have e : ser 5 (a*(1+B)) = a * ((1+B) - A*(1+B)^3/3 + A^2*(1+B)^5/5 - A^3*(1+B)^7/7 +
        A^4*(1+B)^9/9) := by
      simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero, hA]
      push_cast
      ring
    rw [e] at tail
    have sum := near_trans (x := 1 + g/a) (y := 1 + B + A*(cubic A - B))
      (z := (1+B) - A*(1+B)^3/3 + A^2*(1+B)^5/5 - A^3*(1+B)^7/7 + A^4*(1+B)^9/9)
      (d := 1.82*A/2^53 + 1/2^101) (e := A/2^59)
      (by rw [show 1 + g/a - (1 + B + A*(cubic A - B)) = g/a - (B + A*(cubic A - B)) by ring]
          exact main) (by rw [abs_sub_comm]; exact low) le_rfl
    have bound : 1.82*A/2^53 + 1/2^101 + A/2^59 ≤ 0.4599/2^67 := by
      calc 1.82*A/2^53 + 1/2^101 + A/2^59 ≤ 1.82*(1/2^16 + 1/2^40)/2^53 + 1/2^101 +
            (1/2^16 + 1/2^40)/2^59 := by gcongr
        _ ≤ _ := by norm_num
    have sum := sum.trans bound
    have sum : |a + g - a * ((1+B) - A*(1+B)^3/3 + A^2*(1+B)^5/5 - A^3*(1+B)^7/7 +
        A^4*(1+B)^9/9)| ≤ a * (0.4599/2^67) := by
      rw [show a + g = a * (1 + g/a) by field_simp, ← mul_sub, abs_mul, abs_of_pos a0]
      gcongr
    rw [ab]
    refine near_trans (e := a/2^75) sum (by rw [abs_sub_comm]; exact tail) ?_
    calc a * (0.4599/2^67) + a/2^75 = a * (0.4599/2^67 + 1/2^75) := by ring
      _ ≤ a * (0.47/2^67) := by
        refine mul_le_mul_of_nonneg_left ?_ a0.le
        norm_num
      _ = _ := by ring
  · rw [abs_div, abs_of_pos a0, div_le_iff₀ a0] at size
    exact size.trans (le_of_eq (by ring))

/-! The words of the row 0. -/

/-- A sum with a zero. -/
theorem add_zero_left {o a : W64} (fo : finite o) (zo : real64 o = 0) (fa : finite a) :
    finite (dadd o a) ∧ real64 (dadd o a) = real64 a := by
  have e : real64 o + real64 a = real64 a := by rw [zo, zero_add]
  have := (dadd_rounded fo fa).exact fa e
  rwa [e] at this

/-- FastTwoSum with a zero as one operand. -/
theorem fast_zero {a b : W64} {v : ℝ} (fa : finite a) (fb : finite b) (ra : |real64 a| ≤ 2^1020)
    (rb : |real64 b| ≤ 2^1020) (o : |real64 b| ≤ |real64 a| ∨ real64 a = 0)
    (h : (real64 a = v ∧ real64 b = 0) ∨ (real64 a = 0 ∧ real64 b = v)) :
    let r := asif_m64_fast_two_sum a b
    finiteDD r ∧ real64 r.hi = v ∧ real64 r.lo = 0 := by
  obtain ⟨f, hi, sum, -⟩ := fast_two_sum fa fb ra rb o
  have k : real64 (asif_m64_fast_two_sum a b).hi = v := by
    rw [hi]
    have := dadd_rounded fa fb
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, add_zero] at this
      exact (this.exact fa h1.symm).2
    · rw [h1, h2, zero_add] at this
      exact (this.exact fb h2.symm).2
  refine ⟨f, k, ?_⟩
  have : real64 a + real64 b = v := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  unfold realDD at sum
  rw [this, k] at sum
  linarith

/-- The last operations of the program: from the quotient `t` to the result. -/
def finish (t K : Sdd) : Sdd :=
  let z := dmul t.hi t.hi
  let w := dmul z (dfma t.hi (factor z) (dneg t.lo))
  let r := asif_m64_fast_two_sum K.hi t.hi
  ⟨r.hi, dadd r.lo (dadd K.lo (dadd t.lo w))⟩

theorem finish_spec {t K : Sdd} (ft : finiteDD t) (fK : finiteDD K) (hK : real64 K.hi = 0)
    (kK : real64 K.lo = 0) (a0 : 0 < real64 t.hi) (a71 : 1/2^71 ≤ real64 t.hi)
    (a8 : real64 t.hi ≤ 1/2^8 + 1/2^40) (bt : |real64 t.lo| ≤ 1/2^49 * real64 t.hi) :
    finiteDD (finish t K) ∧ |realDD (finish t K) - arctan (real64 t.hi + real64 t.lo)| ≤
      0.47*real64 t.hi/2^67 ∧ real64 (finish t K).hi = real64 t.hi ∧
        |real64 (finish t K).lo| ≤ real64 t.hi/2^17 := by
  have top {v : ℝ} (h : |v| ≤ 2) : |v| ≤ 2^1020 :=
    h.trans (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ 1020 by norm_num))
  have top3 {v : ℝ} (h : |v| ≤ 2) : |v| ≤ 2^1023 :=
    (top h).trans (pow_le_pow_right₀ one_le_two (by norm_num))
  unfold finish
  dsimp only
  -- The rounded operations.
  obtain ⟨a, ha⟩ : ∃ a, a = real64 t.hi := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = real64 t.lo := ⟨_, rfl⟩
  rw [← ha] at a0 a8 a71 bt ⊢
  rw [← hb] at bt ⊢
  have a250 : a ≤ 1/250 := a8.trans (by norm_num)
  have bt : |b| ≤ a/2^49 := bt.trans (le_of_eq (by ring))
  have b1 : |b| ≤ 1/250 := bt.trans ((div_le_self a0.le (one_le_pow₀ one_le_two)).trans a250)
  have η : tiny ≤ a^3/2^100 := by
    have h : (1/2^71 : ℝ)^3 ≤ a^3 := pow_le_pow_left₀ (by positivity) a71 3
    calc tiny ≤ 1/2^400 := tiny_le (by norm_num)
      _ ≤ (1/2^71 : ℝ)^3/2^100 := by
        rw [div_pow, ← pow_mul, div_div, ← pow_add, one_pow]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ one_le_two (by norm_num))
      _ ≤ _ := by gcongr
  have η1 : tiny ≤ 1/100 := (tiny_le (show 7 ≤ 1075 by norm_num)).trans (by norm_num)
  have aa : |a*a| ≤ 1/100 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨fz, ez⟩ := dmul_spec ft.1 ft.1 (top3 (by rw [← ha]; exact aa.trans (by norm_num)))
  rw [← ha] at ez
  generalize dmul t.hi t.hi = z at *
  have hz15 : |real64 z| ≤ 1/2^15 := by
    refine size_of ez (M := 1/2^16 + 1/2^40) ?_ ?_
    · rw [abs_of_nonneg (by positivity)]
      calc a*a ≤ (1/2^8 + 1/2^40)*(1/2^8 + 1/2^40) := by gcongr
        _ ≤ _ := by norm_num
    · have : |a*a|/2^53 ≤ 1/2^50 := by
        rw [div_le_iff₀ (by positivity)]
        exact aa.trans (by norm_num)
      have := tiny_le (show 50 ≤ 1075 by norm_num)
      linarith [show (1:ℝ)/2^16 + 1/2^40 + (1/2^50 + 1/2^50) ≤ 1/2^15 by norm_num]
  have hP : finite (factor z) ∧ |real64 (factor z) - hornerReal factors (real64 z)| ≤
      15 * (1/2^58) := by
    have inputs : Inputs [(0, 2^(320-15))] [z] := Inputs.none.small 15 (by norm_num) fz hz15
    obtain ⟨f, k⟩ := analyze_real factor_accepted inputs
    have k := k _ (List.mem_singleton_self _)
    have r0 := reg_run factorProgram (l := [z]) (i := 0) (by simp)
    rw [factor_run]
    generalize run factorProgram [z] = R at *
    dsimp only [exReal] at k
    rw [r0, Int.cast_zero, zero_div, sub_zero, Nat.cast_mul, mul_div_assoc,
      units (by norm_num)] at k
    exact ⟨f 9, by exact_mod_cast k⟩
  generalize factor z = P at *
  obtain ⟨fP, eP⟩ := hP
  have P1 : |real64 P| ≤ 1 := by
    have h0 : 0 ≤ real64 z := by
      have := (abs_le.mp ez).1
      rw [abs_of_nonneg (by positivity)] at this
      have k : tiny ≤ a*a/2 := by
        refine η.trans ?_
        have : a^3 ≤ a*a := by nlinarith [mul_pos a0 a0]
        have : 0 < a*a := by positivity
        calc a^3/2^100 ≤ a*a/2^100 := by gcongr
          _ ≤ a*a/2 := by gcongr; norm_num
      have : a*a/2^53 ≤ a*a/4 := by gcongr; norm_num
      nlinarith [mul_pos a0 a0]
    rw [abs_of_nonneg h0] at hz15
    have h1 := factors_near h0 hz15
    have h2 : |cubic (real64 z)| ≤ 1/2 := by
      have : real64 z ≤ 1/1000 := hz15.trans (by norm_num)
      have s2 : (real64 z)^2 ≤ 1/1000 := by nlinarith
      have s3 : (real64 z)^3 ≤ 1/1000 := by
        calc (real64 z)^3 ≤ (1/1000)^3 := by gcongr
          _ ≤ _ := by norm_num
      have := pow_nonneg h0 2
      have := pow_nonneg h0 3
      unfold cubic
      rw [abs_le]
      constructor <;> linarith
    exact size_of (near_trans eP h1 le_rfl) h2 (by norm_num)
  have nb : real64 (dneg t.lo) = -b := by rw [real64_dneg, hb]
  have fn' : finite (dneg t.lo) := finite_dneg.mpr ft.2
  have aP : |a * real64 P + -b| ≤ 1/100 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos a0]
    have : a * |real64 P| ≤ 1/250 * 1 := by gcongr
    linarith
  obtain ⟨ff, ef⟩ := dfma_spec ft.1 fP fn' (top3 (by
    rw [← ha, nb]; exact aP.trans (by norm_num)))
  rw [← ha, nb] at ef
  generalize dfma t.hi P (dneg t.lo) = f at *
  have f1 : |real64 f| ≤ 1/10 := by
    refine size_of ef aP ?_
    have : |a * real64 P + -b|/2^53 ≤ 1/100 := (div_le_self (abs_nonneg _)
      (one_le_pow₀ one_le_two)).trans aP
    linarith
  have zf : |real64 z * real64 f| ≤ 1/100 := by
    rw [abs_mul]
    calc |real64 z| * |real64 f| ≤ 1/2^15 * (1/10) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨fw, ew⟩ := dmul_spec fz ff (top3 (zf.trans (by norm_num)))
  generalize dmul z f = w at *
  have w1 : |real64 w| ≤ 1/10 := by
    refine size_of ew zf ?_
    have : |real64 z * real64 f|/2^53 ≤ 1/100 := (div_le_self (abs_nonneg _)
      (one_le_pow₀ one_le_two)).trans zf
    linarith
  obtain ⟨fg, eg⟩ := dadd_spec ft.2 fw (top3 (by
    rw [← hb]; exact (abs_add_le _ _).trans (by linarith)))
  rw [← hb] at eg
  generalize dadd t.lo w = g at *
  obtain ⟨total, size⟩ := small_total a0 a8 bt tiny_pos.le η ez eP ef ew eg
  -- The last sums are exact.
  obtain ⟨fk, ek⟩ := add_zero_left fK.2 kK fg
  obtain ⟨fr, hr, lr⟩ := fast_zero (v := a) fK.1 ft.1 (top (by rw [hK]; norm_num))
    (top (by rw [← ha, abs_of_pos a0]; linarith)) (.inr hK) (.inr ⟨hK, ha.symm⟩)
  obtain ⟨fo, eo⟩ := add_zero_left fr.2 lr fk
  rw [ek] at eo
  generalize asif_m64_fast_two_sum K.hi t.hi = r at *
  generalize dadd r.lo (dadd K.lo g) = o at *
  refine ⟨⟨fr.1, fo⟩, ?_, ?_, ?_⟩
  · unfold realDD
    dsimp only
    rw [hr, eo]
    exact total
  · exact hr
  · rw [eo]
    exact size

theorem near_spec {l n c e : W64} {K : Sdd} (fl : finite l) (fn : finite n) (fc : finite c)
    (fe : finite e) (fK : finiteDD K) (hc : real64 c = 0) (he : real64 e = 1)
    (hK : real64 K.hi = 0) (kK : real64 K.lo = 0) (n0 : 1/2^70 ≤ real64 n)
    (n1 : real64 n ≤ 1/2^8) (hl : |real64 l| ≤ real64 n/2^50) :
    let r := step l n c e K
    finiteDD r ∧ |realDD r - arctan (real64 n + real64 l)| ≤ 0.48/2^67 * (real64 n + real64 l) ∧
      real64 n/2 ≤ real64 r.hi ∧ real64 r.hi ≤ 1/2^7 ∧ |real64 r.lo| ≤ real64 r.hi/2^17 := by
  have npos : 0 < real64 n := lt_of_lt_of_le (by positivity) n0
  have top {v : ℝ} (h : |v| ≤ 2) : |v| ≤ 2^1020 :=
    h.trans (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ 1020 by norm_num))
  have top3 {v : ℝ} (h : |v| ≤ 2) : |v| ≤ 2^1023 :=
    (top h).trans (pow_le_pow_right₀ one_le_two (by norm_num))
  -- The divisor is 1.
  obtain ⟨fp, hp, sp, lp⟩ := two_prod_exact fc fn (by rw [hc, zero_mul]; exact top3 (by norm_num))
    (.inr (by rw [hc, zero_mul]))
  rw [hc, zero_mul] at sp lp
  rw [abs_zero, zero_div] at lp
  have pl := abs_nonpos_iff.mp lp
  have ph : real64 (asif_m64_two_prod c n).hi = 0 := by unfold realDD at sp; linarith
  obtain ⟨fs, hs, ls⟩ := fast_zero (v := 1) fe fp.1 (top (by rw [he]; norm_num))
    (top (by rw [ph]; norm_num)) (.inl (by rw [ph, he]; norm_num)) (.inl ⟨he, ph⟩)
  have shape : AsIf.Math64.AtanCore.step l n c e K = finish (asif_m64_dd_div ⟨n, l⟩
      ⟨(asif_m64_fast_two_sum e (asif_m64_two_prod c n).hi).hi,
        dadd (asif_m64_fast_two_sum e (asif_m64_two_prod c n).hi).lo
          (dfma c l (asif_m64_two_prod c n).lo)⟩) K := rfl
  rw [shape]
  dsimp only
  generalize asif_m64_two_prod c n = p at *
  generalize asif_m64_fast_two_sum e p.hi = s at *
  have m : finite (dfma c l p.lo) ∧ real64 (dfma c l p.lo) = 0 := by
    have e0 : real64 c * real64 l + real64 p.lo = 0 := by rw [hc, pl]; ring
    have := (dfma_rounded fc fl fp.2).exact finite_zero (e0.trans real64_zero.symm)
    rwa [e0] at this
  obtain ⟨fd, ed⟩ := add_zero_left fs.2 ls m.1
  rw [m.2] at ed
  generalize dadd s.lo (dfma c l p.lo) = d at *
  -- The quotient is the argument.
  have hx : Low (1/2^50) (Sdd.mk n l) := ⟨⟨fn, fl⟩, by
    dsimp only; rw [abs_of_pos npos]; linarith [hl]⟩
  have hy : Low 0 (Sdd.mk s.hi d) := ⟨⟨fs.1, fd⟩, by dsimp only; rw [ed]; simp⟩
  have b450 : (1:ℝ)/2^450 ≤ 1/2^70 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  have t450 : (2:ℝ) ≤ 2^450 := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ 450 by norm_num)
  have n2 : real64 n ≤ 1 := n1.trans (by norm_num)
  obtain ⟨tl, te⟩ := dd_div_spec hx hy (by positivity) (by norm_num) le_rfl (by norm_num)
    (by dsimp only; rw [abs_of_pos npos]; exact b450.trans n0)
    (by dsimp only; rw [abs_of_pos npos]; linarith)
    (by dsimp only; rw [hs, abs_one]; exact b450.trans (by norm_num))
    (by dsimp only; rw [hs, abs_one]; linarith)
  generalize asif_m64_dd_div ⟨n, l⟩ ⟨s.hi, d⟩ = t at *
  have one : realDD (Sdd.mk s.hi d) = 1 := by unfold realDD; dsimp only; rw [hs, ed]; ring
  rw [one, div_one] at te
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = real64 n + real64 l := ⟨_, rfl⟩
  rw [show realDD (Sdd.mk n l) = Q from hQ.symm] at te
  rw [← hQ]
  have lb := abs_le.mp hl
  have Q0 : 0 < Q := by
    rw [hQ]
    linarith [lb.1, show real64 n/2^50 ≤ real64 n/2 by gcongr; norm_num]
  have Qn : real64 n * (1 - 1/2^50) ≤ Q := by rw [hQ]; linarith [lb.1]
  have Qn' : Q ≤ real64 n * (1 + 1/2^50) := by rw [hQ]; linarith [lb.2]
  have te : |realDD t - Q| ≤ Q/2^100 := te.trans (by
    rw [abs_of_pos Q0]
    calc _ ≤ 1/2^100 * Q := by
          refine mul_le_mul_of_nonneg_right ?_ Q0.le
          norm_num
      _ = _ := by ring)
  have tl := tl.mono (show (1+1/2^20)*(1/2^53 + 1/2^50 + 0) ≤ (1:ℝ)/2^49 by norm_num)
  obtain ⟨ft, bt⟩ := tl
  unfold realDD at te
  have tb := abs_le.mp te
  -- The high word of the quotient.
  have a0 : 0 < real64 t.hi := by
    by_contra h
    push Not at h
    rw [abs_of_nonpos h] at bt
    have := (abs_le.mp bt).2
    have k : Q/2^100 ≤ Q/2 := by gcongr; norm_num
    nlinarith [tb.1]
  rw [abs_of_pos a0] at bt
  have bb := abs_le.mp bt
  have a1 : real64 t.hi ≤ Q * (1 + 1/2^47) := by
    have h1 : real64 t.hi * (1 - 1/2^49) ≤ Q * (1 + 1/2^100) := by linarith [tb.2, bb.1]
    have h2 : (1 + 1/2^100 : ℝ) ≤ (1 + 1/2^47) * (1 - 1/2^49) := by norm_num
    have h3 : Q * (1 + 1/2^100) ≤ Q * (1 + 1/2^47) * (1 - 1/2^49) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 Q0.le
    exact le_of_mul_le_mul_right (h1.trans h3) (by norm_num)
  have a2 : Q * (1 - 1/2^47) ≤ real64 t.hi := by
    have h1 : Q * (1 - 1/2^100) ≤ real64 t.hi * (1 + 1/2^49) := by linarith [tb.1, bb.2]
    have h2 : (1 - 1/2^47 : ℝ) * (1 + 1/2^49) ≤ 1 - 1/2^100 := by norm_num
    have h3 : Q * (1 - 1/2^47) * (1 + 1/2^49) ≤ Q * (1 - 1/2^100) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 Q0.le
    exact le_of_mul_le_mul_right (h3.trans h1) (by norm_num)
  have Q1 : Q ≤ 1/2^8 * (1 + 1/2^50) :=
    Qn'.trans (mul_le_mul_of_nonneg_right n1 (by norm_num))
  have a8 : real64 t.hi ≤ 1/2^8 + 1/2^40 := by
    refine a1.trans ?_
    calc Q * (1 + 1/2^47) ≤ 1/2^8 * (1 + 1/2^50) * (1 + 1/2^47) := by gcongr
      _ ≤ _ := by norm_num
  have a71 : 1/2^71 ≤ real64 t.hi := by
    refine le_trans ?_ a2
    calc (1:ℝ)/2^71 ≤ 1/2^70 * (1 - 1/2^50) * (1 - 1/2^47) := by norm_num
      _ ≤ real64 n * (1 - 1/2^50) * (1 - 1/2^47) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right Qn (by norm_num)
  obtain ⟨f, near, hr, low⟩ := finish_spec ft fK hK kK a0 a71 a8 bt
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · refine near_trans near ((lipschitz _ _).trans te) ?_
    calc 0.47*real64 t.hi/2^67 + Q/2^100 ≤ 0.47*(Q * (1 + 1/2^47))/2^67 + Q/2^100 := by gcongr
      _ = (0.47*(1 + 1/2^47)/2^67 + 1/2^100) * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) Q0.le
  · rw [hr]
    refine le_trans ?_ a2
    calc real64 n/2 ≤ real64 n * (1 - 1/2^50) * (1 - 1/2^47) := by
          rw [mul_assoc, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (by norm_num) npos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right Qn (by norm_num)
  · rw [hr]
    exact a8.trans (by norm_num)
  · rw [hr]
    exact low

/-! ## All arguments up to 1 -/

/-- **The arctangent of a double-double from `2^-70` to `1 + 2^-10`.** The low word is also small as
a number, which keeps the errors of the sums in `asif_m64_atan_turn` small. -/
theorem unit_spec {q : Sdd} (fq : finiteDD q) (q0 : 1/2^70 ≤ real64 q.hi)
    (q1 : real64 q.hi ≤ 1 + 1/2^10) (l : |real64 q.lo| ≤ real64 q.hi/2^50) :
    Approx (1/2^16) (0.54/2^67) (asif_m64_atan_unit q) (arctan (realDD q)) ∧
      |real64 (asif_m64_atan_unit q).lo| ≤ 1/2^24 := by
  have x0 : 0 < real64 q.hi := lt_of_lt_of_le (by positivity) q0
  obtain ⟨i, hi, h, near⟩ := index_spec fq.1 x0.le q1
  obtain ⟨⟨fc, ec⟩, ⟨fn, en⟩, fe, ee⟩ := parts fq.1 hi near
  rw [unit_eq hi h]
  dsimp only
  generalize dmul (dsub (mark i) 0x4338000000000000#64) 0x3f80000000000000#64 = c at *
  generalize dfma c c 0x3ff0000000000000#64 = e at *
  generalize dsub q.hi c = n at *
  have ll := abs_le.mp l
  have nn := abs_le.mp near
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = realDD q := ⟨_, rfl⟩
  have eQ : Q = real64 q.hi + real64 q.lo := hQ
  have small : real64 q.hi/2^50 ≤ real64 q.hi/2^20 := by gcongr <;> norm_num
  have Q0 : 0 < Q := by
    have : real64 q.hi/2^20 ≤ real64 q.hi/2 := by gcongr; norm_num
    rw [eQ]; linarith
  have at0 : 0 < arctan Q := arctan_pos.mpr Q0
  -- `arctan Q` is not much smaller than `Q`, for a small `Q`.
  have lower (h : Q ≤ 1/100) : Q * (1 - 1/2^12) ≤ arctan Q := by
    have k := abs_le.mp (series_pos Q0.le (h.trans_lt (by norm_num)) 1)
    simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at k
    norm_num at k
    have : Q^3 ≤ Q * (1/100)^2 := by
      rw [show Q^3 = Q * Q^2 by ring]; gcongr
    linarith [k.1]
  rw [← hQ]
  rcases Nat.eq_zero_or_pos i with z | p
  · subst z
    rw [Nat.cast_zero, zero_div] at ec
    rw [Nat.cast_zero, zero_div, sub_zero] at en
    rw [Nat.cast_zero, mul_zero, add_zero, div_self (by norm_num)] at ee
    rw [Nat.cast_zero, sub_zero] at nn
    obtain ⟨fh, fo, -, -⟩ := AtanTable.words 0 (by norm_num)
    have K0 : real64 (AsIf.Math64.AtanCore.hi 0) = 0 ∧ real64 (lo 0) = 0 :=
      ⟨real64_zero, real64_zero⟩
    obtain ⟨f, near, big, top, low⟩ := near_spec (K := ⟨AsIf.Math64.AtanCore.hi 0, lo 0⟩) fq.2 fn fc
      fe ⟨fh, fo⟩ ec ee K0.1 K0.2 (by rw [en]; exact q0) (by rw [en]; linarith [nn.2])
      (by rw [en]; exact l)
    rw [en, ← eQ] at near
    rw [en] at big
    have hi0 : 0 < real64 (AsIf.Math64.AtanCore.step q.lo n c e
        ⟨AsIf.Math64.AtanCore.hi 0, lo 0⟩).hi := by linarith
    refine ⟨⟨⟨f, ?_⟩, near.trans ?_⟩, low.trans ?_⟩
    · rw [abs_of_pos hi0]
      refine low.trans ?_
      rw [div_eq_mul_one_div, mul_comm]
      gcongr
      · norm_num
      · norm_num
    · rw [abs_of_pos at0]
      have h1 : real64 q.hi ≤ 1/256 := by linarith [nn.2]
      have h2 : Q ≤ 1/100 := by
        rw [eQ]
        have : real64 q.hi/2^20 ≤ 1/256/2^20 := by gcongr
        have : (1:ℝ)/256/2^20 ≤ 1/1000 := by norm_num
        linarith
      calc 0.48/2^67 * Q ≤ 0.54/2^67 * (Q * (1 - 1/2^12)) := by
            rw [← mul_assoc, mul_comm (0.54/2^67 * Q), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by norm_num) Q0.le
        _ ≤ _ := by gcongr; exact lower h2
    · calc _ ≤ (1/2^7 : ℝ)/2^17 := by gcongr
        _ = _ := by norm_num
  · have ir : (1:ℝ) ≤ i := by exact_mod_cast p
    have l49 : |real64 q.lo| ≤ 1/2^49 := l.trans (by
      calc real64 q.hi/2^50 ≤ (1 + 1/2^10)/2^50 := by gcongr
        _ ≤ _ := by norm_num)
    have lb := abs_le.mp l49
    have n8 : |real64 n| ≤ 1/2^8 := by
      rw [en, abs_le]
      constructor <;> linarith [nn.1, nn.2]
    obtain ⟨f, near, low⟩ := far_spec (Q := Q) p hi fq.2 fn fc fe l49 n8 ec ee
      (by rw [eQ, en]; ring)
    -- The result is at least `0.0038`.
    have Q8 : 0.003906 ≤ Q := by
      rw [eQ]; linarith [nn.1, lb.1, show (1:ℝ)/2^49 ≤ 0.0000001 by norm_num]
    have big : 0.0039 ≤ arctan Q := by
      refine le_trans ?_ (arctan_strictMono.monotone Q8)
      have k := abs_le.mp (series_pos (r := 0.003906) (by norm_num) (by norm_num) 2)
      simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at k
      norm_num at k
      linarith [k.1]
    have nr := abs_le.mp near
    have lw := abs_le.mp low
    have hi0 : 0.0038 ≤ real64 (AsIf.Math64.AtanCore.step q.lo n c e
        ⟨AsIf.Math64.AtanCore.hi i, lo i⟩).hi := by
      unfold realDD at nr
      linarith [nr.1, lw.2, show (17.1:ℝ)/2^80 + 1/2^25 ≤ 0.0001 by norm_num]
    refine ⟨⟨⟨f, ?_⟩, near.trans ?_⟩, low.trans (by norm_num)⟩
    · rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hi0)]
      refine low.trans ?_
      calc (1:ℝ)/2^25 ≤ 1/2^16 * 0.0038 := by norm_num
        _ ≤ _ := by gcongr
    · rw [abs_of_pos at0]
      calc (17.1:ℝ)/2^80 ≤ 0.54/2^67 * 0.0039 := by norm_num
        _ ≤ _ := by gcongr

end AsIfReal.Math64.AtanCore
