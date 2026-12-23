import AsIfReal.TgammaPairs
import AsIfReal.BesselITiny
import AsIfReal.Atanpi
import AsIf.MathCore.TgammaSpans

/-!
`asif_tgamma_pos_df`: the error of the gamma function between 1/2 and 43, times a power of `2^-64`.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg Softsign AsIfReal.Erf
open AsIfReal.Softplus (Rel)
open AsIfReal.BesselI (rat_le size_cast)
open AsIf.BesselI (wordRat size)

set_option maxRecDepth 10000

/-! ### The polynomial -/

theorem core_rel {t : DF} (o : Ok t) (lo : -1/2 ≤ dv t) (hi : dv t ≤ 1/2) :
    Rel (asif_tgamma_25_df t) (Gamma (5/2 + dv t)) 7.87 ∧ ∃ x, Pair x (asif_tgamma_25_df t) := by
  obtain ⟨i, i32, near⟩ : ∃ i < 32, |dv t - (middle i : ℚ)| ≤ ((1/64 : ℚ) : ℝ) := by
    have u0 : 0 ≤ (dv t + 1/2)*32 := by linarith
    have a := Nat.floor_le u0
    have b := Nat.lt_floor_add_one ((dv t + 1/2)*32)
    generalize ⌊(dv t + 1/2)*32⌋₊ = k at *
    rcases Nat.lt_or_ge k 32 with h | h
    · refine ⟨k, h, ?_⟩
      unfold middle; push_cast; rw [abs_le]; constructor <;> linarith
    · refine ⟨31, by norm_num, ?_⟩
      have : (32:ℝ) ≤ k := by exact_mod_cast h
      unfold middle; push_cast; rw [abs_le]; constructor <;> linarith
  have mem := List.mem_range.mpr i32
  have ok := List.all_eq_true.mp spans_ok i mem
  have lead := List.all_eq_true.mp leads_ok i mem
  have a : Arg (middle i) (1/64) 0 t (dv t) := ⟨o, by simp, near, by norm_num, le_rfl⟩
  have R := poly_near a ok ⟨lo, hi⟩ (by norm_num) (by norm_num)
  refine ⟨R.mono (by norm_num), ?_⟩
  -- the last addition
  simp only [leadOk, Bool.and_eq_true, decide_eq_true_eq] at lead
  obtain ⟨⟨run, l0⟩, l1⟩ := lead
  have z : finite 0#32 ∧ real 0#32 = 0 := ⟨by unfold finite; decide, real_zero (by decide +kernel)⟩
  have p0 : Partial start.2 (real 0x345ae57d#32) := ⟨by simp [start, BesselI.word_cast]⟩
  have s0 : |real 0x345ae57d#32| ≤ 1/2^20 := by
    rw [← BesselI.word_cast, ← size_cast]
    have : size (wordRat 0x345ae57d#32) ≤ 1/2^20 := by decide +kernel
    have := rat_le this
    push_cast at this
    exact this
  have mono (l : List DF) (n : Bool × Sums) (ok : (pairRun (middle i) (1/64) 0 l n).1 = true) : n.1 = true := by
    induction l generalizing n with
    | nil => exact ok
    | cons c l ih => have := ih _ ok; exact (Bool.and_eq_true _ _ ▸ this : _ ∧ _).1
  have f0 : finite 0x345ae57d#32 := by unfold finite; decide
  obtain ⟨-, w1, w2, w3, w4⟩ := wordRun_near a highT p0 f0 (by simp [start]) (by simpa [start] using s0) (mono _ _ run)
  have wA : (0:ℝ) ≤ (wordRun (middle i) (1/64) 0 highT start).2.A := (abs_nonneg _).trans w4
  obtain ⟨-, -, F, -, -⟩ := pairRun_near a (lowT.take 11) (x := ⟨words t.hi highT 0x345ae57d#32, 0#32⟩) w1
    ⟨w2, z.1, w4, by dsimp only; rw [z.2, abs_zero]; positivity⟩ (by unfold dv; dsimp only; rw [z.2, add_zero]; exact w3)
    (fun h => by simp [wordRun, highT, wordStep] at h) run
  have shape : asif_tgamma_25_df t = asif_df_add (asif_df_mul (pairs t (lowT.take 11) ⟨words t.hi highT 0x345ae57d#32, 0#32⟩) t)
    ⟨0x3faa27d3#32, 0x33547b39#32⟩ := rfl
  rw [shape]
  have ft : Fit (top (middle i) (1/64) 0) t := BesselI.fit_mono (BesselI.fit_ok a.ok) a.size.2.1
  have l0 := rat_le l0
  have l1 := rat_le l1
  push_cast [size_cast] at l0 l1
  have top_eq : top (middle i) (1/64) 0 = (|(middle i : ℝ)| + 1/64 + 0/2^48)*(1+1/2^20) := by unfold top; push_cast; ring
  rw [← top_eq] at l0 l1
  obtain ⟨G, -⟩ := mul_fit F ft l0 (l1.trans (by norm_num))
  have c0 : Fit 2 ⟨0x3faa27d3#32, 0x33547b39#32⟩ ∧ 1.32 ≤ dv (⟨0x3faa27d3#32, 0x33547b39#32⟩ : DF) := by
    have h : real 0x3faa27d3#32 = 11151315/2^23 := by
      unfold real; rw [show val 0x3faa27d3#32 = 11151315*2^126 by decide +kernel]; push_cast; ring
    have l : real 0x33547b39#32 = 13925177/2^48 := by
      unfold real; rw [show val 0x33547b39#32 = 13925177*2^101 by decide +kernel]; push_cast; ring
    refine ⟨⟨by unfold finite; decide, by unfold finite; decide, ?_, ?_⟩, ?_⟩
    · rw [h, abs_of_pos (by norm_num)]; norm_num
    · rw [l, abs_of_pos (by norm_num)]; norm_num
    · unfold dv; rw [h, l]; norm_num
  have G := BesselI.fit_mono G (B := 1.01) (by linarith)
  have g1 := abs_le.mp G.big
  have g2 := abs_le.mp G.small
  refine BesselI.add_pair G (BesselI.fit_mono c0.1 (B := 2.1) (by norm_num)) (by norm_num) ?_
  have := c0.2
  rw [le_abs]; left
  have e : dv (asif_df_mul (pairs t (lowT.take 11) ⟨words t.hi highT 0x345ae57d#32, 0#32⟩) t) =
    real (asif_df_mul (pairs t (lowT.take 11) ⟨words t.hi highT 0x345ae57d#32, 0#32⟩) t).hi +
    real (asif_df_mul (pairs t (lowT.take 11) ⟨words t.hi highT 0x345ae57d#32, 0#32⟩) t).lo := rfl
  rw [e]
  norm_num at *; linarith

/-! ### Words for small integers -/

theorem small_ints : ((List.range 64).all fun j =>
    decide (finite (ofInt (BitVec.ofNat 32 j))) && decide (val (ofInt (BitVec.ofNat 32 j)) = (j:Int)*2^149)) = true := by decide +kernel

theorem small_floors : ((List.range 64).all fun j =>
    decide (toInt (ofInteger (j:Int) false) = BitVec.ofNat 32 j) && decide (toInt (ofInteger (j:Int) true) = BitVec.ofNat 32 j)) = true := by
  decide +kernel

theorem ofInt_small {j : ℕ} (h : j < 64) : finite (ofInt (BitVec.ofNat 32 j)) ∧ val (ofInt (BitVec.ofNat 32 j)) = (j:Int)*2^149 := by
  have := List.all_eq_true.mp small_ints j (List.mem_range.mpr h)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

/-- `(int)floorf(w)`. -/
theorem floor_small {w : W} (f : finite w) {n : ℕ} (hn : n < 64) (lo : (n:ℝ) ≤ real w) (hi : real w < n+1) :
    toInt (floorf w) = BitVec.ofNat 32 n := by
  have e : val w / 2^149 = (n:Int) := by
    have a : (n:ℤ)*2^149 ≤ val w := by
      have : (n:ℝ)*2^149 ≤ val w := by unfold real at lo; rwa [le_div_iff₀ (by positivity)] at lo
      exact_mod_cast this
    have b : val w < (n+1:ℤ)*2^149 := by
      have : (val w:ℝ) < (n+1)*2^149 := by unfold real at hi; rwa [div_lt_iff₀ (by positivity)] at hi
      exact_mod_cast this
    rw [Int.ediv_eq_iff_of_pos (by norm_num)]
    constructor <;> linarith
  have s : floorf w = ofInteger (n:Int) (decide (F.sign ≤ w.toNat)) := by
    unfold floorf integral
    rw [ite_eq_left (show w.toNat % F.sign < F.inf from f)]
    dsimp only
    rw [e]
  rw [s]
  have := List.all_eq_true.mp small_floors n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  cases decide (F.sign ≤ w.toNat)
  · exact this.1
  · exact this.2

/-- The difference of a word and a smaller integer is a word. -/
theorem fits_sub {x : W} (f : finite x) {j : ℕ} (hj : (j:Int)*2^149 ≤ val x) (h : val x ≤ 2^172) : Fits F (val x - (j:Int)*2^149) := by
  obtain ⟨m, s, e, hm, -, hs⟩ := mantissa f
  have ex : val x = (m:Int)*2^s := by
    have : ((val x).natAbs : Int) = val x := by rw [Int.natAbs_of_nonneg]; have : (0:Int) ≤ (j:Int)*2^149 := by positivity
                                                omega
    rw [← this, e]; push_cast; ring
  rcases Nat.le_total s 149 with le | le
  · have k : (2:Int)^149 = 2^(149-s)*2^s := by rw [← pow_add]; congr 1; omega
    have d : val x - (j:Int)*2^149 = ((m:Int) - j*2^(149-s))*2^s := by rw [ex, k]; ring
    have nn : 0 ≤ (m:Int) - j*2^(149-s) := by
      by_contra q
      have : ((m:Int) - j*2^(149-s))*2^s < 0 := mul_neg_of_neg_of_pos (by omega) (by positivity)
      omega
    refine fits_of ((m:Int) - j*2^(149-s)).toNat s ?_ ?_ (by omega)
    · rw [d, Int.natAbs_mul, Int.natAbs_pow]
      congr 1
      omega
    · have : (0:Int) ≤ (j:Int)*2^(149-s) := by positivity
      omega
  · have k : (2:Int)^s = 2^(s-149)*2^149 := by rw [← pow_add]; congr 1; omega
    have d : val x - (j:Int)*2^149 = ((m:Int)*2^(s-149) - j)*2^149 := by rw [ex, k]; ring
    have up : (m:Int)*2^(s-149) ≤ 2^23 := by
      have : (m:Int)*2^(s-149)*2^149 ≤ 2^23*2^149 := by rw [mul_assoc, ← k, ← ex, ← pow_add]; exact h
      exact le_of_mul_le_mul_right this (by positivity)
    have lo : (j:Int) ≤ (m:Int)*2^(s-149) := by
      have : (j:Int)*2^149 ≤ (m:Int)*2^(s-149)*2^149 := by rw [mul_assoc, ← k, ← ex]; exact hj
      exact le_of_mul_le_mul_right this (by positivity)
    refine fits_of ((m:Int)*2^(s-149) - j).toNat 149 ?_ ?_ (by norm_num)
    · rw [d, Int.natAbs_mul, Int.natAbs_pow]
      congr 1
      omega
    · omega

/-! ### The scaling by `2^-64` -/

theorem down_word : finite 0x1f800000#32 ∧ val 0x1f800000#32 = 2^85 := ⟨by unfold finite; decide, by decide +kernel⟩

/-- `w*2^-64` is exact when `w` is not tiny. -/
theorem down_exact {w : W} (f : finite w) (big : 2^88 ≤ (val w).natAbs ∨ val w = 0) :
    finite (fmul w 0x1f800000#32) ∧ val (fmul w 0x1f800000#32)*2^64 = val w := by
  obtain ⟨m, s, e, hm, norm, hs⟩ := mantissa f
  obtain ⟨y, hy, fit⟩ : ∃ y : Int, y*2^64 = val w ∧ Fits F y := by
    rcases big with big | z
    · have s64 : 64 ≤ s := by
        by_contra q
        have : m*2^s ≤ 2^24*2^63 := Nat.mul_le_mul hm.le (Nat.pow_le_pow_right (by decide) (by omega))
        have : m*2^s < 2^88 := lt_of_le_of_lt this (by norm_num)
        omega
      have k : 2^s = 2^(s-64)*2^64 := by rw [← pow_add]; congr 1; omega
      rcases le_total 0 (val w) with p | p
      · refine ⟨((m*2^(s-64) : ℕ) : Int), ?_, fits_of m (s-64) (by rw [Int.natAbs_natCast]) hm.le (by omega)⟩
        rw [← Int.natAbs_of_nonneg p, e, k]; push_cast; ring
      · refine ⟨-((m*2^(s-64) : ℕ) : Int), ?_, fits_of m (s-64) (by rw [Int.natAbs_neg, Int.natAbs_natCast]) hm.le (by omega)⟩
        have : val w = -((val w).natAbs : Int) := by omega
        rw [this, e, k]; push_cast; ring
    · exact ⟨0, by rw [z]; rfl, Fits.zero F⟩
  have r := mul_exact (y := y) f down_word.1 (by rw [down_word.2, ← hy]; ring) fit
  exact ⟨r.1, by rw [show val (fmul w 0x1f800000#32) = y from r.2]; exact hy⟩

theorem cancel_64 {a b : ℤ} (h : a*2^64 = b) : b.natAbs = a.natAbs*2^64 := by rw [← h, Int.natAbs_mul]; norm_num
theorem cancel_nat {a b : ℕ} (h : a*2^64 = b*2^64) : a = b := by omega

/-- One scaling of a normalized pair. -/
theorem scale_down {g : DF} {V δ : ℝ} (h : Rel g V δ) (own : Exp.Pair g.hi g.lo) (d1 : δ ≤ 2^12) (lo : 2^63 ≤ V) :
    Rel ⟨fmul g.hi 0x1f800000#32, fmul g.lo 0x1f800000#32⟩ (V/2^64) (δ + 1.01) ∧
      Exp.Pair (fmul g.hi 0x1f800000#32) (fmul g.lo 0x1f800000#32) := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) lo
  have H := h.hi (d1.trans (by norm_num))
  have L := h.lo (d1.trans (by norm_num))
  rw [abs_of_pos V0] at H L
  have err := h.err
  rw [abs_of_pos V0] at err
  have e1 : δ/2^48*V ≤ 1/2^36*V := by
    refine mul_le_mul_of_nonneg_right ?_ V0.le; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith
  have dvg : dv g = real g.hi + real g.lo := rfl
  have pos : 0 < real g.hi := by
    have := abs_le.mp err; have := abs_le.mp L
    norm_num at *; linarith
  rw [abs_of_pos pos] at H
  have c : real 0x1f800000#32 = 1/2^64 := by unfold real; rw [down_word.2]; norm_num
  have big : 2^150 ≤ val g.hi := by
    have : (2:ℝ)^150 ≤ val g.hi := by
      have q : (val g.hi : ℝ) = real g.hi*2^149 := by unfold real; field_simp
      rw [q]; norm_num at *; linarith
    exact_mod_cast this
  obtain ⟨f1, x1⟩ := down_exact own.hi (.inl (by omega))
  have r1 : real (fmul g.hi 0x1f800000#32) = real g.hi/2^64 := by
    have : (val g.hi : ℝ) = val (fmul g.hi 0x1f800000#32)*2^64 := by exact_mod_cast x1.symm
    unfold real; rw [this]; field_simp
  by_cases small : 2^88 ≤ (val g.lo).natAbs ∨ val g.lo = 0
  · obtain ⟨f2, x2⟩ := down_exact own.lo small
    have r2 : real (fmul g.lo 0x1f800000#32) = real g.lo/2^64 := by
      have : (val g.lo : ℝ) = val (fmul g.lo 0x1f800000#32)*2^64 := by exact_mod_cast x2.symm
      unfold real; rw [this]; field_simp
    have D : dv (⟨fmul g.hi 0x1f800000#32, fmul g.lo 0x1f800000#32⟩ : DF) = dv g/2^64 := by
      unfold dv; dsimp only; rw [r1, r2]; ring
    refine ⟨⟨⟨f1, f2, ?_⟩, ?_⟩, f1, f2, ?_⟩
    · have := h.ok.small
      dsimp only
      rw [r1, r2, abs_div, abs_div, ← mul_div_assoc]; gcongr
    · rw [D, ← sub_div, abs_div, abs_div, abs_of_pos V0, abs_of_pos (show (0:ℝ) < 2^64 by positivity), ← mul_div_assoc]
      gcongr
      refine err.trans ?_
      gcongr; linarith
    · -- the scaled pair is normalized
      have s := own.sum
      have o := BesselI.pair_of_exp own
      have near := o.near
      have m := near.mag
      obtain ⟨C, hC⟩ : ∃ C, C = Grid.round F 1 (val g.hi + val g.lo).natAbs := ⟨_, rfl⟩
      rw [← hC] at m
      have fin := near.fin
      rw [← hC] at fin
      have C1 : 66*2^23 ≤ C := by
        by_contra q
        have : Grid.value F.n C ≤ Grid.value F.n (66*2^23) := (Grid.increasing F.nt (not_le.mp q)).le
        have v : Grid.value F.n (66*2^23) = 2^88 := by decide +kernel
        rw [v, m] at this
        have : (2:ℕ)^88 < 2^150 := by norm_num
        dsimp only at *
        omega
      have xs : (val (fmul g.hi 0x1f800000#32) + val (fmul g.lo 0x1f800000#32))*2^64 = val g.hi + val g.lo := by rw [add_mul, x1, x2]
      have R := round_shift (p := 0) (q := 64) (c' := C - 64*2^23) hC.symm (by omega) (by omega) (by omega) (by omega) fin
      rw [pow_zero, mul_one, ← xs, Int.natAbs_mul, show ((2:Int)^64).natAbs = 2^64 by norm_num, cancel_scale F (by positivity)] at R
      have pos1 : 0 < val (fmul g.hi 0x1f800000#32) := by omega
      have small := o.small
      dsimp only at small
      have pos2 : 0 < val (fmul g.hi 0x1f800000#32) + val (fmul g.lo 0x1f800000#32) := by omega
      have P : Pair (val (fmul g.hi 0x1f800000#32) + val (fmul g.lo 0x1f800000#32)) ⟨fmul g.hi 0x1f800000#32, fmul g.lo 0x1f800000#32⟩ := by
        refine ⟨f1, f2, rfl, ?_, ?_, fun _ => pos1.le, fun q => absurd pos2 (by omega)⟩
        · rw [R]; omega
        · rw [R]
          have v1 : Grid.value F.n (C - 64*2^23)*2^64 = Grid.value F.n C := by
            rw [value_fields (by omega), value_fields (by omega), show (C - 64*2^23) % 2^23 = C % 2^23 by omega, mul_assoc, ← pow_add,
              show (C - 64*2^23)/2^23 - 1 + 64 = C/2^23 - 1 by omega]
          rw [m] at v1
          have x := cancel_64 x1
          generalize Grid.value F.n (C - 64*2^23) = A at v1 ⊢
          exact cancel_nat (v1.trans x)
      have q := Atanpi.normal_of_pair P pos2 pos1
      exact q
  · -- a tiny second word
    rw [not_or] at small
    have tiny : |real g.lo| ≤ 1/2^61 := by
      have : ((val g.lo).natAbs : ℝ) ≤ 2^88 := by exact_mod_cast (by omega : (val g.lo).natAbs ≤ 2^88)
      unfold real
      rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
      norm_num at *; linarith
    obtain ⟨f2, e2⟩ := mul_real own.lo down_word.1 (by rw [c, abs_mul, abs_of_pos (show (0:ℝ) < 1/2^64 by positivity)]; norm_num at *; linarith)
    rw [c, abs_mul, abs_of_pos (show (0:ℝ) < 1/2^64 by positivity)] at e2
    have t2 : |real (fmul g.lo 0x1f800000#32)| ≤ 1/2^120 := by
      have := abs_near e2
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/2^64 by positivity)] at this
      norm_num [-abs_nonneg] at *; linarith
    refine ⟨⟨⟨f1, f2, ?_⟩, ?_⟩, f1, f2, ?_⟩
    · dsimp only
      rw [r1, abs_of_pos (div_pos pos (by positivity))]
      norm_num [-abs_nonneg] at *; linarith
    · have D : dv (⟨fmul g.hi 0x1f800000#32, fmul g.lo 0x1f800000#32⟩ : DF) - V/2^64 = (dv g - V)/2^64 +
          (real (fmul g.lo 0x1f800000#32) - real g.lo*(1/2^64)) := by
        unfold dv; dsimp only; rw [r1]; ring
      have k := abs_add_le ((dv g - V)/2^64) (real (fmul g.lo 0x1f800000#32) - real g.lo*(1/2^64))
      rw [← D, abs_div, abs_of_pos (show (0:ℝ) < 2^64 by positivity)] at k
      rw [abs_of_pos (by positivity : 0 < V/2^64), show (δ + 1.01)/2^48*(V/2^64) = δ/2^48*V/2^64 + 1.01/2^48*(V/2^64) by ring]
      have : |dv g - V|/2^64 ≤ δ/2^48*V/2^64 := by gcongr
      norm_num [-abs_nonneg] at *; linarith
    · refine Coshm1.absorb f1 f2 ?_
      have a1 : ((val (fmul g.lo 0x1f800000#32)).natAbs : ℝ) ≤ 2^29 := by
        have : |real (fmul g.lo 0x1f800000#32)| = ((val (fmul g.lo 0x1f800000#32)).natAbs : ℝ)/2^149 := by
          unfold real; rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
        rw [this, div_le_iff₀ (by positivity)] at t2
        norm_num at *; linarith
      have a1 : (val (fmul g.lo 0x1f800000#32)).natAbs ≤ 2^29 := by exact_mod_cast a1
      omega

end AsIfReal.Tgamma
