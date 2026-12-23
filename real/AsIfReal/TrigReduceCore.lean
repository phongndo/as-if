import AsIfReal.BesselJOsc
import AsIf.MathCore.TrigReduce
import AsIf.MathCore.BesselITiny

/-!
`asif_mc_sincos_reduced` for a reduced argument with an error: the sine and the cosine of the true rest `t`.
-/

namespace AsIfReal.Trig.Reduce
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trig.Reduce Softsign AsIfReal.Erf
open AsIfReal.BesselJ (sin_move cos_move size_real sinPoly_near cosPoly_near)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Elementary bounds of the sine and the cosine -/

theorem cos_big {t : ℝ} (h : |t| ≤ 0.79) : 0.702 ≤ Real.cos t := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  rw [← Real.cos_abs]
  have m := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by norm_num at *; linarith : (0.79:ℝ) ≤ π) h
  have s := cos_move 0.79 (π/4)
  have b : |0.79 - π/4| ≤ 0.0047 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have s1 := Real.abs_sin_le_one (π/4)
  have s2 : |Real.cos 0.79 - Real.cos (π/4)| ≤ 0.0047*(1+0.0047) := s.trans (by gcongr)
  have r : (1.414:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.cos_pi_div_four] at s2
  have := (abs_le.mp s2).1
  norm_num at *; linarith

theorem sin_big {t : ℝ} (h : |t| ≤ 0.79) : |t| * (1 - |t|^2/6) ≤ |Real.sin t| := by
  have e : |Real.sin t| = Real.sin |t| := by
    rcases le_total 0 t with c | c
    · rw [abs_of_nonneg c] at h ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi c (by have := Real.pi_gt_three; norm_num at *; linarith))
    · rw [abs_of_nonpos c] at h ⊢
      rw [Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith) (by have := Real.pi_gt_three; norm_num at *; linarith)
      rw [Real.sin_neg] at this; linarith
  rw [e]
  refine le_trans (le_of_eq ?_) (Real.sin_ge_sub_cube (abs_nonneg t))
  ring

/-! ### Signs of a pair -/

theorem normal_neg {h l : W} (fh : finite h) (fl : finite l) (n : fadd h l = h) (nz : val h ≠ 0) :
    fadd (fneg h) (fneg l) = fneg h := by
  have a : val (fneg h) = -val h := neg_val _
  have b : val (fneg l) = -val l := neg_val _
  have r := fadd_rn fh fl (by rw [n]; exact fh)
  rw [n] at r
  have r' := r.negate
  have f : finite (fadd (fneg h) (fneg l)) := by
    refine (add_result (finite_neg fh) (finite_neg fl)).iff.mpr ?_
    have := (add_result fh fl).iff.mp (by rw [show add h l = h from n]; exact fh)
    rw [show val (neg h) + val (neg l) = -(val h + val l) by rw [show val (neg h) = -val h from a, show val (neg l) = -val l from b]; omega]
    unfold EFT.Overflow at this ⊢; rwa [Int.natAbs_neg]
  have g := fadd_rn (finite_neg fh) (finite_neg fl) f
  rw [show val (neg h) + val (neg l) = -(val h + val l) by rw [show val (neg h) = -val h from a, show val (neg l) = -val l from b]; omega] at g
  have v := RN_unique g r'
  exact AsIf.BesselI.word_inj (v.trans a.symm) (by rw [a]; omega)

/-! ### The core -/

/-- A pair for `v`: its rounded sum is the high word, and the error is at most `E`. -/
structure Good (r : DF) (v E : ℝ) : Prop where
  ok : Ok r
  normal : fadd r.hi r.lo = r.hi
  nonzero : val r.hi ≠ 0
  near : |dv r - v| ≤ E

theorem Good.mono {r : DF} {v E G : ℝ} (g : Good r v E) (h : E ≤ G) : Good r v G := ⟨g.ok, g.normal, g.nonzero, g.near.trans h⟩

theorem Good.neg {r : DF} {v E : ℝ} (g : Good r v E) : Good ⟨fneg r.hi, fneg r.lo⟩ (-v) E := by
  refine ⟨⟨finite_neg g.ok.hi, finite_neg g.ok.lo, ?_⟩, normal_neg g.ok.hi g.ok.lo g.normal g.nonzero, ?_, ?_⟩
  · dsimp only; rw [real_neg, real_neg, abs_neg, abs_neg]; exact g.ok.small
  · dsimp only
    rw [show val (fneg r.hi) = -val r.hi from neg_val _]
    have := g.nonzero; omega
  · have : dv ⟨fneg r.hi, fneg r.lo⟩ - -v = -(dv r - v) := by unfold dv; dsimp only; rw [real_neg, real_neg]; ring
    rw [this, abs_neg]; exact g.near

theorem nonzero_of {r : DF} {v E : ℝ} (o : Ok r) (h : |dv r - v| ≤ E) (e : E < |v|) : val r.hi ≠ 0 := by
  intro z
  have r0 : real r.hi = 0 := by unfold real; rw [z]; simp
  have s := o.small
  rw [r0, abs_zero, mul_zero] at s
  have l0 := abs_eq_zero.mp (le_antisymm s (abs_nonneg _))
  have : dv r = 0 := by unfold dv; rw [r0, l0, add_zero]
  rw [this, zero_sub, abs_neg] at h
  linarith

theorem core_near {r : DF} {t δ : ℝ} (o : Ok r) (t0 : 1/2^30 ≤ |t|) (t1 : |t| ≤ 0.79) (h : |dv r - t| ≤ δ) (d1 : δ ≤ 1/2^26*|t|)
    (d2 : δ ≤ 1/2^44) :
    Good (asif_mc_sincos_reduced r).1 (Real.sin t) ((if |t| ≤ 2/83 then 80.01*|t| else 27.01*|t| + 3.38)/2^48 + δ*Real.cos t) ∧
    Good (asif_mc_sincos_reduced r).2 (Real.cos t) (29.01/2^48 + δ*|Real.sin t|) := by
  have d0 : 0 ≤ δ := (abs_nonneg _).trans h
  have db := abs_near h
  obtain ⟨k1, k2⟩ := parts_of o
  have hb : |real r.hi| ≤ (1+1/2^21) * |t| := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have hl : (1-1/2^21) * |t| ≤ |real r.hi| := by
    have a1 := abs_sub_abs_le_abs_sub t (dv r)
    rw [abs_sub_comm] at a1
    have a2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have low : Sincos.Low r.hi r.lo := by
    have s := o.small
    unfold real at s
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity),
      abs_int, abs_int, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at s
    unfold Sincos.Low
    exact_mod_cast s
  have sz := size_real r.hi
  obtain ⟨n1, n2⟩ := Sincos.sincos_reduced o.hi o.lo low
    (by have : (((1/2^40 : ℚ)) : ℝ) ≤ ((Sincos.size r.hi : ℚ) : ℝ) := by rw [sz]; push_cast; norm_num [-abs_nonneg, -abs_mul] at *; linarith
        exact Rat.cast_le.mp this)
    (by have : ((Sincos.size r.hi : ℚ) : ℝ) ≤ ((51/64 : ℚ) : ℝ) := by rw [sz]; push_cast; norm_num [-abs_nonneg, -abs_mul] at *; linarith
        exact Rat.cast_le.mp this)
  rw [show (⟨r.hi, r.lo⟩ : DF) = r from rfl] at n1 n2
  have vr : ((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ) = dv r := by rw [Rat.cast_add, real_rv, real_rv]; rfl
  have v1 : |((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ)| ≤ 1 := by rw [vr]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have p1 := sinPoly_near v1
  have p2 := cosPoly_near v1
  rw [vr] at p1 p2
  have near {p : DF} {T e : ℚ} (N : Sincos.Near p T e) : |dv p - (T:ℝ)| ≤ (e:ℝ) := by
    have b := N.near
    have b1 := (Rat.cast_le (K := ℝ)).mpr b.1
    have b2 := (Rat.cast_le (K := ℝ)).mpr b.2
    unfold Sincos.sum at b1 b2
    push_cast at b1 b2
    rw [real_rv, real_rv] at b1 b2
    rw [abs_le]; exact ⟨b1, b2⟩
  have e1 := near n1
  have e2 := near n2
  have o1 := Atanpi.ok_of_normal n1.fh n1.fl n1.normal
  have o2 := Atanpi.ok_of_normal n2.fh n2.fl n2.normal
  have cb := cos_big t1
  have c1 := Real.cos_le_one t
  have sq : δ*δ ≤ 1/2^70*|t| := by
    calc δ*δ ≤ (1/2^26*|t|)*(1/2^44) := mul_le_mul d1 d2 d0 (by positivity)
      _ = _ := by ring
  have sq' : 1/2^70*|t| ≤ 1/2^70 := by linarith
  have near1 : |dv (asif_mc_sincos_reduced r).1 - Real.sin t| ≤ (if |t| ≤ 2/83 then 80.01*|t| else 27.01*|t| + 3.38)/2^48 + δ*Real.cos t := by
    have m := sin_move (dv r) t
    rw [abs_of_pos (by linarith : 0 < Real.cos t)] at m
    have m' : |Real.sin (dv r) - Real.sin t| ≤ δ*Real.cos t + δ*δ := by
      refine m.trans ?_
      calc |dv r - t| * (Real.cos t + |dv r - t|) ≤ δ*(Real.cos t + δ) := by gcongr
        _ = _ := by ring
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) ((Sincos.sinPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.sin (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) (Real.sin (dv r)) (Real.sin t)
    have E : ((Sincos.sinError (Sincos.size r.hi) : ℚ) : ℝ) ≤ (if |t| ≤ 2/83 then 80.005*|t| else 27.005*|t| + 3.379)/2^48 := by
      clear m m' s1 s2 e1 e2 p1 p2 v1 vr sq sq' db h d1 d2 k1 k2 hl low n1 n2 o1 o2 cb c1
      unfold Sincos.sinError
      by_cases c : Sincos.size r.hi ≤ 1/41
      · rw [ite_eq_left c]
        have c' : |real r.hi| ≤ 1/41 := by
          rw [← sz]; have := (Rat.cast_le (K := ℝ)).mpr c; push_cast at this ⊢; exact this
        push_cast; rw [sz]
        split <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith
      · rw [ite_eq_right c]
        have c' : 1/41 < |real r.hi| := by
          rw [← sz]; have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp c); push_cast at this ⊢; exact this
        push_cast; rw [sz]
        split <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith
    have last : (if |t| ≤ 2/83 then 80.005*|t| else 27.005*|t| + 3.379)/2^48 + |t|/2^73 + 1/2^70*|t| ≤
        (if |t| ≤ 2/83 then 80.01*|t| else 27.01*|t| + 3.38)/2^48 := by
      clear m m' s1 s2 e1 e2 p1 p2 v1 vr sq sq' db h d1 d2 k1 k2 hl low n1 n2 o1 o2 cb c1 E
      split <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith
    have pt : |dv r|/2^74 ≤ |t|/2^73 := by
      have : |dv r| ≤ 2*|t| := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc |dv r| * 2^73 ≤ 2*|t| * 2^73 := by gcongr
        _ = _ := by ring
    linarith
  have near2 : |dv (asif_mc_sincos_reduced r).2 - Real.cos t| ≤ 29.01/2^48 + δ*|Real.sin t| := by
    have m := cos_move (dv r) t
    have m' : |Real.cos (dv r) - Real.cos t| ≤ δ*|Real.sin t| + δ*δ := by
      refine m.trans ?_
      calc |dv r - t| * (|Real.sin t| + |dv r - t|) ≤ δ*(|Real.sin t| + δ) := by gcongr
        _ = _ := by ring
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) ((Sincos.cosPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.cos (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) (Real.cos (dv r)) (Real.cos t)
    have E : ((Sincos.cosError : ℚ) : ℝ) = 29/2^48 := by unfold Sincos.cosError; norm_num
    rw [E] at e2
    have num : (29:ℝ)/2^48 + 1/2^74 + 1/2^70 ≤ 29.01/2^48 := by norm_num
    linarith
  refine ⟨⟨o1, n1.normal, nonzero_of o1 near1 ?_, near1⟩, ⟨o2, n2.normal, nonzero_of o2 near2 ?_, near2⟩⟩
  · have b := sin_big t1
    have q : |t|^2 ≤ 0.7 := by
      calc |t|^2 ≤ 0.79^2 := by gcongr
        _ ≤ _ := by norm_num
    have b' : |t| * 0.88 ≤ |t| * (1 - |t|^2/6) := mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (abs_nonneg t)
    have dc : δ*Real.cos t ≤ 1/2^26*|t| := (mul_le_of_le_one_right d0 c1).trans d1
    clear near1 near2 n1 n2 e1 e2 p1 p2
    split <;> norm_num [-abs_nonneg, -abs_mul] at * <;> linarith
  · rw [abs_of_pos (by linarith : 0 < Real.cos t)]
    have dc : δ*|Real.sin t| ≤ 1/2^44 := (mul_le_of_le_one_right d0 (Real.abs_sin_le_one t)).trans d2
    refine lt_of_lt_of_le ?_ cb
    refine lt_of_le_of_lt (add_le_add_right dc _) ?_
    norm_num

end AsIfReal.Trig.Reduce
