import AsIfReal.LambertWTools
import AsIfReal.ExpCore

/-!
The parts of one pass of `lambert_w0f` on real numbers: the residual, which the subtraction gives
without an error, the denominator, the quotient, and the update of the pair.
-/

namespace AsIfReal.LambertW
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! Exact cancellation -/

theorem cancel_back {x z h l : W} (hx : finite x) (big : (val x).natAbs ≤ 2^246)
    (hz : finite z) (z0 : val z = 0) (p : Pair (val h + val l) ⟨h, l⟩)
    (sign : (0 ≤ val x ∧ 0 ≤ val h) ∨ (val x ≤ 0 ∧ val h ≤ 0))
    (r1 : (val h).natAbs ≤ 2*(val x).natAbs) (r2 : (val x).natAbs ≤ 2*(val h).natAbs) :
    Pair (val h + val l - val x) (asif_df_add ⟨h, l⟩ ⟨fneg x, fneg z⟩) := by
  have hh : finite h := p.hi
  have hl : finite l := p.lo
  obtain ⟨fd, ed, gap⟩ := cancel hx p sign r1 r2
  have nx : finite (fneg x) := finite_neg hx
  have nz : finite (fneg z) := finite_neg hz
  have vx : val (fneg x) = -val x := neg_val x
  have vz : val (fneg z) = 0 := by rw [show val (fneg z) = -val z from neg_val z, z0]; rfl
  have fit : Fits F (val h - val x) := by
    have := (fits fd).neg
    rwa [ed, Int.neg_sub] at this
  have sum := fadd_exact hh nx (by rw [vx, ← Int.sub_eq_add_neg]; exact fit)
  rw [vx, ← Int.sub_eq_add_neg] at sum
  have back : finite (fsub (fadd h (fneg x)) h) := (fsub_exact sum.1 hh (by
    rw [sum.2, show val h - val x - val h = val (fneg x) by omega]; exact fits nx)).1
  have s := pair_2sum hh nx sum.1 back
  have s0 : val (asif_df_2sum h (fneg x)).lo = 0 := by
    have := s.sum
    change val (fadd h (fneg x)) + _ = _ at this
    omega
  have sh : val (asif_df_2sum h (fneg x)).hi = val h - val x := sum.2
  have sum2 := fadd_exact hl nz (by rw [vz, Int.add_zero]; exact fits hl)
  have t := pair_2sum hl nz sum2.1 (fsub_exact sum2.1 hl (by
    rw [sum2.2, vz, show val l + 0 - val l = val (fneg z) by omega]; exact fits nz)).1
  have th : val (asif_df_2sum l (fneg z)).hi = val l := by
    change val (fadd l (fneg z)) = _; omega
  have t0 : val (asif_df_2sum l (fneg z)).lo = 0 := by have := t.sum; omega
  unfold asif_df_add
  dsimp only
  generalize asif_df_2sum h (fneg x) = S at *
  generalize asif_df_2sum l (fneg z) = T at *
  have u := fadd_exact s.lo t.hi (by rw [s0, Int.zero_add]; exact fits t.hi)
  generalize fadd S.lo T.hi = L at *
  have order : (val L).natAbs ≤ (val S.hi).natAbs ∨ val S.hi = 0 := by omega
  have fin : finite (fadd S.hi L) := by
    refine fadd_finite s.hi u.1 ?_
    have small := p.small
    dsimp only at small
    omega
  have v := pair_fast s.hi u.1 fin order
  generalize asif_df_fast2sum S.hi L = Q at *
  have w := fadd_exact v.lo t.lo (by rw [t0, Int.add_zero]; exact fits v.lo)
  generalize fadd Q.lo T.lo = N at *
  have e : val Q.hi + val N = val h + val l - val x := by have := v.sum; omega
  have near : RN F (val Q.hi + val N) (val Q.hi) := by
    have := v.near
    rwa [show val Q.hi + val N = val S.hi + val L by omega]
  have small := v.small
  have := pair_fast v.hi w.1 ((add_result v.hi w.1).iff.mpr (Nat.ne_of_lt near.fin)) (.inl (by omega))
  rwa [e] at this

/-- The product of two pairs is normalized. -/
theorem mul_pair {r s : DF} (hr : Ok r) (hs : Ok s) (hi : |real r.hi * real s.hi| ≤ 2^90)
    (low : 1/2^60 ≤ |real r.hi * real s.hi|) :
    Pair (val (asif_df_mul r s).hi + val (asif_df_mul r s).lo) (asif_df_mul r s) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real hr.hi hs.hi (hi.trans (by norm_num))
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  have m1 := mul_small (z := real s.hi) hr.small
  have m2 := mul_small (z := real r.hi) hs.small
  rw [mul_comm (real s.lo), mul_comm (real s.hi)] at m2
  generalize real r.hi*real s.hi = M at *
  generalize hA : real r.lo*real s.hi = A at *
  generalize hB : real r.hi*real s.lo = B at *
  have t1 := abs_add_le A (real P.lo)
  obtain ⟨f1, e1⟩ := fma_real hr.lo hs.hi p2 (by rw [hA]; crunch)
  rw [hA] at e1
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = L1 at *
  have t2 := abs_add_le B (real L1)
  obtain ⟨f2, e2⟩ := fma_real hr.hi hs.lo f1 (by rw [hB]; crunch)
  rw [hB] at e2
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo L1 = L2 at *
  have back := abs_near (x := M) (y := real P.hi) (le_of_eq_of_le (abs_sub_comm _ _) p4)
  have n3 := abs_near p4
  have t3 := abs_add_le (real P.hi) (real L2)
  have p := fast_pair p1 f2 (by crunch) (by crunch)
  rw [p.sum]; exact p

/-- Signs and sizes for `cancel_back`. -/
theorem ratio_words {x h : W} {c : ℝ} (e : real x = c*real h) (c1 : 1/2 ≤ c) (c2 : c ≤ 2) :
    ((0 ≤ val x ∧ 0 ≤ val h) ∨ (val x ≤ 0 ∧ val h ≤ 0)) ∧
    (val h).natAbs ≤ 2*(val x).natAbs ∧ (val x).natAbs ≤ 2*(val h).natAbs := by
  have e : (val x : ℝ) = c*val h := by
    unfold real at e
    field_simp at e
    linarith
  rcases le_total 0 (val h) with p | n
  · have p' : (0:ℝ) ≤ val h := by exact_mod_cast p
    have a : (val h : ℝ) ≤ 2*val x := by nlinarith
    have b : (val x : ℝ) ≤ 2*val h := by nlinarith
    have a : val h ≤ 2*val x := by exact_mod_cast a
    have b : val x ≤ 2*val h := by exact_mod_cast b
    omega
  · have p' : (val h : ℝ) ≤ 0 := by exact_mod_cast n
    have a : 2*(val x : ℝ) ≤ val h := by nlinarith
    have b : 2*(val h : ℝ) ≤ val x := by nlinarith
    have a : 2*val x ≤ val h := by exact_mod_cast a
    have b : 2*val h ≤ val x := by exact_mod_cast b
    omega

/-- The high word of a pair is close to its value. -/
theorem top_of {r : DF} (h : Ok r) : |real r.hi| ≤ (1 + 1/2^23)*|dv r| ∧
    |real r.hi - dv r| ≤ 1/2^23*|dv r| ∧ |dv r| ≤ (1 + 1/2^24)*|real r.hi| := by
  have s := h.small
  have t1 := abs_sub (dv r) (real r.lo)
  rw [show dv r - real r.lo = real r.hi by unfold dv; ring] at t1
  have t2 : |real r.hi - dv r| = |real r.lo| := by
    rw [show real r.hi - dv r = -real r.lo by unfold dv; ring, abs_neg]
  have t3 := abs_add_le (real r.hi) (real r.lo)
  change |dv r| ≤ _ at t3
  rw [t2]
  refine ⟨by crunch, by crunch, by crunch⟩

/-- **The residual.** `G` stands for the scaled exponential, `eu` for the computed one, `xs` for the
scaled input. -/
theorem residue {w eu : DF} {xs z : W} {G r c : ℝ} (ow : Ok w) (oe : Ok eu) (fx : finite xs)
    (fz : finite z) (z0 : val z = 0) (G1 : 0.98 ≤ G) (G2 : G ≤ 2.02) (_c0 : 0 ≤ c) (c1 : c ≤ 1/2^30)
    (ge : |dv eu - G| ≤ c*G) (ex : real xs = G*(dv w - r)) (lo : 1/2^40 ≤ |dv w|) (hi : |dv w| ≤ 2^10)
    (ρ : ℝ) (hρ : dv w - r = ρ*dv w) (ρ1 : 0.55 ≤ ρ) (ρ2 : ρ ≤ 1.9) :
    Ok (asif_df_add (asif_df_mul w eu) ⟨fneg xs, fneg z⟩) ∧
      |dv (asif_df_add (asif_df_mul w eu) ⟨fneg xs, fneg z⟩) - G*r| ≤ (c + 6.1/2^48)*(G*|dv w|) := by
  obtain ⟨w1, w2, w3⟩ := top_of ow
  obtain ⟨e1, e2, e3⟩ := top_of oe
  have G0 : 0 < G := by linarith
  have cG : c*G ≤ 1/2^30*G := mul_le_mul_of_nonneg_right c1 G0.le
  have eu1 := abs_le.mp ge
  have eb : |dv eu| ≤ (1+1/2^28)*G ∧ 0.97 ≤ dv eu := by
    rw [abs_le]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> crunch
  have ehi : |real eu.hi| ≤ (1+1/2^22)*G := by
    refine e1.trans ?_
    calc _ ≤ (1 + 1/2^23)*((1+1/2^28)*G) := by gcongr; exact eb.1
      _ = ((1 + 1/2^23)*(1+1/2^28))*G := by ring
      _ ≤ _ := by gcongr; norm_num
  have elo : 0.96 ≤ |real eu.hi| := by
    have h := e3
    rw [abs_of_pos (by linarith [eb.2] : 0 < dv eu)] at h
    have := eb.2
    norm_num [-abs_nonneg] at h this ⊢; linarith
  have wlo : 1/2^41 ≤ |real w.hi| := by crunch
  have P1 : |real w.hi*real eu.hi| ≤ (1+1/2^21)*(G*|dv w|) := by
    rw [abs_mul]
    calc _ ≤ ((1 + 1/2^23)*|dv w|)*((1+1/2^22)*G) := by gcongr
      _ = ((1 + 1/2^23)*(1+1/2^22))*(G*|dv w|) := by ring
      _ ≤ _ := by gcongr; norm_num
  have size : G*|dv w| ≤ 2.02*2^10 := by gcongr
  have P2 : 1/2^60 ≤ |real w.hi*real eu.hi| := by
    rw [abs_mul]
    calc (1:ℝ)/2^60 ≤ 1/2^41*0.96 := by norm_num
      _ ≤ _ := by gcongr
  have P3 : |real w.hi*real eu.hi| ≤ 2^90 := P1.trans (by crunch)
  have sm (r : DF) (h : Ok r) : |real r.lo| ≤ 1/2^24*(1+1/2^20)*|real r.hi| :=
    h.small.trans (by have := abs_nonneg (real r.hi); crunch)
  obtain ⟨op, ep⟩ := Hypot1.df_mul_real ow.hi ow.lo oe.hi oe.lo (sm w ow) (sm eu oe) P3 P2
  have pp := mul_pair ow oe P3 P2
  generalize asif_df_mul w eu = p at *
  -- The product against `G*w`.
  have near : |dv p - G*dv w| ≤ (c + 6.1/2^48)*(G*|dv w|) := by
    have t := abs_add_le (dv p - dv w*dv eu) (dv w*(dv eu - G))
    rw [show dv p - dv w*dv eu + dv w*(dv eu - G) = dv p - G*dv w by ring, abs_mul] at t
    have t2 : |dv w| * |dv eu - G| ≤ c*(G*|dv w|) := by
      calc _ ≤ |dv w| * (c*G) := by gcongr
        _ = _ := by ring
    have t3 : (6/2^48 + 1/2^64)*|real w.hi*real eu.hi| ≤ 6.1/2^48*(G*|dv w|) := by
      calc _ ≤ (6/2^48 + 1/2^64)*((1+1/2^21)*(G*|dv w|)) := by gcongr
        _ = ((6/2^48 + 1/2^64)*(1+1/2^21))*(G*|dv w|) := by ring
        _ ≤ _ := by gcongr; norm_num
    linarith
  -- The high word of the product has the size of `xs`.
  obtain ⟨p1, p2, p3⟩ := top_of op
  have W0 : 0 < |dv w| := lt_of_lt_of_le (by positivity) lo
  have GW : 0 < G*|dv w| := by positivity
  have ph : |real p.hi - G*dv w| ≤ 1/2^20*(G*|dv w|) := by
    have t := abs_add_le (real p.hi - dv p) (dv p - G*dv w)
    rw [sub_add_sub_cancel] at t
    have n := abs_near near
    have a : |G*dv w| = G*|dv w| := by rw [abs_mul, abs_of_pos G0]
    rw [a] at n
    have k : (c + 6.1/2^48)*(G*|dv w|) ≤ 1/2^29*(G*|dv w|) := by
      gcongr; linarith [show (6.1:ℝ)/2^48 ≤ 1/2^31 by norm_num, show (1:ℝ)/2^30+1/2^31 ≤ 1/2^29 by norm_num]
    crunch
  -- so it is a multiple of `xs` between 1/2 and 2.
  have ne : dv w ≠ 0 := abs_pos.mp W0
  obtain ⟨t, ht⟩ : ∃ t, real p.hi = t*(G*dv w) := ⟨real p.hi/(G*dv w), by field_simp⟩
  have tn : |t - 1| ≤ 1/2^20 := by
    have : real p.hi - G*dv w = (t-1)*(G*dv w) := by rw [ht]; ring
    rw [this, abs_mul, show |G*dv w| = G*|dv w| by rw [abs_mul, abs_of_pos G0]] at ph
    exact le_of_mul_le_mul_right ph GW
  have tn := abs_le.mp tn
  have t0 : 0 < t := by linarith [tn.1, show (1:ℝ)/2^20 < 1 by norm_num]
  have words := ratio_words (x := xs) (h := p.hi) (c := ρ/t) (by
      rw [ex, hρ, ht]; field_simp)
    (by rw [le_div_iff₀ t0]; linarith [tn.2, show (1:ℝ)/2^20 ≤ 1/10 by norm_num])
    (by rw [div_le_iff₀ t0]; linarith [tn.1, show (1:ℝ)/2^20 ≤ 1/40 by norm_num])
  have xb : (val xs).natAbs ≤ 2^246 := by
    have : |real xs| ≤ 2^12 := by
      rw [ex, hρ, abs_mul, abs_mul, abs_of_pos G0, abs_of_pos (by linarith : 0 < ρ)]
      calc G*(ρ*|dv w|) = ρ*(G*|dv w|) := by ring
        _ ≤ 1.9*(2.02*2^10) := by gcongr
        _ ≤ _ := by norm_num
    unfold real at this
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity), abs_int] at this
    have : ((val xs).natAbs : ℝ) ≤ ((2^246 : ℕ) : ℝ) := this.trans (by norm_num)
    exact_mod_cast this
  have res := ok_of_pair (cancel_back fx xb fz z0 pp words.1 words.2.1 words.2.2)
  change Ok (asif_df_add p _) ∧ dv (asif_df_add p _) = _ at res
  refine ⟨res.1, ?_⟩
  have v : dv (asif_df_add p ⟨fneg xs, fneg z⟩) = dv p - G*(dv w - r) := by
    rw [res.2, ← ex]; unfold dv real; push_cast; ring
  rw [v, show dv p - G*(dv w - r) - G*r = dv p - G*dv w by ring]
  exact near

/-- **The update** `w + t` for a small correction `t`. -/
theorem close_add {w t : DF} {D : ℝ} (ow : Ok w) (t1 : finite t.hi) (t2 : finite t.lo)
    (th : |real t.hi| ≤ D) (tl : |real t.lo| ≤ 1/2^15*D) (hD : D ≤ 0.4*|real w.hi|)
    (top : |real w.hi| ≤ 2^20) : Ok (asif_df_add w t) ∧
      |dv (asif_df_add w t) - (dv w + dv t)| ≤ (3/2^48 + 1/2^60)*|real w.hi| + 1/2^38*D := by
  have w0 := abs_nonneg (real w.hi)
  have wl := ow.small
  obtain ⟨o1, e1⟩ := two_real ow.hi t1 (by crunch)
  obtain ⟨o2, e2⟩ := two_real ow.lo t2 (by crunch)
  unfold asif_df_add
  dsimp only
  generalize asif_df_2sum w.hi t.hi = S at *
  generalize asif_df_2sum w.lo t.lo = T at *
  have dS : dv S = real S.hi + real S.lo := rfl
  have dT : dv T = real T.hi + real T.lo := rfl
  have Ss := o1.small
  have Ts := o2.small
  obtain ⟨S1, S2, S3⟩ := top_of o1
  obtain ⟨T1, T2, T3⟩ := top_of o2
  have a1 := abs_add_le (real w.hi) (real t.hi)
  have a2 := abs_sub_abs_le_abs_sub (real w.hi) (-real t.hi)
  rw [abs_neg, sub_neg_eq_add] at a2
  have a3 := abs_add_le (real w.lo) (real t.lo)
  rw [← e1] at a1 a2
  rw [← e2] at a3
  have t3 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = L at *
  have order : |real L| ≤ 1/2^10*|real w.hi| := by crunch
  have big : 1/2*|real w.hi| ≤ |real S.hi| := by crunch
  have t4 := abs_add_le (real S.hi) (real L)
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by crunch) (by crunch)
  have a4 := abs_sub_abs_le_abs_sub (real S.hi) (-real L)
  rw [abs_neg, sub_neg_eq_add, ← e3] at a4
  rw [← e3] at t4
  generalize asif_df_fast2sum S.hi L = V at *
  have dV : dv V = real V.hi + real V.lo := rfl
  have Vs := o3.small
  obtain ⟨V1, V2, V3⟩ := top_of o3
  have t5 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by crunch)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = N at *
  have t6 := abs_add_le (real V.hi) (real N)
  obtain ⟨o4, e4⟩ := fast_real o3.hi f2 (by crunch) (by crunch)
  refine ⟨o4, ?_⟩
  rw [e4]
  have b := abs_add_le (real L - (real S.lo + real T.hi)) (real N - (real V.lo + real T.lo))
  rw [show real L - (real S.lo + real T.hi) + (real N - (real V.lo + real T.lo)) =
    real V.hi + real N - (dv w + dv t) by
      have : dv w = real w.hi + real w.lo := rfl
      have : dv t = real t.hi + real t.lo := rfl
      linarith] at b
  have D0 : 0 ≤ D := (abs_nonneg _).trans th
  clear a2 a4 S3 T3 V3 big order o1 o2 o3 o4
  crunch

end AsIfReal.LambertW
