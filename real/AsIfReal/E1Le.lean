import AsIfReal.E1Loop
import AsIf.MathCore.E1Main
import AsIf.MathCore.RsqrtTools

/-!
The value of `asif_e1_le_df x` for `0 < x ≤ 5/4` against `E_1(x)`.
-/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real
open AsIf.E1 (pass le_is)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The exact series -/

theorem pt_low {X : ℝ} (x0 : 0 ≤ X) (x1 : X ≤ 5/4) (n : ℕ) :
    (X - X*X/4 ≤ pt n X ∧ pt n X ≤ X) ∧ (X - X*X/4 ≤ pt (n+1) X ∧ pt (n+1) X ≤ X) := by
  have h0 := mul_nonneg x0 x0
  induction n with
  | zero =>
    have e : pt (0+1) X = X - X*X/4 := by simp only [pt, tm]; push_cast; ring
    rw [e]; simp only [pt]
    exact ⟨⟨by linarith, le_rfl⟩, le_rfl, by linarith⟩
  | succ n ih =>
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ih
    refine ⟨⟨b1, b2⟩, ?_⟩
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = X*((n+1 : ℕ)+1)/((n+1 : ℕ)+2)^2 := ⟨_, rfl⟩
    have c0 : 0 ≤ c := by rw [hc]; positivity
    have c1 : c ≤ 1 := by
      rw [hc, div_le_one (by positivity)]; push_cast
      calc X*((n:ℝ)+1+1) ≤ 5/4*(n+1+1) := by gcongr
        _ ≤ _ := by nlinarith
    have e : pt (n+1+1) X = (1-c)*pt (n+1) X + c*pt n X := by
      rw [show pt (n+1+1) X = pt (n+1) X + tm (n+1) X*(-X)*((n+1 : ℕ)+1)/((n+1 : ℕ)+2)^2 from rfl,
        show tm (n+1) X = pt (n+1) X - pt n X by rw [show pt (n+1) X = pt n X + tm (n+1) X from rfl]; ring, hc]
      ring
    have c2 : 0 ≤ 1 - c := by linarith
    have p1 := mul_le_mul_of_nonneg_left a1 c0
    have p2 := mul_le_mul_of_nonneg_left a2 c0
    have p3 := mul_le_mul_of_nonneg_left b1 c2
    have p4 := mul_le_mul_of_nonneg_left b2 c2
    rw [e]
    constructor <;> linarith

theorem pt_range {X : ℝ} (x0 : 0 ≤ X) (x1 : X ≤ 5/4) (n : ℕ) :
    (3/5*X ≤ pt n X ∧ pt n X ≤ X) ∧ (3/5*X ≤ pt (n+1) X ∧ pt (n+1) X ≤ X) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := pt_low x0 x1 n
  have h : X*X ≤ 5/4*X := mul_le_mul_of_nonneg_right x1 x0
  exact ⟨⟨by linarith, b⟩, by linarith, d⟩

/-- `E_1` is not small up to 5/4. -/
theorem E1_low {X : ℝ} (x0 : 0 < X) (x1 : X ≤ 5/4) : 0.138 ≤ E1 X := by
  have m : E1 (5/4) ≤ E1 X := by
    rcases eq_or_lt_of_le x1 with e | l
    · rw [e]
    · exact (anti (show X ∈ Set.Ioi (0:ℝ) from x0) (show (5/4:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num [Set.mem_Ioi]) l).le
  refine le_trans ?_ m
  have s := abs_le.mp (series_near (x := 5/4) (by norm_num) le_rfl)
  have c := abs_le.mp const_near
  have l : log (5/4) ≤ 0.23105 := by
    have a : log ((5/4:ℝ)^3) ≤ log 2 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at a
    have := log_two_lt_d9
    push_cast at a; linarith
  have p : 0.9466 ≤ pt 17 (5/4) := by simp only [pt, tm]; norm_num
  norm_num at s c ⊢
  linarith [s.1, c.1]

theorem tm_small {X : ℝ} (x0 : 0 ≤ X) (x1 : X ≤ 5/4) (n : ℕ) : |tm n X| ≤ X*(5/16)^n := by
  induction n with
  | zero => simp [tm, abs_of_nonneg x0]
  | succ n ih =>
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have c1 : X*(n+1)/(n+2)^2 ≤ 5/16 := by
      rw [div_le_iff₀ (by positivity)]
      calc X*((n:ℝ)+1) ≤ 5/4*(n+1) := by gcongr
        _ ≤ _ := by nlinarith
    have c0 : 0 ≤ X*(n+1)/((n:ℝ)+2)^2 := by positivity
    rw [show tm (n+1) X = tm n X*(-(X*(n+1)/(n+2)^2)) by rw [tm]; ring, abs_mul, abs_neg, abs_of_nonneg c0, pow_succ]
    calc |tm n X| * (X*(n+1)/(n+2)^2) ≤ X*(5/16)^n*(5/16) := by gcongr
      _ = _ := by ring

/-! ### The loop -/

theorem factors : ∀ i < 17, (finite (ofInt (2#32 + BitVec.ofNat 32 i - 1#32)) ∧
    val (ofInt (2#32 + BitVec.ofNat 32 i - 1#32)) = ((i+1 : ℕ) : ℤ)*2^149) ∧
    finite (ofInt ((2#32 + BitVec.ofNat 32 i)*(2#32 + BitVec.ofNat 32 i))) ∧
    val (ofInt ((2#32 + BitVec.ofNat 32 i)*(2#32 + BitVec.ofNat 32 i))) = (((i+2)^2 : ℕ) : ℤ)*2^149 := by
  unfold finite; decide +kernel

/-- The next term. -/
theorem term_step {t : DF} {x : W} {i : ℕ} (hi : i < 17) (fx : finite x) (x0 : 0 ≤ real x) (x1 : real x ≤ 5/4)
    (t1 : finite t.hi) (t2 : finite t.lo) (tl : |real t.lo| ≤ 1/2^24*|real t.hi| + 1/2^120) (th : |dv t| ≤ 2)
    {s : DF} : finite (pass x i (t, s)).1.hi ∧ finite (pass x i (t, s)).1.lo ∧
      |real (pass x i (t, s)).1.lo| ≤ 1/2^24*|real (pass x i (t, s)).1.hi| + 1/2^120 ∧
      |((i:ℝ)+2)^2*dv (pass x i (t, s)).1 - dv t*(-real x)*(i+1)| ≤ 14.3/2^48*|dv t*(-real x)*(i+1)| + 1/2^104 := by
  obtain ⟨⟨fc, vc⟩, fK, vK⟩ := factors i hi
  have rc := real_of vc
  have rK := real_of vK
  unfold pass
  dsimp only
  generalize ofInt (2#32 + BitVec.ofNat 32 i - 1#32) = c at *
  generalize ofInt ((2#32 + BitVec.ofNat 32 i)*(2#32 + BitVec.ofNat 32 i)) = K at *
  push_cast at rc rK
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have i1 : (i:ℝ) ≤ 16 := by exact_mod_cast (show i ≤ 16 by omega)
  have hx : |real (fneg x)| = real x := by rw [real_neg, abs_neg, abs_of_nonneg x0]
  have T : |real t.hi| ≤ (1 + 1/2^23)*|dv t| + 1/2^119 := by
    have a := abs_sub (dv t) (real t.lo)
    rw [show dv t - real t.lo = real t.hi by unfold dv; ring] at a
    norm_num [-abs_nonneg] at *; linarith [abs_nonneg (dv t)]
  have d0 := abs_nonneg (dv t)
  obtain ⟨a1, a2, a3, a4, -⟩ := mulf_slop (q := fneg x) t1 t2 (finite_neg fx) tl (by norm_num [-abs_nonneg] at *; linarith) (by rw [hx]; linarith)
  generalize asif_df_mul_f t (fneg x) = m at *
  rw [real_neg] at a3
  obtain ⟨y, hy⟩ : ∃ y, y = dv t*(-real x) := ⟨_, rfl⟩
  rw [← hy] at a3 ⊢
  have Y : |real t.hi*(-real x)| ≤ (1 + 1/2^23)*|y| + 1/2^118 := by
    rw [hy, abs_mul, abs_mul, abs_neg, abs_of_nonneg x0]
    calc |real t.hi| * real x ≤ ((1 + 1/2^23)*|dv t| + 1/2^119)*real x := by gcongr
      _ = (1 + 1/2^23)*(|dv t| * real x) + 1/2^119*real x := by ring
      _ ≤ (1 + 1/2^23)*(|dv t| * real x) + 1/2^119*(5/4) := by gcongr
      _ ≤ _ := by norm_num
  have Y1 : |y| ≤ 5/2 := by
    rw [hy, abs_mul, abs_neg, abs_of_nonneg x0]
    calc |dv t| * real x ≤ 2*(5/4) := by gcongr
      _ = _ := by norm_num
  have y0 := abs_nonneg y
  have a3 : |dv m - y| ≤ 2.011/2^48*|y| + 1/2^129 := by norm_num [-abs_nonneg] at *; linarith
  have n1 := abs_near a3
  have M : |real m.hi| ≤ (1 + 1/2^22)*|y| + 1/2^128 := by
    have a := abs_sub (dv m) (real m.lo)
    rw [show dv m - real m.lo = real m.hi by unfold dv; ring] at a
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨b1, b2, b3, b4, -⟩ := mulf_slop a1 a2 fc (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by rw [rc, abs_of_nonneg (by positivity)]; linarith)
  generalize asif_df_mul_f m c = q at *
  rw [rc] at b3
  have c0 : (0:ℝ) < i + 1 := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = y*((i:ℝ)+1) := ⟨_, rfl⟩
  have az : |z| = |y| * ((i:ℝ)+1) := by rw [hz, abs_mul, abs_of_pos c0]
  have z0 := abs_nonneg z
  have Z1 : |z| ≤ 43 := by
    rw [az]
    calc |y| * ((i:ℝ)+1) ≤ 5/2*17 := by gcongr; linarith
      _ ≤ _ := by norm_num
  have b5 : |real m.hi*(i+1)| ≤ (1 + 1/2^22)*|z| + 1/2^123 := by
    rw [abs_mul, abs_of_pos c0, az]
    calc |real m.hi| * ((i:ℝ)+1) ≤ ((1 + 1/2^22)*|y| + 1/2^128)*(i+1) := by gcongr
      _ = (1 + 1/2^22)*(|y| * (i+1)) + 1/2^128*(i+1) := by ring
      _ ≤ (1 + 1/2^22)*(|y| * (i+1)) + 1/2^128*17 := by gcongr; linarith
      _ ≤ _ := by norm_num
  have a5 : |dv m*(i+1) - z| ≤ 2.011/2^48*|z| + 1/2^124 := by
    rw [hz, ← sub_mul, abs_mul, abs_of_pos c0, ← hz, az]
    calc |dv m - y| * ((i:ℝ)+1) ≤ (2.011/2^48*|y| + 1/2^129)*(i+1) := by gcongr
      _ = 2.011/2^48*(|y| * (i+1)) + 1/2^129*(i+1) := by ring
      _ ≤ 2.011/2^48*(|y| * (i+1)) + 1/2^129*17 := by gcongr; linarith
      _ ≤ _ := by norm_num
  have q1 : |dv q - z| ≤ 4.03/2^48*|z| + 1/2^122 := by
    have a := abs_add_le (dv q - dv m*(i+1)) (dv m*(i+1) - z)
    rw [sub_add_sub_cancel] at a
    norm_num [-abs_nonneg] at *; linarith
  have n2 := abs_near q1
  have q2 : |real q.hi| ≤ (1 + 1/2^22)*|z| + 1/2^120 := by
    have a := abs_sub (dv q) (real q.lo)
    rw [show dv q - real q.lo = real q.hi by unfold dv; ring] at a
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨r1, r2, r3, r4⟩ := div_slop (κ := ((i:ℝ)+2)^2) b1 b2 fK rK zero_word.1 zero_word.2 (by nlinarith) (by nlinarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_div q ⟨K, 0x00000000#32⟩ = v at *
  refine ⟨r1, r2, r3, ?_⟩
  rw [← hz]
  have a := abs_add_le (((i:ℝ)+2)^2*dv v - dv q) (dv q - z)
  rw [sub_add_sub_cancel] at a
  clear hz az hy Y rc rK vc vK b3 b5 a5 a3
  norm_num [-abs_nonneg] at *; linarith

/-- The state after `n` passes. -/
structure State (X : ℝ) (n : ℕ) (s : DF × DF) : Prop where
  t1 : finite s.1.hi
  t2 : finite s.1.lo
  tl : |real s.1.lo| ≤ 1/2^24*|real s.1.hi| + 1/2^120
  te : |dv s.1 - tm n X| ≤ 15*n/2^48*|tm n X| + 1/2^90
  so : Ok s.2
  se : |dv s.2 - pt n X| ≤ (3.01*n + 16*(0.67 - (0.46*n + 0.67)*(5/16)^n))/2^48*X + n/2^89

set_option maxHeartbeats 2000000 in
theorem state_step {x : W} {n : ℕ} {s : DF × DF} (hn : n < 17) (fx : finite x) (x0 : 1/2^26 ≤ real x) (x1 : real x ≤ 5/4)
    (S : State (real x) n s) : State (real x) (n+1) (pass x n s) := by
  obtain ⟨t, u⟩ := s
  obtain ⟨t1, t2, tl, te, so, se⟩ := S
  dsimp only at t1 t2 tl te so se
  have X0 : 0 ≤ real x := le_trans (by positivity) x0
  have small := tm_small X0 x1 n
  have small' := tm_small X0 x1 (n+1)
  have R0 : (0:ℝ) ≤ (5/16)^n := by positivity
  have R1 : ((5:ℝ)/16)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have n1 : (n:ℝ) ≤ 16 := by exact_mod_cast (show n ≤ 16 by omega)
  have T0 : |tm n (real x)| ≤ 5/4 := small.trans (by
    calc real x*(5/16)^n ≤ 5/4*1 := by gcongr
      _ = _ := by norm_num)
  have tn : |tm (n+1) (real x)| ≤ 5/16*real x := small'.trans (by
    rw [pow_succ]
    calc real x*((5/16)^n*(5/16)) ≤ real x*(1*(5/16)) := by gcongr
      _ = _ := by ring)
  have E0 := abs_nonneg (tm n (real x))
  have E1' := abs_nonneg (tm (n+1) (real x))
  have cn : 15*(n:ℝ)/2^48 ≤ 1/2^40 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have rough : |dv t - tm n (real x)| ≤ 1/2^40*|tm n (real x)| + 1/2^90 := te.trans (by gcongr)
  have near := abs_near rough
  obtain ⟨a1, a2, a3, a4⟩ := term_step (s := u) hn fx X0 x1 t1 t2 tl (by norm_num [-abs_nonneg] at *; linarith)
  have second : (pass x n (t, u)).2 = asif_df_add u (pass x n (t, u)).1 := rfl
  -- the term
  have κ0 : (0:ℝ) < (n+2)^2 := by positivity
  have tt : ((n:ℝ)+2)^2*tm (n+1) (real x) = tm n (real x)*(-real x)*(n+1) := by rw [tm]; field_simp
  have te' : |dv (pass x n (t, u)).1 - tm (n+1) (real x)| ≤ 15*(n+1 : ℕ)/2^48*|tm (n+1) (real x)| + 1/2^90 := by
    refine le_of_mul_le_mul_left ?_ κ0
    have e : ((n:ℝ)+2)^2*|dv (pass x n (t, u)).1 - tm (n+1) (real x)| =
        |(((n:ℝ)+2)^2*dv (pass x n (t, u)).1 - dv t*(-real x)*(n+1)) + (dv t - tm n (real x))*(-real x)*(n+1)| := by
      rw [show (((n:ℝ)+2)^2*dv (pass x n (t, u)).1 - dv t*(-real x)*(n+1)) + (dv t - tm n (real x))*(-real x)*(n+1) =
        ((n:ℝ)+2)^2*(dv (pass x n (t, u)).1 - tm (n+1) (real x)) by rw [mul_sub, tt]; ring, abs_mul, abs_of_pos κ0]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    obtain ⟨m, hm⟩ : ∃ m, m = real x*((n:ℝ)+1) := ⟨_, rfl⟩
    have m0 : 0 ≤ m := by rw [hm]; positivity
    have m1 : m ≤ 5/16*(n+2)^2 := by
      rw [hm]
      calc real x*((n:ℝ)+1) ≤ 5/4*(n+1) := by gcongr
        _ ≤ _ := by nlinarith
    have at' : ((n:ℝ)+2)^2*|tm (n+1) (real x)| = |tm n (real x)| * m := by
      rw [← abs_of_pos κ0, ← abs_mul, tt, mul_assoc, abs_mul, hm,
        show -real x*((n:ℝ)+1) = -(real x*(n+1)) by ring, abs_neg, abs_of_nonneg (show 0 ≤ real x*((n:ℝ)+1) by positivity)]
    have am (u : ℝ) : |u*(-real x)*((n:ℝ)+1)| = |u| * m := by
      rw [show u*(-real x)*((n:ℝ)+1) = -(u*m) by rw [hm]; ring, abs_neg, abs_mul, abs_of_nonneg m0]
    rw [am] at a4 ⊢
    have b1 := mul_le_mul_of_nonneg_right te m0
    have b2 := mul_le_mul_of_nonneg_right near m0
    have κ4 : (4:ℝ) ≤ (n+2)^2 := by nlinarith
    push_cast
    rw [show ((n:ℝ)+2)^2*(15*(n+1)/2^48*|tm (n+1) (real x)| + 1/2^90) =
      15*(n+1)/2^48*(((n:ℝ)+2)^2*|tm (n+1) (real x)|) + 1/2^90*(n+2)^2 by ring, at']
    have P0 := mul_nonneg E0 m0
    rw [show (15*(n:ℝ)/2^48*|tm n (real x)| + 1/2^90)*m = n*(15/2^48*(|tm n (real x)| * m)) + 1/2^90*m by ring] at b1
    rw [show (|tm n (real x)| + (1/2^40*|tm n (real x)| + 1/2^90))*m = (1 + 1/2^40)*(|tm n (real x)| * m) + 1/2^90*m by ring] at b2
    rw [show 15*((n:ℝ)+1)/2^48*(|tm n (real x)| * m) = n*(15/2^48*(|tm n (real x)| * m)) + 15/2^48*(|tm n (real x)| * m) by ring]
    generalize |tm n (real x)| * m = P at *
    generalize (n:ℝ)*(15/2^48*P) = Q at *
    clear at' am e tt a1 a2 a3 te rough near small small' second se
    norm_num [-abs_nonneg] at *; linarith
  -- the sum
  obtain ⟨⟨-, -⟩, p1, p2⟩ := pt_range X0 x1 n
  obtain ⟨⟨p3, p4⟩, -⟩ := pt_range X0 x1 n
  have next : pt (n+1) (real x) = pt n (real x) + tm (n+1) (real x) := rfl
  have cn' : 15*((n+1 : ℕ) : ℝ)/2^48 ≤ 1/2^40 := by
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have rough' : |dv (pass x n (t, u)).1 - tm (n+1) (real x)| ≤ 1/2^40*|tm (n+1) (real x)| + 1/2^90 := te'.trans (by gcongr)
  have near' := abs_near rough'
  rw [show pass x n (t, u) = ((pass x n (t, u)).1, asif_df_add u (pass x n (t, u)).1) from rfl]
  generalize (pass x n (t, u)).1 = v at *
  have vh : |real v.hi| ≤ (1 + 1/2^22)*|tm (n+1) (real x)| + 1/2^89 := by
    have a := abs_sub (dv v) (real v.lo)
    rw [show dv v - real v.lo = real v.hi by unfold dv; ring] at a
    norm_num [-abs_nonneg] at *; linarith
  have pot : 0 ≤ (0.46*(n:ℝ) + 0.67)*(5/16)^n := by positivity
  have se1 : |dv u - pt n (real x)| ≤ 1/2^42*real x := by
    refine se.trans ?_
    have c : (3.01*(n:ℝ) + 16*(0.67 - (0.46*n + 0.67)*(5/16)^n))/2^48 ≤ 60/2^48 := by gcongr; linarith
    have d := mul_le_mul_of_nonneg_right c X0
    have g : (n:ℝ)/2^89 ≤ 16/2^89 := by gcongr
    norm_num at d g x0 ⊢; linarith
  obtain ⟨u1, u2, u3⟩ := LambertW.top_of so
  have us := so.small
  have w := abs_le.mp se1
  have ub : |dv u| ≤ (1 + 1/2^42)*real x := by rw [abs_le]; constructor <;> linarith [w.1, w.2]
  have uh : |real u.hi| ≤ (1 + 1/2^22)*real x := by norm_num [-abs_nonneg] at *; linarith
  have L : |real u.lo| + |real v.lo| ≤ 1/2^24*((1 + 1/2^21)*real x + (1 + 1/2^22)*|tm (n+1) (real x)|) := by
    norm_num [-abs_nonneg] at *; linarith
  have sum : real u.hi + real v.hi = pt (n+1) (real x) + (dv u - pt n (real x)) + (dv v - tm (n+1) (real x)) - (real u.lo + real v.lo) := by
    rw [next]; unfold dv; ring
  have ab := abs_add_le (real u.lo) (real v.lo)
  have h1 := abs_le.mp (ab.trans L)
  have h2 := abs_le.mp rough'
  have hi : real u.hi + real v.hi ≤ (1 + 1/2^20)*real x := by
    rw [sum]; norm_num [-abs_nonneg] at *; linarith [h1.1, h1.2, h2.1, h2.2, w.1, w.2]
  have lo : 1/2*real x ≤ real u.hi + real v.hi := by
    rw [sum]; norm_num [-abs_nonneg] at *; linarith [h1.1, h1.2, h2.1, h2.2, w.1, w.2]
  have H : |real u.hi + real v.hi| ≤ (1 + 1/2^20)*real x := by rw [abs_of_nonneg (by linarith)]; exact hi
  obtain ⟨o, e⟩ := Asin.df_add_real so.hi so.lo a1 a2 L
    (by rw [abs_of_nonneg (show 0 ≤ real u.hi + real v.hi by linarith)]; norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨a1, a2, a3, te', o, ?_⟩
  dsimp only
  have total : dv (asif_df_add u v) - pt (n+1) (real x) = (dv (asif_df_add u v) - (dv u + dv v)) + (dv u - pt n (real x)) +
      (dv v - tm (n+1) (real x)) := by rw [next]; ring
  rw [total]
  have g1 := abs_add_le ((dv (asif_df_add u v) - (dv u + dv v)) + (dv u - pt n (real x))) (dv v - tm (n+1) (real x))
  have g2 := abs_add_le (dv (asif_df_add u v) - (dv u + dv v)) (dv u - pt n (real x))
  have e : |dv (asif_df_add u v) - (dv u + dv v)| ≤ 3.004/2^48*real x + 1.002/2^48*|tm (n+1) (real x)| := by
    norm_num [-abs_nonneg] at *; linarith
  -- the potential pays for the term
  have pay : (1.002 + 15*((n:ℝ)+1))*|tm (n+1) (real x)| ≤
      16*((0.46*(n:ℝ) + 0.67)*(5/16)^n - (0.46*((n:ℝ)+1) + 0.67)*(5/16)^(n+1))*real x := by
    calc (1.002 + 15*((n:ℝ)+1))*|tm (n+1) (real x)| ≤ (1.002 + 15*((n:ℝ)+1))*(real x*(5/16)^(n+1)) := by gcongr
      _ = (1.002 + 15*((n:ℝ)+1))*(5/16)*(real x*(5/16)^n) := by rw [pow_succ]; ring
      _ ≤ 16*((0.46*(n:ℝ) + 0.67) - (0.46*((n:ℝ)+1) + 0.67)*(5/16))*(real x*(5/16)^n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        norm_num; linarith
      _ = _ := by rw [pow_succ]; ring
  push_cast at te' ⊢
  have f1 : (3.01*((n:ℝ)+1) + 16*(0.67 - (0.46*((n:ℝ)+1) + 0.67)*(5/16)^(n+1)))/2^48*real x + ((n:ℝ)+1)/2^89 =
      ((3.01*(n:ℝ) + 16*(0.67 - (0.46*n + 0.67)*(5/16)^n))/2^48*real x + (n:ℝ)/2^89) + 3.01/2^48*real x +
      (16*((0.46*(n:ℝ) + 0.67)*(5/16)^n - (0.46*((n:ℝ)+1) + 0.67)*(5/16)^(n+1))*real x)/2^48 + 1/2^89 := by ring
  have f2 : 15*((n:ℝ)+1)/2^48*|tm (n+1) (real x)| + 1.002/2^48*|tm (n+1) (real x)| =
      ((1.002 + 15*((n:ℝ)+1))*|tm (n+1) (real x)|)/2^48 := by ring
  have f3 := div_le_div_of_nonneg_right pay (show (0:ℝ) ≤ 2^48 by positivity)
  rw [f1]
  have f4 : 3.004/2^48*real x ≤ 3.01/2^48*real x := by gcongr; norm_num
  have f5 : (1:ℝ)/2^90 ≤ 1/2^89 := by norm_num
  linarith

theorem loop_state {x : W} (fx : finite x) (x0 : 1/2^26 ≤ real x) (x1 : real x ≤ 5/4) (n : ℕ) (hn : n ≤ 17) :
    State (real x) n (loop (pass x) n (⟨x, 0x00000000#32⟩, ⟨x, 0x00000000#32⟩)) := by
  induction n with
  | zero =>
    obtain ⟨fz, rz⟩ := zero_word
    have d : dv ⟨x, 0x00000000#32⟩ = real x := by unfold dv; dsimp only; rw [rz, add_zero]
    have o : Ok ⟨x, 0x00000000#32⟩ := ⟨fx, fz, by dsimp only; rw [rz, abs_zero]; positivity⟩
    refine ⟨fx, fz, ?_, ?_, o, ?_⟩
    · change |real 0x00000000#32| ≤ _
      rw [rz, abs_zero]; positivity
    · change |dv ⟨x, 0x00000000#32⟩ - real x| ≤ _
      rw [d, _root_.sub_self, abs_zero]; positivity
    · change |dv ⟨x, 0x00000000#32⟩ - real x| ≤ _
      rw [d, _root_.sub_self, abs_zero]; norm_num
  | succ n ih => exact state_step (by omega) fx x0 x1 (ih (by omega))

/-! ### The sum of all parts -/

theorem flt_nat {a b : W} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) :
    flt a b = decide (a.toNat < b.toNat) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite b := by unfold finite; rw [F_sign, F_inf]; omega
  have s : value F.n a.toNat < value F.n b.toNat ↔ a.toNat < b.toNat := by
    constructor
    · intro h; by_contra c; exact absurd (value_le.mpr (Nat.not_lt.mp c)) (Nat.not_le.mpr h)
    · intro h; exact Nat.lt_of_le_of_ne (value_le.mpr h.le) fun e => absurd (value_le.mp e.ge) (Nat.not_le.mpr h)
  rw [AsIf.MathCore.flt_eq fa fb, AsIf.Log2.val_pos (lt_trans ha (by norm_num)),
    AsIf.Log2.val_pos (lt_trans hb (by norm_num))]
  simp only [Nat.cast_lt, s]

theorem gamma_words : (finite 0xbf13c468#32 ∧ finite 0x31e4127a#32) ∧ real 0xbf13c468#32 = -9684072/2^24 ∧
    real 0x31e4127a#32 = 14946938/2^51 := by
  have h : finite 0xbf13c468#32 ∧ finite 0x31e4127a#32 := by unfold finite; decide
  have a : val 0xbf13c468#32 = -9684072*2^125 := by decide +kernel
  have b : val 0x31e4127a#32 = 14946938*2^98 := by decide +kernel
  refine ⟨h, ?_, ?_⟩ <;> unfold real
  · rw [a]; push_cast; norm_num
  · rw [b]; push_cast; norm_num

/-- The last addition. -/
theorem close_sum {B S : DF} {D X P β : ℝ} (b1 : finite B.hi) (b2 : finite B.lo) (so : Ok S) (bl : |real B.lo| ≤ 1/2^24*β)
    (β1 : β ≤ 100) (b : |dv B - D| ≤ 1/2^38) (s : |dv S - P| ≤ 1/2^38) (X0 : 1/2^26 ≤ X) (X1 : X ≤ 5/4) (P0 : 0 ≤ P)
    (P1 : P ≤ X) (low : 0.137 ≤ D + P) (high : D ≤ 100) :
    Ok (asif_df_add B S) ∧ |dv (asif_df_add B S) - (dv B + dv S)| ≤ 1/2^48*(2.01*(D+P) + 1.01*β + 1.01*X + 0.01) := by
  obtain ⟨s1, s2, s3⟩ := LambertW.top_of so
  have sl := so.small
  have n := abs_near s
  rw [abs_of_nonneg P0] at n
  have β0 : 0 ≤ β := by have := (abs_nonneg _).trans bl; linarith
  have L : |real B.lo| + |real S.lo| ≤ 1/2^24*(β + 1.001*X) := by norm_num [-abs_nonneg] at *; linarith
  have w := abs_le.mp ((abs_add_le (real B.lo) (real S.lo)).trans L)
  have b' := abs_le.mp b
  have s' := abs_le.mp s
  have e : real B.hi + real S.hi = (D + P) + (dv B - D) + (dv S - P) - (real B.lo + real S.lo) := by unfold dv; ring
  have hi : real B.hi + real S.hi ≤ D + P + 1/2^15 := by
    rw [e]; norm_num [-abs_nonneg, -abs_pos] at *; linarith [w.1, w.2, b'.1, b'.2, s'.1, s'.2]
  have lo : 0.13 ≤ real B.hi + real S.hi := by
    rw [e]; norm_num [-abs_nonneg, -abs_pos] at *; linarith [w.1, w.2, b'.1, b'.2, s'.1, s'.2]
  have H : |real B.hi + real S.hi| = real B.hi + real S.hi := abs_of_nonneg (by linarith)
  have big : |real B.hi| + |real S.hi| ≤ 2^90 := by
    have a := abs_sub (dv B) (real B.lo)
    rw [show dv B - real B.lo = real B.hi by unfold dv; ring] at a
    have c := abs_near b
    have d : |D| ≤ 100 := by rw [abs_le]; constructor <;> linarith
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨o, d⟩ := Asin.df_add_real b1 b2 so.hi so.lo L (by rw [H]; norm_num [-abs_nonneg, -abs_pos] at *; linarith) big
  rw [H] at d
  refine ⟨o, d.trans ?_⟩
  norm_num [-abs_nonneg, -abs_pos] at *; linarith

/-- A positive word below `5/4` has a logarithm of at most `2^8` in size. -/
theorem le_log_bound {x : W} {ℓ : ℝ} (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) (r0 : 0 < real x)
    (r1 : real x ≤ 5/4)
    (hℓ : ℓ = log (real x)) : |ℓ| ≤ 2^8 := by
  -- a word is at least 2^-149
  have low : 1/2^149 ≤ real x := by
    have v := AsIf.Log2.val_pos (x := x) (by omega)
    have : 1 ≤ value F.n x.toNat := by
      have := (value_le (i := 1) (j := x.toNat)).mpr x0
      rwa [value_low (by omega)] at this
    unfold real; rw [v]
    have : (1:ℝ) ≤ value F.n x.toNat := by exact_mod_cast this
    push_cast; gcongr
  have a : -(149*log 2) ≤ ℓ := by
    rw [hℓ, show -(149*log 2) = log (1/2^149) by rw [one_div, Real.log_inv, Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) low
  have b := Real.log_le_sub_one_of_pos r0
  have c := log_two_lt_d9
  rw [abs_le]; constructor
  · norm_num [-abs_nonneg, -abs_pos] at *; linarith
  · rw [hℓ]; linarith

set_option maxHeartbeats 2000000 in
/-- The inputs of `le_near` below `2^-26`: one last addition of `x` to the base `B`, near
`D = -γ - log x`. -/
theorem le_tiny {x : W} {B : DF} {D ℓ : ℝ} (fx : finite x) (r0 : 0 < real x) (r1 : real x ≤ 5/4)
    (tiny : real x < 1/2^26) (hℓ : ℓ = log (real x)) (ℓb : |ℓ| ≤ 2^8)
    (better : real x ≤ 1/2 → Ok B ∧ D = |ℓ| - (9684072/2^24 - 14946938/2^51) ∧ 0.693 ≤ |ℓ|)
    (b1 : |dv B - D| ≤ 1/2^48*(6.01*|D| + 10.32*|ℓ| + 8.08))
    (b2 : real x ≤ 1/2 → |dv B - D| ≤ 1/2^48*(2.01*|D| + 8.32*|ℓ| + 7.57))
    (s1 : |E1 (real x) - (D + pt 17 (real x))| ≤ 0.41/2^48) :
    Ok (asif_df_add_f B x) ∧ |dv (asif_df_add_f B x) - E1 (real x)| ≤ (22.5*|ℓ| + 15.6 + 65*real x)/2^48 ∧
    (real x ≤ 1/2 → |dv (asif_df_add_f B x) - E1 (real x)| ≤ (13.4*|ℓ| + 5.3 + 65*real x)/2^48) := by
  have ℓ0 := abs_nonneg ℓ
  have Dn := abs_nonneg D
  have nB := abs_near b1
  have half : real x ≤ 1/2 := tiny.le.trans (by norm_num)
  obtain ⟨o, d, -⟩ := better half
  have ℓl : 18 ≤ |ℓ| := by
    have := Real.log_le_log r0 tiny.le
    rw [one_div, Real.log_inv, Real.log_pow, ← hℓ] at this
    have := log_two_gt_d9
    have a : ℓ ≤ -18 := by push_cast at *; linarith
    rw [abs_of_neg (by linarith)]; linarith
  have D1 : |D| = D := abs_of_pos (by rw [d]; norm_num; linarith)
  have Dl : 17.42 ≤ |D| := by rw [D1, d]; norm_num; linarith
  have Dv : |D| ≤ |ℓ| - 0.577 := by
    rw [D1, d]; linarith [show (0.577:ℝ) ≤ 9684072/2^24 - 14946938/2^51 by norm_num]
  have Dw : |ℓ| ≤ |D| + 0.578 := by
    rw [D1, d]; linarith [show (9684072:ℝ)/2^24 - 14946938/2^51 ≤ 0.578 by norm_num]
  obtain ⟨t1, t2, t3⟩ := LambertW.top_of o
  have os := o.small
  have hB : 17.41 ≤ |real B.hi| := by
    have := abs_near (x := D) (y := dv B) (le_of_eq_of_le (abs_sub_comm _ _) b1)
    norm_num [-abs_nonneg] at *; linarith
  have ax : |real x| = real x := abs_of_pos r0
  obtain ⟨c1, c2, c3, c4, c5⟩ := addf_slop o.hi o.lo fx (by have := abs_nonneg (real B.hi); norm_num [-abs_nonneg] at *; linarith)
    (by rw [ax]; norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  have ok : Ok (asif_df_add_f B x) := by
    have := (Softsign.addf_real o.hi o.lo (os.trans (by gcongr <;> norm_num)) fx
      (by rw [ax]; norm_num [-abs_nonneg] at *; linarith) (by
        have := abs_sub_abs_le_abs_sub (real B.hi) (-real x)
        rw [abs_neg, sub_neg_eq_add, ax] at this
        norm_num [-abs_nonneg] at *; linarith)).1
    exact this
  have p : |pt 17 (real x) - real x| ≤ 0.02/2^48 := by
    obtain ⟨⟨p1, p2⟩, -⟩ := pt_low r0.le r1 17
    have q : real x*real x ≤ 1/2^26*(1/2^26) := mul_le_mul tiny.le tiny.le r0.le (by positivity)
    rw [abs_le]; constructor
    · norm_num [-abs_nonneg, -abs_pos] at *; linarith
    · norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have e : dv (asif_df_add_f B x) - E1 (real x) = (dv (asif_df_add_f B x) - (dv B + real x)) + (dv B - D) -
      (pt 17 (real x) - real x) - (E1 (real x) - (D + pt 17 (real x))) := by ring
  have hb : |real B.hi| ≤ 1.001*|D| := by norm_num [-abs_nonneg] at *; linarith
  have b2 := b2 half
  have total : |dv (asif_df_add_f B x) - E1 (real x)| ≤ (13.4*|ℓ| + 5.3 + 65*real x)/2^48 := by
    rw [e]
    have g1 := abs_sub ((dv (asif_df_add_f B x) - (dv B + real x)) + (dv B - D) - (pt 17 (real x) - real x)) (E1 (real x) - (D + pt 17 (real x)))
    have g2 := abs_sub ((dv (asif_df_add_f B x) - (dv B + real x)) + (dv B - D)) (pt 17 (real x) - real x)
    have g3 := abs_add_le (dv (asif_df_add_f B x) - (dv B + real x)) (dv B - D)
    clear e b1 better
    norm_num [-abs_nonneg] at *; linarith
  refine ⟨ok, total.trans ?_, fun _ => total⟩
  gcongr
  · norm_num
  · norm_num

set_option maxHeartbeats 2000000 in
/-- The inputs of `le_near` from `2^-26` to `5/4`: the base `B` plus the series. -/
theorem le_series {x : W} {B : DF} {D ℓ : ℝ} (fx : finite x) (r0 : 0 < real x) (r1 : real x ≤ 5/4)
    (X26 : 1/2^26 ≤ real x) (hℓ : ℓ = log (real x)) (Db : |D| ≤ 0.5773 + |ℓ|)
    (better : real x ≤ 1/2 → Ok B ∧ D = |ℓ| - (9684072/2^24 - 14946938/2^51) ∧ 0.693 ≤ |ℓ|)
    (a1 : finite B.hi) (a2 : finite B.lo) (a4 : |real B.lo| ≤ 1/2^24*(4.01*|D| + 1/2^10))
    (b1 : |dv B - D| ≤ 1/2^48*(6.01*|D| + 10.32*|ℓ| + 8.08))
    (b2 : real x ≤ 1/2 → |dv B - D| ≤ 1/2^48*(2.01*|D| + 8.32*|ℓ| + 7.57))
    (s1 : |E1 (real x) - (D + pt 17 (real x))| ≤ 0.41/2^48) :
    Ok (asif_df_add B (loop (pass x) 17 (⟨x, 0x00000000#32⟩, ⟨x, 0x00000000#32⟩)).2) ∧
    |dv (asif_df_add B (loop (pass x) 17 (⟨x, 0x00000000#32⟩, ⟨x, 0x00000000#32⟩)).2) - E1 (real x)| ≤
      (22.5*|ℓ| + 15.6 + 65*real x)/2^48 ∧
    (real x ≤ 1/2 → |dv (asif_df_add B (loop (pass x) 17 (⟨x, 0x00000000#32⟩, ⟨x, 0x00000000#32⟩)).2) -
      E1 (real x)| ≤ (13.4*|ℓ| + 5.3 + 65*real x)/2^48) := by
  have ℓ0 := abs_nonneg ℓ
  have Dn := abs_nonneg D
  have St := loop_state fx X26 r1 17 (by norm_num)
  generalize (loop (pass x) 17 (⟨x, 0x00000000#32⟩, ⟨x, 0x00000000#32⟩)) = Z at *
  obtain ⟨-, -, -, -, so, se⟩ := St
  have se : |dv Z.2 - pt 17 (real x)| ≤ 61.92/2^48*real x + 1/2^84 := by
    refine se.trans ?_
    have c : (3.01*((17:ℕ):ℝ) + 16*(0.67 - (0.46*((17:ℕ):ℝ) + 0.67)*(5/16)^17))/2^48 ≤ 61.92/2^48 := by norm_num
    have := mul_le_mul_of_nonneg_right c r0.le
    have g : ((17:ℕ):ℝ)/2^89 ≤ 1/2^84 := by norm_num
    linarith
  obtain ⟨⟨p1, p2⟩, -⟩ := pt_range r0.le r1 17
  have lowE := E1_low r0 r1
  have ℓs : |ℓ| ≤ 18.03 := by
    have a := Real.log_le_log (by positivity) X26
    rw [one_div, Real.log_inv, Real.log_pow, ← hℓ] at a
    have b := Real.log_le_sub_one_of_pos r0
    rw [← hℓ] at b
    have c := log_two_lt_d9
    rw [abs_le]; push_cast at a
    constructor <;> linarith
  have s1' := abs_le.mp s1
  have low : 0.137 ≤ D + pt 17 (real x) := by norm_num at s1' ⊢; linarith [s1'.1, s1'.2]
  have Dle := le_abs_self D
  have e : dv (asif_df_add B Z.2) - E1 (real x) = (dv (asif_df_add B Z.2) - (dv B + dv Z.2)) + (dv B - D) +
      (dv Z.2 - pt 17 (real x)) - (E1 (real x) - (D + pt 17 (real x))) := by ring
  have g1 := abs_sub ((dv (asif_df_add B Z.2) - (dv B + dv Z.2)) + (dv B - D) + (dv Z.2 - pt 17 (real x))) (E1 (real x) - (D + pt 17 (real x)))
  have g2 := abs_add_le ((dv (asif_df_add B Z.2) - (dv B + dv Z.2)) + (dv B - D)) (dv Z.2 - pt 17 (real x))
  have g3 := abs_add_le (dv (asif_df_add B Z.2) - (dv B + dv Z.2)) (dv B - D)
  rw [← e] at g1
  have near : |dv B - D| ≤ 1/2^38 := b1.trans (by norm_num [-abs_nonneg] at *; linarith)
  have near' : |dv Z.2 - pt 17 (real x)| ≤ 1/2^38 := se.trans (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  obtain ⟨o, d⟩ := close_sum a1 a2 so a4 (by norm_num [-abs_nonneg] at *; linarith) near near' X26 r1 (by linarith) p2 low
    (by linarith)
  refine ⟨o, ?_, fun half => ?_⟩
  · clear better b2 a4 near near' e s1' lowE
    norm_num [-abs_nonneg] at *; linarith
  · obtain ⟨ob, dD, -⟩ := better half
    have D1 : |D| = D := by
      apply abs_of_pos
      have := (better half).2.2
      rw [dD]; norm_num; linarith
    have b2 := b2 half
    obtain ⟨t1, t2, t3⟩ := LambertW.top_of ob
    have bl : |real B.lo| ≤ 1/2^24*(1.0001*|D| + 1/2^10) := by
      have := ob.small
      have := abs_near near
      norm_num [-abs_nonneg] at *; linarith
    obtain ⟨-, d⟩ := close_sum a1 a2 so bl (by norm_num [-abs_nonneg] at *; linarith) near near' X26 r1 (by linarith) p2 low
      (by linarith)
    have Dv : |D| ≤ |ℓ| - 0.577 := by
      rw [D1, dD]; linarith [show (0.577:ℝ) ≤ 9684072/2^24 - 14946938/2^51 by norm_num]
    clear better b1 a4 near near' e s1' lowE
    norm_num [-abs_nonneg] at *; linarith

set_option maxHeartbeats 4000000 in
/-- **`asif_e1_le_df` for `0 < x ≤ 5/4`.** -/
theorem le_near {x : W} (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) (r0 : 0 < real x) (r1 : real x ≤ 5/4)
    (cut1 : x.toNat < 0x32800000 → real x < 1/2^26) (cut2 : ¬ x.toNat < 0x32800000 → 1/2^26 ≤ real x) :
    Ok (asif_e1_le_df x) ∧
    |dv (asif_e1_le_df x) - E1 (real x)| ≤ (22.5*|log (real x)| + 15.6 + 65*real x)/2^48 ∧
    (real x ≤ 1/2 → |dv (asif_e1_le_df x) - E1 (real x)| ≤ (13.4*|log (real x)| + 5.3 + 65*real x)/2^48) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  obtain ⟨l1, l2, l3, l4⟩ := log_near x0 x1
  have ser := series_near r0 r1
  have con := const_near
  obtain ⟨⟨fg, fg'⟩, rg, rg'⟩ := gamma_words
  have pos := pos r0
  rw [le_is]
  dsimp only
  generalize asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩ = K at *
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = log (real x) := ⟨_, rfl⟩
  rw [← hℓ] at l3 l4 ser ⊢
  have ℓ0 := abs_nonneg ℓ
  have ℓb := le_log_bound x0 x1 r0 r1 hℓ
  -- the base
  have dn : dv ⟨fneg K.hi, fneg K.lo⟩ = -dv K := by unfold dv; dsimp only; rw [real_neg, real_neg]; ring
  have dg : dv ⟨0xbf13c468#32, 0x31e4127a#32⟩ = -9684072/2^24 + 14946938/2^51 := by unfold dv; dsimp only; rw [rg, rg']
  have L : |real 0x31e4127a#32| + |real (fneg K.lo)| ≤ 1/2^24*((1 + 1/2^10)*|ℓ| + 1/4) := by
    rw [rg', real_neg, abs_neg, abs_of_pos (by norm_num)]
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = -9684072/2^24 + 14946938/2^51 - ℓ := ⟨_, rfl⟩
  have H : |real 0xbf13c468#32 + real (fneg K.hi) - D| ≤ 1/2^24*(1.01*|ℓ| + 0.3) := by
    have e : real 0xbf13c468#32 + real (fneg K.hi) - D = -(real 0x31e4127a#32 + real (fneg K.lo)) - (dv K - ℓ) := by
      rw [hD, ← dg, real_neg, real_neg]; unfold dv; dsimp only; ring
    rw [e]
    have a := abs_sub (-(real 0x31e4127a#32 + real (fneg K.lo))) (dv K - ℓ)
    rw [abs_neg] at a
    have b := abs_add_le (real 0x31e4127a#32) (real (fneg K.lo))
    norm_num [-abs_nonneg] at *; linarith
  have H1 := abs_near H
  have Dn := abs_nonneg D
  have Db : |D| ≤ 0.5773 + |ℓ| := by
    rw [hD]
    refine (abs_sub _ _).trans ?_
    norm_num [-abs_nonneg]
  have big : |real 0xbf13c468#32| + |real (fneg K.hi)| ≤ 2^60 := by
    have a := abs_sub (dv K) (real K.lo)
    rw [show dv K - real K.lo = real K.hi by unfold dv; ring] at a
    have b := abs_near l3
    rw [rg, real_neg, abs_neg]
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨a1, a2, a3, a4⟩ := add_any (r := ⟨0xbf13c468#32, 0x31e4127a#32⟩) (s := ⟨fneg K.hi, fneg K.lo⟩) fg fg'
    (finite_neg l1) (finite_neg l2) L big (by norm_num [-abs_nonneg] at *; linarith)
  have better (h : real x ≤ 1/2) : Ok (asif_df_add ⟨0xbf13c468#32, 0x31e4127a#32⟩ ⟨fneg K.hi, fneg K.lo⟩) ∧
      |dv (asif_df_add ⟨0xbf13c468#32, 0x31e4127a#32⟩ ⟨fneg K.hi, fneg K.lo⟩) - (dv ⟨0xbf13c468#32, 0x31e4127a#32⟩ +
        dv ⟨fneg K.hi, fneg K.lo⟩)| ≤ 1/2^48*(2.01*|D| + 1.01*|ℓ| + 0.26) ∧ D = |ℓ| - (9684072/2^24 - 14946938/2^51) ∧ 0.693 ≤ |ℓ| := by
    have a : ℓ ≤ -0.693 := by
      have := Real.log_le_log r0 h
      rw [one_div, Real.log_inv, ← hℓ] at this
      have := log_two_gt_d9
      linarith
    have b : |ℓ| = -ℓ := abs_of_neg (by linarith)
    have d : D = |ℓ| - (9684072/2^24 - 14946938/2^51) := by rw [hD, b]; ring
    have d1 : 0.1 ≤ D := by rw [d, b]; norm_num; linarith
    have d2 : |D| = D := abs_of_pos (by linarith)
    have lower : 0.9*D ≤ |real 0xbf13c468#32 + real (fneg K.hi)| := by
      have := abs_near (x := D) (y := real 0xbf13c468#32 + real (fneg K.hi)) (le_of_eq_of_le (abs_sub_comm _ _) H)
      rw [d2] at this
      norm_num [-abs_nonneg] at *; linarith
    obtain ⟨o, e⟩ := Asin.df_add_real (r := ⟨0xbf13c468#32, 0x31e4127a#32⟩) (s := ⟨fneg K.hi, fneg K.lo⟩) fg fg'
      (finite_neg l1) (finite_neg l2) L (by dsimp only; norm_num [-abs_nonneg] at *; linarith) (big.trans (by norm_num))
    refine ⟨o, e.trans ?_, d, by rw [b]; linarith⟩
    dsimp only
    norm_num [-abs_nonneg] at *; linarith
  rw [dn, dg] at a3 better
  dsimp only at a3 a4
  have a3 : |dv (asif_df_add ⟨0xbf13c468#32, 0x31e4127a#32⟩ ⟨fneg K.hi, fneg K.lo⟩) - (-9684072/2^24 + 14946938/2^51 + -dv K)| ≤
      1/2^48*(6.01*|D| + 3.01*|ℓ| + 0.77) := by norm_num [-abs_nonneg] at *; linarith
  have a4 : |real (asif_df_add ⟨0xbf13c468#32, 0x31e4127a#32⟩ ⟨fneg K.hi, fneg K.lo⟩).lo| ≤ 1/2^24*(4.01*|D| + 1/2^10) := by
    norm_num [-abs_nonneg] at *; linarith
  generalize asif_df_add ⟨0xbf13c468#32, 0x31e4127a#32⟩ ⟨fneg K.hi, fneg K.lo⟩ = B at *
  -- the base against `D`
  have b1 : |dv B - D| ≤ 1/2^48*(6.01*|D| + 10.32*|ℓ| + 8.08) := by
    have e : dv B - D = (dv B - (-9684072/2^24 + 14946938/2^51 + -dv K)) - (dv K - ℓ) := by rw [hD]; ring
    rw [e]
    have := abs_sub (dv B - (-9684072/2^24 + 14946938/2^51 + -dv K)) (dv K - ℓ)
    norm_num [-abs_nonneg] at *; linarith
  have b2 (h : real x ≤ 1/2) : |dv B - D| ≤ 1/2^48*(2.01*|D| + 8.32*|ℓ| + 7.57) := by
    have e : dv B - D = (dv B - (-9684072/2^24 + 14946938/2^51 + -dv K)) - (dv K - ℓ) := by rw [hD]; ring
    rw [e]
    have := abs_sub (dv B - (-9684072/2^24 + 14946938/2^51 + -dv K)) (dv K - ℓ)
    have := (better h).2.1
    norm_num [-abs_nonneg] at *; linarith
  -- the series
  have s1 : |E1 (real x) - (D + pt 17 (real x))| ≤ 0.41/2^48 := by
    have e : E1 (real x) - (D + pt 17 (real x)) = (E1 (real x) - (c0 - ℓ + pt 17 (real x))) + (c0 - (-9684072/2^24 + 14946938/2^51)) := by
      rw [hD]; ring
    rw [e]
    have := abs_add_le (E1 (real x) - (c0 - ℓ + pt 17 (real x))) (c0 - (-9684072/2^24 + 14946938/2^51))
    norm_num [-abs_nonneg] at *; linarith
  have better' (h : real x ≤ 1/2) : Ok B ∧ D = |ℓ| - (9684072/2^24 - 14946938/2^51) ∧ 0.693 ≤ |ℓ| :=
    ⟨(better h).1, (better h).2.2⟩
  by_cases small : x.toNat < 0x32800000
  · have fl : flt x 0x32800000#32 = true := by
      rw [flt_nat (by omega) (by decide), decide_eq_true_eq]; exact small
    rw [fl, Bool.cond_true]
    exact le_tiny fx r0 r1 (cut1 small) hℓ ℓb better' b1 b2 s1
  · have fl : flt x 0x32800000#32 = false := by
      rw [flt_nat (by omega) (by decide), decide_eq_false_iff_not]; exact small
    rw [fl, Bool.cond_false]
    exact le_series fx r0 r1 (cut2 small) hℓ Db better' a1 a2 a4 b1 b2 s1

end AsIfReal.E1
