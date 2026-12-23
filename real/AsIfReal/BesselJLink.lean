import AsIfReal.BesselJRound
import AsIfReal.BesselJWave
import AsIf.MathCore.BesselJTable

/-! The table of the sweeps against the tables of the C code and the exact amplitudes. -/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.Poly AsIf.BesselI AsIf.BesselJ Softsign AsIfReal.Erf AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Lists -/

theorem evens_ev (u : ℝ) : ∀ (ds : List ℤ) (i : ℕ), evens (fun j => u^j) ds i = u^i*ev (evl ds) (u^2)/2^80
  | [], i => by simp [evens, evl, ev]
  | [d], i => by simp only [evens, evl, ev]; ring
  | d::_::ds, i => by simp only [evens, evl, ev, evens_ev u ds (i+2)]; ring

theorem odds_ev (u : ℝ) : ∀ (ds : List ℤ) (i : ℕ), odds (fun j => u^j) ds i = u^(i+1)*ev (odl ds) (u^2)/2^80
  | [], i => by simp [odds, odl, ev]
  | [d], i => by simp [odds, odl, ev]
  | _::d::ds, i => by simp only [odds, odl, ev, odds_ev u ds (i+2)]; ring

theorem evl_take : ∀ (ds : List ℤ) (n : ℕ), evl (ds.take (2*n)) = (evl ds).take n
  | [], n => by simp [evl]
  | ds, 0 => by simp [evl]
  | [d], n+1 => by rw [show 2*(n+1) = 2*n+1+1 by ring]; simp [evl]
  | d::_::ds, n+1 => by
    rw [show 2*(n+1) = 2*n+1+1 by ring, List.take_succ_cons, List.take_succ_cons, evl, evl, List.take_succ_cons, evl_take ds n]

theorem odl_take : ∀ (ds : List ℤ) (n : ℕ), odl (ds.take (2*n)) = (odl ds).take n
  | [], n => by simp [odl]
  | ds, 0 => by simp [odl]
  | [d], n+1 => by rw [show 2*(n+1) = 2*n+1+1 by ring]; simp [odl]
  | _::d::ds, n+1 => by
    rw [show 2*(n+1) = 2*n+1+1 by ring, List.take_succ_cons, List.take_succ_cons, odl, odl, List.take_succ_cons, odl_take ds n]

theorem ev_split (y : ℝ) : ∀ (l : List ℤ) (n : ℕ), ev l y = ev (l.take n) y + y^n*ev (l.drop n) y
  | l, 0 => by simp [ev]
  | [], n+1 => by simp [ev]
  | a::l, n+1 => by rw [List.take_succ_cons, List.drop_succ_cons, ev, ev, ev_split y l n]; ring

theorem ev_small {y : ℝ} (hy : |y| ≤ 1) : ∀ l : List ℤ, |ev l y| ≤ ((l.map Int.natAbs).sum : ℕ)
  | [] => by simp [ev]
  | a::l => by
    rw [ev, List.map_cons, List.sum_cons]
    push_cast
    have h := ev_small hy l
    have m : |y*ev l y| ≤ ((l.map Int.natAbs).sum : ℕ) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans h
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) (by push_cast at m; exact m))
    exact abs_int a

/-! ### The exact amplitudes -/

theorem comp_ev (s : ℤ) (x : ℝ) : ∀ l : List ℤ, ev (comp s l) x*16 = 16^l.length*ev l (((x+s)/4)^2)
  | [] => by simp [comp, ev]
  | c::l => by
    have h := comp_ev s x l
    simp only [comp, ev_add, ev_times, ev, List.length_cons]
    push_cast
    linear_combination (s+x)*(s+x)*h

theorem ampOk_sound {s : ℤ} {p q ds : List ℤ} (h : ampOk s p q ds = true) (le : (evl ds).length = 12) (lo : (odl ds).length = 12)
    {x : ℝ} (_x0 : x ≠ 0) (hx : |32/x-s| ≤ 1) :
    |amp s p x - evens (fun j => (8/x)^j) ds 0| ≤ 1/2^53 ∧ |amp s q x - odds (fun j => (8/x)^j) ds 0| ≤ 1/2^53 := by
  simp only [ampOk, Bool.and_eq_true] at h
  have a := below_sound h.1 hx
  have b := below_sound h.2 hx
  have ce := comp_ev s (32/x-s) (evl ds)
  have co := comp_ev s (32/x-s) (odl ds)
  have u : (32/x-s+s)/4 = 8/x := by ring
  rw [u, le] at ce
  rw [u, lo] at co
  rw [ev_add, ev_scale, ev_scale] at a b
  rw [ev_times, show (s:ℝ) + (32/x-s) = 4*(8/x) by ring] at b
  rw [evens_ev, odds_ev, pow_zero, one_mul, zero_add, pow_one]
  unfold amp
  simp only [ev] at a b
  push_cast at a b
  generalize ev p (32/x-s) = P at *
  generalize ev q (32/x-s) = Q at *
  generalize ev (comp s (evl ds)) (32/x-s) = A at *
  generalize ev (comp s (odl ds)) (32/x-s) = B at *
  generalize ev (evl ds) ((8/x)^2) = E at *
  generalize ev (odl ds) ((8/x)^2) = O at *
  generalize 8/x = w at *
  have eA : A = 2^44*E := by norm_num [-abs_nonneg] at *; linarith
  have eB : B = 2^44*O := by norm_num [-abs_nonneg] at *; linarith
  rw [eA] at a
  rw [eB] at b
  constructor
  · rw [abs_le] at a ⊢; constructor <;> linarith [a.1, a.2]
  · rw [abs_le] at b ⊢; constructor <;> linarith [b.1, b.2]

theorem amps_near {pA qA pB qB ds : List ℤ} (hA : ampOk 3 pA qA ds = true) (hB : ampOk 1 pB qB ds = true) (le : (evl ds).length = 12)
    (lo : (odl ds).length = 12) {x : ℝ} (hx : 8 ≤ x) :
    |amps pA pB x - evens (fun j => (8/x)^j) ds 0| ≤ 1/2^53 ∧ |amps qA qB x - odds (fun j => (8/x)^j) ds 0| ≤ 1/2^53 := by
  have x0 : 0 < x := by linarith
  unfold amps
  by_cases c : x ≤ 16
  · rw [ite_eq_left c, ite_eq_left c]
    refine ampOk_sound hA le lo x0.ne' ?_
    have h1 : 32/x ≤ 4 := by rw [div_le_iff₀ x0]; linarith
    have h2 : 2 ≤ 32/x := by rw [le_div_iff₀ x0]; linarith
    rw [abs_le]; push_cast; constructor <;> linarith
  · rw [ite_eq_right c, ite_eq_right c]
    refine ampOk_sound hB le lo x0.ne' ?_
    have h1 : 32/x ≤ 2 := by rw [div_le_iff₀ x0]; linarith [not_le.mp c]
    have h2 : 0 ≤ 32/x := by positivity
    rw [abs_le]; push_cast; constructor <;> linarith

/-! ### The tables of the C code -/

theorem dsOk_sound {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : ∀ (P Q : List DF) (ds : List ℤ), dsOk P Q ds = true →
    |Erf.poly P y - ev (evl ds) y/2^80| ≤ (P.length:ℝ)/2^80 ∧ |Erf.poly Q y - 8*ev (odl ds) y/2^80| ≤ 8*(Q.length:ℝ)/2^80 ∧
      (evl ds).length = P.length ∧ (odl ds).length = Q.length
  | [], [], [], _ => by simp [Erf.poly, evl, odl, ev]
  | p::P, q::Q, d::e::ds, h => by
    simp only [dsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2, i3, i4⟩ := dsOk_sound y0 y1 P Q ds h3
    have near {z w B : ℤ} {b : ℕ} (hB : B = b) (h : (z - w).natAbs ≤ b) : |(z:ℝ) - w| ≤ b := by
      rw [← Int.cast_sub, abs_int]; exact_mod_cast h
    have n1 : |(d:ℝ)*2^69 - (val p.hi + val p.lo)| ≤ 2^69 := by
      have := near (b := 2^69) (B := 2^69) (by norm_num) h1; exact_mod_cast this
    have n2 : |(e:ℝ)*2^72 - (val q.hi + val q.lo)| ≤ 2^72 := by
      have := near (b := 2^72) (B := 2^72) (by norm_num) h2; exact_mod_cast this
    have ym {t b : ℝ} (h : |t| ≤ b) : |y*t| ≤ b := by
      rw [abs_mul, abs_of_nonneg y0]; exact (mul_le_of_le_one_left (abs_nonneg _) y1).trans h
    refine ⟨?_, ?_, by simp [evl, i3], by simp [odl, i4]⟩
    · rw [Erf.poly, evl, ev, dv_val, List.length_cons]
      push_cast
      have a : |((val p.hi + val p.lo : ℝ)/2^149 - d/2^80)| ≤ 1/2^80 := by
        rw [show ((val p.hi + val p.lo : ℝ)/2^149 - d/2^80) = -((d:ℝ)*2^69 - (val p.hi + val p.lo))/2^149 by ring, abs_div, abs_neg,
          abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
        exact n1.trans (by norm_num)
      rw [show (val p.hi + val p.lo : ℝ)/2^149 + y*Erf.poly P y - (d + y*ev (evl ds) y)/2^80 =
        ((val p.hi + val p.lo : ℝ)/2^149 - d/2^80) + y*(Erf.poly P y - ev (evl ds) y/2^80) by ring]
      refine (abs_add_le _ _).trans ((add_le_add a (ym i1)).trans (le_of_eq (by ring)))
    · rw [Erf.poly, odl, ev, dv_val, List.length_cons]
      push_cast
      have a : |((val q.hi + val q.lo : ℝ)/2^149 - 8*e/2^80)| ≤ 8/2^80 := by
        rw [show ((val q.hi + val q.lo : ℝ)/2^149 - 8*e/2^80) = -((e:ℝ)*2^72 - (val q.hi + val q.lo))/2^149 by ring, abs_div, abs_neg,
          abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
        exact n2.trans (by norm_num)
      rw [show (val q.hi + val q.lo : ℝ)/2^149 + y*Erf.poly Q y - 8*(e + y*ev (odl ds) y)/2^80 =
        ((val q.hi + val q.lo : ℝ)/2^149 - 8*e/2^80) + y*(Erf.poly Q y - 8*ev (odl ds) y/2^80) by ring]
      refine (abs_add_le _ _).trans ((add_le_add a (ym i2)).trans (le_of_eq (by ring)))
  | [], _::_, _, h => by simp [dsOk] at h
  | _::_, [], _, h => by simp [dsOk] at h
  | [], [], _::_, h => by simp [dsOk] at h
  | _::_, _::_, [], h => by simp [dsOk] at h
  | _::_, _::_, [_], h => by simp [dsOk] at h

/-! ### All together -/

/-- The checks of a table. -/
structure DsOk (P Q : List DF) (c : BitVec 32) (ds pA qA pB qB : List ℤ) : Prop where
  code : (dsOk P Q ds && decide ((ds.getD 1 0*2^72 - val c).natAbs ≤ 2^99 ∧ (ds.getD 0 0 - 2^80).natAbs ≤ 2^27)) = true
  len : P.length = 12 ∧ Q.length = 12
  cuts : ∀ e < 54, cutOk ds e = true ∧ 1 ≤ cutLen e ∧ cutLen e ≤ 12
  ampA : ampOk 3 pA qA ds = true
  ampB : ampOk 1 pB qB ds = true

theorem dsOk0 : DsOk TP0 TQ0 (fneg 0x3e000000#32) ds0 p0A q0A p0B q0B :=
  ⟨ds_ok0, by decide +kernel, fun e he => ⟨(cuts_ok e he).1, (cuts_ok e he).2.2⟩, ampA0, ampB0⟩

theorem dsOk1 : DsOk TP1 TQ1 0x3ec00000#32 ds1 p1A q1A p1B q1B :=
  ⟨ds_ok1, by decide +kernel, fun e he => ⟨(cuts_ok e he).2.1, (cuts_ok e he).2.2⟩, ampA1, ampB1⟩

/-- The terms that `cut` leaves out. -/
theorem cutOk_near {ds : List ℤ} {e : ℕ} (h : cutOk ds e = true) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1/2^e) :
    |evens (fun j => u^j) ds 0 - evens (fun j => u^j) (ds.take (2*cutLen e)) 0| ≤ 1/2^64 ∧
      |odds (fun j => u^j) ds 0 - odds (fun j => u^j) (ds.take (2*cutLen e)) 0| ≤ 1/2^64 := by
  simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq] at h
  generalize cutLen e = n at h ⊢
  have u2 : u ≤ 1 := u1.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have sq1 : |u^2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ u0 u2
  have pw : (u^2)^n ≤ 1/2^(2*n*e) := by
    rw [← pow_mul, show 2*n*e = e*(2*n) by ring, pow_mul (2:ℝ) e (2*n), one_div, ← inv_pow]
    exact pow_le_pow_left₀ u0 (by rw [← one_div]; exact u1) _
  have tail {l : List ℤ} (h : ((l.drop n).map Int.natAbs).sum ≤ 2^(2*n*e+16)) :
      |(u^2)^n*ev (l.drop n) (u^2)| ≤ 2^16 := by
    have b := ev_small sq1 (l.drop n)
    have h' : (((l.drop n).map Int.natAbs).sum : ℝ) ≤ 2^(2*n*e+16) := by exact_mod_cast h
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 1/2^(2*n*e)*2^(2*n*e+16) := mul_le_mul pw (b.trans h') (abs_nonneg _) (by positivity)
      _ = 2^16 := by rw [pow_add]; field_simp
  rw [evens_ev, evens_ev, odds_ev, odds_ev, evl_take, odl_take, ev_split (u^2) (evl ds) n, ev_split (u^2) (odl ds) n]
  have t1 := tail h.1
  have t2 := tail h.2
  generalize (u^2)^n*ev ((evl ds).drop n) (u^2) = A at *
  generalize (u^2)^n*ev ((odl ds).drop n) (u^2) = B at *
  constructor
  · rw [show u^0*(ev ((evl ds).take n) (u^2) + A)/2^80 - u^0*ev ((evl ds).take n) (u^2)/2^80 = A/2^80 by ring, abs_div,
      abs_of_pos (by positivity : (0:ℝ) < 2^80), div_le_iff₀ (by positivity)]
    exact t1.trans (by norm_num)
  · rw [show u^(0+1)*(ev ((odl ds).take n) (u^2) + B)/2^80 - u^(0+1)*ev ((odl ds).take n) (u^2)/2^80 = u*B/2^80 by ring, abs_div,
      abs_of_pos (by positivity : (0:ℝ) < 2^80), div_le_iff₀ (by positivity), abs_mul, abs_of_nonneg u0]
    exact ((mul_le_of_le_one_left (abs_nonneg _) u2).trans t2).trans (by norm_num)

theorem first_two {ds : List ℤ} (u : ℝ) (h : 2 ≤ ds.length) : evens (fun j => u^j) (ds.take 2) 0 = (ds.getD 0 0 : ℝ)/2^80 ∧
    odds (fun j => u^j) (ds.take 2) 0 = (ds.getD 1 0 : ℝ)/2^80*u := by
  match ds, h with
  | a::b::l, _ => simp [evens, odds]

/-- **The four amplitudes.** -/
theorem link {P Q : List DF} {c : BitVec 32} {ds pA qA pB qB : List ℤ} (D : DsOk P Q c ds pA qA pB qB) {e M : ℕ} (he : e ≤ 124)
    (h0 : 2^23 ≤ M) (h1 : M < 2^24) :
    |amps pA pB (arg e M) - evens (fun j => (8/arg e M)^j) (AsIf.BesselJ.cut e ds) 0| ≤ 1/2^51 ∧
    |amps qA qB (arg e M) - odds (fun j => (8/arg e M)^j) (AsIf.BesselJ.cut e ds) 0| ≤ 1/2^51 ∧
    |ampP P (inp e M) - evens (fun j => (8/arg e M)^j) (AsIf.BesselJ.cut e ds) 0| ≤ 1/2^60 ∧
    |ampQ Q c (inp e M) - odds (fun j => (8/arg e M)^j) (AsIf.BesselJ.cut e ds) 0| ≤ 1/2^60 := by
  have x8 := arg_ge (e := e) h0
  have x0 : 0 < arg e M := by linarith
  have xe : 2^(e+3) ≤ arg e M := by
    have : (2:ℝ)^23 ≤ M := by exact_mod_cast h0
    unfold arg
    calc (2:ℝ)^(e+3) = 2^23*(2^e/2^20) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
  have u0 : 0 ≤ 8/arg e M := by positivity
  have u1 : 8/arg e M ≤ 1/2^e := by
    rw [div_le_div_iff₀ x0 (by positivity)]
    calc 8*(2:ℝ)^e = 2^(e+3) := by rw [pow_add]; ring
      _ ≤ _ := by rw [one_mul]; exact xe
  have code := D.code
  simp only [Bool.and_eq_true, decide_eq_true_eq] at code
  obtain ⟨k1, k2, k3⟩ := code
  have uu : 64/arg e M^2 = (8/arg e M)^2 := by rw [div_pow]; norm_num
  have y0 : 0 ≤ 64/arg e M^2 := by positivity
  have y1 : 64/arg e M^2 ≤ 1 := by rw [uu]; exact pow_le_one₀ u0 (u1.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)))
  obtain ⟨p1, p2, l1, l2⟩ := dsOk_sound y0 y1 P Q ds k1
  obtain ⟨a1, a2⟩ := amps_near D.ampA D.ampB (l1.trans D.len.1) (l2.trans D.len.2) x8
  have wn := (inp_nat he h0 h1).1
  unfold ampP ampQ
  rw [inp_real he h0 h1]
  by_cases c54 : 54 ≤ e
  · -- the constants
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨c1, c2⟩ := cutOk_near (D.cuts 53 (by norm_num)).1 u0 (u1.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))))
    have two : 2 ≤ ds.length := by
      by_contra c
      have : (evl ds).length ≤ 1 := by
        match ds, c with
        | [], _ => simp [evl]
        | [_], _ => simp [evl]
        | _::_::_, c => simp at c
      have := l1.trans D.len.1
      omega
    rw [show 2*cutLen 53 = 2 by decide] at c1 c2
    obtain ⟨f1, f2⟩ := first_two (8/arg e M) two
    rw [f1] at c1
    rw [f2] at c2
    have g : AsIf.BesselJ.cut e ds = [2^80, ds.getD 1 0] := by unfold AsIf.BesselJ.cut; rw [ite_eq_left c54]
    rw [g]
    have s1 : evens (fun j => (8/arg e M)^j) [2^80, ds.getD 1 0] 0 = 1 := by simp [evens]; norm_num
    have s2 : odds (fun j => (8/arg e M)^j) [2^80, ds.getD 1 0] 0 = (ds.getD 1 0 : ℝ)/2^80*(8/arg e M) := by simp [odds]
    rw [s1, s2]
    have k3' : |((ds.getD 0 0 : ℤ) : ℝ) - 2^80| ≤ 2^27 := by
      have : |(((ds.getD 0 0 : ℤ) - 2^80 : ℤ) : ℝ)| ≤ 2^27 := by rw [abs_int]; exact_mod_cast k3
      exact_mod_cast this
    have k4 : |((ds.getD 0 0 : ℤ) : ℝ)/2^80 - 1| ≤ 1/2^53 := by
      rw [show ((ds.getD 0 0 : ℤ) : ℝ)/2^80 - 1 = (((ds.getD 0 0 : ℤ) : ℝ) - 2^80)/2^80 by field_simp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^80),
        div_le_iff₀ (by positivity)]
      exact k3'.trans (by norm_num)
    have rc : |real c - ((ds.getD 1 0 : ℤ) : ℝ)/2^77| ≤ 1/2^50 := by
      have k2' : |((ds.getD 1 0 : ℤ) : ℝ)*2^72 - (val c : ℝ)| ≤ 2^99 := by
        have : |(((ds.getD 1 0 : ℤ)*2^72 - val c : ℤ) : ℝ)| ≤ 2^99 := by rw [abs_int]; exact_mod_cast k2
        exact_mod_cast this
      have e : real c - ((ds.getD 1 0 : ℤ) : ℝ)/2^77 = -(((ds.getD 1 0 : ℤ) : ℝ)*2^72 - (val c : ℝ))/2^149 := by
        unfold real; rw [show (2:ℝ)^149 = 2^72*2^77 by norm_num]; field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
      exact k2'.trans (by norm_num)
    refine ⟨?_, ?_, by simp, ?_⟩
    · have t1 := abs_sub_le (amps pA pB (arg e M)) (evens (fun j => (8/arg e M)^j) ds 0) 1
      have t2 := abs_sub_le (evens (fun j => (8/arg e M)^j) ds 0) (((ds.getD 0 0 : ℤ) : ℝ)/2^80) 1
      norm_num [-abs_nonneg] at *; linarith
    · have t1 := abs_sub_le (amps qA qB (arg e M)) (odds (fun j => (8/arg e M)^j) ds 0) (((ds.getD 1 0 : ℤ) : ℝ)/2^80*(8/arg e M))
      norm_num [-abs_nonneg] at *; linarith
    · rw [show real c/arg e M - ((ds.getD 1 0 : ℤ) : ℝ)/2^80*(8/arg e M) = (real c - ((ds.getD 1 0 : ℤ) : ℝ)/2^77)/arg e M by field_simp; ring,
        abs_div, abs_of_pos x0, div_le_iff₀ x0]
      refine rc.trans ?_
      have : (2:ℝ)^57 ≤ arg e M := (pow_le_pow_right₀ (by norm_num) (by omega)).trans xe
      calc (1:ℝ)/2^50 ≤ 1/2^60*2^57 := by norm_num
        _ ≤ _ := by gcongr
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    obtain ⟨c1, c2⟩ := cutOk_near (D.cuts e (by omega)).1 u0 u1
    have g : AsIf.BesselJ.cut e ds = ds.take (2*cutLen e) := by unfold AsIf.BesselJ.cut; rw [ite_eq_right c54]
    rw [g]
    have q1 : |Erf.poly P (64/arg e M^2) - evens (fun j => (8/arg e M)^j) ds 0| ≤ 12/2^80 := by
      rw [evens_ev, ← uu, pow_zero, one_mul]; rw [D.len.1] at p1; exact_mod_cast p1
    have q2 : |Erf.poly Q (64/arg e M^2)/arg e M - odds (fun j => (8/arg e M)^j) ds 0| ≤ 12/2^80 := by
      rw [odds_ev, ← uu, zero_add, pow_one]
      rw [D.len.2] at p2
      rw [show Erf.poly Q (64/arg e M^2)/arg e M - 8/arg e M*ev (odl ds) (64/arg e M^2)/2^80 =
        (Erf.poly Q (64/arg e M^2) - 8*ev (odl ds) (64/arg e M^2)/2^80)/arg e M by ring, abs_div, abs_of_pos x0, div_le_iff₀ x0]
      refine p2.trans ?_
      push_cast; norm_num [-abs_nonneg] at *; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := abs_sub_le (amps pA pB (arg e M)) (evens (fun j => (8/arg e M)^j) ds 0) (evens (fun j => (8/arg e M)^j) (ds.take (2*cutLen e)) 0)
      norm_num [-abs_nonneg] at *; linarith
    · have := abs_sub_le (amps qA qB (arg e M)) (odds (fun j => (8/arg e M)^j) ds 0) (odds (fun j => (8/arg e M)^j) (ds.take (2*cutLen e)) 0)
      norm_num [-abs_nonneg] at *; linarith
    · have := abs_sub_le (Erf.poly P (64/arg e M^2)) (evens (fun j => (8/arg e M)^j) ds 0) (evens (fun j => (8/arg e M)^j) (ds.take (2*cutLen e)) 0)
      norm_num [-abs_nonneg] at *; linarith
    · have := abs_sub_le (Erf.poly Q (64/arg e M^2)/arg e M) (odds (fun j => (8/arg e M)^j) ds 0) (odds (fun j => (8/arg e M)^j) (ds.take (2*cutLen e)) 0)
      norm_num [-abs_nonneg] at *; linarith

/-- A swept input of a function whose lift is the wave with the amplitudes of the table. -/
theorem swept {second shift : Bool} {P Q : List DF} {c : BitVec 32} (T : Tables P Q c) {ds pA qA pB qB : List ℤ} (D : DsOk P Q c ds pA qA pB qB)
    {f : ℝ → ℝ} (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second shift*lin (second == shift) (amps pA pB x) (amps qA qB x) (cos x) (sin x)| ≤ 1/2^76)
    {deep : ℕ → Bool} {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) (S : Seen (second == shift) (AsIf.BesselJ.cut e ds) deep e M) :
    Rounds (f (arg e M)) (farOf second shift (evalJ P) (evalJ Q) c (inp e M)) ∨ deep M = true := by
  obtain ⟨V, hV, F | d⟩ := S
  · left
    obtain ⟨l1, l2, l3, l4⟩ := link D he h0 h1
    refine far_rounds T he h0 h1 ?_ l3 l4 hV F
    have a := hf _ (arg_ge (e := e) h0)
    have b := lin_move (second == shift) (abs_cos_le_one (arg e M)) (abs_sin_le_one (arg e M)) l1 l2
    have b' := b
    rw [← one_mul (|_ - _|), ← sgn_abs second shift, ← abs_mul, mul_sub] at b'
    have t := abs_sub_le (√(π*arg e M)*f (arg e M)) (sgn second shift*lin (second == shift) (amps pA pB (arg e M)) (amps qA qB (arg e M))
      (cos (arg e M)) (sin (arg e M))) (sgn second shift*lin (second == shift) (evens (fun j => (8/arg e M)^j) (AsIf.BesselJ.cut e ds) 0)
        (odds (fun j => (8/arg e M)^j) (AsIf.BesselJ.cut e ds) 0) (cos (arg e M)) (sin (arg e M)))
    have sa := sgn_abs second shift
    norm_num [-abs_nonneg] at *; linarith
  · exact .inr d

end AsIfReal.BesselJ
