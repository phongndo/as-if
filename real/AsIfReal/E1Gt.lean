import AsIfReal.E1Loop
import AsIfReal.E1Series
import AsIf.MathCore.E1GtTable
import AsIf.MathCore.E1Main

/-!
The value of `asif_e1e_gt_df x` for `5/4 ≤ x ≤ 2^25` against `G(x) = e^x E_1(x)`.
-/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real
open AsIf.E1 (bodyF bodyP levels gt_is sub_word)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### One division -/

/-- `C` is the exact tail and `c` the computed one, in units of `2^-90`. -/
structure Rel (lo hi δ : ℕ) (C c : ℝ) : Prop where
  low : (lo:ℝ) ≤ 2^90*C
  high : 2^90*C ≤ hi
  near : 2^90*|c - C| ≤ δ

theorem nat_down (n m : ℕ) : ((n/m : ℕ) : ℝ) ≤ (n:ℝ)/m := Nat.cast_div_le

theorem nat_up (n : ℕ) {m : ℕ} (h : 0 < m) : (n:ℝ)/m ≤ ((n/m : ℕ) : ℝ) + 1 := by
  have h' : (0:ℝ) < m := by exact_mod_cast h
  rw [div_le_iff₀ h']
  have a := Nat.div_add_mod n m
  have b := Nat.mod_lt n h
  have : n ≤ (n/m+1)*m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n/m)]; omega
  exact_mod_cast this

/-- A quotient `q` of `K` by `d`, against the quotient by `D`. -/
theorem close_quot {D d q : ℝ} {kk sl sh dl E N : ℕ} (low : (sl:ℝ) ≤ 2^90*D) (high : 2^90*D ≤ sh)
    (e : 2^90*|d - D| ≤ E) (dl' : dl + E = sl) (dl0 : 0 < dl) (N0 : 0 < N) (hq : |d*q - kk| ≤ 1/N*kk) :
    Rel (kk*2^180/sh) (kk*2^180/sl + 1) (kk*2^180*E/(dl*sl) + kk*2^180/(dl*N) + 2) (kk/D) q := by
  have U : (0:ℝ) < 2^90 := by positivity
  have l0 : (0:ℝ) < dl := by exact_mod_cast dl0
  have s0' : 0 < sl := by omega
  have s0 : (0:ℝ) < sl := by exact_mod_cast s0'
  have sum : (dl:ℝ) + E = sl := by exact_mod_cast dl'
  have D0 : 0 < D := by by_contra c; push Not at c; nlinarith
  have h0' : (0:ℝ) < sh := lt_of_lt_of_le (by positivity) high
  have h0 : 0 < sh := by exact_mod_cast h0'
  have near : 2^90*(D - d) ≤ E := (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) U.le).trans e
  have d1 : (dl:ℝ) ≤ 2^90*d := by linarith
  have d0 : 0 < d := by by_contra c; push Not at c; nlinarith
  have k0 : (0:ℝ) ≤ kk := Nat.cast_nonneg kk
  have N1 : (0:ℝ) < N := by exact_mod_cast N0
  have E0 : (0:ℝ) ≤ E := Nat.cast_nonneg E
  refine ⟨?_, ?_, ?_⟩
  · refine (nat_down _ _).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ h0' D0, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (kk:ℝ)*2^180*D = kk*2^90*(2^90*D) := by ring
      _ ≤ (kk:ℝ)*2^90*sh := by gcongr
      _ = _ := by ring
  · push_cast
    refine le_trans ?_ (nat_up _ s0')
    rw [mul_div_assoc', div_le_div_iff₀ D0 s0]; push_cast
    calc 2^90*(kk:ℝ)*sl ≤ 2^90*(kk:ℝ)*(2^90*D) := by gcongr
      _ = _ := by ring
  · have split : q - kk/D = (d*q - kk)/d + kk*(D - d)/(d*D) := by field_simp; ring
    have a1 : 2^90*|(d*q - kk)/d| ≤ (kk*2^180 : ℝ)/(dl*N) := by
      rw [abs_div, abs_of_pos d0, mul_div_assoc', div_le_div_iff₀ d0 (by positivity)]
      calc 2^90*|d*q - kk| * ((dl:ℝ)*N) ≤ 2^90*(1/N*kk)*((2^90*d)*N) := by gcongr
        _ = _ := by field_simp
    have a2 : 2^90*|kk*(D - d)/(d*D)| ≤ (kk*2^180*E : ℝ)/(dl*sl) := by
      rw [abs_div, abs_mul, abs_of_nonneg k0, abs_of_pos (mul_pos d0 D0), abs_sub_comm, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2^90*(kk*|d - D|)*((dl:ℝ)*sl) = kk*(2^90*|d - D|)*(dl*sl) := by ring
        _ ≤ kk*E*((2^90*d)*(2^90*D)) := by gcongr
        _ = _ := by ring
    have b1 := nat_up (kk*2^180*E) (m := dl*sl) (by positivity)
    have b2 := nat_up (kk*2^180) (m := dl*N) (by positivity)
    push_cast at b1 b2 ⊢
    rw [split]
    calc 2^90*|(d*q - kk)/d + kk*(D - d)/(d*D)| ≤ 2^90*(|(d*q - kk)/d| + |kk*(D - d)/(d*D)|) := by
          gcongr; exact abs_add_le _ _
      _ = 2^90*|(d*q - kk)/d| + 2^90*|kk*(D - d)/(d*D)| := by ring
      _ ≤ _ := by linarith

variable {x : W} {a b k lo hi δ : ℕ} {C : ℝ} {f : ℕ → ℕ → ℕ → Bool}

/-- The enclosure of the denominator. -/
theorem denom {X κ : ℝ} (xa : (a:ℝ) ≤ 2^90*X) (xb : 2^90*X ≤ b) (hκ : κ = 2*k+1) {c : ℝ} (R : Rel lo hi δ C c)
    (h : hi + 2^90 ≤ a + (2*k+1)*2^90) :
    ((a + (2*k+1)*2^90 - hi : ℕ) : ℝ) ≤ 2^90*(X + κ - C) ∧ 2^90*(X + κ - C) ≤ ((b + (2*k+1)*2^90 - lo : ℕ) : ℝ) ∧
      ((b + (2*k+1)*2^90 - lo : ℕ) : ℝ) = b + (2*k+1)*2^90 - lo := by
  have ab : (a:ℝ) ≤ b := xa.trans xb
  have ab : a ≤ b := by exact_mod_cast ab
  have lh : (lo:ℝ) ≤ hi := R.low.trans R.high
  have lh : lo ≤ hi := by exact_mod_cast lh
  have r1 := R.low
  have r2 := R.high
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hκ]
  push_cast
  refine ⟨?_, ?_, by norm_num⟩ <;> · ring_nf at *; linarith

theorem float_step {c w K : W} (fx : finite x) (xa : (a:ℝ) ≤ 2^90*real x) (xb : 2^90*real x ≤ b) (k1 : 1 ≤ k) (k2 : k ≤ 52)
    (fw : finite w) (rw' : real w = 2*k+1) (fK : finite K) (rK : real K = (k*k : ℕ)) (fc : finite c)
    (R : Rel lo hi δ C (real c)) (ok : AsIf.E1.stepF a b k lo hi δ f = true) :
    ∃ lo' hi' δ', f lo' hi' δ' = true ∧ finite (fdiv K (fsub (fadd x w) c)) ∧
      Rel lo' hi' δ' ((k*k : ℕ)/(real x + 2*k + 1 - C)) (real (fdiv K (fsub (fadd x w) c))) := by
  have U : (0:ℝ) < 2^90 := by positivity
  unfold AsIf.E1.stepF at ok
  simp only [AsIf.Program.forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨h1, h2, ok⟩ := ok
  obtain ⟨E, hE⟩ : ∃ E, E = (b + (2*k+1)*2^90)/16777215 + 1 + δ +
    (b + (2*k+1)*2^90 - lo + ((b + (2*k+1)*2^90)/16777215 + 1 + δ))/16777215 + 1 := ⟨_, rfl⟩
  rw [← hE] at h1 ok
  obtain ⟨d1, d2, d3⟩ := denom (k := k) xa xb rfl R (by omega)
  rw [show real x + (2*(k:ℝ)+1) - C = real x + 2*k + 1 - C by ring] at d1 d2
  refine ⟨_, _, _, ok, ?_⟩
  have r3 := R.near
  -- sizes
  have B2 : (b:ℝ) + (2*k+1)*2^90 + hi + δ ≤ 2^116 := by exact_mod_cast h2
  have hi0 := Nat.cast_nonneg (α := ℝ) hi
  have δ0 := Nat.cast_nonneg (α := ℝ) δ
  have a0 := Nat.cast_nonneg (α := ℝ) a
  have x0 : 0 ≤ real x := le_of_mul_le_mul_left (by linarith : (2:ℝ)^90*0 ≤ 2^90*real x) U
  obtain ⟨P, hP⟩ : ∃ P, P = real x + (2*(k:ℝ)+1) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have P1 : 2^90*P ≤ b + (2*k+1)*2^90 := by rw [hP]; linarith
  have P2 : P ≤ 2^26 := by
    have : 2^90*P ≤ 2^116 := by linarith
    norm_num at this ⊢; linarith
  -- the sum
  obtain ⟨fs, es⟩ := add_real fx fw (by rw [rw', ← hP, abs_of_pos P0]; norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  rw [rw', ← hP] at es
  generalize fadd x w = s at *
  have es' : |real s - P| ≤ P/16777215 := by
    have n := abs_near es
    rw [abs_of_pos P0] at n
    rw [le_div_iff₀ (by norm_num)]
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = real x + 2*k + 1 - C := ⟨_, rfl⟩
  rw [← hD] at d1 d2 ⊢
  have n3 : 2^90*|real s - real c - D| ≤ ((b + (2*k+1)*2^90)/16777215 + 1 + δ : ℕ) := by
    have t := abs_sub (real s - P) (real c - C)
    rw [show real s - P - (real c - C) = real s - real c - D by rw [hP, hD]; ring] at t
    have u := nat_up (b + (2*k+1)*2^90) (m := 16777215) (by norm_num)
    push_cast at u ⊢
    have v : 2^90*(P/16777215) ≤ (b + (2*k+1)*2^90)/16777215 := by rw [mul_div_assoc']; gcongr
    calc 2^90*|real s - real c - D| ≤ 2^90*(P/16777215 + |real c - C|) := by gcongr; linarith
      _ = 2^90*(P/16777215) + 2^90*|real c - C| := by ring
      _ ≤ _ := by linarith
  generalize hN : (b + (2*k+1)*2^90)/16777215 + 1 + δ = N at *
  obtain ⟨sh, hsh⟩ : ∃ sh, sh = b + (2*k+1)*2^90 - lo := ⟨_, rfl⟩
  rw [← hsh] at d2 d3 hE ⊢
  have l1 : (1:ℝ) ≤ ((a + (2*k+1)*2^90 - hi - E : ℕ) : ℝ)/2^90 := by
    rw [le_div_iff₀ U, one_mul]
    exact_mod_cast (show 2^90 ≤ a + (2*k+1)*2^90 - hi - E by omega)
  have l2 : ((a + (2*k+1)*2^90 - hi - E : ℕ) : ℝ) + E = ((a + (2*k+1)*2^90 - hi : ℕ) : ℝ) := by
    exact_mod_cast (show a + (2*k+1)*2^90 - hi - E + E = a + (2*k+1)*2^90 - hi by omega)
  have E0 := Nat.cast_nonneg (α := ℝ) E
  have D0 : 0 < D := by
    rw [le_div_iff₀ U] at l1
    exact lt_of_mul_lt_mul_left (by linarith : (2:ℝ)^90*0 < 2^90*D) U.le
  have lo0 := Nat.cast_nonneg (α := ℝ) lo
  have nb : (N:ℝ) ≤ 2^117 := by
    have : N ≤ 2^117 := by rw [← hN]; have := h2; omega
    exact_mod_cast this
  have sb : (sh:ℝ) ≤ 2^116 := by linarith
  -- the difference
  have es2 : 2^90*|real s - real c| ≤ sh + N := by
    have t := abs_add_le (real s - real c - D) D
    rw [sub_add_cancel, abs_of_pos D0] at t
    calc 2^90*|real s - real c| ≤ 2^90*(|real s - real c - D| + D) := by gcongr
      _ = 2^90*|real s - real c - D| + 2^90*D := by ring
      _ ≤ _ := by linarith
  have e2 : real s + real (fneg c) = real s - real c := by rw [real_neg]; ring
  obtain ⟨fd, ed⟩ := add_real fs (show finite (fneg c) from finite_neg fc) (by
    rw [e2]; exact le_of_mul_le_mul_left (by linarith [show (2:ℝ)^116 + 2^117 ≤ 2^90*2^127 by norm_num]) U)
  rw [e2] at ed
  have e3 : fsub s c = fadd s (fneg c) := rfl
  rw [e3]
  generalize fadd s (fneg c) = d at *
  have ed' : |real d - (real s - real c)| ≤ |real s - real c|/16777215 := by
    have n := abs_near ed
    rw [le_div_iff₀ (by norm_num)]
    norm_num [-abs_nonneg] at *; linarith
  have n4 : 2^90*|real d - D| ≤ E := by
    have t := abs_add_le (real d - (real s - real c)) (real s - real c - D)
    rw [sub_add_sub_cancel] at t
    have u := nat_up (sh + N) (m := 16777215) (by norm_num)
    have v : 2^90*(|real s - real c|/16777215) ≤ ((sh:ℝ) + N)/16777215 := by rw [mul_div_assoc']; gcongr
    rw [hE]; push_cast at u ⊢
    calc 2^90*|real d - D| ≤ 2^90*(|real s - real c|/16777215 + |real s - real c - D|) := by gcongr; linarith
      _ = 2^90*(|real s - real c|/16777215) + 2^90*|real s - real c - D| := by ring
      _ ≤ _ := by linarith
  -- the quotient
  have nd : 2^90*(D - real d) ≤ E := (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) U.le).trans n4
  have nd' : 2^90*(real d - D) ≤ E := (mul_le_mul_of_nonneg_left (le_abs_self _) U.le).trans n4
  have dg : 1 ≤ real d := by
    rw [le_div_iff₀ U] at l1
    have : 2^90*1 ≤ 2^90*real d := by linarith
    exact le_of_mul_le_mul_left this U
  have Eb : (E:ℝ) ≤ 2^120 := by
    have : E ≤ 2^120 := by
      have : N ≤ 2^117 := by exact_mod_cast nb
      have : sh ≤ 2^116 := by exact_mod_cast sb
      omega
    exact_mod_cast this
  have dt : real d ≤ 2^31 := by
    have : 2^90*real d ≤ 2^90*2^31 := by linarith [show (2:ℝ)^86 + 2^120 ≤ 2^90*2^31 by norm_num]
    exact le_of_mul_le_mul_left this U
  have kr1 : (1:ℝ) ≤ (k*k : ℕ) := by exact_mod_cast Nat.mul_pos k1 k1
  have kr2 : ((k*k : ℕ):ℝ) ≤ 2704 := by exact_mod_cast Nat.mul_le_mul k2 k2
  have ad : |real d| = real d := abs_of_pos (by linarith)
  obtain ⟨fq, eq⟩ := div_real fK fd (by linarith) (by
    rw [rK, ad, abs_of_nonneg (by positivity)]
    calc ((k*k : ℕ):ℝ) ≤ 1*2^100 := kr2.trans (by norm_num)
      _ ≤ _ := by gcongr)
  refine ⟨fq, ?_⟩
  rw [ad, rK] at eq
  generalize fdiv K d = q at *
  refine close_quot (E := E) (N := 16777213) d1 d2 n4 (by omega) (by omega) (by norm_num) ?_
  have aq : real d*(1/2^24*|real q| + 1/2^150) = 1/2^24*|real d*real q| + real d/2^150 := by rw [abs_mul, ad]; ring
  rw [aq] at eq
  have nq := abs_near eq
  rw [abs_of_nonneg (show (0:ℝ) ≤ (k*k : ℕ) by linarith)] at nq
  have tiny : real d/2^150 ≤ 1/2^119 := by rw [div_le_iff₀ (by positivity)]; norm_num at dt ⊢; linarith
  generalize ((k*k : ℕ) : ℝ) = κ at *
  clear fs es n3 es2 e2 ed ed' n4 nd nd' hE hN hsh d1 d2 d3 l1 l2 nb sb Eb es' P1 P2 B2 xa xb R h1 h2 ok
  norm_num [-abs_nonneg] at *; linarith

set_option maxHeartbeats 1000000 in
theorem pair_step {c : DF} {w K : W} {kk : ℕ} (fx : finite x) (xa : (a:ℝ) ≤ 2^90*real x) (xb : 2^90*real x ≤ b)
    (kk1 : 1 ≤ kk) (kk2 : kk ≤ 2704) (fw : finite w) (rw' : real w = 2*k+1) (fK : finite K) (rK : real K = kk) (oc : Ok c)
    (R : Rel lo hi δ C (dv c)) (ok : AsIf.E1.stepP a b k kk lo hi δ f = true) :
    ∃ lo' hi' δ', f lo' hi' δ' = true ∧
      Ok (asif_df_div ⟨K, 0x00000000#32⟩ (asif_df_add (asif_df_2sum x w) ⟨fneg c.hi, fneg c.lo⟩)) ∧
      Rel lo' hi' δ' (kk/(real x + 2*k + 1 - C))
        (dv (asif_df_div ⟨K, 0x00000000#32⟩ (asif_df_add (asif_df_2sum x w) ⟨fneg c.hi, fneg c.lo⟩))) := by
  have U : (0:ℝ) < 2^90 := by positivity
  unfold AsIf.E1.stepP at ok
  simp only [AsIf.Program.forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨h1, h2, h3, ok⟩ := ok
  obtain ⟨E, hE⟩ : ∃ E, E = δ + (2*(b + (2*k+1)*2^90 - lo) + (b + (2*k+1)*2^90) + hi + 3*δ)/280900000000000 + 1 := ⟨_, rfl⟩
  rw [← hE] at h1 h3 ok
  obtain ⟨d1, d2, d3⟩ := denom (k := k) xa xb rfl R (by omega)
  rw [show real x + (2*(k:ℝ)+1) - C = real x + 2*k + 1 - C by ring] at d1 d2
  refine ⟨_, _, _, ok, ?_⟩
  have r1 := R.low
  have r2 := R.high
  have r3 := R.near
  have B2 : (b:ℝ) + (2*k+1)*2^90 + hi + δ ≤ 2^116 := by exact_mod_cast h2
  obtain ⟨dl, hdl⟩ : ∃ dl, dl = a + (2*k+1)*2^90 - hi - E := ⟨_, rfl⟩
  obtain ⟨sl, hsl⟩ : ∃ sl, sl = a + (2*k+1)*2^90 - hi := ⟨_, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ sh, sh = b + (2*k+1)*2^90 - lo := ⟨_, rfl⟩
  rw [← hdl] at h3
  rw [← hsl, ← hsh, show sl - E = dl by omega]
  rw [← hsl] at d1
  rw [← hsh] at d2 d3 hE
  have B3 : (b:ℝ) + (2*k+1)*2^90 + hi + δ ≤ 2^10*dl := by exact_mod_cast h3
  have l1 : (2^90:ℝ) ≤ dl := by exact_mod_cast (show 2^90 ≤ dl by omega)
  have l2 : (dl:ℝ) + E = sl := by exact_mod_cast (show dl + E = sl by omega)
  have E1' : (δ:ℝ) ≤ E := by exact_mod_cast (show δ ≤ E by omega)
  have hi0 := Nat.cast_nonneg (α := ℝ) hi
  have lo0 := Nat.cast_nonneg (α := ℝ) lo
  have δ0 := Nat.cast_nonneg (α := ℝ) δ
  have a0 := Nat.cast_nonneg (α := ℝ) a
  have x0 : 0 ≤ real x := le_of_mul_le_mul_left (by linarith : (2:ℝ)^90*0 ≤ 2^90*real x) U
  obtain ⟨P, hP⟩ : ∃ P, P = real x + (2*(k:ℝ)+1) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have P1 : 2^90*P ≤ b + (2*k+1)*2^90 := by rw [hP]; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = real x + 2*k + 1 - C := ⟨_, rfl⟩
  rw [← hD] at d1 d2 ⊢
  have PC : P - C = D := by rw [hP, hD]; ring
  -- the high words
  obtain ⟨oS, eS⟩ := two_real fx fw (by rw [rw', abs_of_nonneg x0, abs_of_nonneg (by positivity), ← hP]; norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  rw [rw', ← hP] at eS
  generalize asif_df_2sum x w = S at *
  obtain ⟨t1, t2, t3⟩ := LambertW.top_of oS
  obtain ⟨u1, u2, u3⟩ := LambertW.top_of oc
  have sS := oS.small
  have sc := oc.small
  rw [eS, abs_of_pos P0] at t1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dv c := ⟨_, rfl⟩
  rw [← hQ] at r3 u1
  have Q0 := abs_nonneg Q
  have Q1 : 2^90*|Q| ≤ hi + δ := by
    have t := abs_add_le (Q - C) C
    rw [sub_add_cancel, abs_of_nonneg (le_of_mul_le_mul_left (by linarith : (2:ℝ)^90*0 ≤ 2^90*C) U)] at t
    calc 2^90*|Q| ≤ 2^90*(|Q - C| + C) := by gcongr
      _ = 2^90*|Q - C| + 2^90*C := by ring
      _ ≤ _ := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = P - Q := ⟨_, rfl⟩
  have r3' := abs_le.mp (show |(2:ℝ)^90*(Q - C)| ≤ (δ:ℝ) by rw [abs_mul, abs_of_pos U]; exact r3)
  have V1 : (dl:ℝ) ≤ 2^90*V := by
    have : 2^90*V = 2^90*D - 2^90*(Q - C) := by rw [hV, ← PC]; ring
    linarith [r3'.2]
  have V2 : 2^90*V ≤ sh + δ := by
    have : 2^90*V = 2^90*D - 2^90*(Q - C) := by rw [hV, ← PC]; ring
    linarith [r3'.1]
  have V0 : 0 < V := lt_of_mul_lt_mul_left (by linarith : (2:ℝ)^90*0 < 2^90*V) U.le
  have PQ : P + |Q| ≤ 2^10*V := by
    have : 2^90*(P + |Q|) ≤ 2^90*(2^10*V) := by linarith
    exact le_of_mul_le_mul_left this U
  have L : |real S.lo| + |real (fneg c.lo)| ≤ 1/2^24*(1 + 1/2^23)*(P + |Q|) := by
    rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith
  have H1 : |real S.hi + real (fneg c.hi) - V| ≤ 1/2^24*(1 + 1/2^23)*(P + |Q|) := by
    have e : real S.hi + real (fneg c.hi) - V = -(real S.lo + real (fneg c.lo)) := by
      rw [hV, ← eS, hQ, real_neg, real_neg]; unfold dv; ring
    rw [e, abs_neg]
    exact (abs_add_le _ _).trans L
  have H2 := abs_near H1
  have H3 := abs_near (x := V) (y := real S.hi + real (fneg c.hi)) (le_of_eq_of_le (abs_sub_comm _ _) H1)
  rw [abs_of_pos V0] at H2 H3
  have Vb : V ≤ 2^28 := by
    have : 2^90*V ≤ 2^90*2^28 := by linarith [show (2:ℝ)^86 + 2^116 ≤ 2^90*2^28 by norm_num]
    exact le_of_mul_le_mul_left this U
  obtain ⟨od, ed⟩ := Asin.df_add_real (r := S) (s := ⟨fneg c.hi, fneg c.lo⟩) oS.hi oS.lo (finite_neg oc.hi) (finite_neg oc.lo) L
    (by dsimp only; norm_num [-abs_nonneg] at *; linarith)
    (by dsimp only; rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith)
  have en : dv S + dv ⟨fneg c.hi, fneg c.lo⟩ = V := by
    rw [hV, eS, hQ]; unfold dv; dsimp only; rw [real_neg, real_neg]; ring
  rw [en] at ed
  dsimp only at ed
  generalize asif_df_add S ⟨fneg c.hi, fneg c.lo⟩ = d at *
  have ed' : |dv d - V| ≤ 1.0012/2^48*(2*V + (P + |Q|)) := by norm_num [-abs_nonneg] at *; linarith
  have n4 : 2^90*|dv d - D| ≤ E := by
    have t := abs_sub (dv d - V) (Q - C)
    rw [show dv d - V - (Q - C) = dv d - D by rw [hV, ← PC]; ring] at t
    have u := nat_up (2*sh + (b + (2*k+1)*2^90) + hi + 3*δ) (m := 280900000000000) (by norm_num)
    rw [hE]; push_cast at u ⊢
    have v : 2^90*(1.0012/2^48*(2*V + (P + |Q|))) ≤ (2*(sh:ℝ) + (b + (2*k+1)*2^90) + hi + 3*δ)/280900000000000 := by
      have e : 2^90*(1.0012/2^48*(2*V + (P + |Q|))) = 1.0012/2^48*(2*(2^90*V) + (2^90*P + 2^90*|Q|)) := by ring
      have g : 2*(2^90*V) + (2^90*P + 2^90*|Q|) ≤ 2*(sh:ℝ) + (b + (2*k+1)*2^90) + hi + 3*δ := by linarith
      have g0 : 0 ≤ 2*(2^90*V) + (2^90*P + 2^90*|Q|) := by positivity
      rw [e, le_div_iff₀ (by norm_num)]
      generalize 2*(2^90*V) + (2^90*P + 2^90*|Q|) = y at *
      generalize 2*(sh:ℝ) + (b + (2*k+1)*2^90) + hi + 3*δ = z at *
      norm_num; linarith
    calc 2^90*|dv d - D| ≤ 2^90*(1.0012/2^48*(2*V + (P + |Q|)) + |Q - C|) := by gcongr; linarith
      _ = 2^90*(1.0012/2^48*(2*V + (P + |Q|))) + 2^90*|Q - C| := by ring
      _ ≤ _ := by linarith
  -- the quotient
  have nd : 2^90*(D - dv d) ≤ E := (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) U.le).trans n4
  have dg : 1 ≤ dv d := by
    have : 2^90*1 ≤ 2^90*dv d := by linarith
    exact le_of_mul_le_mul_left this U
  have dt : dv d ≤ 2^29 := by
    have := (le_abs_self _).trans ed'
    norm_num [-abs_nonneg] at *; linarith
  have ad : |dv d| = dv d := abs_of_pos (by linarith)
  obtain ⟨v1, v2, v3⟩ := LambertW.top_of od
  rw [ad] at v1 v2
  have v2 := abs_le.mp v2
  have kr1 : (1:ℝ) ≤ kk := by exact_mod_cast kk1
  have kr2 : (kk:ℝ) ≤ 2704 := by exact_mod_cast kk2
  have ak : |real K| = kk := by rw [rK, abs_of_nonneg (by linarith)]
  obtain ⟨oq, eq⟩ := df_div_real (x := K) (z := 0x00000000#32) fK zero_word.1 (by decide +kernel) od
    (by norm_num at v2 ⊢; linarith [v2.1]) (by norm_num at v2 dt ⊢; linarith [v2.2])
    (by rw [ak]; linarith [show (1:ℝ)/2^30 ≤ 1 by norm_num]) (by rw [ak]; linarith [show (2704:ℝ) ≤ 2^30 by norm_num])
  refine ⟨oq, ?_⟩
  refine close_quot (E := E) (N := 93000000000000) d1 d2 n4 (by omega) (by omega) (by norm_num) ?_
  rw [ak, rK] at eq
  refine eq.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  norm_num

/-! ### The loops -/

/-- The word of a positive integer below 53, its successor of the double, and its square. -/
theorem level_words : ∀ k < 53, (finite (ofInt (2#32*BitVec.ofNat 32 k + 1#32)) ∧
      val (ofInt (2#32*BitVec.ofNat 32 k + 1#32)) = ((2*k+1 : ℕ) : ℤ)*2^149) ∧
    (finite (ofInt (BitVec.ofNat 32 k*BitVec.ofNat 32 k)) ∧ val (ofInt (BitVec.ofNat 32 k*BitVec.ofNat 32 k)) = ((k*k : ℕ) : ℤ)*2^149) ∧
    finite (fmul (ofInt (BitVec.ofNat 32 k)) (ofInt (BitVec.ofNat 32 k))) ∧
      val (fmul (ofInt (BitVec.ofNat 32 k)) (ofInt (BitVec.ofNat 32 k))) = ((k*k : ℕ) : ℤ)*2^149 := by
  unfold finite; decide +kernel

theorem runF_sound (fx : finite x) (xa : (a:ℝ) ≤ 2^90*real x) (xb : 2^90*real x ≤ b) {n : ℕ} (n1 : n ≤ 52) (m i : ℕ)
    (him : i + m ≤ n) {lo hi δ : ℕ} (fc : finite (loop (bodyF (BitVec.ofNat 32 n) x) i 0x00000000#32))
    (R : Rel lo hi δ (cf (real x) i (n-i+1)) (real (loop (bodyF (BitVec.ofNat 32 n) x) i 0x00000000#32)))
    (ok : AsIf.E1.runF a b m (n-i) lo hi δ f = true) :
    ∃ lo' hi' δ', f lo' hi' δ' = true ∧ finite (loop (bodyF (BitVec.ofNat 32 n) x) (i+m) 0x00000000#32) ∧
      Rel lo' hi' δ' (cf (real x) (i+m) (n-(i+m)+1)) (real (loop (bodyF (BitVec.ofNat 32 n) x) (i+m) 0x00000000#32)) := by
  induction m generalizing i lo hi δ with
  | zero => exact ⟨lo, hi, δ, ok, fc, R⟩
  | succ m ih =>
    rw [AsIf.E1.runF] at ok
    obtain ⟨⟨w1, w2⟩, -, w5, w6⟩ := level_words (n-i) (by omega)
    obtain ⟨lo', hi', δ', ok', f', R'⟩ := float_step (k := n-i) fx xa xb (by omega) (by omega) w1 (by rw [real_of w2]; norm_num)
      w5 (real_of w6) fc R ok
    have next : loop (bodyF (BitVec.ofNat 32 n) x) (i+1) 0x00000000#32 =
        fdiv (fmul (ofInt (BitVec.ofNat 32 (n-i))) (ofInt (BitVec.ofNat 32 (n-i))))
          (fsub (fadd x (ofInt (2#32*BitVec.ofNat 32 (n-i) + 1#32))) (loop (bodyF (BitVec.ofNat 32 n) x) i 0x00000000#32)) := by
      rw [← sub_word (show i ≤ n by omega) (by omega)]; rfl
    rw [← next] at f' R'
    have e : (((n-i)*(n-i) : ℕ) : ℝ)/(real x + 2*((n-i : ℕ) : ℝ) + 1 - cf (real x) i (n-i+1)) = cf (real x) (i+1) (n-(i+1)+1) := by
      rw [show n-(i+1)+1 = n-i by omega, cf]; push_cast; rw [pow_two]
    rw [e] at R'
    have := ih (i+1) (by omega) f' R' (by rwa [show Nat.pred (n-i) = n-(i+1) by rw [Nat.pred_eq_sub_one]; omega] at ok')
    rwa [show i+(m+1) = i+1+m by omega]

theorem runP_sound (fx : finite x) (xa : (a:ℝ) ≤ 2^90*real x) (xb : 2^90*real x ≤ b) {p q : ℕ} (p1 : p ≤ 52) {c0 : DF} (m i : ℕ)
    (him : i + m ≤ p) {lo hi δ : ℕ} (oc : Ok (loop (bodyP (BitVec.ofNat 32 p) x) i c0))
    (R : Rel lo hi δ (cf (real x) (q+i) (p-i+1)) (dv (loop (bodyP (BitVec.ofNat 32 p) x) i c0)))
    (ok : AsIf.E1.runP a b m (p-i) lo hi δ f = true) :
    ∃ lo' hi' δ', f lo' hi' δ' = true ∧ Ok (loop (bodyP (BitVec.ofNat 32 p) x) (i+m) c0) ∧
      Rel lo' hi' δ' (cf (real x) (q+(i+m)) (p-(i+m)+1)) (dv (loop (bodyP (BitVec.ofNat 32 p) x) (i+m) c0)) := by
  induction m generalizing i lo hi δ with
  | zero => exact ⟨lo, hi, δ, ok, oc, R⟩
  | succ m ih =>
    rw [AsIf.E1.runP] at ok
    obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, -⟩ := level_words (p-i) (by omega)
    obtain ⟨lo', hi', δ', ok', f', R'⟩ := pair_step (k := p-i) fx xa xb (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_le_mul (show p-i ≤ 52 by omega) (show p-i ≤ 52 by omega)) w1 (by rw [real_of w2]; norm_num)
      w3 (real_of w4) oc R ok
    have next : loop (bodyP (BitVec.ofNat 32 p) x) (i+1) c0 =
        asif_df_div ⟨ofInt (BitVec.ofNat 32 (p-i)*BitVec.ofNat 32 (p-i)), 0x00000000#32⟩ (asif_df_add
          (asif_df_2sum x (ofInt (2#32*BitVec.ofNat 32 (p-i) + 1#32))) ⟨fneg (loop (bodyP (BitVec.ofNat 32 p) x) i c0).hi,
            fneg (loop (bodyP (BitVec.ofNat 32 p) x) i c0).lo⟩) := by
      rw [← sub_word (show i ≤ p by omega) (by omega)]; rfl
    rw [← next] at f' R'
    have e : (((p-i)*(p-i) : ℕ) : ℝ)/(real x + 2*((p-i : ℕ) : ℝ) + 1 - cf (real x) (q+i) (p-i+1)) = cf (real x) (q+(i+1)) (p-(i+1)+1) := by
      rw [show p-(i+1)+1 = p-i by omega, show q+(i+1) = q+i+1 by omega, cf]; push_cast; rw [pow_two]
    rw [e] at R'
    have := ih (i+1) (by omega) f' R' (by rwa [show Nat.pred (p-i) = p-(i+1) by rw [Nat.pred_eq_sub_one]; omega] at ok')
    rwa [show i+(m+1) = i+1+m by omega]

/-- **One range of inputs.** -/
theorem frac_sound (fx : finite x) (xa : (a:ℝ) ≤ 2^90*real x) (xb : 2^90*real x ≤ b) (x0 : 0 < real x) {n t T : ℕ} (n1 : n ≤ 52)
    (tr : |1/(real x + 1 - cf (real x) n 1) - G (real x)| ≤ t/2^120) (ok : AsIf.E1.fracOk n a b t T = true) :
    Ok (levels n (min n 16) x) ∧ |dv (levels n (min n 16) x) - G (real x)| ≤ T/2^52*G (real x) := by
  obtain ⟨fz, rz⟩ := zero_word
  unfold AsIf.E1.fracOk at ok
  obtain ⟨p, hp⟩ : ∃ p, p = min n 16 := ⟨_, rfl⟩
  rw [show Nat.min n 16 = p from hp.symm] at ok
  have m1 : n - 16 = n - p := by omega
  rw [m1] at ok
  obtain ⟨l1, h1, d1, ok, f1, R1⟩ := runF_sound fx xa xb n1 (n-p) 0 (by omega) (lo := 0) (hi := 0) (δ := 0)
    (by change finite 0x00000000#32; exact fz) (by
      change Rel 0 0 0 0 (real 0x00000000#32)
      rw [rz]; constructor <;> simp) ok
  rw [Nat.zero_add] at f1 R1
  rw [show n-(n-p)+1 = p+1 by omega] at R1
  generalize hc : loop (bodyF (BitVec.ofNat 32 n) x) (n-p) 0x00000000#32 = c at *
  have dc : dv ⟨c, 0x00000000#32⟩ = real c := by unfold dv; dsimp only; rw [rz, add_zero]
  obtain ⟨l2, h2, d2, ok, o2, R2⟩ := runP_sound fx xa xb (p := p) (q := n-p) (c0 := ⟨c, 0x00000000#32⟩) (by omega) p 0 (by omega)
    (by change Ok ⟨c, 0x00000000#32⟩; exact ⟨f1, fz, by dsimp only; rw [rz, abs_zero]; positivity⟩)
    (by change Rel l1 h1 d1 (cf (real x) (n-p+0) (p-0+1)) (dv ⟨c, 0x00000000#32⟩); rw [dc]; exact R1) ok
  rw [Nat.zero_add] at o2 R2
  rw [show n-p+p = n by omega, show p-p+1 = 1 by omega] at R2
  have one := one_neg
  have o1 : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := by
    refine ⟨by unfold finite; decide, ?_⟩
    unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; push_cast; norm_num
  obtain ⟨l3, h3, d3, ok, o3, R3⟩ := pair_step (k := 0) (kk := 1) fx xa xb le_rfl (by norm_num) o1.1 (by rw [o1.2]; norm_num)
    o1.1 (by rw [o1.2]; norm_num) o2 R2 ok
  have out : levels n p x = asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ (asif_df_add (asif_df_2sum x 0x3f800000#32)
      ⟨fneg (loop (bodyP (BitVec.ofNat 32 p) x) p ⟨c, 0x00000000#32⟩).hi, fneg (loop (bodyP (BitVec.ofNat 32 p) x) p ⟨c, 0x00000000#32⟩).lo⟩) := by
    rw [← hc]; rfl
  rw [← hp, out]
  refine ⟨o3, ?_⟩
  generalize asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ (asif_df_add (asif_df_2sum x 0x3f800000#32)
      ⟨fneg (loop (bodyP (BitVec.ofNat 32 p) x) p ⟨c, 0x00000000#32⟩).hi, fneg (loop (bodyP (BitVec.ofNat 32 p) x) p ⟨c, 0x00000000#32⟩).lo⟩) = v at *
  have e : ((1:ℕ):ℝ)/(real x + 2*((0:ℕ):ℝ) + 1 - cf (real x) n 1) = 1/(real x + 1 - cf (real x) n 1) := by norm_num
  rw [e] at R3
  have low := (cf_near x0 n).1
  generalize 1/(real x + 1 - cf (real x) n 1) = r at *
  have r1 := R3.low
  have r3 := R3.near
  rw [Nat.ble_eq] at ok
  have ok : (2:ℝ)^52*(d3*2^30 + t) ≤ T*(l3*2^30) := by exact_mod_cast ok
  have a1 := abs_add_le (dv v - r) (r - G (real x))
  rw [sub_add_sub_cancel] at a1
  have a2 : |dv v - r| ≤ d3/2^90 := by rw [le_div_iff₀ (by positivity)]; linarith
  have T0 := Nat.cast_nonneg (α := ℝ) T
  have a3 : (l3:ℝ)/2^90 ≤ G (real x) := by
    refine le_trans ?_ low
    rw [div_le_iff₀ (by positivity)]; linarith
  calc |dv v - G (real x)| ≤ d3/2^90 + t/2^120 := by linarith
    _ = (2:ℝ)^52*(d3*2^30 + t)/2^172 := by ring
    _ ≤ T*(l3*2^30)/2^172 := by gcongr
    _ = T/2^52*(l3/2^90) := by ring
    _ ≤ _ := by gcongr

/-! ### The truncation error -/

theorem dens_sound {A s : ℕ} (A0 : 0 < A) (m i : ℕ) {c d : ℕ} {k : ℕ → Bool} (hc : (c:ℝ) = 2^(s*i)*den i ((A:ℝ)/2^s))
    (hd : (d:ℝ) = 2^(s*(i+1))*den (i+1) ((A:ℝ)/2^s)) (ok : AsIf.E1.dens A s m i c d k = true) :
    ∃ d : ℕ, (d:ℝ) = 2^(s*(i+1+m))*den (i+1+m) ((A:ℝ)/2^s) ∧ k d = true := by
  induction m generalizing i c d with
  | zero => exact ⟨d, hd, ok⟩
  | succ m ih =>
    have S0 : (0:ℝ) < 2^s := by positivity
    have x0 : (0:ℝ) < (A:ℝ)/2^s := div_pos (by exact_mod_cast A0) S0
    rw [AsIf.E1.dens, AsIf.Program.forceNat_eq, AsIf.Program.forceNat_eq] at ok
    have e : (((A + (2*(i+1)+1)*2^s)*d - (i+1)*(i+1)*2^(2*s)*c : ℕ) : ℝ) = 2^(s*(i+1+1))*den (i+1+1) ((A:ℝ)/2^s) := by
      have g := (den_grow x0 (i+1)).2
      have g0 := den_grow x0 i
      have v : 2^(s*(i+1+1))*den (i+1+1) ((A:ℝ)/2^s) = (A + (2*(i+1)+1)*2^s)*d - (i+1)*(i+1)*2^(2*s)*c := by
        rw [hc, hd, show den (i+1+1) ((A:ℝ)/2^s) = ((A:ℝ)/2^s+2*i+3)*den (i+1) ((A:ℝ)/2^s) - (i+1)^2*den i ((A:ℝ)/2^s) from rfl,
          show s*(i+1+1) = s*i + s + s by ring, show s*(i+1) = s*i + s by ring, show 2*s = s + s by ring]
        simp only [pow_add]
        field_simp
        ring
      have pos : (0:ℝ) < 2^(s*(i+1+1))*den (i+1+1) ((A:ℝ)/2^s) := mul_pos (by positivity) (den_pos x0 _)
      rw [v] at pos ⊢
      have le : (i+1)*(i+1)*2^(2*s)*c ≤ (A + (2*(i+1)+1)*2^s)*d := by
        have : (((i+1)*(i+1)*2^(2*s)*c : ℕ) : ℝ) ≤ (((A + (2*(i+1)+1)*2^s)*d : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [Nat.cast_sub le]; push_cast; ring
    obtain ⟨d', e1, e2⟩ := ih (i+1) hd e ok
    exact ⟨d', by rw [e1, show i+1+1+m = i+1+(m+1) by omega], e2⟩

theorem gap_sound {n s A w u t : ℕ} (ok : AsIf.E1.gapOk n s A w u t = true) :
    0 < A ∧ gap n ((A:ℝ)/2^s)*(w/2^s) + u/2^120 ≤ t/2^120 := by
  unfold AsIf.E1.gapOk at ok
  rw [AsIf.E1.factN_eq, Nat.one_mul, fact_eq] at ok
  have A0 : 0 < A := by
    by_contra c
    have : A = 0 := by omega
    subst this
    have all (m i c d : ℕ) (k : ℕ → Bool) (h : ∀ d, k d = false) : AsIf.E1.dens 0 s m i c d k = false := by
      induction m generalizing i c d with
      | zero => exact h d
      | succ m ih => rw [AsIf.E1.dens, AsIf.Program.forceNat_eq, AsIf.Program.forceNat_eq]; exact ih _ _ _
    exact Bool.false_ne_true ((all _ _ _ _ _ (by intro d; rfl)).symm.trans ok)
  refine ⟨A0, ?_⟩
  have S0 : (0:ℝ) < 2^s := by positivity
  have x0 : (0:ℝ) < (A:ℝ)/2^s := div_pos (by exact_mod_cast A0) S0
  obtain ⟨d, e, ok⟩ := dens_sound A0 n 0 (by simp [den]) (by simp only [den, zero_add, mul_one]; push_cast; field_simp) ok
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨-, ut, ok⟩ := ok
  rw [show 0+1+n = n+1 by omega] at e
  have p := den_pos x0 (n+1)
  have d0 : (0:ℝ) < d := by rw [e]; positivity
  have a0 : (0:ℝ) < A := by exact_mod_cast A0
  have ok : ((n+1).factorial : ℝ)^2*2^(120 + (2*(n+1))*s)*w ≤ ((t:ℝ)-u)*A*d^2 := by
    have : (((n+1).factorial^2*2^(120 + (2*(n+1))*s)*w : ℕ) : ℝ) ≤ (((t-u)*A*d^2 : ℕ) : ℝ) := by exact_mod_cast ok
    push_cast [Nat.cast_sub ut] at this
    exact this
  have g : gap n ((A:ℝ)/2^s) = ((n+1).factorial : ℝ)^2*2^((2*(n+1))*s)*2^s/(A*d^2) := by
    unfold gap
    rw [e, mul_pow, ← pow_mul, show s*(n+1)*2 = 2*(n+1)*s by ring]
    field_simp
  rw [g]
  have h : ((n+1).factorial : ℝ)^2*2^((2*(n+1))*s)*2^s/(A*d^2)*(w/2^s) ≤ ((t:ℝ)-u)/2^120 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((n+1).factorial : ℝ)^2*2^((2*(n+1))*s)*2^s*w*2^120 = ((n+1).factorial : ℝ)^2*2^(120 + (2*(n+1))*s)*w*2^s := by
          rw [pow_add]; ring
      _ ≤ ((t:ℝ)-u)*A*d^2*2^s := by gcongr
      _ = _ := by ring
  rw [sub_div] at h
  linarith

/-- The error of a convergent below a point where it is known. -/
theorem gap_step {n : ℕ} {a b X : ℝ} (a0 : 0 < a) (aX : a ≤ X) (Xb : X ≤ b) :
    G X - num (n+1) X/den (n+1) X ≤ gap n a*(b-a) + (G b - num (n+1) b/den (n+1) b) := by
  have res (t : ℝ) (t0 : 0 < t) : HasDerivAt (fun t => num (n+1) t/den (n+1) t)
      (num (n+1) t/den (n+1) t - 1/t + gap n t) t := by
    have p := den_pos t0 (n+1)
    refine ((hasDerivAt_num t0.ne' n).1.div (hasDerivAt_den t0.ne' n).1 p.ne').congr_deriv ?_
    have c := cross t n
    unfold gap
    rw [Nat.factorial_succ]; push_cast
    field_simp
    linear_combination ((n:ℝ)+1)^2*c
  have g0 : 0 ≤ gap n a := by unfold gap; positivity
  -- `D + gap n a * t` does not decrease
  have mono : MonotoneOn (fun t => G t - num (n+1) t/den (n+1) t + gap n a*t) (Set.Icc X b) := by
    have der (t : ℝ) (ht : X ≤ t) := ((hasDerivAt_G (a0.trans_le (aX.trans ht))).sub (res t (a0.trans_le (aX.trans ht)))).add
      ((hasDerivAt_id t).const_mul (gap n a))
    refine monotoneOn_of_deriv_nonneg (convex_Icc X b) (fun t ht => (der t ht.1).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht; exact (der t ht.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have t0 : 0 < t := a0.trans_le (aX.trans ht.1.le)
      have d := (der t ht.1.le).deriv
      change 0 ≤ deriv (fun t => G t - num (n+1) t/den (n+1) t + gap n a*t) t
      have d' : deriv (fun t => G t - num (n+1) t/den (n+1) t + gap n a*t) t = _ := d
      rw [d']
      have c := (conv_near t0 n).1
      have m := gap_anti a0 n (aX.trans ht.1.le)
      linarith
  have h := mono ⟨le_rfl, Xb⟩ ⟨Xb, le_rfl⟩ Xb
  dsimp only at h
  have := mul_le_mul_of_nonneg_left (show b - X ≤ b - a by linarith) g0
  linarith [mul_sub (gap n a) b X]

/-- **The rows.** -/
theorem rows_sound {n s : ℕ} (n1 : n ≤ 52) (s1 : s ≤ 60) (l : List (ℕ × ℕ × ℕ)) (ok : AsIf.E1.rowsOk n s l = true) :
    (∀ p ∈ l.head?, 0 < p.1 ∧ G ((p.1:ℝ)/2^s) - num (n+1) ((p.1:ℝ)/2^s)/den (n+1) ((p.1:ℝ)/2^s) ≤ p.2.1/2^120) ∧
    ∀ i, ∀ p ∈ l[i]?, ∀ q ∈ l[i+1]?, ∀ x : W, finite x → (p.1:ℝ)/2^s ≤ real x → real x ≤ (q.1:ℝ)/2^s →
      Ok (levels n (min n 16) x) ∧ |dv (levels n (min n 16) x) - G (real x)| ≤ p.2.2/2^52*G (real x) := by
  have S0 : (0:ℝ) < 2^s := by positivity
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [AsIf.E1.rowsOk, Bool.and_eq_true] at ok
    obtain ⟨ok, rest⟩ := ok
    obtain ⟨ih1, ih2⟩ := ih rest
    cases l with
    | nil =>
      obtain ⟨A0, g⟩ := gap_sound ok
      refine ⟨fun p' hp => ?_, fun i p' hp q hq => ?_⟩
      · rw [List.head?_cons, Option.mem_some_iff] at hp
        subst hp
        refine ⟨A0, ?_⟩
        have x0 : (0:ℝ) < (p.1:ℝ)/2^s := div_pos (by exact_mod_cast A0) S0
        have c := (conv_near x0 n).2
        have e : ((2^s : ℕ) : ℝ)/2^s = 1 := by push_cast; exact div_self S0.ne'
        rw [e] at g
        push_cast at g
        linarith
      · rw [List.getElem?_cons_succ] at hq
        simp at hq
    | cons q l =>
      simp only [Bool.and_eq_true, Nat.blt_eq] at ok
      obtain ⟨lt, g, fr⟩ := ok
      obtain ⟨A0, g⟩ := gap_sound g
      have x0 : (0:ℝ) < (p.1:ℝ)/2^s := div_pos (by exact_mod_cast A0) S0
      have hq := (ih1 q (by simp)).2
      rw [Nat.cast_sub lt.le, sub_div] at g
      have err {X : ℝ} (h1 : (p.1:ℝ)/2^s ≤ X) (h2 : X ≤ (q.1:ℝ)/2^s) : G X - num (n+1) X/den (n+1) X ≤ p.2.1/2^120 := by
        have := gap_step (n := n) x0 h1 h2
        linarith
      refine ⟨fun p' hp => ?_, fun i p' hp q' hq' x fx xa xb => ?_⟩
      · rw [List.head?_cons, Option.mem_some_iff] at hp
        subst hp
        exact ⟨A0, err le_rfl (by gcongr)⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.mem_some_iff] at hp hq'
          subst hp hq'
          have X0 := x0.trans_le xa
          have cast (A : ℕ) : ((A*2^(90-s) : ℕ) : ℝ) = 2^90*((A:ℝ)/2^s) := by
            have : (2:ℝ)^90 = 2^(90-s)*2^s := by rw [← pow_add]; congr 1; omega
            rw [this]; push_cast; field_simp
          refine frac_sound fx (by rw [cast]; gcongr) (by rw [cast]; gcongr) X0 n1 ?_ fr
          rw [cf_conv X0, abs_sub_comm, abs_of_nonneg (by linarith [(conv_near X0 n).1])]
          exact err xa xb
        | succ i =>
          rw [List.getElem?_cons_succ] at hp hq'
          exact ih2 i p' hp q' hq' x fx xa xb

end AsIfReal.E1
