import AsIfReal.SinfWave
import AsIfReal.TanfTile

/-!
The vectors of `wavesF` hold the sines and cosines of the small angles of a box: every doubling is one application of the
addition theorems.
-/

namespace AsIfReal.Sinf
open AsIf AsIf.Sinf AsIf.Sweep AsIf.Trig AsIf.Packed AsIfReal AsIfReal.BesselJ AsIfReal.Tanf Real
open AsIf.Tanf (P roundF)
open AsIf.BesselJ (Level levelF)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- What the lanes hold for the angle `x/2^η`. -/
noncomputable def sn (η : ℕ) (x : ℝ) : ℝ := 2^η*sin (x/2^η)
noncomputable def cn (η : ℕ) (x : ℝ) : ℝ := 2^η*(cos (x/2^η) - 1)

theorem sn_le (η : ℕ) (x : ℝ) : |sn η x| ≤ |x| := by
  have p : (0:ℝ) < 2^η := by positivity
  unfold sn
  rw [abs_mul, abs_of_pos p]
  calc 2^η * |sin (x/2^η)| ≤ 2^η * |x/2^η| := mul_le_mul_of_nonneg_left abs_sin_le_abs p.le
    _ = _ := by rw [abs_div, abs_of_pos p]; field_simp

theorem cn_le (η : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cn η x| ≤ |x| := by
  have p : (0:ℝ) < 2^η := by positivity
  have p1 : (1:ℝ) ≤ 2^η := one_le_pow₀ (by norm_num)
  have h : |cos (x/2^η) - 1| ≤ |x/2^η| := by
    have a : |x/2^η| ≤ 1 := by rw [abs_div, abs_of_pos p]; exact (div_le_self (abs_nonneg _) p1).trans hx
    have b := one_sub_sq_div_two_le_cos (x := x/2^η)
    have c := cos_le_one (x/2^η)
    rw [abs_of_nonpos (by linarith)]
    have : (x/2^η)^2 = abs (x/2^η) * abs (x/2^η) := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg (x/2^η)]
  unfold cn
  rw [abs_mul, abs_of_pos p]
  calc 2^η * |cos (x/2^η) - 1| ≤ 2^η * |x/2^η| := by gcongr
    _ = _ := by rw [abs_div, abs_of_pos p]; field_simp

theorem sn_add (η : ℕ) (x σ : ℝ) : sn η (x+σ) = sn η x*cos (σ/2^η) + cn η x*sin (σ/2^η) + 2^η*sin (σ/2^η) := by
  unfold sn cn; rw [add_div, sin_add]; ring

theorem cn_add (η : ℕ) (x σ : ℝ) : cn η (x+σ) = cn η x*cos (σ/2^η) + -sn η x*sin (σ/2^η) + -(2^η*(1 - cos (σ/2^η))) := by
  unfold sn cn; rw [add_div, cos_add]; ring

/-- Two vectors with the sines and the cosines of `n` angles, up to `M` units. -/
def Pair (η n : ℕ) (X : ℕ → ℝ) (M : ℝ) (s c : ℕ) : Prop := ∃ u v : ℕ → ℤ, Holds n u s ∧ Holds n v c ∧
  ∀ i < n, |(u i:ℝ) - 2^54*sn η (X i)| ≤ M ∧ |(v i:ℝ) - 2^54*cn η (X i)| ≤ M

theorem ipack_nonneg {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ ipack 118 f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (ih fun i hi => h i (by omega)) (mul_nonneg (h n (by omega)) (by positivity))

theorem Holds.neg {n : ℕ} {u : ℕ → ℤ} {v : ℕ} (h : Holds n u v) : Holds n (fun i => -u i) (2^56*ones n - v) := by
  have a := h.val
  have e : ipack 118 (fun i => -u i) n = -ipack 118 u n := by
    have := ipack_mul (w := 118) (f := u) (-1:ℤ) (n := n)
    simpa using this
  -- the sum of the two is `2^56` in every lane
  have le : v ≤ 2^56*ones n := by
    have f := (Tanf.Lanes.zero n).add h 1
    have small : ∀ i < n, 0 ≤ 2^55 - u i := fun i hi => by have := (abs_le.mp (h.small i hi)).2; linarith
    have s : (0:ℤ) ≤ ipack 118 (fun i => 2^55 - u i) n := ipack_nonneg small
    have t : ipack 118 (fun i => 2^55 - u i) n = 2^55*ones n - ipack 118 u n := by
      have h1 := ipack_add (w := 118) (f := fun i => 2^55 - u i) (g := u) (n := n)
      have h2 : ipack 118 (fun i => 2^55 - u i + u i) n = 2^55*ones n := by
        have := (ones_fits n).ifits.smul ((2:ℤ)^55)
        unfold IFits at this
        rw [this]
        congr 1
        funext i; push_cast; ring
      rw [h2] at h1
      linarith
    rw [t] at s
    have : (v:ℤ) ≤ ((2^56*ones n : ℕ):ℤ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨?_, fun i hi => by rw [abs_neg]; exact h.small i hi⟩
  rw [Nat.cast_sub le, e, a]; push_cast; ring

theorem Holds.const (n : ℕ) {x : ℤ} {a : ℕ} (hx : |x| ≤ 2^55) (e : (a:ℤ) = 2^55 + x) : Holds n (fun _ => x) (a*ones n) := by
  refine ⟨?_, fun _ _ => hx⟩
  have h1 : ipack 118 (fun _ => x) n = x*ones n := by
    have := (ones_fits n).ifits.smul x
    unfold IFits at this
    rw [this]
    congr 1
    funext i; push_cast; ring
  rw [h1]; push_cast; rw [e]; ring

/-! ### One doubling -/

/-- The error of one lane. -/
theorem lane_sum {C S x u v : ℤ} {Cr Sr U V k M : ℝ} (hC : |(C:ℝ)/2^56 - Cr| ≤ 2/2^56) (hS : |(S:ℝ)/2^56 - Sr| ≤
    2/2^56) (hx : |(x:ℝ) - 2^54*k| ≤ 2)
    (hu : |(u:ℝ) - 2^54*U| ≤ M) (hv : |(v:ℝ) - 2^54*V| ≤ M) (hU : |U| ≤ 1/4) (hV : |V| ≤ 1/4) (hM : M ≤ 128) (C0 : 0 ≤ Cr)
        (C1 : Cr ≤ 1)
    (S0 : 0 ≤ Sr) (S1 : Sr ≤ 1/32) : |(near56 (C*u + S*v + 2^56*x) : ℝ) - 2^54*(U*Cr + V*Sr + k)| ≤ M*33/32+4 := by
  have size {u : ℤ} {U : ℝ} (hu : |(u:ℝ) - 2^54*U| ≤ M) (hU : |U| ≤ 1/4) : |(u:ℝ)| ≤ 2^53 := by
    have := abs_sub_abs_le_abs_sub (u:ℝ) (2^54*U)
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)] at this
    have : (2:ℝ)^54*|U| ≤ 2^54*(1/4) := by gcongr
    linarith [show (2:ℝ)^54*(1/4) + 128 ≤ 2^53 by norm_num]
  have su := size hu hU
  have sv := size hv hV
  have M0 : 0 ≤ M := (abs_nonneg _).trans hu
  have n := near56_near (C*u + S*v + 2^56*x)
  have t1 : |((C:ℝ)/2^56 - Cr)*u| ≤ 1/4 := by
    rw [abs_mul]
    calc _ ≤ 2/2^56*(2:ℝ)^53 := by gcongr
      _ = _ := by norm_num
  have t2 : |((S:ℝ)/2^56 - Sr)*v| ≤ 1/4 := by
    rw [abs_mul]
    calc _ ≤ 2/2^56*(2:ℝ)^53 := by gcongr
      _ = _ := by norm_num
  have t3 : |Cr*((u:ℝ) - 2^54*U)| ≤ 1*M := by rw [abs_mul, abs_of_nonneg C0]; gcongr
  have t4 : |Sr*((v:ℝ) - 2^54*V)| ≤ 1/32*M := by rw [abs_mul, abs_of_nonneg S0]; gcongr
  have e : ((C*u + S*v + 2^56*x : ℤ):ℝ)/2^56 - 2^54*(U*Cr + V*Sr + k) =
      ((C:ℝ)/2^56 - Cr)*u + ((S:ℝ)/2^56 - Sr)*v + Cr*((u:ℝ) - 2^54*U) + Sr*((v:ℝ) - 2^54*V) + ((x:ℝ) - 2^54*k) :=
          by push_cast; ring
  have m : |((C*u + S*v + 2^56*x : ℤ):ℝ)/2^56 - 2^54*(U*Cr + V*Sr + k)| ≤ 1/4 + 1/4 + 1*M + 1/32*M + 2 := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ hx)
    refine (abs_add_le _ _).trans (add_le_add ?_ t4)
    refine (abs_add_le _ _).trans (add_le_add ?_ t3)
    exact (abs_add_le _ _).trans (add_le_add t1 t2)
  refine (abs_sub_le _ _ _).trans ((add_le_add n m).trans ?_)
  linarith

theorem lane_small {z : ℤ} {Z M : ℝ} (M1 : M ≤ 128) (h : |(z:ℝ) - 2^54*Z| ≤ M*33/32+4) (hZ : |Z| ≤ 1/4) : |z| ≤ 2^55 := by
  have a := abs_sub_abs_le_abs_sub (z:ℝ) (2^54*Z)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)] at a
  have b : (2:ℝ)^54*|Z| ≤ 2^54*(1/4) := by gcongr
  have d : M*33/32+4 ≤ 136 := by linarith
  have k := h.trans d
  clear h d
  have c : |(z:ℝ)| ≤ 2^55 := by linarith [show (2:ℝ)^54*(1/4) + 136 ≤ 2^55 by norm_num]
  exact_mod_cast c

theorem more {a M : ℝ} (M0 : 0 ≤ M) (h : a ≤ M) : a ≤ M*33/32+4 := by linarith

/-- The four numbers of a rotation by `θ = E/2^331`. -/
theorem turn_words {η E : ℕ} (hη : η ≤ 40) (hE : (E:ℝ)/2^331 ≤ 1/32) :
    |((sinN E/2^64 : ℕ):ℝ)/2^56 - sin (E/2^331)| ≤ 2/2^56 ∧ |((cosN E/2^64 : ℕ):ℝ)/2^56 - cos (E/2^331)| ≤ 2/2^56 ∧
    |((sinN E/2^(66-η) : ℕ):ℝ) - 2^54*(2^η*sin (E/2^331))| ≤ 2 ∧ |(((2^120-cosN E)/2^(66-η) : ℕ):ℝ)
        - 2^54*(2^η*(1 - cos (E/2^331)))| ≤ 2 ∧
    sinN E/2^64 ≤ 2^56 ∧ cosN E/2^64 ≤ 2^56 := by
  obtain ⟨hs, hc, s1, c1⟩ := wave_small hE
  generalize sinN E = s at *
  generalize cosN E = c at *
  generalize sin ((E:ℝ)/2^331) = S at *
  generalize cos ((E:ℝ)/2^331) = C at *
  have a {n : ℕ} {X : ℝ} (h : |(n:ℝ)/2^120 - X| ≤ 8/2^120) : |((n/2^64 : ℕ):ℝ)/2^56 - X| ≤ 2/2^56 := by
    have f := floor_two n 64
    have e : (n:ℝ)/2^120 = (n:ℝ)/2^64/2^56 := by rw [div_div, ← pow_add]
    rw [e] at h
    have h := abs_le.mp h
    have k : (8:ℝ)/2^120 ≤ 1/2^56 := by norm_num
    have k2 : (2:ℝ)/2^56 = 1/2^56 + 1/2^56 := by ring
    have f1 : ((n/2^64 : ℕ):ℝ)/2^56 ≤ (n:ℝ)/2^64/2^56 := by gcongr; exact f.1
    have f2 : (n:ℝ)/2^64/2^56 ≤ ((n/2^64 : ℕ):ℝ)/2^56 + 1/2^56 := by rw [← add_div]; gcongr; exact f.2
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have b {n : ℕ} {X : ℝ} (h : |(n:ℝ)/2^120 - X| ≤ 8/2^120) : |((n/2^(66-η) : ℕ):ℝ) - 2^54*(2^η*X)| ≤ 2 := by
    have f := floor_two n (66-η)
    have p : (0:ℝ) < 2^54*2^η := by positivity
    have e : (n:ℝ)/2^(66-η) = 2^54*2^η*((n:ℝ)/2^120) := by
      have : (2:ℝ)^120 = 2^54*2^η*2^(66-η) := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [this]; field_simp
    have h' : |2^54*2^η*((n:ℝ)/2^120) - 2^54*(2^η*X)| ≤ 1/2 := by
      rw [show 2^54*2^η*((n:ℝ)/2^120) - 2^54*(2^η*X) = 2^54*2^η*((n:ℝ)/2^120 - X) by ring, abs_mul, abs_of_pos p]
      have : (2:ℝ)^η ≤ 2^40 := pow_le_pow_right₀ (by norm_num) hη
      calc _ ≤ (2:ℝ)^54*2^40*(8/2^120) := by gcongr
        _ ≤ _ := by norm_num
    rw [← e] at h'
    have h' := abs_le.mp h'
    rw [abs_le]; constructor <;> linarith [f.1, f.2, h'.1, h'.2]
  have hc' : |((2^120-c : ℕ):ℝ)/2^120 - (1-C)| ≤ 8/2^120 := by
    have : ((2^120-c : ℕ):ℝ)/2^120 - (1-C) = -((c:ℝ)/2^120 - C) := by rw [Nat.cast_sub c1]; push_cast; field_simp; ring
    rw [this, abs_neg]
    exact hc.trans (by gcongr; norm_num)
  exact ⟨a hs, a (hc.trans (by gcongr; norm_num)), b hs, b hc', by omega, by omega⟩

theorem turnsF_succ (η cnt E n one s c : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : turnsF η (cnt+1) E n one s c f =
    roundF one ((2^57-1)*one) (cosN E/2^64*s + sinN E/2^64*c + 2^56*(2^55 + sinN E/2^(66-η))*one)
        (cosN E/2^64 + sinN E/2^64 + 2^56) fun s' =>
    roundF one ((2^57-1)*one) (cosN E/2^64*c + sinN E/2^64*(2^56*one-s) + 2^56*(2^55 - (2^120-cosN E)/2^(66-η))*one)
        (cosN E/2^64 + sinN E/2^64 + 2^56) fun c' =>
    turnsF η cnt (E+E) (n+n) (one + one*2^(118*n)) (s + s'*2^(118*n)) (c + c'*2^(118*n)) f := by
  have h (a n : ℕ) : Nat.shiftRight a n = a/2^n := Nat.shiftRight_eq_div_pow _ _
  have e : turnsF η (cnt+1) E n one s c f = wave E fun sE cE =>
      forceNat (Nat.shiftRight sE 64) fun S => forceNat (Nat.shiftRight cE 64) fun C =>
      forceNat (Nat.shiftRight sE (Nat.sub 66 η)) fun x => forceNat (Nat.shiftRight (Nat.sub (Nat.pow 2 120) cE)
          (Nat.sub 66 η)) fun y =>
      forceNat (Nat.pow 2 (Nat.mul 118 n)) fun top => forceNat (Nat.mul (2^57-1) one)
          fun mask => forceNat (Nat.sub (Nat.mul (2^56) one) s) fun ns =>
      forceNat (Nat.add (Nat.add C S) (2^56)) fun bias =>
      roundF one mask (Nat.add (Nat.add (Nat.mul C s) (Nat.mul S c)) (Nat.mul (Nat.mul (2^56) (Nat.add (2^55) x)) one))
          bias fun s' =>
      roundF one mask (Nat.add (Nat.add (Nat.mul C c) (Nat.mul S ns)) (Nat.mul (Nat.mul (2^56) (Nat.sub (2^55) y)) one))
          bias fun c' =>
      forceNat (Nat.add s (Nat.mul s' top)) fun s => forceNat (Nat.add c (Nat.mul c' top))
          fun c => forceNat (Nat.add one (Nat.mul one top)) fun one =>
      turnsF η cnt (Nat.add E E) (Nat.add n n) one s c f := rfl
  rw [e, wave_eq]
  simp only [forceNat_eq, h]
  rfl

/-- Two products and a constant, rounded. -/
theorem round_two {n : ℕ} {u v : ℕ → ℤ} {s c C S a : ℕ} {x : ℤ} (hu : Holds n u s) (hv : Holds n v c) (hx : |x| ≤ 2^55)
    (ea : (a:ℤ) = 2^55 + x)
    (hC : C ≤ 2^56) (hS : S ≤ 2^56) (small : ∀ i < n, |(near56 (C*u i + S*v i + 2^56*x) : ℤ)| ≤ 2^55) :
    ∃ w, Holds n (fun i => near56 (C*u i + S*v i + 2^56*x)) w ∧
      ∀ f : ℕ → Bool, roundF (ones n) ((2^57-1)*ones n) (C*s + S*c + 2^56*a*ones n) (C + S + 2^56) f = f w := by
  have l := (((Tanf.Lanes.zero n).add hu C).add hv S).add (Holds.const n hx ea) (2^56)
  have g : (fun i => 0 + (C:ℤ)*u i + S*v i + ((2^56 : ℕ):ℤ)*x) = fun i => (C:ℤ)*u i + S*v i + 2^56*x :=
      by funext i; push_cast; ring
  have e1 : 0 + C*s + S*c + 2^56*(a*ones n) = C*s + S*c + 2^56*a*ones n := by ring
  have e2 : 0 + C + S + 2^56 = C + S + 2^56 := by ring
  rw [e1, e2] at l
  have l : Tanf.Lanes n (fun i => (C:ℤ)*u i + S*v i + 2^56*x) (C*s + S*c + 2^56*a*ones n) (C + S + 2^56) := by rw [← g]; exact l
  exact roundF_spec l (by omega) small

theorem turn_spec {η n E : ℕ} (hη3 : 3 ≤ η) (hη : η ≤ 40) {X : ℕ → ℝ} (hX : ∀ i < n, |X i| ≤ 1/4) (hX' : ∀ i < n,
    |X i + scaled η E| ≤ 1/4)
    (σ1 : scaled η E ≤ 1/4) {M : ℝ} (M0 : 0 ≤ M) (M1 : M ≤ 128) {s c : ℕ} (h : Pair η n X M s c) :
    ∃ s' c', Pair η (n+n) (fun i => if i < n then X i else X (i-n) + scaled η E) (M*33/32+4) s' c' ∧
      ∀ (cnt : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool), turnsF η (cnt+1) E n (ones n) s c f = turnsF η cnt (E+E) (n+n) (ones (n+n))
          s' c' f := by
  have p : (0:ℝ) < 2^η := by positivity
  have p8 : (8:ℝ) ≤ 2^η := by
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hη3
  have eθ : scaled η E/2^η = (E:ℝ)/2^331 := by unfold scaled; field_simp
  have θ0 : (0:ℝ) ≤ (E:ℝ)/2^331 := by positivity
  have θ1 : (E:ℝ)/2^331 ≤ 1/32 := by rw [← eθ, div_le_iff₀ p]; linarith
  obtain ⟨hS, hC, hx, hy, S1, C1⟩ := turn_words hη θ1
  have Sr0 : 0 ≤ sin ((E:ℝ)/2^331) := sin_nonneg_of_nonneg_of_le_pi θ0 (by linarith [pi_gt_three])
  have Sr1 : sin ((E:ℝ)/2^331) ≤ 1/32 := (sin_le θ0).trans θ1
  have Cr1 := cos_le_one ((E:ℝ)/2^331)
  have Cr0 : 0 ≤ cos ((E:ℝ)/2^331) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  obtain ⟨u, v, hu, hv, near⟩ := h
  have e := fun cnt => turnsF_succ η cnt E n (ones n) s c
  generalize sinN E/2^64 = S at *
  generalize cosN E/2^64 = C at *
  generalize sinN E/2^(66-η) = x at *
  generalize (2^120-cosN E)/2^(66-η) = y at *
  have addS (i : ℕ) := sn_add η (X i) (scaled η E)
  have addC (i : ℕ) := cn_add η (X i) (scaled η E)
  have h0 := scaled_nonneg η E
  have kS := sn_le η (scaled η E)
  have kC := cn_le η (x := scaled η E) (by rw [abs_of_nonneg h0]; linarith)
  rw [abs_of_nonneg h0] at kS kC
  unfold sn at kS
  unfold cn at kC
  rw [eθ] at addS addC kS kC
  generalize sin ((E:ℝ)/2^331) = Sr at *
  generalize cos ((E:ℝ)/2^331) = Cr at *
  have kS := abs_le.mp (kS.trans σ1)
  have kC := abs_le.mp (kC.trans σ1)
  have cast (z : ℕ) : (z:ℝ) = ((z:ℤ):ℝ) := (Int.cast_natCast z).symm
  have hx1 := abs_le.mp hx
  have hy1 := abs_le.mp hy
  have x1 : x ≤ 2^55 := by
    have : (x:ℝ) ≤ 2^55 := by linarith [show (2:ℝ)^54*(1/4) + 2 ≤ 2^55 by norm_num,
        mul_le_mul_of_nonneg_left kS.2 (show (0:ℝ) ≤ 2^54 by positivity)]
    exact_mod_cast this
  have y1 : y ≤ 2^55 := by
    have : 2^η*(1-Cr) ≤ 1/4 := by linarith [kC.1]
    have : (y:ℝ) ≤ 2^55 := by linarith [show (2:ℝ)^54*(1/4) + 2 ≤ 2^55 by norm_num,
        mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2^54 by positivity)]
    exact_mod_cast this
  rw [cast] at hS hC hx hy
  have U1 (i : ℕ) (hi : i < n) : |sn η (X i)| ≤ 1/4 := (sn_le η _).trans (hX i hi)
  have V1 (i : ℕ) (hi : i < n) : |cn η (X i)| ≤ 1/4 := (cn_le η ((hX i hi).trans (by norm_num))).trans (hX i hi)
  have U2 (i : ℕ) (hi : i < n) : |sn η (X i + scaled η E)| ≤ 1/4 := (sn_le η _).trans (hX' i hi)
  have V2 (i : ℕ) (hi : i < n) : |cn η (X i + scaled η E)| ≤ 1/4 := (cn_le η ((hX' i hi).trans (by norm_num))).trans (hX' i hi)
  -- the new lanes
  have hy' : |((-(y:ℤ) : ℤ):ℝ) - 2^54*(-(2^η*(1-Cr)))| ≤ 2 := by
    rw [show ((-(y:ℤ) : ℤ):ℝ) - 2^54*(-(2^η*(1-Cr))) = -(((y:ℤ):ℝ) - 2^54*(2^η*(1-Cr))) by push_cast; ring, abs_neg]; exact hy
  have n1 : ∀ i < n, |(near56 (C*u i + S*v i + 2^56*x) : ℝ) - 2^54*sn η (X i + scaled η E)| ≤ M*33/32+4 := fun i hi => by
    rw [addS]; exact lane_sum hC hS hx (near i hi).1 (near i hi).2 (U1 i hi) (V1 i hi) M1 Cr0 Cr1 Sr0 Sr1
  have n2 : ∀ i < n, |(near56 (C*v i + S*(-u i) + 2^56*(-(y:ℤ))) : ℝ) - 2^54*cn η (X i + scaled η E)| ≤ M*33/32+4 :=
      fun i hi => by
    rw [addC]
    refine lane_sum hC hS hy' (near i hi).2 ?_ (V1 i hi) (by rw [abs_neg]; exact U1 i hi) M1 Cr0 Cr1 Sr0 Sr1
    rw [show ((-u i : ℤ):ℝ) - 2^54*(-sn η (X i)) = -((u i:ℝ) - 2^54*sn η (X i)) by push_cast; ring, abs_neg]; exact (near i hi).1
  obtain ⟨s', hs', fs⟩ := round_two hu hv (x := x) (a := 2^55 + x) (by rw [Nat.abs_cast]; exact_mod_cast x1)
    (by push_cast; ring) C1 S1
    (fun i hi => lane_small M1 (n1 i hi) (U2 i hi))
  obtain ⟨c', hc', fc⟩ := round_two hv (Holds.neg hu) (x := -(y:ℤ)) (a := 2^55 - y)
    (by rw [abs_neg, Nat.abs_cast]; exact_mod_cast y1)
    (by rw [Nat.cast_sub y1]; push_cast; ring) C1 S1 (fun i hi => lane_small M1 (n2 i hi) (V2 i hi))
  refine ⟨s + s'*2^(118*n), c + c'*2^(118*n), ⟨_, _, hu.append hs', hv.append hc', fun i hi => ?_⟩, fun cnt f => ?_⟩
  · dsimp only
    split
    · rename_i lt
      have := near i lt
      exact ⟨more M0 this.1, more M0 this.2⟩
    · exact ⟨n1 (i-n) (by omega), n2 (i-n) (by omega)⟩
  · rw [e, fs, fc, ones_double]

/-! ### All doublings -/

theorem turnsF_spec {η : ℕ} (hη3 : 3 ≤ η) (hη : η ≤ 40) (cnt : ℕ) : ∀ (E n : ℕ) (X : ℕ → ℝ) (M : ℝ) (s c : ℕ), 0 < n →
    (∀ i < n*2^cnt, |place n X (scaled η E) i| ≤ 1/4) → ((2^cnt/2 : ℕ):ℝ)*scaled η E ≤ 1/4 → 0 ≤ M → (M+128)*(33/32)^cnt ≤
        256 → Pair η n X M s c →
    ∃ s' c', Pair η (n*2^cnt) (place n X (scaled η E)) ((M+128)*(33/32)^cnt - 128) s' c' ∧ ∀ f : ℕ → ℕ → ℕ → ℕ → Bool,
      turnsF η cnt E n (ones n) s c f = f (n*2^cnt) (ones (n*2^cnt)) s' c' := by
  induction cnt with
  | zero =>
    intro E n X M s c n0 hX hσ M0 M1 h
    refine ⟨s, c, ?_, fun f => ?_⟩
    · obtain ⟨u, v, hu, hv, near⟩ := h
      rw [pow_zero, Nat.mul_one]
      refine ⟨u, v, hu, hv, fun i hi => ?_⟩
      rw [place_self X _ hi]
      simpa using near i hi
    · rw [pow_zero, Nat.mul_one]; rfl
  | succ cnt ih =>
    intro E n X M s c n0 hX hσ M0 M1 h
    have p2 : (1:ℝ) ≤ 2^cnt := one_le_pow₀ (by norm_num)
    have σ0 := scaled_nonneg η E
    have h2 : ((2^(cnt+1)/2 : ℕ):ℝ) = 2^cnt := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]; push_cast; rfl
    rw [h2] at hσ
    have σ1 : scaled η E ≤ 1/4 := le_trans (by nlinarith) hσ
    have n2 : n + n ≤ n*2^(cnt+1) := by
      have : 1 ≤ 2^cnt := Nat.one_le_two_pow
      rw [pow_succ]; nlinarith
    have r1 : (1:ℝ) ≤ (33/32)^(cnt+1) := one_le_pow₀ (by norm_num)
    have M128 : M ≤ 128 := by nlinarith
    obtain ⟨s1, c1, h1, e⟩ := turn_spec hη3 hη (X := X) (E := E)
      (fun i hi => by have := hX i (by omega); rwa [place_self X _ hi] at this)
      (fun i hi => by have := hX (i+n) (by omega); rwa [place_next X _ hi] at this) σ1 M0 M128 h
    have pl : ∀ i, place (n+n) (fun i => if i < n then X i else X (i-n) + scaled η E) (scaled η (E+E))
        i = place n X (scaled η E) i := fun i => by
      rw [scaled_two]; exact place_double n0 X _ i
    have nn : (n+n)*2^cnt = n*2^(cnt+1) := by rw [pow_succ]; ring
    have m : (M*33/32+4+128)*(33/32)^cnt = (M+128)*(33/32)^(cnt+1) := by rw [pow_succ]; ring
    obtain ⟨s2, c2, h2, e'⟩ := ih (E+E) (n+n) _ (M*33/32+4) s1 c1 (by omega)
        (fun i hi => by rw [pl]; exact hX i (by rw [← nn]; exact hi))
      (by
        rw [scaled_two]
        have : ((2^cnt/2 : ℕ):ℝ) ≤ 2^cnt/2 := by
          have := Nat.cast_div_le (α := ℝ) (m := 2^cnt) (n := 2)
          push_cast at this; exact this
        nlinarith)
      (by linarith) (by rw [m]; exact M1) h1
    rw [nn, m] at h2
    refine ⟨s2, c2, ?_, fun f => by rw [e, e', nn]⟩
    obtain ⟨u, v, hu, hv, near⟩ := h2
    exact ⟨u, v, hu, hv, fun i hi => by rw [← pl]; exact near i hi⟩

/-! ### The vectors of an arc -/
/-- The constants of a level, for any vector of ones. -/
def level (one t g : ℕ) : Level := ⟨t*one, (2^g-1)*one, (2^113+2*t-1)*one⟩

theorem level_eq (one t g : ℕ) (f : Level → Bool) : levelF one t g f = f (level one t g) := by
  unfold levelF; simp only [forceNat_eq]; rfl


/-- What `wavesF` checks and computes. -/
structure WavesOk (E1 E2 : ℕ) (w : Waves) : Prop where
  ab : w.v.a + w.v.b ≤ 14
  eta3 : 3 ≤ w.v.eta
  eta : w.v.eta ≤ 40
  one : w.v.one = ones (2^w.v.a*2^w.v.b)
  pair : Pair w.v.eta (2^w.v.a*2^w.v.b) (lane w.v.eta E1 E2 w.v.a w.v.b) 80 w.sn w.cs
  ns : w.ns = 2^56*ones (2^w.v.a*2^w.v.b) - w.sn
  reach : scaled w.v.eta (reach E1 E2 w.v.a w.v.b) ≤ 1/4
  w1 : 2^54*scaled w.v.eta (Tanf.reach E1 E2 w.v.a w.v.b) + 120 ≤ w.v.w1
  l1 : w.v.l1 = lvl (2^w.v.a*2^w.v.b) thr 87
  l2 : w.v.l2 = lvl (2^w.v.a*2^w.v.b) (2*thr) 85
  tp : w.v.tp = 2^113*ones (2^w.v.a*2^w.v.b)

theorem wavesF_spec {E1 E2 a b eta : ℕ} {f : Waves → Bool} (ok : wavesF E1 E2 a b eta f = true) :
    ∃ w, f w = true ∧ WavesOk E1 E2 w ∧ w.v.a = a ∧ w.v.b = b := by
  unfold wavesF at ok
  rw [forceNat_eq, forceNat_eq, Bool.and_eq_true] at ok
  obtain ⟨g, ok⟩ := ok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at g
  obtain ⟨⟨hC, hab⟩, h3, h40⟩ := g
  have hs (x n : ℕ) : Nat.shiftRight x n = x/2^n := Nat.shiftRight_eq_div_pow _ _
  have hR : Nat.add (Nat.mul (Nat.div (Nat.pow 2 a) 2) E1) (Nat.mul (Nat.div (Nat.pow 2 b) 2) E2) = Tanf.reach E1 E2 a b := rfl
  rw [hR] at ok hC
  rw [hs] at ok hC
  rw [wave_eq] at ok
  simp only [forceNat_eq, hs, level_eq] at ok
  change a + b ≤ 14 at hab
  change _/2^(277-eta) < _ at hC
  have ok : turnsF eta a E1 1 1 (2^55 - sinN (Tanf.reach E1 E2 a b)/2^(66-eta))
      (2^55 - (2^120 - cosN (Tanf.reach E1 E2 a b))/2^(66-eta)) (fun n one s c =>
      turnsF eta b E2 n one s c fun _ one s c => f ⟨⟨a, b, eta, one, [], Tanf.reach E1 E2 a b/2^(277-eta) + 128, 0, 0,
        level one thr 87, level one (2*thr) 85, 2^113*one⟩, s, c, 2^56*one - s⟩) = true := ok
  set R := Tanf.reach E1 E2 a b
  have x0 := scaled_nonneg eta R
  have sh := scaled_shift (η := eta) (g := 54) (by omega) R
  rw [show 331-54-eta = 277-eta by omega] at sh
  have hx : scaled eta R ≤ 1/4 := by
    have : ((R/2^(277-eta) : ℕ):ℝ) + 1 ≤ 2^52 := by exact_mod_cast hC
    linarith [sh.2]
  have p : (0:ℝ) < 2^eta := by positivity
  have p8 : (8:ℝ) ≤ 2^eta := by
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h3
  have eθ : scaled eta R/2^eta = (R:ℝ)/2^331 := by unfold scaled; field_simp
  have θ1 : (R:ℝ)/2^331 ≤ 1/32 := by rw [← eθ, div_le_iff₀ p]; linarith
  obtain ⟨-, -, hs1, hc1, -, -⟩ := turn_words h40 θ1
  have hs0 := sn_le eta (-scaled eta R)
  have hc0 := cn_le eta (x := -scaled eta R) (by rw [abs_neg, abs_of_nonneg x0]; linarith)
  have es : sn eta (-scaled eta R) = -(2^eta*sin ((R:ℝ)/2^331)) := by unfold sn; rw [neg_div, eθ, sin_neg]; ring
  have ec : cn eta (-scaled eta R) = -(2^eta*(1 - cos ((R:ℝ)/2^331))) := by unfold cn; rw [neg_div, eθ, cos_neg]; ring
  rw [es, abs_neg, abs_neg, abs_of_nonneg x0] at hs0
  rw [ec, abs_neg, abs_neg, abs_of_nonneg x0] at hc0
  -- the first lane
  have first {x : ℕ} {k : ℝ} (h : |(x:ℝ) - 2^54*k| ≤ 2) (hk : |k| ≤ scaled eta R) : Holds 1 (fun _ => -(x:ℤ)) (2^55 - x) ∧
      |((-(x:ℤ) : ℤ):ℝ) - 2^54*(-k)| ≤ 2 := by
    have h' := abs_le.mp h
    have k' := abs_le.mp (hk.trans hx)
    have x1 : x ≤ 2^55 := by
      have : (x:ℝ) ≤ 2^55 := by linarith [show (2:ℝ)^54*(1/4) + 2 ≤ 2^55 by norm_num]
      exact_mod_cast this
    have o1 : ones 1 = 1 := by decide
    refine ⟨?_, ?_⟩
    · have := Holds.const 1 (x := -(x:ℤ)) (a := 2^55 - x) (by rw [abs_neg, Nat.abs_cast]; exact_mod_cast x1)
        (by rw [Nat.cast_sub x1]; push_cast; ring)
      rwa [o1, Nat.mul_one] at this
    · rw [show ((-(x:ℤ) : ℤ):ℝ) - 2^54*(-k) = -((x:ℝ) - 2^54*k) by push_cast; ring, abs_neg]; exact h
  obtain ⟨S1, S2⟩ := first hs1 hs0
  obtain ⟨C1, C2⟩ := first hc1 hc0
  have seed : Pair eta 1 (fun _ => -scaled eta R) 2 (2^55 - sinN R/2^(66-eta)) (2^55 - (2^120 - cosN R)/2^(66-eta)) :=
    ⟨_, _, S1, C1, fun i _ => by dsimp only; rw [es, ec]; exact ⟨S2, C2⟩⟩
  clear first S1 S2 C1 C2 hs0 hc0 es ec hs1 hc1
  generalize 2^55 - sinN R/2^(66-eta) = s0 at *
  generalize 2^55 - (2^120 - cosN R)/2^(66-eta) = c0 at *
  -- the two rounds of doublings
  have s1 := scaled_nonneg eta E1
  have s2 := scaled_nonneg eta E2
  have e := reach_eq eta E1 E2 a b
  have b1 : 0 ≤ ((2^a/2 : ℕ):ℝ)*scaled eta E1 := mul_nonneg (Nat.cast_nonneg _) s1
  have b2 : 0 ≤ ((2^b/2 : ℕ):ℝ)*scaled eta E2 := mul_nonneg (Nat.cast_nonneg _) s2
  have small : ∀ l < 2^a*2^b, |lane eta E1 E2 a b l| ≤ 1/4 := fun l hl => (lane_le hl).trans hx
  have p1 : ∀ i < 1*2^a, place 1 (fun _ => -scaled eta R) (scaled eta E1) i = lane eta E1 E2 a b i := fun i hi => by
    rw [Nat.one_mul] at hi
    unfold place lane; rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.div_one]; simp [R]
  have pb : 0 < 2^b := by positivity
  have r14 : (33/32:ℝ)^14 ≤ 1.6 := by norm_num
  have ra : (1:ℝ) ≤ (33/32)^a := one_le_pow₀ (by norm_num)
  have rb : (1:ℝ) ≤ (33/32)^b := one_le_pow₀ (by norm_num)
  have rab : (33/32:ℝ)^a*(33/32)^b ≤ 1.6 := by
    rw [← pow_add]; exact (pow_le_pow_right₀ (by norm_num) hab).trans r14
  have ra2 : (33/32:ℝ)^a ≤ 1.6 := by nlinarith
  have o1 : ones 1 = 1 := by decide
  obtain ⟨s', c', h1, e1⟩ := turnsF_spec h3 h40 a E1 1 _ 2 s0 c0 one_pos
    (fun i hi => by rw [p1 i hi]; rw [Nat.one_mul] at hi; exact small i (lt_of_lt_of_le hi (Nat.le_mul_of_pos_right _ pb)))
    (by linarith) (by norm_num) (by linarith) seed
  rw [Nat.one_mul] at h1 e1 p1
  have p2 : ∀ i, place (2^a) (place 1 (fun _ => -scaled eta R) (scaled eta E1)) (scaled eta E2)
      i = lane eta E1 E2 a b i := fun i => by
    have m : i%2^a < 2^a := Nat.mod_lt _ (by positivity)
    unfold place lane; rw [Nat.div_one]
  have mm : ((2+128)*(33/32:ℝ)^a - 128 + 128)*(33/32)^b = 130*((33/32)^a*(33/32)^b) := by ring
  obtain ⟨s2', c2', h2, e2⟩ := turnsF_spec h3 h40 b E2 (2^a) _ _ s' c' (by positivity) (fun i hi => by rw [p2]; exact small i hi)
    (by linarith) (by linarith) (by rw [mm]; linarith) h1
  rw [o1] at e1
  rw [e1, e2] at ok
  refine ⟨_, ok, ⟨hab, h3, h40, rfl, ?_, rfl, hx, ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
  · obtain ⟨u, v, hu, hv, near⟩ := h2
    refine ⟨u, v, hu, hv, fun i hi => ?_⟩
    have := near i hi
    rw [p2, mm] at this
    constructor <;> [refine this.1.trans ?_; refine this.2.trans ?_] <;> linarith
  · push_cast; linarith [sh.2]

end AsIfReal.Sinf
