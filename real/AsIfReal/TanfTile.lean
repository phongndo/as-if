import AsIfReal.TanfTans
import AsIfReal.TanfTan

/-!
The vectors of an arc, and the sum over the powers in one box.
-/

namespace AsIfReal.Tanf
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed AsIf.Tanf AsIfReal.BesselJ Real
open AsIf.BesselJ (Level levelF bad scan)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

theorem levelF_eq (n t g : ℕ) (f : Level → Bool) : levelF (ones n) t g f = f (lvl n t g) := by
  unfold levelF; simp only [forceNat_eq]; rfl

theorem tanAt_small {η : ℕ} (hη : 4 ≤ η) {x : ℝ} (hx : |x| ≤ 1/4) : |tanAt η x| ≤ 33/32*|x| := by
  have p : (0:ℝ) < 2^η := by positivity
  have p16 : (16:ℝ) ≤ 2^η := by
    calc (16:ℝ) = 2^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hη
  have hh : |x/2^η| ≤ 1/64 := by rw [abs_div, abs_of_pos p, div_le_iff₀ p]; linarith
  have t := tan_near hh
  have g : ∀ a ∈ G, (0:ℚ) ≤ a := by decide +kernel
  have z1 : (x/2^η)^2 ≤ 1/2^12 := by rw [← sq_abs]; nlinarith [abs_nonneg (x/2^η)]
  have g0 := ev_nonneg g (sq_nonneg (x/2^η))
  have g1 : ev G ((x/2^η)^2) ≤ 65/64 := (ev_mono g (sq_nonneg _) z1).trans (by simp only [ev, G]; norm_num)
  have b : |tan (x/2^η)| ≤ 33/32*|x/2^η| := by
    have h1 := abs_sub_abs_le_abs_sub (tan (x/2^η)) (x/2^η*ev G ((x/2^η)^2))
    rw [abs_mul, abs_of_nonneg g0] at h1
    have := mul_le_mul_of_nonneg_left g1 (abs_nonneg (x/2^η))
    linarith [abs_nonneg (x/2^η)]
  unfold tanAt
  rw [abs_mul, abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left b p.le).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos p]; field_simp

/-- What `vecsF` checks and computes. -/
structure VecsOk (E1 E2 c : ℕ) (v : Vecs) : Prop where
  ab : v.a + v.b ≤ 14
  eta : 4 ≤ v.eta
  one : v.one = ones (2^v.a*2^v.b)
  len : v.ws.length ≤ 15
  pow : Powers (2^v.a*2^v.b) (fun l => tanAt v.eta (lane v.eta E1 E2 v.a v.b l)) 1 v.ws
  reach : scaled v.eta (reach E1 E2 v.a v.b) ≤ 1/4
  w1 : 2^54*(33/32*scaled v.eta (Tanf.reach E1 E2 v.a v.b)) ≤ v.w1 + 2
  z : 2^54*(17/64:ℝ)^(1+v.ws.length) ≤ v.z
  bud : v.bud ≤ 2^80
  l1 : v.l1 = lvl (2^v.a*2^v.b) (c*2^63+2*v.bud) 87
  l2 : v.l2 = lvl (2^v.a*2^v.b) (2*(c*2^63+2*v.bud)) 85
  tp : v.tp = 2^113*ones (2^v.a*2^v.b)

theorem vecsF_spec {E1 E2 a b N K eta c β : ℕ} {f : Vecs → Bool} (ok : vecsF E1 E2 a b N K eta c β f = true) :
    ∃ v, f v = true ∧ VecsOk E1 E2 c v ∧ v.a = a ∧ v.b = b := by
  unfold vecsF at ok
  rw [forceNat_eq, forceNat_eq, forceNat_eq, Bool.and_eq_true] at ok
  obtain ⟨g, ok⟩ := ok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at g
  obtain ⟨⟨⟨hC, hab⟩, h4, h200⟩, ⟨hK1, hK⟩, hN, hβ⟩ := g
  change Nat.shiftRight (Tanf.reach E1 E2 a b) (277-eta) < 2^52 at hC
  change a + b ≤ 14 at hab
  change seedF (Nat.shiftRight (Tanf.reach E1 E2 a b) (277-eta)) N (2^54) false (fun vs => growF N (275-eta) (binom.take (N+1)) a E1 1 1 vs fun n one vs =>
    growF N (275-eta) (binom.take (N+1)) b E2 n one vs fun _ one vs => (fun one vs => forceNat ((2^57-1)*one) fun mask =>
    tansF one mask (2*eta) (tanRows.take K) (vs.drop 1) (2^54*17/64) 55 fun ws z =>
    forceNat (Nat.shiftRight (Tanf.reach E1 E2 a b) (277-eta) + Nat.shiftRight (Tanf.reach E1 E2 a b) (277-eta)/32 + 1) fun w1 => forceNat (2^β) fun bud =>
    forceNat (c*2^63 + 2*bud) fun t => levelF one t 87 fun l1 => levelF one (2*t) 85 fun l2 => forceNat (2^113*one) fun tp =>
    f ⟨a, b, eta, one, ws, w1, z, bud, l1, l2, tp⟩) one vs) = true at ok
  have hs : Nat.shiftRight (Tanf.reach E1 E2 a b) (277-eta) = Tanf.reach E1 E2 a b/2^(277-eta) := Nat.shiftRight_eq_div_pow _ _
  rw [hs] at ok hC
  have sh := scaled_shift (η := eta) (g := 54) (by omega) (Tanf.reach E1 E2 a b)
  rw [show 331-54-eta = 277-eta by omega] at sh
  have hx : scaled eta (Tanf.reach E1 E2 a b) ≤ 1/4 := by
    have : ((Tanf.reach E1 E2 a b/2^(277-eta) : ℕ):ℝ) + 1 ≤ 2^52 := by exact_mod_cast hC
    linarith [sh.2]
  obtain ⟨W, hW, eW⟩ := box_pow (N := N) hN h200 hab hx
  rw [eW] at ok
  obtain ⟨ws, z, len, hp, hz, hf⟩ := tansF_spec hN h4 hW (fun i hi => (lane_le hi).trans hx) K 1 (2^54*17/64) 55 le_rfl (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [forceNat_eq, range_drop, tan_take K (by omega), hf] at ok
  simp only [forceNat_eq, levelF_eq] at ok
  refine ⟨_, ok, ⟨hab, h4, rfl, by rw [len]; omega, hp, hx, ?_, by rw [len]; exact hz, Nat.pow_le_pow_right (by decide) hβ, rfl, rfl, rfl⟩, rfl, rfl⟩
  have d : ((Tanf.reach E1 E2 a b/2^(277-eta) : ℕ):ℝ) ≤ (((Tanf.reach E1 E2 a b/2^(277-eta))/32*32+32 : ℕ):ℝ) := by
    exact_mod_cast (Nat.lt_div_mul_add (a := Tanf.reach E1 E2 a b/2^(277-eta)) (b := 32) (by decide)).le
  have s2 := sh.2
  generalize Tanf.reach E1 E2 a b/2^(277-eta) = C at *
  push_cast at d ⊢
  linarith

/-! ### The sum over the powers -/

/-- The powers from `k` on: a geometric series. -/
noncomputable def full (s : ℕ) (ρ y C : ℝ) (k : ℕ) : ℝ := C/2^s*(2^54*y^k)/(1-ρ*y)

theorem full_step {s : ℕ} {ρ y C : ℝ} {k : ℕ} (h : 1 - ρ*y ≠ 0) : full s ρ y C k = C/2^s*(2^54*y^k) + full s ρ y (C*ρ) (k+1) := by
  unfold full
  rw [div_eq_iff h, add_mul, div_mul_cancel₀ _ h]; ring

theorem floor_two (a n : ℕ) : ((a/2^n : ℕ):ℝ) ≤ a/2^n ∧ (a:ℝ)/2^n ≤ ((a/2^n : ℕ):ℝ) + 1 := by
  have h := fl a (b := 2^n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact ⟨h.1, h.2⟩

theorem sumF_spec {n T s sh : ℕ} {y : ℕ → ℝ} (hy : ∀ i < n, |y i| ≤ 17/64) (hT : T ≤ 2^sh) (hs : 4 ≤ s) (ws : List (ℕ × ℕ)) :
    ∀ (k c acc bias err : ℕ) (g : ℕ → ℤ) (C : ℝ), Powers n y k ws → 1 ≤ k → k + ws.length ≤ 16 → (c:ℝ) ≤ C → C ≤ c + k → Lanes n g acc bias →
    ∃ (acc' bias' err' c' : ℕ) (g' : ℕ → ℤ), (∀ f : ℕ → ℕ → ℕ → ℕ → Bool, sumF T s sh ws c acc bias err f = f acc' bias' err' c') ∧ Lanes n g' acc' bias' ∧
      (c':ℝ) ≤ C*((T:ℝ)/2^sh)^ws.length ∧ C*((T:ℝ)/2^sh)^ws.length ≤ c' + (k + ws.length) ∧
      ∀ i < n, |((g' i:ℝ) - g i) - (full s (T/2^sh) (y i) C k - full s (T/2^sh) (y i) (C*((T:ℝ)/2^sh)^ws.length) (k+ws.length))| ≤
          ((err':ℝ) - err) + ws.length*2^55 ∧
        |(g' i:ℝ) - g i| ≤ ((bias':ℝ) - bias)*(2^54*|y i|) + ((err':ℝ) - err) := by
  have ρ0 : (0:ℝ) ≤ T/2^sh := by positivity
  have ρ1 : (T:ℝ)/2^sh ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hT
  induction ws with
  | nil =>
    intro k c acc bias err g C _ _ _ c0 c1 hg
    refine ⟨acc, bias, err, c, g, fun f => rfl, hg, by simpa using c0, by simpa using c1, fun i _ => ?_⟩
    simp
  | cons w ws ih =>
    intro k c acc bias err g C hp hk hl c0 c1 hg
    obtain ⟨⟨u, hu, eu⟩, hp⟩ := hp
    rw [List.length_cons] at hl
    have k16 : (k:ℝ) ≤ 16 := by exact_mod_cast (by omega : k ≤ 16)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have f1 := floor_two c s
    have f2 := floor_two (c*T) sh
    rw [Nat.cast_mul, mul_div_assoc] at f2
    have m1 := mul_le_mul_of_nonneg_right c0 ρ0
    have m2 := mul_le_mul_of_nonneg_right c1 ρ0
    have m3 := mul_le_mul_of_nonneg_left ρ1 k0
    obtain ⟨acc', bias', err', c', g', hf, hg', hc0, hc1, hn⟩ := ih (k+1) (c*T/2^sh) (acc + c/2^s*w.1) (bias + c/2^s) (err + c/2^s*w.2) _
      (C*((T:ℝ)/2^sh)) hp (by omega) (by omega) (by linarith) (by push_cast; linarith) (hg.add hu (c/2^s))
    have e1 : C*((T:ℝ)/2^sh)*((T:ℝ)/2^sh)^ws.length = C*((T:ℝ)/2^sh)^(ws.length+1) := by rw [pow_succ]; ring
    rw [e1] at hc0 hc1 hn
    refine ⟨acc', bias', err', c', g', fun f => ?_, hg', by rw [List.length_cons]; exact hc0, by rw [List.length_cons]; push_cast at hc1 ⊢; linarith, fun i hi => ?_⟩
    · change forceNat (Nat.shiftRight c s) (fun a => forceNat (Nat.shiftRight (c*T) sh) fun c => forceNat (acc + a*w.1) fun acc => forceNat (bias + a) fun bias =>
        forceNat (err + a*w.2) fun err => sumF T s sh ws c acc bias err f) = _
      simp only [forceNat_eq]
      have s1 : Nat.shiftRight c s = c/2^s := Nat.shiftRight_eq_div_pow _ _
      have s2 : Nat.shiftRight (c*T) sh = c*T/2^sh := Nat.shiftRight_eq_div_pow _ _
      rw [s1, s2, hf]
    · obtain ⟨n1, n2⟩ := hn i hi
      have eu := eu i hi
      have yi := hy i hi
      have y1 : |y i|^k ≤ |y i| := by
        calc |y i|^k ≤ |y i|^1 := pow_le_pow_of_le_one (abs_nonneg _) (by linarith) hk
          _ = _ := pow_one _
      have ry : |(T:ℝ)/2^sh*y i| ≤ 17/64 := by rw [abs_mul, abs_of_nonneg ρ0]; nlinarith [abs_nonneg (y i)]
      have nz : 1 - (T:ℝ)/2^sh*y i ≠ 0 := by have := (abs_le.mp ry).2; intro h; linarith
      have a0 : (0:ℝ) ≤ ((c/2^s : ℕ):ℝ) := Nat.cast_nonneg _
      have p16 : (16:ℝ) ≤ 2^s := by
        calc (16:ℝ) = 2^4 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs
      have A0 : ((c/2^s : ℕ):ℝ) ≤ C/2^s := f1.1.trans (by gcongr)
      have A1 : C/2^s ≤ ((c/2^s : ℕ):ℝ) + 2 := by
        have : C/2^s ≤ (c + k)/2^s := by gcongr
        have : (k:ℝ)/2^s ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        rw [add_div] at *
        linarith [f1.2]
      rw [List.length_cons, full_step nz, show k+(ws.length+1) = k+1+ws.length by omega]
      generalize full s ((T:ℝ)/2^sh) (y i) (C*((T:ℝ)/2^sh)) (k+1) = F1 at *
      generalize full s ((T:ℝ)/2^sh) (y i) (C*((T:ℝ)/2^sh)^(ws.length+1)) (k+1+ws.length) = F2 at *
      generalize C/2^s = A at *
      generalize c/2^s = a at *
      push_cast at n1 n2 ⊢
      have yk : |y i^k| ≤ |y i| := by rw [abs_pow]; exact y1
      have b1 : |(a:ℝ)*u i - A*(2^54*y i^k)| ≤ (a:ℝ)*w.2 + 2^55 := by
        have : (a:ℝ)*u i - A*(2^54*y i^k) = a*((u i:ℝ) - 2^54*y i^k) + (a-A)*(2^54*y i^k) := by ring
        rw [this]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_left eu a0
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)]
          have : |(a:ℝ)-A| ≤ 2 := by rw [abs_le]; constructor <;> linarith
          calc |(a:ℝ)-A| * (2^54 * |y i^k|) ≤ 2*(2^54*1) := by gcongr; linarith
            _ = _ := by norm_num
      have b2 : |(a:ℝ)*u i| ≤ (a:ℝ)*(2^54*|y i|) + (a:ℝ)*w.2 := by
        rw [abs_mul, abs_of_nonneg a0, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ a0
        have h1 := abs_sub_abs_le_abs_sub (u i:ℝ) (2^54*y i^k)
        have h2 : |2^54*y i^k| ≤ 2^54*|y i| := by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)]; gcongr
        linarith
      constructor
      · have : (g' i:ℝ) - g i - (A*(2^54*y i^k) + F1 - F2) = ((g' i:ℝ) - (g i + a*u i) - (F1 - F2)) + (a*u i - A*(2^54*y i^k)) := by ring
        rw [this]
        refine (abs_add_le _ _).trans ((add_le_add n1 b1).trans (le_of_eq ?_)); ring
      · have : (g' i:ℝ) - g i = ((g' i:ℝ) - (g i + a*u i)) + a*u i := by ring
        rw [this]
        refine (abs_add_le _ _).trans ((add_le_add n2 b2).trans (le_of_eq ?_)); ring

end AsIfReal.Tanf
