import AsIfReal.TanfVec

/-!
All doublings: the powers of the angles of a box, from one lane to `2^a*2^b`.
-/

namespace AsIfReal.Tanf
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed AsIf.Tanf AsIfReal.BesselJ

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- An angle, in units of `2^-331`, as a multiple of `2^-η`. -/
noncomputable def scaled (η E : ℕ) : ℝ := E*2^η/2^331

theorem scaled_shift {η g : ℕ} (h : η + g ≤ 331) (E : ℕ) : ((E/2^(331-g-η) : ℕ) : ℝ) ≤ 2^g*scaled η E ∧ 2^g*scaled η E ≤ ((E/2^(331-g-η) : ℕ) : ℝ) + 1 := by
  have p : (0:ℝ) < 2^(331-g-η) := by positivity
  have e : 2^g*scaled η E = (E:ℝ)/2^(331-g-η) := by
    unfold scaled
    have : (2:ℝ)^331 = 2^(331-g-η)*2^g*2^η := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]; field_simp
  have f1 := Nat.cast_div_le (α := ℝ) (m := E) (n := 2^(331-g-η))
  have f2 : ((E : ℕ) : ℝ) ≤ ((E/2^(331-g-η)*2^(331-g-η) + 2^(331-g-η) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_div_mul_add (a := E) (b := 2^(331-g-η)) (by positivity)).le
  rw [e]
  push_cast at f1 f2
  refine ⟨f1, ?_⟩
  rw [div_le_iff₀ p]; linarith

theorem scaled_two (η E : ℕ) : scaled η (E+E) = 2*scaled η E := by unfold scaled; push_cast; ring

theorem scaled_nonneg (η E : ℕ) : 0 ≤ scaled η E := by unfold scaled; positivity

/-- The angle of lane `i` after some doublings. -/
noncomputable def place (n : ℕ) (X : ℕ → ℝ) (σ : ℝ) (i : ℕ) : ℝ := X (i%n) + ((i/n : ℕ):ℝ)*σ

theorem place_double {n : ℕ} (n0 : 0 < n) (X : ℕ → ℝ) (σ : ℝ) (i : ℕ) :
    place (n+n) (fun i => if i < n then X i else X (i-n) + σ) (2*σ) i = place n X σ i := by
  unfold place
  have d := Nat.div_add_mod i (n+n)
  have m := Nat.mod_lt i (show 0 < n+n by omega)
  generalize i%(n+n) = r at *
  generalize i/(n+n) = q at *
  by_cases c : r < n
  · have e1 : i%n = r := by rw [← d, show (n+n)*q + r = r + n*(2*q) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c]
    have e2 : i/n = 2*q := by rw [← d, show (n+n)*q + r = r + n*(2*q) by ring, Nat.add_mul_div_left _ _ n0, Nat.div_eq_of_lt c, Nat.zero_add]
    rw [e1, e2]
    simp only [c, ↓reduceIte]; push_cast; ring
  · have c' : r - n < n := by omega
    have e0 : i = (r-n) + n*(2*q+1) := by
      have : n*(2*q+1) = (n+n)*q + n := by ring
      omega
    have e1 : i%n = r-n := by rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c']
    have e2 : i/n = 2*q+1 := by rw [e0, Nat.add_mul_div_left _ _ n0, Nat.div_eq_of_lt c', Nat.zero_add]
    rw [e1, e2]
    simp only [c, ↓reduceIte]; push_cast; ring

theorem place_self {n : ℕ} (X : ℕ → ℝ) (σ : ℝ) {i : ℕ} (h : i < n) : place n X σ i = X i := by
  unfold place; rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp

theorem place_next {n : ℕ} (X : ℕ → ℝ) (σ : ℝ) {i : ℕ} (h : i < n) : place n X σ (i+n) = X i + σ := by
  unfold place
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt h]; simp

theorem growF_spec {N η : ℕ} (hN : N ≤ 15) (hη : η ≤ 200) (cnt : ℕ) :
    ∀ (E n : ℕ) (X : ℕ → ℝ) (M s : ℝ) (V : ℕ → ℕ), 0 < n → (∀ i < n*2^cnt, |place n X (scaled η E) i| ≤ 1/4) →
    ((2^cnt/2 : ℕ):ℝ)*scaled η E ≤ 1/4 → 1/4 ≤ s → s + (2^cnt-1)*scaled η E ≤ 3/4 → 0 ≤ M → M + 2*cnt ≤ 31 → Pow n N X M s V →
    ∃ W, Pow (n*2^cnt) N (place n X (scaled η E)) (M+2*cnt) (s + (2^cnt-1)*scaled η E) W ∧ ∀ f : ℕ → ℕ → List ℕ → Bool,
      growF N (275-η) (binom.take (N+1)) cnt E n (ones n) ((List.range' 0 (N+1)).map V) f =
        f (n*2^cnt) (ones (n*2^cnt)) ((List.range' 0 (N+1)).map W) := by
  induction cnt with
  | zero =>
    intro E n X M s V n0 hX hσ s0 s1 M0 M1 hV
    refine ⟨V, ?_, fun f => ?_⟩
    · intro k hk
      obtain ⟨u, h, e⟩ := hV k hk
      rw [pow_zero, Nat.mul_one]
      refine ⟨u, h, fun i hi => ?_⟩
      rw [place_self X _ hi]
      simpa using e i hi
    · rw [pow_zero, Nat.mul_one]; rfl
  | succ cnt ih =>
    intro E n X M s V n0 hX hσ s0 s1 M0 M1 hV
    have p2 : (1:ℝ) ≤ 2^cnt := one_le_pow₀ (by norm_num)
    have σ0 := scaled_nonneg η E
    have h2 : ((2^(cnt+1)/2 : ℕ):ℝ) = 2^cnt := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]; push_cast; rfl
    rw [h2] at hσ
    have σ1 : scaled η E ≤ 1/4 := le_trans (by nlinarith) hσ
    have s1' : s + (2^cnt*2-1)*scaled η E ≤ 3/4 := by rw [← pow_succ]; exact s1
    push_cast at M1
    have c0 : (0:ℝ) ≤ cnt := Nat.cast_nonneg _
    have n2 : n + n ≤ n*2^(cnt+1) := by
      have : 1 ≤ 2^cnt := Nat.one_le_two_pow
      rw [pow_succ]; nlinarith
    have sh := scaled_shift (η := η) (g := 56) (by omega) E
    rw [show 331-56-η = 275-η by omega] at sh
    obtain ⟨W, hW, e⟩ := double_spec hN (X := X) (σ := scaled η E) (s := s) (M := M)
      (fun i hi => by have := hX i (by omega); rwa [place_self X _ hi] at this)
      (fun i hi => by have := hX (i+n) (by omega); rwa [place_next X _ hi] at this)
      σ0 σ1 s0 (by nlinarith) M0 (by linarith) sh.1 sh.2 hV
    have pl : ∀ i, place (n+n) (fun i => if i < n then X i else X (i-n) + scaled η E) (scaled η (E+E)) i = place n X (scaled η E) i := fun i => by
      rw [scaled_two]; exact place_double n0 X _ i
    have nn : (n+n)*2^cnt = n*2^(cnt+1) := by rw [pow_succ]; ring
    obtain ⟨W', hW', e'⟩ := ih (E+E) (n+n) _ (M+2) (s+scaled η E) W (by omega)
      (fun i hi => by rw [pl]; exact hX i (by rw [← nn]; exact hi))
      (by
        rw [scaled_two]
        have : ((2^cnt/2 : ℕ):ℝ) ≤ 2^cnt/2 := by have := Nat.cast_div_le (α := ℝ) (m := 2^cnt) (n := 2); push_cast at this; exact this
        nlinarith)
      (by linarith) (by rw [scaled_two]; nlinarith) (by linarith) (by linarith) hW
    refine ⟨W', ?_, fun f => ?_⟩
    · rw [nn] at hW'
      have a1 : M + 2 + 2*(cnt:ℝ) = M + 2*((cnt+1 : ℕ):ℝ) := by push_cast; ring
      have a2 : s + scaled η E + (2^cnt-1)*scaled η (E+E) = s + (2^(cnt+1)-1)*scaled η E := by rw [scaled_two, pow_succ]; ring
      rw [a1, a2] at hW'
      intro k hk
      obtain ⟨u, h, q⟩ := hW' k hk
      exact ⟨u, h, fun i hi => by rw [← pl]; exact q i hi⟩
    · change forceNat (Nat.shiftRight E (275-η)) (fun S => powsF S N (2^56) fun ps => forceNat (Nat.pow 2 (Nat.mul 118 n)) fun top =>
        forceNat (Nat.mul (2^57-1) (ones n)) fun mask => doubleF (ones n) mask top ps (binom.take (N+1)) ((List.range' 0 (N+1)).map V) [] fun vs =>
        forceNat (Nat.add (ones n) (Nat.mul (ones n) top)) fun one =>
        growF N (275-η) (binom.take (N+1)) cnt (Nat.add E E) (Nat.add n n) one vs f) = _
      rw [forceNat_eq, powsF_spec, forceNat_eq, forceNat_eq, binom_take N hN]
      have hs : Nat.shiftRight E (275-η) = E/2^(275-η) := Nat.shiftRight_eq_div_pow _ _
      rw [hs]
      refine (e _).trans ?_
      rw [forceNat_eq]
      have o : Nat.add (ones n) (Nat.mul (ones n) (Nat.pow 2 (Nat.mul 118 n))) = ones (n+n) := (ones_double n).symm
      rw [o, ← binom_take N hN]
      have := e' f
      rw [nn] at this
      exact this

/-! ### The first lane -/

/-- The sign of the `k`-th power, starting with `b`. -/
def turned : Bool → ℕ → Bool
  | b, 0 => b
  | b, k+1 => turned (!b) k

theorem turned_pow (k : ℕ) : ∀ b, (cond b (-1) 1 : ℝ)*(-1)^k = cond (turned b k) (-1) 1 := by
  induction k with
  | zero => intro b; simp [turned]
  | succ k ih => intro b; rw [turned, ← ih, pow_succ]; cases b <;> simp

theorem seedF_spec (c N : ℕ) : ∀ (p : ℕ) (b : Bool) (f : List ℕ → Bool), seedF c N p b f =
    f ((List.range (N+1)).map fun k => cond (turned b k) (2^55 - pw 54 c p k) (2^55 + pw 54 c p k)) := by
  induction N with
  | zero =>
    intro p b f
    change forceNat (cond b (Nat.sub (2^55) p) (Nat.add (2^55) p)) (fun v => f [v]) = _
    rw [forceNat_eq]; rfl
  | succ N ih =>
    intro p b f
    change forceNat (cond b (Nat.sub (2^55) p) (Nat.add (2^55) p)) (fun v => forceNat (Nat.shiftRight (Nat.mul p c) 54) fun q =>
      seedF c N q (!b) fun l => f (v::l)) = _
    rw [forceNat_eq, forceNat_eq, ih, List.range_succ_eq_map (n := N+1), List.map_cons, List.map_map]
    have hs : Nat.shiftRight (Nat.mul p c) 54 = p*c/2^54 := Nat.shiftRight_eq_div_pow _ _
    rw [hs]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp, pw_shift, Nat.succ_eq_add_one, turned]

/-- The lane of the first angle, `-x`. -/
theorem seed_pow {N c : ℕ} {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/4) (h0 : (c:ℝ) ≤ 2^54*x) (h1 : 2^54*x ≤ c+1) :
    Pow 1 N (fun _ => -x) 3 (1/4) (fun k => cond (turned false k) (2^55 - pw 54 c (2^54) k) (2^55 + pw 54 c (2^54) k)) := by
  intro k _
  beta_reduce
  have a := pw_le x0 h0 k
  have b := pw_ge x0 x1 h0 h1 k
  have l1 : x^k ≤ 1 := pow_le_one₀ x0 (by linarith)
  generalize pw 54 c (2^54) k = q at *
  have q1 : q ≤ 2^54 := by
    have : (q : ℝ) ≤ 2^54 := a.trans (by linarith)
    exact_mod_cast this
  have o : (1:ℝ) ≤ (1+1/4)^k := one_le_pow₀ (by norm_num)
  have t := turned_pow k false
  have pk : (-x)^k = (-1)^k*x^k := by rw [← mul_pow]; congr 1; ring
  rw [Bool.cond_false, one_mul] at t
  rw [pk, t]
  have o1 : ones 1 = 1 := by decide
  have ip (z : ℤ) : ipack 118 (fun _ => z) 1 = z := by simp [ipack]
  cases turned false k with
  | true =>
    refine ⟨fun _ => -(q:ℤ), ⟨?_, fun i _ => ?_⟩, fun i _ => ?_⟩
    · rw [ip, o1, Bool.cond_true, Nat.cast_sub (by omega)]; push_cast; ring
    · rw [abs_le]; constructor <;> omega
    · rw [Bool.cond_true, abs_le]; push_cast; constructor <;> linarith
  | false =>
    refine ⟨fun _ => (q:ℤ), ⟨?_, fun i _ => ?_⟩, fun i _ => ?_⟩
    · rw [ip, o1, Bool.cond_false]; push_cast; ring
    · rw [abs_le]; constructor <;> omega
    · rw [Bool.cond_false, abs_le]; push_cast; constructor <;> linarith

/-! ### The vectors of a box -/

/-- Half the size of the box. -/
def reach (E1 E2 a b : ℕ) : ℕ := 2^a/2*E1 + 2^b/2*E2

/-- The angle of lane `l`, from the centre. -/
noncomputable def lane (η E1 E2 a b l : ℕ) : ℝ := -scaled η (reach E1 E2 a b) + ((l%2^a : ℕ):ℝ)*scaled η E1 + ((l/2^a : ℕ):ℝ)*scaled η E2

theorem half_step (a : ℕ) : (2:ℝ)^a - 1 ≤ 2*((2^a/2 : ℕ):ℝ) := by
  cases a with
  | zero => simp
  | succ a => rw [pow_succ, pow_succ, Nat.mul_div_cancel _ (by decide)]; push_cast; linarith

theorem reach_eq (η E1 E2 a b : ℕ) : scaled η (reach E1 E2 a b) = ((2^a/2 : ℕ):ℝ)*scaled η E1 + ((2^b/2 : ℕ):ℝ)*scaled η E2 := by
  unfold scaled reach; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring

theorem lane_le {η E1 E2 a b l : ℕ} (h : l < 2^a*2^b) : |lane η E1 E2 a b l| ≤ scaled η (reach E1 E2 a b) := by
  have s1 := scaled_nonneg η E1
  have s2 := scaled_nonneg η E2
  have m : l%2^a + 1 ≤ 2^a := Nat.mod_lt _ (by positivity)
  have d : l/2^a + 1 ≤ 2^b := Nat.div_lt_of_lt_mul h
  have m : ((l%2^a : ℕ):ℝ) + 1 ≤ 2^a := by exact_mod_cast m
  have d : ((l/2^a : ℕ):ℝ) + 1 ≤ 2^b := by exact_mod_cast d
  have ha := half_step a
  have hb := half_step b
  have e := reach_eq η E1 E2 a b
  unfold lane
  have p1 := mul_le_mul_of_nonneg_right (show ((l%2^a : ℕ):ℝ) ≤ 2*((2^a/2 : ℕ):ℝ) by linarith) s1
  have p2 := mul_le_mul_of_nonneg_right (show ((l/2^a : ℕ):ℝ) ≤ 2*((2^b/2 : ℕ):ℝ) by linarith) s2
  have q1 : 0 ≤ ((l%2^a : ℕ):ℝ)*scaled η E1 := mul_nonneg (Nat.cast_nonneg _) s1
  have q2 : 0 ≤ ((l/2^a : ℕ):ℝ)*scaled η E2 := mul_nonneg (Nat.cast_nonneg _) s2
  rw [abs_le]; constructor <;> linarith

/-- **The powers of the angles of a box.** -/
theorem box_pow {N η E1 E2 a b : ℕ} (hN : N ≤ 15) (hη : η ≤ 200) (hab : a + b ≤ 14) (hx : scaled η (reach E1 E2 a b) ≤ 1/4) :
    ∃ W, Pow (2^a*2^b) N (lane η E1 E2 a b) 31 (3/4) W ∧ ∀ f : ℕ → List ℕ → Bool,
      seedF (reach E1 E2 a b/2^(277-η)) N (2^54) false (fun vs => growF N (275-η) (binom.take (N+1)) a E1 1 1 vs fun n one vs =>
        growF N (275-η) (binom.take (N+1)) b E2 n one vs fun _ one vs => f one vs) =
      f (ones (2^a*2^b)) ((List.range' 0 (N+1)).map W) := by
  have s1 := scaled_nonneg η E1
  have s2 := scaled_nonneg η E2
  have x0 := scaled_nonneg η (reach E1 E2 a b)
  have e := reach_eq η E1 E2 a b
  have ha := half_step a
  have hb := half_step b
  have h1 : 0 ≤ ((2^a/2 : ℕ):ℝ)*scaled η E1 := mul_nonneg (Nat.cast_nonneg _) s1
  have h2 : 0 ≤ ((2^b/2 : ℕ):ℝ)*scaled η E2 := mul_nonneg (Nat.cast_nonneg _) s2
  have r1 := mul_le_mul_of_nonneg_right ha s1
  have r2 := mul_le_mul_of_nonneg_right hb s2
  have hab' : (a:ℝ) + b ≤ 14 := by exact_mod_cast hab
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have sh := scaled_shift (η := η) (g := 54) (by omega) (reach E1 E2 a b)
  rw [show 331-54-η = 277-η by omega] at sh
  have small : ∀ l < 2^a*2^b, |lane η E1 E2 a b l| ≤ 1/4 := fun l hl => (lane_le hl).trans hx
  have p1 : ∀ i < 1*2^a, place 1 (fun _ => -scaled η (reach E1 E2 a b)) (scaled η E1) i = lane η E1 E2 a b i := fun i hi => by
    rw [Nat.one_mul] at hi
    unfold place lane; rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.div_one]; simp
  have pb : 0 < 2^b := by positivity
  obtain ⟨V, hV, eV⟩ := growF_spec (N := N) (η := η) hN hη a E1 1 (fun _ => -scaled η (reach E1 E2 a b)) 3 (1/4) _ one_pos
    (fun i hi => by rw [p1 i hi]; rw [Nat.one_mul] at hi; exact small i (lt_of_lt_of_le hi (Nat.le_mul_of_pos_right _ pb)))
    (by linarith) le_rfl (by linarith) (by norm_num) (by linarith) (seed_pow x0 hx sh.1 sh.2)
  rw [Nat.one_mul] at hV eV p1
  have p2 : ∀ i, place (2^a) (place 1 (fun _ => -scaled η (reach E1 E2 a b)) (scaled η E1)) (scaled η E2) i = lane η E1 E2 a b i := fun i => by
    have m : i%2^a < 2^a := Nat.mod_lt _ (by positivity)
    unfold place lane; rw [Nat.div_one]
  obtain ⟨W, hW, eW⟩ := growF_spec (N := N) (η := η) hN hη b E2 (2^a) _ _ _ V (by positivity) (fun i hi => by rw [p2]; exact small i hi)
    (by linarith) (by linarith [mul_nonneg (show (0:ℝ) ≤ 2^a-1 by linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := a)]) s1]) (by linarith) (by linarith) (by linarith) hV
  refine ⟨W, ?_, fun f => ?_⟩
  · intro k hk
    obtain ⟨u, h, q⟩ := hW k hk
    refine ⟨u, h, fun i hi => ?_⟩
    have := q i hi
    rw [p2] at this
    refine this.trans ?_
    have g1 : 0 ≤ (2^b-1)*scaled η E2 := mul_nonneg (by linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := b)]) s2
    have g2 : 0 ≤ (2^a-1)*scaled η E1 := mul_nonneg (by linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := a)]) s1
    gcongr
    · linarith
    · linarith
  · rw [seedF_spec, List.range_eq_range']
    have o : ones 1 = 1 := by decide
    have := eV (fun n one vs => growF N (275-η) (binom.take (N+1)) b E2 n one vs fun _ one vs => f one vs)
    rw [o] at this
    exact this.trans (eW _)

end AsIfReal.Tanf
