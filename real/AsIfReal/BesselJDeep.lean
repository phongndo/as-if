import AsIfReal.BesselJLink
import AsIf.MathCore.BesselJNear
import AsIfReal.LogTools
import AsIfReal.BesselJSame

/-!
The deep check: the kernel runs the branch `x ≥ 8` on one input and computes the exact value next to it, with an error
below `2^-66`. Both lie strictly between the same two midpoints.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.BesselJ.Run Softsign AsIfReal.Erf AsIfReal.BesselI

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The exact value -/

theorem evF_near {v : ℤ} {y : ℝ} (hv : |(v:ℝ)/2^100 - y| ≤ 1/2^100) (hy : |y| ≤ 1) {k : ℤ → Bool} (l m : List ℤ) (r : ℤ) (n : ℕ)
    (hs : (l.map Int.natAbs).sum + (m.map Int.natAbs).sum ≤ 2^103) (hn : n + l.length ≤ 40)
    (hr : |(r:ℝ)/2^100 - ev m y/2^100| ≤ 10*(n:ℝ)/2^100) (h : evF v k l r = true) :
    ∃ s : ℤ, |(s:ℝ)/2^100 - ev (l.reverse ++ m) y/2^100| ≤ 400/2^100 ∧ k s = true := by
  induction l generalizing m r n with
  | nil =>
    refine ⟨r, ?_, h⟩
    rw [List.reverse_nil, List.nil_append]
    have : (n:ℝ) ≤ 40 := by exact_mod_cast (by simpa using hn : n ≤ 40)
    refine hr.trans ?_
    gcongr; linarith
  | cons c l ih =>
    unfold evF at h
    rw [forceInt_eq] at h
    rw [List.map_cons, List.sum_cons] at hs
    rw [List.length_cons] at hn
    have n40 : (n:ℝ) ≤ 40 := by exact_mod_cast (by omega : n ≤ 40)
    have res := ih (c::m) _ (n+1) (by rw [List.map_cons, List.sum_cons]; omega) (by omega) ?_ h
    · rwa [List.reverse_cons, List.append_assoc]
    · have f := floor_shift (r*v) 100
      generalize (r*v) >>> 100 = W at f ⊢
      have g : |ev m y| ≤ 2^103 := (ev_small hy m).trans (by exact_mod_cast (by omega : (m.map Int.natAbs).sum ≤ 2^103))
      rw [ev]
      push_cast at f ⊢
      generalize ev m y = E at *
      have g' : |E/2^100| ≤ 8 := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^100), div_le_iff₀ (by positivity)]; exact g.trans (by norm_num)
      have R : |(r:ℝ)/2^100| ≤ 8.5 := by
        have := abs_near hr
        have e40 : 10*(n:ℝ)/2^100 ≤ 400/2^100 := by gcongr; linarith
        norm_num [-abs_nonneg] at *; linarith
      rw [show ((c:ℝ)+W)/2^100 - (c+y*E)/2^100 = (W - r*v/2^100)/2^100 + (r/2^100*(v/2^100-y) + y*(r/2^100-E/2^100)) by ring]
      have t1 : |((W:ℝ) - r*v/2^100)/2^100| ≤ 1/2^100 := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^100)]; gcongr
      have t2 : |(r:ℝ)/2^100*(v/2^100-y)| ≤ 8.5*(1/2^100) := by rw [abs_mul]; gcongr
      have t3 : |y*(r/2^100-E/2^100)| ≤ 1*(10*(n:ℝ)/2^100) := by rw [abs_mul]; gcongr
      have t4 := (abs_add_le _ _).trans (add_le_add t1 ((abs_add_le _ _).trans (add_le_add t2 t3)))
      refine t4.trans (le_of_sub_nonneg ?_)
      rw [show 10*((n:ℝ)+1)/2^100 - (1/2^100 + (8.5*(1/2^100) + 1*(10*(n:ℝ)/2^100))) = 0.5/2^100 by ring]
      positivity

/-- The rotors of the table. -/
theorem rotors_eq : sqList 80 148 base = rotors := by
  have h := rotors_ok
  rw [listF_eq] at h
  exact of_decide_eq_true h

theorem rotors_length : rotors.length = 148 := by rw [← rotors_eq]; simp [sqList]

theorem rotors_near {e : ℕ} (he : e ≤ 124) (j : ℕ) (hj : j < ((rotors.drop e).take 24).length) :
    ‖cx 80 (((rotors.drop e).take 24)[j]) - rotor (2^j*(2^e/2^20))‖ ≤ 9/4/2^80 := by
  have j24 : j < 24 := by rw [List.length_take] at hj; omega
  have near := sqList_near (g := 80) (n := 148) (k := e+j) (by norm_num) (by omega) (by norm_num) (z := base) (θ := 1/2^20) (e := 1/2^200)
    (fun k _ hk => by
      refine (sqIter_near (by omega : k ≤ 190) base_near).trans ?_
      have p : (2:ℝ)^k ≤ 2^170 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ (2:ℝ)^170*(8/2^400) := by
            have : (0:ℝ) ≤ 3/2^400 := by positivity
            have : (2:ℝ)^k*(8/2^400) ≤ 2^170*(8/2^400) := by gcongr
            linarith
        _ ≤ _ := by norm_num)
  rw [List.getElem_take, List.getElem_drop, List.getElem_of_eq rotors_eq.symm, show 2^j*(2^e/2^20 : ℝ) = 2^(e+j)*(1/2^20) by rw [pow_add]; ring]
  exact near.trans (by norm_num)

theorem turnsF_near {k : ℤ × ℤ → Bool} (l : List (ℤ × ℤ)) (h : ℝ) (i m : ℕ) (z : ℤ × ℤ) (a : ℝ)
    (H : ∀ j (hj : j < l.length), ‖cx 80 l[j] - rotor (2^j*h)‖ ≤ 9/4/2^80) (hm : m < 2^l.length) (hi : i + l.length ≤ 60)
    (hz : ‖cx 80 z - rotor a‖ ≤ (3+5*i)/2^80) (run : turnsF k l m z = true) :
    ∃ z', ‖cx 80 z' - rotor (a + m*h)‖ ≤ 303/2^80 ∧ k z' = true := by
  induction l generalizing h i m z a with
  | nil =>
    have m0 : m = 0 := by simpa using hm
    subst m0
    refine ⟨z, ?_, run⟩
    have : (i:ℝ) ≤ 60 := by exact_mod_cast (by simpa using hi : i ≤ 60)
    rw [Nat.cast_zero, zero_mul, add_zero]
    refine hz.trans ?_
    gcongr; linarith
  | cons r l ih =>
    rw [List.length_cons] at hm hi
    have tail : ∀ j (hj : j < l.length), ‖cx 80 l[j] - rotor (2^j*(2*h))‖ ≤ 9/4/2^80 := fun j hj => by
      have := H (j+1) (by rw [List.length_cons]; omega)
      rwa [List.getElem_cons_succ, show 2^(j+1)*h = 2^j*(2*h) by rw [pow_succ]; ring] at this
    have m2 : m/2 < 2^l.length := by rw [pow_succ] at hm; omega
    have split : (m:ℝ) = 2*((m/2 : ℕ):ℝ) + ((m%2 : ℕ):ℝ) := by exact_mod_cast (by omega : m = 2*(m/2) + m%2)
    unfold turnsF at run
    by_cases c : m % 2 = 1
    · rw [show Nat.beq (Nat.mod m 2) 1 = true from Nat.beq_eq.mpr c, Bool.cond_true, mulF_eq, forceNat_eq] at run
      have w := H 0 (by simp)
      rw [List.getElem_cons_zero] at w
      obtain ⟨z', e, kz⟩ := ih (2*h) (i+1) (m/2) _ _ tail m2 (by omega) (turn_near (by omega) hz w) run
      refine ⟨z', ?_, kz⟩
      rw [c] at split
      rwa [split, show a + (2*((m/2 : ℕ):ℝ) + ((1:ℕ):ℝ))*h = a + 2^0*h + ((m/2 : ℕ):ℝ)*(2*h) by push_cast; ring]
    · have c0 : m % 2 = 0 := by omega
      rw [show Nat.beq (Nat.mod m 2) 1 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact c, Bool.cond_false, forceNat_eq] at run
      obtain ⟨z', e, kz⟩ := ih (2*h) (i+1) (m/2) z a tail m2 (by omega) (hz.trans (by push_cast; gcongr; linarith)) run
      refine ⟨z', ?_, kz⟩
      rw [c0] at split
      rwa [split, show a + (2*((m/2 : ℕ):ℝ) + ((0:ℕ):ℝ))*h = a + ((m/2 : ℕ):ℝ)*(2*h) by push_cast; ring]

theorem rotorParts_near {z : ℤ × ℤ} {θ d : ℝ} (h : ‖cx 80 z - rotor θ‖ ≤ d) : |(z.1:ℝ)/2^80 - cos θ| ≤ d ∧ |(z.2:ℝ)/2^80 - sin θ| ≤ d := by
  have e : cx 80 z - rotor θ = (((z.1:ℝ)/2^80 - cos θ : ℝ) : ℂ) + (((z.2:ℝ)/2^80 - sin θ : ℝ) : ℂ)*Complex.I := by
    rw [rotor_eq]; unfold cx; push_cast; ring
  rw [e] at h
  generalize (z.1:ℝ)/2^80 - cos θ = a at *
  generalize (z.2:ℝ)/2^80 - sin θ = b at *
  have x := (Complex.abs_re_le_norm _).trans h
  have y := (Complex.abs_im_le_norm _).trans h
  constructor
  · simpa using x
  · simpa using y

/-- The last product. -/
theorem prod_near {s : ℕ} {z : ℤ × ℤ} {a b : ℤ} {θ S α β : ℝ} (hz : ‖cx 80 z - rotor θ‖ ≤ 303/2^80) (hs : |(s:ℝ)/2^80 - S| ≤ 1/2^70)
    (S0 : 0 ≤ S) (S1 : S ≤ 4/5) (ha : |(a:ℝ)/2^100 - α| ≤ 800/2^100) (hb : |(b:ℝ)/2^100 - β| ≤ 800/2^100) (A1 : |α| ≤ 3/2) (B1 : |β| ≤ 3/2) :
    |((((s:ℤ)*(a*z.1 + b*z.2)) >>> 160 : ℤ) : ℝ)/2^100 - (α*cos θ + β*sin θ)*S| ≤ 1/2^67 := by
  obtain ⟨hc, hd⟩ := rotorParts_near hz
  have f := floor_shift ((s:ℤ)*(a*z.1 + b*z.2)) 160
  generalize ((s:ℤ)*(a*z.1 + b*z.2)) >>> 160 = W at *
  push_cast at f
  have c1 := abs_cos_le_one θ
  have s1 := abs_sin_le_one θ
  generalize cos θ = c at *
  generalize sin θ = d at *
  have one {a α z c : ℝ} (ha : |a/2^100 - α| ≤ 800/2^100) (A1 : |α| ≤ 3/2) (hc : |z/2^80 - c| ≤ 303/2^80) (c1 : |c| ≤ 1) :
      |a/2^100*(z/2^80) - α*c| ≤ 455/2^80 := by
    have z2 : |z/2^80| ≤ 2 := by have := abs_near hc; norm_num [-abs_nonneg] at *; linarith
    rw [show a/2^100*(z/2^80) - α*c = (a/2^100-α)*(z/2^80) + α*(z/2^80-c) by ring]
    have t1 : |(a/2^100-α)*(z/2^80)| ≤ 800/2^100*2 := by rw [abs_mul]; gcongr
    have t2 : |α*(z/2^80-c)| ≤ 3/2*(303/2^80) := by rw [abs_mul]; gcongr
    exact ((abs_add_le _ _).trans (add_le_add t1 t2)).trans (by norm_num)
  have p := one ha A1 hc c1
  have q := one hb B1 hd s1
  have u : |α*c + β*d| ≤ 3 := by
    have t1 : |α*c| ≤ 3/2*1 := by rw [abs_mul]; gcongr
    have t2 : |β*d| ≤ 3/2*1 := by rw [abs_mul]; gcongr
    exact ((abs_add_le _ _).trans (add_le_add t1 t2)).trans (by norm_num)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (a:ℝ)/2^100*(z.1/2^80) + (b:ℝ)/2^100*(z.2/2^80) := ⟨_, rfl⟩
  have e : |X - (α*c + β*d)| ≤ 910/2^80 := by
    rw [hX, show (a:ℝ)/2^100*(z.1/2^80) + (b:ℝ)/2^100*(z.2/2^80) - (α*c + β*d) = ((a:ℝ)/2^100*(z.1/2^80) - α*c) + ((b:ℝ)/2^100*(z.2/2^80) - β*d) by ring]
    exact ((abs_add_le _ _).trans (add_le_add p q)).trans (by norm_num)
  have X3 : |X| ≤ 3.01 := by have := abs_near e; norm_num [-abs_nonneg] at *; linarith
  have g : |(W:ℝ)/2^100 - s/2^80*X| ≤ 1/2^100 := by
    rw [hX, show (W:ℝ)/2^100 - s/2^80*((a:ℝ)/2^100*(z.1/2^80) + (b:ℝ)/2^100*(z.2/2^80)) = (W - s*(a*z.1 + b*z.2)/2^160)/2^100 by ring, abs_div,
      abs_of_pos (by positivity : (0:ℝ) < 2^100)]
    gcongr
  generalize α*c + β*d = U at *
  clear hX f p q hc hd ha hb one
  rw [show (W:ℝ)/2^100 - U*S = (W/2^100 - s/2^80*X) + ((s/2^80-S)*X + S*(X-U)) by ring]
  have t1 : |((s:ℝ)/2^80-S)*X| ≤ 1/2^70*3.01 := by rw [abs_mul]; gcongr
  have t2 : |S*(X-U)| ≤ 4/5*(910/2^80) := by rw [abs_mul, abs_of_nonneg S0]; gcongr
  exact ((abs_add_le _ _).trans (add_le_add g ((abs_add_le _ _).trans (add_le_add t1 t2)))).trans (by norm_num)

theorem goF_near {first : Bool} {s : ℕ} {z : ℤ × ℤ} {k : ℤ → Bool} {P Q : List ℤ} {v : ℤ} {y θ S : ℝ} (hv : |(v:ℝ)/2^100 - y| ≤ 1/2^100)
    (hy : |y| ≤ 1) (sP : (P.map Int.natAbs).sum ≤ 5*2^98) (sQ : (Q.map Int.natAbs).sum ≤ 2^98) (lP : P.length ≤ 40) (lQ : Q.length ≤ 40)
    (hz : ‖cx 80 z - rotor θ‖ ≤ 303/2^80) (hs : |(s:ℝ)/2^80 - S| ≤ 1/2^70) (S0 : 0 ≤ S) (S1 : S ≤ 4/5)
    (h : goF first s z k P.reverse Q.reverse v = true) :
    ∃ A : ℤ, |(A:ℝ)/2^100 - lin first (ev P y/2^100) (ev Q y/2^100) (cos θ) (sin θ)*S| ≤ 1/2^67 ∧ k A = true := by
  have sr (l : List ℤ) : (l.reverse.map Int.natAbs).sum = (l.map Int.natAbs).sum := by rw [List.map_reverse, List.sum_reverse]
  have z0 : |((0:ℤ):ℝ)/2^100 - ev [] y/2^100| ≤ 10*((0:ℕ):ℝ)/2^100 := by simp [ev]
  unfold goF at h
  obtain ⟨p, ep, h⟩ := evF_near hv hy P.reverse [] 0 0 (by rw [sr]; simp; omega) (by simpa using lP) z0 h
  obtain ⟨q, eq, h⟩ := evF_near hv hy Q.reverse [] 0 0 (by rw [sr]; simp; omega) (by simpa using lQ) z0 h
  rw [List.reverse_reverse, List.append_nil] at ep eq
  have bP : |ev P y/2^100| ≤ 5/4 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^100), div_le_iff₀ (by positivity)]
    refine (ev_small hy P).trans (((Nat.cast_le (α := ℝ)).mpr sP).trans ?_)
    push_cast; norm_num
  have bQ : |ev Q y/2^100| ≤ 1/4 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^100), div_le_iff₀ (by positivity)]
    refine (ev_small hy Q).trans (((Nat.cast_le (α := ℝ)).mpr sQ).trans ?_)
    push_cast; norm_num
  generalize ev P y/2^100 = α at *
  generalize ev Q y/2^100 = β at *
  have add : |((p+q : ℤ) : ℝ)/2^100 - (α+β)| ≤ 800/2^100 := by
    rw [show ((p+q : ℤ) : ℝ)/2^100 - (α+β) = (p/2^100-α) + (q/2^100-β) by push_cast; ring]
    exact ((abs_add_le _ _).trans (add_le_add ep eq)).trans (by norm_num)
  have subPQ : |((p-q : ℤ) : ℝ)/2^100 - (α-β)| ≤ 800/2^100 := by
    rw [show ((p-q : ℤ) : ℝ)/2^100 - (α-β) = (p/2^100-α) - (q/2^100-β) by push_cast; ring]
    exact ((abs_sub _ _).trans (add_le_add ep eq)).trans (by norm_num)
  have subQP : |((q-p : ℤ) : ℝ)/2^100 - (β-α)| ≤ 800/2^100 := by
    rw [show ((q-p : ℤ) : ℝ)/2^100 - (β-α) = (q/2^100-β) - (p/2^100-α) by push_cast; ring]
    exact ((abs_sub _ _).trans (add_le_add eq ep)).trans (by norm_num)
  have b1 : |α+β| ≤ 3/2 := (abs_add_le _ _).trans (by linarith)
  have b2 : |α-β| ≤ 3/2 := (abs_sub _ _).trans (by linarith)
  have b3 : |β-α| ≤ 3/2 := (abs_sub _ _).trans (by linarith)
  cases first
  · rw [Bool.cond_false, forceInt_eq, forceInt_eq, forceInt_eq] at h
    exact ⟨_, prod_near hz hs S0 S1 subQP add b3 b1, h⟩
  · rw [Bool.cond_true, forceInt_eq, forceInt_eq, forceInt_eq] at h
    exact ⟨_, prod_near hz hs S0 S1 add subPQ b1 b2, h⟩

/-- The lists of the check are those of the exact amplitudes. -/
structure ExactOk (X : Exact) (pA qA pB qB : List ℤ) : Prop where
  eq : X = ⟨pA.reverse, qA.reverse, pB.reverse, qB.reverse⟩
  small : ((pA.map Int.natAbs).sum ≤ 5*2^98 ∧ (qA.map Int.natAbs).sum ≤ 2^98) ∧ (pB.map Int.natAbs).sum ≤ 5*2^98 ∧ (qB.map Int.natAbs).sum ≤ 2^98
  len : (pA.length ≤ 40 ∧ qA.length ≤ 40) ∧ pB.length ≤ 40 ∧ qB.length ≤ 40

theorem exact_ok0 : ExactOk exact0 p0A q0A p0B q0B := ⟨rfl, by decide +kernel, by decide +kernel⟩
theorem exact_ok1 : ExactOk exact1 p1A q1A p1B q1B := ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem shiftArg_near {e M : ℕ} (h0 : 2^23 ≤ M) (s : ℕ) : |((((2^125/(M*2^e) : ℕ) : ℤ) - (s:ℤ)*2^100 : ℤ) : ℝ)/2^100 - (32/arg e M - ((s:ℕ):ℤ))| ≤ 1/2^100 := by
  have D : 0 < M*2^e := Nat.mul_pos (by omega) (Nat.two_pow_pos e)
  have f := Nat.lt_div_mul_add (a := 2^125) (b := M*2^e) D
  have g := Nat.div_mul_le_self (2^125) (M*2^e)
  have DR : (0:ℝ) < M*2^e := by exact_mod_cast D
  have f : (2:ℝ)^125 < ((2^125/(M*2^e) : ℕ) : ℝ)*(M*2^e) + M*2^e := by exact_mod_cast f
  have g : ((2^125/(M*2^e) : ℕ) : ℝ)*(M*2^e) ≤ 2^125 := by exact_mod_cast g
  generalize 2^125/(M*2^e) = w at *
  have a : 32/arg e M = 2^125/(M*2^e)/2^100 := by
    have M0 : (0:ℝ) < M := pos_of_mul_pos_left DR (by positivity)
    unfold arg
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [a]
  have l1 : (2:ℝ)^125/(M*2^e) ≤ w + 1 := by rw [div_le_iff₀ DR]; linarith
  have l2 : (w:ℝ) ≤ 2^125/(M*2^e) := by rw [le_div_iff₀ DR]; exact g
  generalize (2:ℝ)^125/(M*2^e) = Q at *
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem exactF_near {first : Bool} {X : Exact} {pA qA pB qB : List ℤ} (ok : ExactOk X pA qA pB qB) {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M)
    (h1 : M < 2^24) {k : ℤ → Bool} (h : exactF first X e M k = true) :
    ∃ A : ℤ, |(A:ℝ)/2^100 - lin first (amps pA pB (arg e M)) (amps qA qB (arg e M)) (cos (arg e M)) (sin (arg e M))*(1/√(π*(M*half e/2^23)))| ≤ 1/2^67 ∧
      k A = true := by
  obtain ⟨rfl, ⟨⟨s1, s2⟩, s3, s4⟩, ⟨l1, l2⟩, l3, l4⟩ := ok
  unfold exactF at h
  rw [forceNat_eq, forceNat_eq] at h
  obtain ⟨s, es⟩ := rootF_some (α := Bool) (Nat.shiftRight (Nat.mul (Nat.mul pi80 M) (Nat.add 1 (Nat.mod (Nat.add e 1) 2))) 23) 9 (2^80*3/10)
  rw [es, forceNat_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨lo, hi⟩, h⟩ := h
  have rt := root_ok (e := e) (s := s) h0 h1 rfl (Nat.le_of_ble_eq_true lo) (Nat.le_of_ble_eq_true hi)
  obtain ⟨S0, S1⟩ := root_le (e := e) h0
  have S1 : 1/√(π*(M*half e/2^23)) ≤ 4/5 := by
    refine le_trans ?_ S1
    exact le_mul_of_one_le_left S0.le (one_le_sqrt.mpr (by norm_num))
  generalize 1/√(π*(M*half e/2^23)) = S at *
  have len : ((rotors.drop e).take 24).length = 24 := by rw [List.length_take, List.length_drop, rotors_length]; omega
  obtain ⟨z, hz, h⟩ := turnsF_near _ (2^e/2^20) 0 M (2^80, 0) 0 (rotors_near he) (by rw [len]; exact h1) (by rw [len]; norm_num) (by
    rw [show cx 80 ((2:ℤ)^80, 0) = 1 by unfold cx; push_cast; norm_num, show rotor 0 = 1 by unfold rotor; simp, _root_.sub_self, norm_zero]
    positivity) h
  rw [zero_add, show (M:ℝ)*(2^e/2^20) = arg e M from rfl] at hz
  rw [forceNat_eq] at h
  have x8 := arg_ge (e := e) h0
  have x0 : 0 < arg e M := by linarith
  have ax : arg e M*2^20 = M*2^e := by unfold arg; field_simp
  by_cases e0 : e = 0
  · subst e0
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, forceInt_eq] at h
    have x16 : arg 0 M ≤ 16 := by
      have : (M:ℝ) ≤ 2^24 := by exact_mod_cast h1.le
      rw [pow_zero, mul_one] at ax; linarith
    have hv := shiftArg_near (e := 0) h0 3
    have a1 : amps pA pB (arg 0 M) = ev pA (32/arg 0 M - ((3:ℕ):ℤ))/2^100 := by unfold amps amp; rw [ite_eq_left x16]; rfl
    have a2 : amps qA qB (arg 0 M) = ev qA (32/arg 0 M - ((3:ℕ):ℤ))/2^100 := by unfold amps amp; rw [ite_eq_left x16]; rfl
    rw [a1, a2]
    refine goF_near hv ?_ s1 s2 l1 l2 hz rt S0.le S1 h
    have h1 : 32/arg 0 M ≤ 4 := by rw [div_le_iff₀ x0]; linarith
    have h2 : 2 ≤ 32/arg 0 M := by rw [le_div_iff₀ x0]; linarith
    rw [abs_le]; push_cast; constructor <;> linarith
  · rw [show Nat.beq e 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact e0, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, forceInt_eq] at h
    obtain ⟨big, h⟩ := h
    have big : (2:ℝ)^24 < M*2^e := by have : 2^24 < M*2^e := big
                                      exact_mod_cast this
    have x16 : ¬ arg e M ≤ 16 := by rw [← ax] at big; intro c; linarith
    have hv := shiftArg_near (e := e) h0 1
    have a1 : amps pA pB (arg e M) = ev pB (32/arg e M - ((1:ℕ):ℤ))/2^100 := by unfold amps amp; rw [ite_eq_right x16]; rfl
    have a2 : amps qA qB (arg e M) = ev qB (32/arg e M - ((1:ℕ):ℤ))/2^100 := by unfold amps amp; rw [ite_eq_right x16]; rfl
    rw [a1, a2]
    refine goF_near hv ?_ s3 s4 l3 l4 hz rt S0.le S1 h
    have h1 : 32/arg e M ≤ 2 := by rw [div_le_iff₀ x0]; linarith [not_le.mp x16]
    have h2 : 0 ≤ 32/arg e M := by positivity
    rw [abs_le]; push_cast; constructor <;> linarith

/-! ### One input -/

theorem run_rounds {o : DF} {z : ℤ} (fh : finite o.hi) (fl : finite o.lo) (s : val o.hi + val o.lo = z) (v : val (fadd o.hi o.lo) = val o.hi)
    (f : finite (fadd o.hi o.lo)) (z0 : 2^114 ≤ z.natAbs) (z1 : z.natAbs ≤ 2^175) {k : ℕ} (k63 : k ≤ 63) :
    Rounds ((z:ℝ)/2^149/2^k) (asif_mc_scale_df_pow2 o (-(BitVec.ofNat 32 k))) := by
  have pz : Alg.Pair z o := ⟨fh, fl, s, by have r := fadd_rn fh fl f; rw [s, v] at r; exact r⟩
  have dz := (ok_of_pair pz).2
  have z0' : (2:ℝ)^114 ≤ (z.natAbs : ℝ) := by exact_mod_cast z0
  have z1' : (z.natAbs : ℝ) ≤ 2^175 := by exact_mod_cast z1
  have a : |dv o| = (z.natAbs : ℝ)/2^149 := by rw [dz, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
  have r := scale_rounds pz (by rw [a, le_div_iff₀ (by positivity)]; exact le_trans (by norm_num) z0')
    (by rw [a, div_le_iff₀ (by positivity)]; exact z1'.trans (by norm_num)) k63
  rwa [dz] at r

/-- The exact value `A` of `exactF`, for the function `f` and the scale `2^k` of the code. -/
theorem exact_lift {second shift : Bool} {pA qA pB qB : List ℤ} {f : ℝ → ℝ}
    (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second shift*lin (second == shift) (amps pA pB x) (amps qA qB x) (cos x) (sin x)| ≤ 1/2^76)
    {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) {A : ℤ}
    (hA : |(A:ℝ)/2^100 - lin (second == shift) (amps pA pB (arg e M)) (amps qA qB (arg e M)) (cos (arg e M)) (sin (arg e M))*(1/√(π*(M*half e/2^23)))| ≤ 1/2^67) :
    ∃ k ≤ 63, halfExpo (inp e M) = BitVec.ofNat 32 k ∧ |f (arg e M)*2^k - ((cond (second && shift) (-A) A : ℤ) : ℝ)/2^100| ≤ 1/2^66 := by
  obtain ⟨-, lo, hi⟩ := inp_nat he h0 h1
  obtain ⟨k, k63, hk, -, xm, m1, -⟩ := split_real (a := inp e M) (by omega) hi
  have m4 := mant_lt (x := inp e M) (by omega) hi
  refine ⟨k, k63, hk, ?_⟩
  have a := hf _ (arg_ge (e := e) h0)
  rw [inp_real he h0 h1] at xm
  obtain ⟨r1, r4⟩ := half_range (e := e) h0 h1
  rw [arg_split] at xm
  obtain ⟨-, em⟩ := quad_unique r1 r4 m1 m4 xm
  rw [← arg_split e M] at xm
  rw [em] at hA
  have X0 : 0 < arg e M := lt_of_lt_of_le (by norm_num) (arg_ge h0)
  generalize real (mant (inp e M)) = m at *
  have rx : √(π*arg e M) = √(π*m)*2^k := by
    rw [xm, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_assoc, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rw [rx] at a
  clear rx xm
  generalize lin (second == shift) (amps pA pB (arg e M)) (amps qA qB (arg e M)) (cos (arg e M)) (sin (arg e M)) = L at *
  generalize f (arg e M) = y at *
  have R1 : 1 ≤ √(π*m) := one_le_sqrt.mpr (by nlinarith [pi_gt_three])
  have R0 : 0 < √(π*m) := by linarith
  generalize √(π*m) = R at *
  have ca : ((cond (second && shift) (-A) A : ℤ) : ℝ) = sgn second shift*A := by
    unfold sgn; cases second && shift <;> simp
  have sa := sgn_abs second shift
  rw [ca]
  generalize sgn second shift = σ at *
  have t1 : |(R*2^k*y - σ*L)/R| ≤ 1/2^76 := by
    rw [abs_div, abs_of_pos R0]; exact (div_le_self (abs_nonneg _) R1).trans a
  rw [show y*2^k - σ*A/2^100 = (R*2^k*y - σ*L)/R - σ*(A/2^100 - L*(1/R)) by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, sa, one_mul]
  norm_num [-abs_nonneg] at *; linarith

/-- **An input that passes the deep check is rounded correctly.** -/
theorem deep_rounds {second shift : Bool} {P Q : List DF} {c : BitVec 32} {CP CQ : List Coef} (hP : coefsOk P.reverse CP = true)
    (hQ : coefsOk Q.reverse CQ = true) {X : Exact} {pA qA pB qB : List ℤ} (ok : ExactOk X pA qA pB qB) {f : ℝ → ℝ}
    (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second shift*lin (second == shift) (amps pA pB x) (amps qA qB x) (cos x) (sin x)| ≤ 1/2^76)
    {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) (h : deepR second shift CP CQ c X e M = true) :
    Rounds (f (arg e M)) (farOf second shift (evalJ P) (evalJ Q) c (inp e M)) := by
  unfold deepR at h
  rw [forceWord_eq] at h
  obtain ⟨o, z, ho, fh, fl, hz, hs, ff, h⟩ := farR_sound hP hQ h
  obtain ⟨A, hA, h⟩ := exactF_near ok he h0 h1 h
  obtain ⟨z0, z1, same⟩ := sameR_sound h
  obtain ⟨k, k63, hk, key⟩ := exact_lift hf he h0 h1 hA
  rw [farOf_eq, show resOf second shift (evalJ P) (evalJ Q) c (inp e M) = o from ho, hk]
  have r := same k63 key (run_rounds fh fl hz hs ff z0 z1 k63)
  rwa [mul_div_cancel_right₀ _ (by positivity)] at r

/-- **An input of the table**, with its result `w`. -/
theorem hard_rounds {second shift : Bool} {X : Exact} {pA qA pB qB : List ℤ} (ok : ExactOk X pA qA pB qB) {f : ℝ → ℝ}
    (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second shift*lin (second == shift) (amps pA pB x) (amps qA qB x) (cos x) (sin x)| ≤ 1/2^76)
    {e M : ℕ} {w : BitVec 32} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) (h : hardR second shift X e M w = true) : Rounds (f (arg e M)) w := by
  simp only [hardR, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq, forceInt_eq] at h
  obtain ⟨fw, h⟩ := h
  obtain ⟨A, hA, h⟩ := exactF_near ok he h0 h1 h
  obtain ⟨z0, -, same⟩ := sameR_sound h
  obtain ⟨k, k63, hk, key⟩ := exact_lift hf he h0 h1 hA
  have kk : (halfExpo (BitVec.ofNat 32 ((e+129)*2^23 + M))).toNat = k := by
    change (halfExpo (inp e M)).toNat = k
    rw [hk, BitVec.toNat_ofNat]; omega
  rw [kk] at same z0
  have w0 : val w ≠ 0 := by rintro c; rw [c] at z0; simp at z0
  have r := same k63 key (w := w) (by
    push_cast
    rw [show (val w:ℝ)*2^k/2^149/2^k = real w by unfold real; field_simp]
    exact AsIfReal.Log.rounds_exact fw w0)
  rwa [mul_div_cancel_right₀ _ (by positivity)] at r

theorem deepN_or {second : Bool} {n : ℕ} {hard : List (List (BitVec 32))} {e M : ℕ} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24)
    (h : deepN second n hard e M = true) :
    cond (Nat.beq n 0) (deepR second false CP0 CQ0 (fneg 0x3e000000#32) exact0 e M) (deepR second true CP1 CQ1 0x3ec00000#32 exact1 e M) = true ∨
      ∃ l ∈ hard, l.getD 0 0 = inp e M := by
  unfold deepN at h
  rw [Bool.or_eq_true, List.any_eq_true] at h
  refine h.imp id fun ⟨l, hl, p⟩ => ⟨l, hl, ?_⟩
  exact BitVec.eq_of_toNat_eq ((of_decide_eq_true p).trans (inp_nat he h0 h1).1.symm)

end AsIfReal.BesselJ
