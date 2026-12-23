import AsIf.MathCore.LambertWRun

/-! Soundness of the fast roundings of `LambertWRun`. -/

namespace AsIf.Lam
open MathCore EFT EFT.Lane Grid Alg

theorem frc_eq (n : Nat) (k : Nat → Bool) : frc n k = k n := by unfold frc; cases n <;> rfl
theorem rec_eq (a b c : Bool) : Bool.rec (motive := fun _ => Bool) b a c = cond c a b := by cases c <;> rfl

theorem B2_eq : B2 = B + B := by decide +kernel
theorem BB_eq : BB = B*B := by decide +kernel
theorem BS_eq : BS = B*S := by decide +kernel
theorem S_scale : Product.scale F = S := by decide +kernel
theorem S_eq : S = 2^149 := by decide +kernel
theorem S_pos : 0 < S := by decide +kernel
theorem B_big : 2^278 < B := by decide +kernel

/-- The search tree for the powers `2^lo, ...`. -/
def mk : Nat → Nat → Tree
  | lo, 0 => if lo ≤ 251 then .leaf (2^lo) else .bad
  | lo, n+1 => if 252 < lo+2^n then mk lo n else .node (2^(lo+2^n)) (mk lo n) (mk (lo+2^n) n)

deriving instance DecidableEq for Tree

theorem tree_eq : tree = mk 0 8 := by decide +kernel

theorem find_sound {k : Nat → Bool} {m : Nat} : ∀ (n lo : Nat), Tree.find (mk lo n) m k = true →
    (lo = 0 ∨ 2^lo ≤ m) → (252 < lo+2^n ∨ m < 2^(lo+2^n)) →
    ∃ e, e ≤ 251 ∧ (e = 0 ∨ 2^e ≤ m) ∧ m < 2^(e+1) ∧ k (2^e) = true := by
  intro n
  induction n with
  | zero =>
    intro lo h a b
    unfold mk at h
    by_cases c : lo ≤ 251
    · rw [ite_eq_left c] at h
      exact ⟨lo, c, a, b.resolve_left (by omega), h⟩
    · rw [ite_eq_right c] at h
      cases h
  | succ n ih =>
    intro lo h a b
    have two : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    unfold mk at h
    by_cases c : 252 < lo+2^n
    · rw [ite_eq_left c] at h
      exact ih lo h a (.inl c)
    · rw [ite_eq_right c] at h
      change Bool.rec (motive := fun _ => Bool) (Tree.find (mk lo n) m k) (Tree.find (mk (lo+2^n) n) m k)
        (Nat.ble (2^(lo+2^n)) m) = true at h
      rw [rec_eq] at h
      cases t : Nat.ble (2^(lo+2^n)) m with
      | true =>
        rw [t, cond_t] at h
        exact ih _ h (.inr (Nat.le_of_ble_eq_true t)) (by rwa [Nat.add_assoc, ← two])
      | false =>
        rw [t, cond_f] at h
        exact ih _ h a (.inr (Nat.lt_of_not_le fun le => by rw [Nat.ble_eq.mpr le] at t; cases t))

theorem value_split {q e : Nat} (hq : q < 2^24) (he : e = 0 ∨ 2^23 ≤ q) :
    value F.n (q+e*2^23) = q*2^e ∧ value F.n (q+e*2^23+1) = (q+1)*2^e := by
  have s : spacing F.n (q+e*2^23) = 2^e := by
    unfold spacing; rw [F_n]; exact congrArg (2^·) (by omega)
  have v : value F.n (q+e*2^23) = q*2^e := by
    by_cases low : 2^23 ≤ q
    · rw [value_fields (by omega), show (q+e*2^23)%2^23 = q - 2^23 by omega,
        show (q+e*2^23)/2^23 - 1 = e by omega, show 2^23 + (q-2^23) = q by omega]
    · have e0 : e = 0 := he.resolve_right low
      subst e0
      rw [Nat.zero_mul, Nat.add_zero, value_low hq, Nat.pow_zero, Nat.mul_one]
  refine ⟨v, ?_⟩
  rw [step (by decide), v, s, Nat.succ_mul]

theorem half_up (M : Nat) {D : Nat} (hD : 0 < D) : (2*M + (D-1) + M/D%2)/(2*D) =
    M/D + (if D < 2*(M%D) ∨ (D = 2*(M%D) ∧ M/D%2 = 1) then 1 else 0) := by
  have decomp := Nat.div_add_mod M D
  have rem := Nat.mod_lt M hD
  generalize M%D = r at *
  generalize M/D = q at *
  rw [show 2*M + (D-1) + q%2 = (2*r + (D-1) + q%2) + 2*D*q by rw [Nat.mul_assoc]; omega,
    Nat.add_mul_div_left _ _ (by omega : 0 < 2*D), Nat.add_comm]
  congr 1
  split
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- The two neighbours of a quotient, and the one that is nearest. -/
theorem near_core {s M i D q r Q u : Nat} (hs : 0 < s) (hQ : Q = D*q) (c0 : s*value F.n i = Q)
    (c1 : s*value F.n (i+1) = Q + D) (decomp : Q + r = M) (rem : r < D) (odd : i%2 = q%2)
    (hu : (D < 2*r ∨ (D = 2*r ∧ q%2 = 1)) ∧ u = 1 ∨ ¬ (D < 2*r ∨ (D = 2*r ∧ q%2 = 1)) ∧ u = 0) :
    NearestEven (fun i => s*value F.n i) M (i+u) := by
  refine bracket (i := i) (fun h => scaled_increasing F hs h) ?_ ?_ ?_ ?_
  · show s*value F.n i ≤ M
    rw [c0]; omega
  · show M ≤ s*value F.n (i+1)
    rw [c1]; omega
  · rcases hu with ⟨_, h⟩ | ⟨_, h⟩
    · exact .inr (congrArg (i + ·) h)
    · exact .inl (congrArg (i + ·) h)
  · show i < i+u ↔ (s*value F.n i + s*value F.n (i+1) < 2*M ∨
      (s*value F.n i + s*value F.n (i+1) = 2*M ∧ i%2 = 1))
    rw [c0, c1, odd]
    clear c0 c1 hQ hs
    rcases hu with ⟨h, z⟩ | ⟨h, z⟩ <;> subst z <;> omega

theorem round_unique {s M i : Nat} (hs : 0 < s) (near : NearestEven (fun i => s*value F.n i) M i)
    (hi : i < 0x7f800000) : round F s M = i := by
  have cut := (round_correct F hs M).2
  rw [F_inf] at cut
  generalize round F s M = R at *
  have b : ¬ Above (s*value F.n i) (s*value F.n (i+1)) i M := fun h => Nat.lt_irrefl i ((near i).mpr h)
  have c : ¬ i < R := fun h => b ((cut i hi).mp h)
  have d : ¬ R < i := fun h =>
    Nat.lt_irrefl R ((cut R (Nat.lt_trans h hi)).mpr ((near R).mp h))
  exact Nat.le_antisymm (Nat.le_of_not_lt c) (Nat.le_of_not_lt d)

theorem value_next {q e u : Nat} (hq : q < 2^24) (he : e = 0 ∨ 2^23 ≤ q) (hu : u ≤ 1) :
    value F.n (q+u+e*2^23) = (q+u)*2^e := by
  obtain ⟨a, b⟩ := value_split hq he
  rcases (show u = 0 ∨ u = 1 by omega) with z | z
  · rw [z, Nat.add_zero]; exact a
  · rw [z, Nat.add_right_comm]; exact b

theorem top_size {r E : Nat} (h : r ≤ 2^24) (hE : E ≤ 2^251) : r*E ≤ 2^275 :=
  Nat.le_trans (Nat.mul_le_mul h hE) (by decide +kernel)

/-- One rounding with the exponent `e` found. `D` is the divisor. -/
theorem round_div {s M e D : Nat} (hs : 0 < s) (hD : D = 2^e*s) (D0 : 0 < D) (lo : e = 0 ∨ 2^23*D ≤ M)
    (hi : M < 2^24*D) (he : e ≤ 251) : ∃ r, r = (2*M + (D-1) + M/D%2)/(2*D) ∧
      round F s M = r + e*2^23 ∧ value F.n (r + e*2^23) = r*2^e ∧ r + e*2^23 < F.inf ∧ r*2^e ≤ 2^275 := by
  have decomp := Nat.div_add_mod M D
  have rem := Nat.mod_lt M D0
  have q24 : M/D < 2^24 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have q23 : e = 0 ∨ 2^23 ≤ M/D := lo.imp id fun h => (Nat.le_div_iff_mul_le D0).mpr h
  refine ⟨_, rfl, ?_⟩
  rw [half_up M D0]
  obtain ⟨u, hu, u1, cases⟩ : ∃ u, u = (if D < 2*(M%D) ∨ (D = 2*(M%D) ∧ M/D%2 = 1) then 1 else 0) ∧ u ≤ 1 ∧
      ((D < 2*(M%D) ∨ (D = 2*(M%D) ∧ M/D%2 = 1)) ∧ u = 1 ∨
        ¬ (D < 2*(M%D) ∨ (D = 2*(M%D) ∧ M/D%2 = 1)) ∧ u = 0) := by
    by_cases c : D < 2*(M%D) ∨ (D = 2*(M%D) ∧ M/D%2 = 1)
    · exact ⟨1, (ite_eq_left c).symm, Nat.le_refl 1, .inl ⟨c, rfl⟩⟩
    · exact ⟨0, (ite_eq_right c).symm, Nat.zero_le 1, .inr ⟨c, rfl⟩⟩
  rw [← hu]
  clear hu lo hi
  generalize M%D = r at *
  generalize M/D = q at *
  obtain ⟨v0, v1⟩ := value_split q24 q23
  have near := near_core (i := q+e*2^23) hs rfl (by rw [v0, hD, Nat.mul_comm q, ← Nat.mul_assoc, Nat.mul_comm s])
    (by rw [v1, hD, Nat.mul_comm (q+1), ← Nat.mul_assoc, Nat.mul_comm s, Nat.mul_succ]) decomp rem (by omega) cases
  have small : q+e*2^23+u < 0x7f800000 := by omega
  have eq := round_unique hs near small
  refine ⟨by rw [eq]; omega, value_next q24 q23 u1, by rw [F_inf]; omega, ?_⟩
  exact top_size (by omega) (Nat.pow_le_pow_right (by decide) he)

/-- One rounding with the exponent `e` found. -/
theorem round_at {s M e : Nat} (hs : 0 < s) (lo : e = 0 ∨ 2^23*(2^e*s) ≤ M) (hi : M < 2^24*(2^e*s))
    (he : e ≤ 251) : ∃ r, r = (2*M + (2^e*s-1) + M/(2^e*s)%2)/(2*(2^e*s)) ∧
      round F s M = r + e*2^23 ∧ value F.n (r + e*2^23) = r*2^e ∧ r + e*2^23 < F.inf ∧ r*2^e ≤ 2^275 :=
  round_div hs rfl (Nat.mul_pos (Nat.pow_pos (by decide)) hs) lo hi he

theorem rnd_sound {s M : Nat} {k : Nat → Bool} (hs : 0 < s) (h : rnd s M k = true) :
    round F s M < F.inf ∧ value F.n (round F s M) ≤ 2^275 ∧ k (value F.n (round F s M)) = true := by
  unfold rnd at h
  rw [frc_eq, tree_eq] at h
  obtain ⟨e, he, lo, hi, h⟩ := find_sound 8 0 h (.inl rfl) (.inl (by decide))
  rw [frc_eq] at h
  have C0 : 0 < s*8388608 := by omega
  obtain ⟨r, hr, eq, val, fin, small⟩ := round_at (M := M) (e := e) hs
    (lo.imp id fun h => by
      have := (Nat.le_div_iff_mul_le C0).mp h
      generalize 2^e = E at *
      rw [Nat.mul_left_comm, Nat.mul_comm (2^23) s]; exact this)
    (by
      have := (Nat.div_lt_iff_lt_mul C0).mp hi
      rw [Nat.pow_succ 2 e] at this
      generalize 2^e = E at *
      refine Nat.lt_of_lt_of_eq this ?_
      rw [Nat.mul_left_comm (2^24), Nat.mul_assoc, Nat.mul_left_comm 2 s, Nat.mul_comm (2^24) s])
    he
  rw [eq, val]
  refine ⟨fin, small, ?_⟩
  rw [hr]
  exact h

/-- `y` is `x/s` rounded, and of moderate size. -/
structure Out (s : Nat) (x y : Int) : Prop where
  fin : round F s x.natAbs < F.inf
  mag : value F.n (round F s x.natAbs) = y.natAbs
  pos : 0 ≤ x → 0 ≤ y
  neg : x ≤ 0 → y ≤ 0
  small : y.natAbs ≤ 2^275

theorem Out.unique {s : Nat} {x y z : Int} (h : Out s x y) (mag : value F.n (round F s x.natAbs) = z.natAbs)
    (pos : 0 ≤ x → 0 ≤ z) (neg : x ≤ 0 → z ≤ 0) : z = y := by
  have := h.mag
  have := h.pos
  have := h.neg
  omega

theorem value_zero : value F.n 0 = 0 := by decide +kernel
theorem round_zero {s : Nat} (hs : 0 < s) : round F s 0 = 0 := by
  have := round_exact F (i := 0) hs (Nat.zero_le _)
  rwa [value_zero, Nat.mul_zero] at this

theorem diff_up {P Q : Nat} (h : Q ≤ P) : ((P:Int) - Q).natAbs = P - Q ∧ ((P:Int) - Q ≤ 0 → P - Q = 0) := by omega
theorem diff_down {P Q : Nat} (h : P < Q) : ((P:Int) - Q).natAbs = Q - P ∧ ¬ (0:Int) ≤ (P:Int) - Q := by omega
theorem below_shift {b v p q : Nat} (h : v ≤ p) (g : p ≤ q) (l : q < b) : ((b - v : Nat) : Int) = -(v:Int) + (b:Int) := by
  omega

theorem out_up {s P Q v : Nat} (hs : 0 < s) (h : Q ≤ P) (hv : value F.n (round F s (P - Q)) = v)
    (fin : round F s (P - Q) < F.inf) (small : v ≤ 2^275) : Out s ((P:Int) - Q) (v:Int) := by
  obtain ⟨e, z⟩ := diff_up h
  constructor
  · rw [e]; exact fin
  · rw [e, hv, Int.natAbs_natCast]
  · intro _; exact Int.natCast_nonneg _
  · intro le
    rw [z le, round_zero hs, value_zero] at hv
    rw [← hv]; exact Int.le_refl 0
  · rw [Int.natAbs_natCast]; exact small

theorem out_down {s P Q v : Nat} (h : P < Q) (hv : value F.n (round F s (Q - P)) = v)
    (fin : round F s (Q - P) < F.inf) (small : v ≤ 2^275) : Out s ((P:Int) - Q) (-(v:Int)) := by
  obtain ⟨e, z⟩ := diff_down h
  constructor
  · rw [e]; exact fin
  · rw [e, hv, Int.natAbs_neg, Int.natAbs_natCast]
  · intro ge; exact absurd ge z
  · intro _; exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
  · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact small

theorem up_word {b v n : Nat} (h : n = b + v) : (n:Int) = (v:Int) + (b:Int) := by omega

theorem rndS_sound {s P Q : Nat} {k : Nat → Bool} (hs : 0 < s) (h : rndS s P Q k = true) :
    ∃ (n : Nat) (y : Int), k n = true ∧ (n:Int) = y + (B:Int) ∧ Out s ((P:Int) - Q) y := by
  have p : (2:Nat)^275 ≤ 2^278 := by decide +kernel
  unfold rndS at h
  rw [rec_eq] at h
  cases t : Nat.ble Q P with
  | true =>
    rw [t, cond_t, frc_eq] at h
    obtain ⟨fin, small, h⟩ := rnd_sound hs h
    rw [frc_eq] at h
    obtain ⟨v, hv⟩ : ∃ v, value F.n (round F s (P - Q)) = v := ⟨_, rfl⟩
    have o := out_up hs (Nat.le_of_ble_eq_true t) hv fin (hv ▸ small)
    have h : k (B + v) = true := hv ▸ h
    exact ⟨B + v, (v:Int), h, up_word rfl, o⟩
  | false =>
    rw [t, cond_f, frc_eq] at h
    obtain ⟨fin, small, h⟩ := rnd_sound hs h
    rw [frc_eq] at h
    obtain ⟨v, hv⟩ : ∃ v, value F.n (round F s (Q - P)) = v := ⟨_, rfl⟩
    have small : v ≤ 2^275 := hv ▸ small
    have o := out_down (Nat.lt_of_not_le fun le => by rw [Nat.ble_eq.mpr le] at t; cases t) hv fin small
    have h : k (B - v) = true := hv ▸ h
    exact ⟨B - v, -(v:Int), h, below_shift small p B_big, o⟩

/-- The number `n` stands for the finite word `w`. -/
structure Is (n : Nat) (w : W) : Prop where
  fin : finite w
  eq : (n:Int) = val w + (B:Int)
  small : (val w).natAbs ≤ 2^275

theorem is_word {n : Nat} {w : W} (h : (decide (w.toNat % F.sign < F.inf) && (decide ((n:Int) = val w + (B:Int)) &&
    decide ((val w).natAbs ≤ 2^275))) = true) : Is n w := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

variable {a b c m n : W} {x y z ah al bh bl : Nat} {k : Nat → Bool} {f : Nat → Nat → Bool} {u v : DF}

theorem sum_out {X Y : Int} {w : W} (r : Result X w) (o : Out 1 X Y) : finite w ∧ val w = Y := by
  have fin : finite w := r.iff.mpr (Nat.ne_of_lt o.fin)
  have g := r.spec fin
  exact ⟨fin, o.unique g.mag g.pos g.neg⟩

theorem prod_out {X Y : Int} {w : W} (r : RoundedWord X w) (o : Out S X Y) : finite w ∧ val w = Y := by
  rw [← S_scale] at o
  have fin : finite w := r.iff.mpr o.fin
  have g := r.spec fin
  exact ⟨fin, o.unique g.mag g.pos g.neg⟩

theorem addK_sound (ha : Is x a) (hb : Is y b) (h : addK x y k = true) :
    ∃ z, Is z (fadd a b) ∧ k z = true := by
  obtain ⟨n, Y, h, e, o⟩ := rndS_sound (by decide) h
  have r := add_result ha.fin hb.fin
  have X : ((Nat.add x y : Nat) : Int) - (B2 : Nat) = val a + val b := by
    have := ha.eq; have := hb.eq
    change ((x + y : Nat) : Int) - (B2 : Nat) = _
    rw [B2_eq]; omega
  rw [X] at o
  have s := sum_out r o
  exact ⟨n, ⟨s.1, by rw [e, ← s.2]; rfl, by have := o.small; rw [← s.2] at this; exact this⟩, h⟩

theorem expand {A C : Int} (B : Int) : (A+B)*(C+B) + B*B - B*((A+B)+(C+B)) = A*C := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
    Int.mul_comm B A, Int.mul_comm B C]
  omega

theorem mulK_sound (ha : Is x a) (hb : Is y b) (h : mulK x y k = true) :
    ∃ z, Is z (fmul a b) ∧ k z = true := by
  obtain ⟨n, Y, h, e, o⟩ := rndS_sound S_pos h
  have r := mul_result ha.fin hb.fin
  have X : ((Nat.add (Nat.mul x y) BB : Nat) : Int) - (Nat.mul B (Nat.add x y) : Nat) = val a * val b := by
    change ((x*y + BB : Nat) : Int) - (B*(x+y) : Nat) = _
    rw [BB_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_add,
      ha.eq, hb.eq]
    exact expand _
  rw [X] at o
  have s := prod_out r o
  exact ⟨n, ⟨s.1, by rw [e, ← s.2]; rfl, by have := o.small; rw [← s.2] at this; exact this⟩, h⟩

theorem fmaK_sound (ha : Is x a) (hb : Is y b) (hc : Is z c) (h : fmaK x y z k = true) :
    ∃ w, Is w (fmaf a b c) ∧ k w = true := by
  obtain ⟨n, Y, h, e, o⟩ := rndS_sound S_pos h
  have r := fused_result ha.fin hb.fin hc.fin
  rw [S_scale] at r
  have X : ((Nat.add (Nat.add (Nat.mul x y) BB) (Nat.mul z S) : Nat) : Int) -
      (Nat.add (Nat.mul B (Nat.add x y)) BS : Nat) = val a * val b + val c * (S : Int) := by
    change ((x*y + BB + z*S : Nat) : Int) - (B*(x+y) + BS : Nat) = _
    rw [BB_eq, BS_eq]
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [ha.eq, hb.eq, hc.eq, Int.add_mul (val c)]
    have := expand (A := val a) (C := val b) (B:Int)
    omega
  rw [X] at o
  have s := prod_out r o
  exact ⟨n, ⟨s.1, by rw [e, ← s.2]; rfl, by have := o.small; rw [← s.2] at this; exact this⟩, h⟩

theorem negK_sound (ha : Is x a) (h : negK x k = true) : ∃ z, Is z (fneg a) ∧ k z = true := by
  unfold negK at h
  rw [frc_eq] at h
  have v : val (fneg a) = -val a := neg_val a
  have big := B_big
  have p : (2:Nat)^275 ≤ 2^278 := by decide +kernel
  refine ⟨_, ⟨finite_neg ha.fin, ?_, by rw [v, Int.natAbs_neg]; exact ha.small⟩, h⟩
  have := ha.eq; have := ha.small
  rw [v]
  change ((B2 - x : Nat) : Int) = _
  rw [B2_eq]
  generalize (2:Nat)^275 = p5 at *
  generalize (2:Nat)^278 = p8 at *
  omega

/-- Two numbers for a pair. -/
structure Two (x y : Nat) (u : DF) : Prop where
  hi : Is x u.hi
  lo : Is y u.lo

theorem small_diff {X Y : Int} (h : X.natAbs ≤ 2^275) (g : Y.natAbs ≤ 2^275) :
    (X - Y).natAbs ≤ 2^276 := by
  have two : (2:Nat)^276 = 2^275 + 2^275 := by decide +kernel
  rw [two]
  generalize (2:Nat)^275 = p at *
  omega

theorem rn_of_out {X Y : Int} (o : Out 1 X Y) : RN F X Y := ⟨o.fin, o.mag, o.pos, o.neg⟩

/-- The error of a sum is a word. -/
theorem error_is {P : Nat} {X : Int} {r : DF} (hP : (P:Int) = X + (B2:Nat)) (p : Pair X r) (hx : Is x r.hi) :
    Is (Nat.sub P x) r.lo := by
  have sum := p.sum
  have e := hx.eq
  have t := p.small
  have s := hx.small
  have big := B_big
  have p58 : (2:Nat)^275 ≤ 2^278 := by decide +kernel
  have le : (val r.lo).natAbs ≤ 2^275 := by omega
  refine ⟨p.lo, ?_, le⟩
  change ((P - x : Nat) : Int) = _
  rw [B2_eq] at hP
  generalize (2:Nat)^275 = p5 at *
  generalize (2:Nat)^278 = p8 at *
  omega

theorem twoSumK_sound (ha : Is x a) (hb : Is y b) (h : twoSumK x y f = true) :
    ∃ s e, Two s e (asif_df_2sum a b) ∧ f s e = true := by
  unfold twoSumK at h
  rw [frc_eq] at h
  obtain ⟨s, hs, h⟩ := addK_sound ha hb h
  rw [frc_eq] at h
  have back : finite (fsub (fadd a b) a) := (sub_result hs.fin ha.fin).iff.mpr
    (no_overflow_small (small_diff hs.small ha.small))
  have p := pair_2sum ha.fin hb.fin hs.fin back
  exact ⟨s, _, ⟨hs, error_is (by
    have := ha.eq; have := hb.eq
    change ((x + y : Nat) : Int) = _
    rw [B2_eq]; omega) p hs⟩, h⟩

theorem ordered_sound (ha : Is x a) (hb : Is y b) (h : ordered x y (Nat.add x y) = true) :
    (val b).natAbs ≤ (val a).natAbs := by
  unfold ordered at h
  rw [rec_eq] at h
  have := ha.eq; have := hb.eq
  have two := B2_eq
  cases t : Nat.ble y x with
  | true =>
    rw [t, cond_t] at h
    have t := Nat.le_of_ble_eq_true t
    have h : B2 ≤ x + y := Nat.le_of_ble_eq_true h
    omega
  | false =>
    rw [t, cond_f] at h
    have t : ¬ y ≤ x := fun le => by rw [Nat.ble_eq.mpr le] at t; cases t
    have h : x + y ≤ B2 := Nat.le_of_ble_eq_true h
    omega

theorem subK_sound (ha : Is x a) (hb : Is y b) (h : rndS 1 x y k = true) :
    ∃ z, Is z (fsub a b) ∧ k z = true := by
  obtain ⟨n, Y, h, e, o⟩ := rndS_sound (by decide) h
  have r := sub_result ha.fin hb.fin
  have X : (x : Int) - (y : Int) = val a - val b := by
    have := ha.eq; have := hb.eq
    omega
  rw [X] at o
  have s := sum_out r o
  exact ⟨n, ⟨s.1, by rw [e, ← s.2]; rfl, by have := o.small; rw [← s.2] at this; exact this⟩, h⟩

theorem fastK_sound (ha : Is x a) (hb : Is y b) (h : fastK x y f = true) :
    ∃ s e, Two s e (asif_df_fast2sum a b) ∧ f s e = true := by
  unfold fastK at h
  rw [frc_eq] at h
  obtain ⟨s, hs, h⟩ := addK_sound ha hb h
  rw [rec_eq] at h
  cases t : ordered x y (Nat.add x y) with
  | true =>
    rw [t, cond_t] at h
    rw [frc_eq] at h
    have p := pair_fast ha.fin hb.fin hs.fin (.inl (ordered_sound ha hb t))
    exact ⟨s, _, ⟨hs, error_is (by
      have := ha.eq; have := hb.eq
      change ((x + y : Nat) : Int) = _
      rw [B2_eq]; omega) p hs⟩, h⟩
  | false =>
    rw [t, cond_f] at h
    obtain ⟨z, hz, h⟩ := subK_sound hs ha h
    obtain ⟨e, he, h⟩ := subK_sound hb hz h
    exact ⟨s, e, ⟨hs, he⟩, h⟩

theorem prodK_sound (ha : Is x a) (hb : Is y b) (h : prodK x y f = true) :
    ∃ s e, Two s e (asif_df_2prod a b) ∧ f s e = true := by
  unfold prodK at h
  rw [frc_eq, frc_eq] at h
  obtain ⟨p, hp, h⟩ := mulK_sound ha hb h
  obtain ⟨n, Y, h, e, o⟩ := rndS_sound S_pos h
  have r := fused_result ha.fin hb.fin (finite_neg hp.fin)
  rw [S_scale, neg_val] at r
  have X : ((Nat.add (Nat.add (Nat.mul x y) BB) BS : Nat) : Int) -
      (Nat.add (Nat.mul B (Nat.add x y)) (Nat.mul p S) : Nat) =
        val a * val b + -val (fmul a b) * (S : Int) := by
    change ((x*y + BB + BS : Nat) : Int) - (B*(x+y) + p*S : Nat) = _
    rw [BB_eq, BS_eq]
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [ha.eq, hb.eq, hp.eq, Int.add_mul (val (fmul a b)), Int.neg_mul]
    have := expand (A := val a) (C := val b) (B:Int)
    omega
  rw [X] at o
  have s := prod_out r o
  exact ⟨p, n, ⟨hp, s.1, by rw [e, ← s.2]; rfl, by have := o.small; rw [← s.2] at this; exact this⟩, h⟩

end AsIf.Lam
