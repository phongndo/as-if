import AsIf.MathCore.AlgTools

/-!
A fast run of the C functions on pairs of words in the kernel. A finite word is the integer `val w`, in
units of `2^-149`. Each operation passes the exponent of its result on; the next one starts its search for the
leading bit there. A wrong exponent costs time, and a number out of range ends the run with `false`.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg

set_option exponentiation.threshold 600

/-! ### Rounding -/

/-- `x/2^s` rounded to binary32, in units of `2^-149`. -/
def near (s : Nat) (x : Int) : Int :=
  if x < 0 then -(value F.n (round F (2^s) x.natAbs) : Int) else (value F.n (round F (2^s) x.natAbs) : Int)

theorem near_of {s : Nat} {x p : Int} (mag : value F.n (round F (2^s) x.natAbs) = p.natAbs)
    (pos : 0 ≤ x → 0 ≤ p) (neg : x ≤ 0 → p ≤ 0) : p = near s x := by
  unfold near
  rw [mag]
  split
  · have := neg (by omega); omega
  · have := pos (by omega); omega

theorem round_small {s n : Nat} (h : n < 2^(s+274)) : round F (2^s) n ≤ 252*2^23 := by
  have top : value F.n (252*2^23) = 2^274 := by decide +kernel
  have p : 0 < 2^s := Nat.pow_pos (by decide)
  have m := round_mono F (a := n) (b := 2^s*value F.n (252*2^23)) p p
    (Nat.mul_le_mul_left _ (by rw [top, ← Nat.pow_add]; exact Nat.le_of_lt h))
  rwa [round_exact F p (by decide)] at m

theorem near_small {s : Nat} {x : Int} (h : x.natAbs < 2^(s+274)) : (near s x).natAbs ≤ 2^274 := by
  have top : value F.n (252*2^23) = 2^274 := by decide +kernel
  have m := value_le.mpr (round_small h)
  rw [top] at m
  unfold near
  split <;> omega

theorem value_shift {m e : Nat} (hm : m ≤ 2^24) (he : 0 < e → 2^23 ≤ m) : value F.n (m + e*2^23) = m*2^e := by
  by_cases e0 : e = 0
  · subst e0
    rw [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    by_cases eq : m = 2^24
    · subst eq; decide +kernel
    · exact value_low (by omega)
  · have := he (by omega)
    rw [value_fields (by omega)]
    by_cases eq : m = 2^24
    · subst eq
      rw [show (2^24 + e*2^23) % 2^23 = 0 by omega, show (2^24 + e*2^23)/2^23 - 1 = e+1 by omega, Nat.pow_succ 2 e]
      generalize 2^e = E
      omega
    · rw [show (m + e*2^23) % 2^23 = m - 2^23 by omega, show (m + e*2^23)/2^23 - 1 = e by omega,
        show 2^23 + (m - 2^23) = m by omega]

/-- The rounded value is a multiple of a power of two. -/
theorem value_round {s n : Nat} (h : n < 2^(s+274)) :
    value F.n (round F (2^s) n) * 2^s = nearestShift n (max s (n.log2 - 23)) * 2^(max s (n.log2 - 23)) := by
  rw [roundTo_eq]
  unfold roundTo
  dsimp only
  have spec := nearestShift_spec n (max s (n.log2 - 23))
  dsimp only at spec
  have lt : n.log2 < s+274 := by
    by_cases z : n = 0
    · subst z; simp
    · exact (Nat.log2_lt z).mpr h
  have top : n < 2^(max s (n.log2 - 23) + 24) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have low : s < max s (n.log2 - 23) → 2^(max s (n.log2 - 23) + 23) ≤ n := fun h => by
    have : n ≠ 0 := by rintro rfl; simp at h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le this)
  have st : s ≤ max s (n.log2 - 23) := Nat.le_max_left _ _
  have en : max s (n.log2 - 23) ≤ s + 250 := by omega
  generalize max s (n.log2 - 23) = t at *
  generalize nearestShift n t = m at *
  have T0 : 0 < 2^t := Nat.pow_pos (by decide)
  rw [Nat.pow_add] at top low
  have m24 : m ≤ 2^24 := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right (2^t) (show 2^24+1 ≤ m from lt)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have m23 : s < t → 2^23 ≤ m := fun h => by
    have := low h
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right (2^t) (show m+1 ≤ 2^23 from lt)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le st
  rw [Nat.add_sub_cancel_left, Nat.min_eq_right (by omega), value_shift m24 (fun h => m23 (by omega)), Nat.pow_add,
    Nat.mul_assoc, Nat.mul_comm (2^e)]

/-- The rounding to a multiple of `2^t` with few operations. -/
theorem cut_eq {t : Nat} (n : Nat) (ht : 0 < t) : nearestShift n t * 2^t =
    cond (Nat.beq (((n + 2^(t-1)) >>> t) <<< t) (n + 2^(t-1)))
      (((n + 2^(t-1)) >>> t - ((n + 2^(t-1)) >>> t) % 2) * 2^t) (((n + 2^(t-1)) >>> t) <<< t) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  unfold nearestShift
  dsimp only
  have H : 0 < 2^u := Nat.pow_pos (by decide)
  rw [show 2^(u+1) = 2*2^u by rw [Nat.pow_succ]; omega]
  generalize 2^u = H' at *
  have a := Nat.div_add_mod n (2*H')
  have b := Nat.mod_lt n (show 0 < 2*H' by omega)
  generalize n % (2*H') = r at *
  generalize n / (2*H') = q at *
  have m1 : (q+1)*(2*H') = 2*H'*q + 2*H' := by rw [Nat.succ_mul, Nat.mul_comm q]
  have m2 : (q+1+1)*(2*H') = 2*H'*q + 2*H' + 2*H' := by rw [Nat.succ_mul, m1]
  have m0 : q*(2*H') = 2*H'*q := Nat.mul_comm _ _
  by_cases c : H' ≤ r
  · have d : (n + H')/(2*H') = q+1 := Nat.div_eq_of_lt_le (by rw [m1]; omega) (by rw [m2]; omega)
    rw [d, m1]
    by_cases eq : r = H'
    · rw [show Nat.beq (2*H'*q + 2*H') (n + H') = true by rw [Nat.beq_eq]; omega, Bool.cond_true]
      by_cases o : q % 2 = 1
      · rw [ite_eq_left (by right; omega), show (q+1) - (q+1)%2 = q+1 by omega]
      · rw [ite_eq_right (by omega), show (q+1) - (q+1)%2 = q by omega]
    · rw [show Nat.beq (2*H'*q + 2*H') (n + H') = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, Bool.cond_false,
        ite_eq_left (by left; omega), m1]
  · have d : (n + H')/(2*H') = q := Nat.div_eq_of_lt_le (by rw [m0]; omega) (by rw [m1]; omega)
    rw [d, m0, show Nat.beq (2*H'*q) (n + H') = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, Bool.cond_false,
      ite_eq_right (by omega), m0]

/-- The place of the leading bit of `v`, from `n` downwards. -/
noncomputable def lead (v : Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n ih => cond (Nat.ble (Nat.pow 2 n) v) n ih) n

theorem lead_eq {v n : Nat} (h0 : v ≠ 0) (hv : v < 2^n) : lead v n = v.log2 := by
  induction n with
  | zero => simp at hv; omega
  | succ n ih =>
    change cond (Nat.ble (2^n) v) n (lead v n) = _
    by_cases c : 2^n ≤ v
    · rw [Nat.ble_eq_true_of_le c, Bool.cond_true]
      exact ((Nat.log2_eq_iff h0).mpr ⟨c, hv⟩).symm
    · rw [show Nat.ble (2^n) v = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact c]
      exact ih (by omega)

noncomputable def expo (U n : Nat) : Nat := cond (Nat.blt n (Nat.pow 2 U)) (lead n U) (length n)

theorem expo_eq {U n : Nat} (h : n ≠ 0) : expo U n = n.log2 := by
  unfold expo
  by_cases c : n < 2^U
  · rw [show Nat.blt n (Nat.pow 2 U) = true from Nat.blt_eq.mpr c, Bool.cond_true]; exact lead_eq h c
  · rw [show Nat.blt n (Nat.pow 2 U) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact c, Bool.cond_false, length_eq]

/-- Round `n/2^s`. The answer goes on in units of `2^-(149+s)` and of `2^-149`, with the exponent of `n`. -/
noncomputable def rndN (s U n : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  cond (Nat.beq n 0) (k 0 0 0)
  (forceNat (expo U n) fun e => cond (Nat.blt e (Nat.add s 274))
    (forceNat (Nat.add s (Nat.sub (Nat.sub e 23) s)) fun t => cond (Nat.beq t 0) (k n n e)
      (forceNat (Nat.add n (Nat.pow 2 (Nat.sub t 1))) fun y => forceNat (Nat.shiftRight y t) fun q =>
      forceNat (Nat.shiftLeft q t) fun p =>
      forceNat (cond (Nat.beq p y) (Nat.mul (Nat.sub q (Nat.mod q 2)) (Nat.pow 2 t)) p) fun p =>
      forceNat (Nat.shiftRight p s) fun v => k p v e)) false)

theorem rndN_sound {s U n : Nat} {k : Nat → Nat → Nat → Bool} (h : rndN s U n k = true) : ∃ e, n < 2^(s+274) ∧
    k (value F.n (round F (2^s) n) * 2^s) (value F.n (round F (2^s) n)) e = true := by
  unfold rndN at h
  by_cases z : n = 0
  · subst z
    have v : value F.n (round F (2^s) 0) = 0 := by
      have := value_round (s := s) (n := 0) (Nat.pow_pos (by decide))
      rw [show nearestShift 0 (max s (Nat.log2 0 - 23)) = 0 by simp [nearestShift], Nat.zero_mul] at this
      exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    rw [v, Nat.zero_mul]
    exact ⟨0, Nat.pow_pos (by decide), h⟩
  · rw [show Nat.beq n 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact z, Bool.cond_false, forceNat_eq, expo_eq z] at h
    cases c : Nat.blt n.log2 (Nat.add s 274) with
    | false => rw [c, Bool.cond_false] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [c, Bool.cond_true] at h
      have small : n < 2^(s+274) := (Nat.log2_lt z).mp (Nat.blt_eq.mp c)
      refine ⟨n.log2, small, ?_⟩
      have v := value_round small
      have te : Nat.add s (Nat.sub (Nat.sub n.log2 23) s) = max s (n.log2 - 23) := by
        change s + (n.log2 - 23 - s) = _; omega
      rw [forceNat_eq, te] at h
      have st : s ≤ max s (n.log2 - 23) := Nat.le_max_left _ _
      clear te
      generalize max s (n.log2 - 23) = t at *
      by_cases t0 : t = 0
      · subst t0
        have s0 : s = 0 := by omega
        subst s0
        rw [show nearestShift n 0 = n by unfold nearestShift; simp [Nat.mod_one]] at v
        simp only [Nat.pow_zero, Nat.mul_one] at v ⊢
        rw [v]
        exact h
      · rw [show Nat.beq t 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact t0, Bool.cond_false] at h
        simp only [forceNat_eq] at h
        rw [cut_eq n (by omega)] at v
        change k (cond (Nat.beq (((n + 2^(t-1)) >>> t) <<< t) (n + 2^(t-1)))
          (((n + 2^(t-1)) >>> t - ((n + 2^(t-1)) >>> t) % 2) * 2^t) (((n + 2^(t-1)) >>> t) <<< t))
          ((cond (Nat.beq (((n + 2^(t-1)) >>> t) <<< t) (n + 2^(t-1)))
          (((n + 2^(t-1)) >>> t - ((n + 2^(t-1)) >>> t) % 2) * 2^t) (((n + 2^(t-1)) >>> t) <<< t)) >>> s) n.log2 = true at h
        rw [← v, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))] at h
        exact h

/-- Round an integer. -/
noncomputable def rnd (s U : Nat) (x : Int) (k : Int → Int → Nat → Bool) : Bool :=
  match x with
  | .ofNat n => rndN s U n fun p v e => k (.ofNat p) (.ofNat v) e
  | .negSucc n => forceNat (Nat.succ n) fun n => rndN s U n fun p v e =>
      forceInt (Int.negOfNat p) fun p => forceInt (Int.negOfNat v) fun v => k p v e

theorem rnd_sound {s U : Nat} {x : Int} {k : Int → Int → Nat → Bool} (h : rnd s U x k = true) :
    ∃ e, x.natAbs < 2^(s+274) ∧ k (near s x*2^s) (near s x) e = true := by
  cases x with
  | ofNat n =>
    change rndN s U n (fun p v e => k (.ofNat p) (.ofNat v) e) = true at h
    obtain ⟨e, small, h⟩ := rndN_sound h
    refine ⟨e, small, ?_⟩
    unfold near
    rw [ite_eq_right (by simp)]
    have c : (Int.ofNat (value F.n (round F (2^s) n) * 2^s)) = (value F.n (round F (2^s) n) : Int) * 2^s := by
      change ((value F.n (round F (2^s) n) * 2^s : Nat) : Int) = _
      push_cast; rfl
    rw [c] at h
    exact h
  | negSucc n =>
    unfold rnd at h
    dsimp only at h
    rw [forceNat_eq] at h
    obtain ⟨e, small, h⟩ := rndN_sound h
    refine ⟨e, small, ?_⟩
    rw [forceInt_eq, forceInt_eq, Int.negOfNat_eq, Int.negOfNat_eq] at h
    unfold near
    rw [ite_eq_left (Int.negSucc_lt_zero n), Int.natAbs_negSucc, Int.neg_mul]
    exact_mod_cast h

/-! ### Words and pairs -/

/-- The word `w` is finite and has the value `v`. -/
structure Is (w : W) (v : Int) : Prop where
  fin : finite w
  eq : val w = v
  small : v.natAbs ≤ 2^274

structure IsD (r : DF) (h l : Int) : Prop where
  hi : Is r.hi h
  lo : Is r.lo l

theorem Is.neg {a : W} {x : Int} (h : Is a x) : Is (fneg a) (-x) :=
  ⟨finite_neg h.fin, by rw [← h.eq]; exact neg_val a, by rw [Int.natAbs_neg]; exact h.small⟩

theorem IsD.neg {r : DF} {x y : Int} (h : IsD r x y) : IsD ⟨fneg r.hi, fneg r.lo⟩ (-x) (-y) := ⟨h.hi.neg, h.lo.neg⟩

theorem rn_near {x p : Int} (h : RN F x p) : p = near 0 x := near_of (by rw [Nat.pow_zero]; exact h.mag) h.pos h.neg

variable {a b c : W} {x y z : Int}

theorem add_is (ha : Is a x) (hb : Is b y) (h : (x+y).natAbs < 2^(0+274)) : Is (fadd a b) (near 0 (x+y)) := by
  have f := fadd_finite ha.fin hb.fin (by
    rw [ha.eq, hb.eq]; exact Nat.le_trans (Nat.le_of_lt h) (Nat.pow_le_pow_right (by decide) (by decide)))
  have r := fadd_rn ha.fin hb.fin f
  rw [ha.eq, hb.eq] at r
  exact ⟨f, rn_near r, near_small h⟩

theorem mul_is (fa : finite a) (ha : val a = x) (fb : finite b) (hb : val b = y) (h : (x*y).natAbs < 2^(149+274)) :
    Is (fmul a b) (near 149 (x*y)) := by
  have r := mul_result fa fb
  rw [ha, hb] at r
  have f : finite (fmul a b) := r.iff.mpr (Nat.lt_of_le_of_lt (round_small (s := 149) h) (by decide))
  have p := r.spec f
  exact ⟨f, near_of p.mag p.pos p.neg, near_small h⟩

theorem fma_is (fa : finite a) (ha : val a = x) (fb : finite b) (hb : val b = y) (hc : Is c z)
    (h : (x*y + z*2^149).natAbs < 2^(149+274)) : Is (fmaf a b c) (near 149 (x*y + z*2^149)) := by
  have r := fused_result fa fb hc.fin
  rw [ha, hb, hc.eq] at r
  have f : finite (fmaf a b c) := r.iff.mpr (Nat.lt_of_le_of_lt (round_small (s := 149) h) (by decide))
  have p := r.spec f
  exact ⟨f, near_of p.mag p.pos p.neg, near_small h⟩

/-! ### Exact sums -/

noncomputable def twoP (U : Nat) (a b : Int) (k : Int → Int → Nat → Bool) : Bool :=
  forceInt (a+b) fun x => rnd 0 U x fun _ s e => forceInt (x-s) fun t => k s t e

theorem pair_is {r : DF} (p : Pair x r) (h : (val r.hi).natAbs ≤ 2^274) : IsD r (near 0 x) (x - near 0 x) := by
  have e := rn_near p.near
  have s := p.sum
  have m := p.small
  exact ⟨⟨p.hi, e, by rw [← e]; exact h⟩, ⟨p.lo, by omega, by rw [← e]; omega⟩⟩

theorem twoP_sound {U : Nat} {k : Int → Int → Nat → Bool} (ha : Is a x) (hb : Is b y) (h : twoP U x y k = true) :
    ∃ s t e, IsD (asif_df_2sum a b) s t ∧ k s t e = true := by
  unfold twoP at h
  rw [forceInt_eq] at h
  obtain ⟨e, small, h⟩ := rnd_sound h
  rw [forceInt_eq] at h
  have s := add_is ha hb small
  have g : finite (fsub (fadd a b) a) := (sub_result s.fin ha.fin).iff.mpr (no_overflow_small (by
    have h1 := s.small
    have h2 := ha.small
    rw [← s.eq] at h1
    rw [← ha.eq] at h2
    omega))
  have p := pair_2sum ha.fin hb.fin s.fin g
  rw [ha.eq, hb.eq] at p
  exact ⟨_, _, e, pair_is p (by have := s.small; rw [← s.eq] at this; exact this), h⟩

noncomputable def fastP (U : Nat) (a b : Int) (k : Int → Int → Nat → Bool) : Bool :=
  and (or (Nat.ble b.natAbs a.natAbs) (Nat.beq a.natAbs 0))
    (forceInt (a+b) fun x => rnd 0 U x fun _ s e => forceInt (x-s) fun t => k s t e)

theorem fastP_sound {U : Nat} {k : Int → Int → Nat → Bool} (ha : Is a x) (hb : Is b y) (h : fastP U x y k = true) :
    ∃ s t e, IsD (asif_df_fast2sum a b) s t ∧ k s t e = true := by
  unfold fastP at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, forceInt_eq] at h
  obtain ⟨order, h⟩ := h
  obtain ⟨e, small, h⟩ := rnd_sound h
  rw [forceInt_eq] at h
  have s := add_is ha hb small
  have p := pair_fast ha.fin hb.fin s.fin (by rw [ha.eq, hb.eq]; omega)
  rw [ha.eq, hb.eq] at p
  exact ⟨_, _, e, pair_is p (by have := s.small; rw [← s.eq] at this; exact this), h⟩

/-! ### Pairs -/

/-- The larger exponent. -/
def maxE (a b : Nat) : Nat := cond (Nat.ble a b) b a

/-- `asif_df_add`. -/
noncomputable def addD (ah al : Int) (ae : Nat) (bh bl : Int) (be : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  forceNat (Nat.add (maxE ae be) 2) fun U => forceNat (Nat.sub U 24) fun L =>
  twoP U ah bh fun s sl _ => twoP L al bl fun t tl _ =>
  forceInt (sl+t) fun u => rnd 0 L u fun _ l _ =>
  fastP U s l fun s l _ => forceInt (l+tl) fun u => rnd 0 L u fun _ l _ => fastP U s l k

theorem addD_sound {a b : DF} {ah al bh bl : Int} {ae be : Nat} {k : Int → Int → Nat → Bool} (ha : IsD a ah al) (hb : IsD b bh bl)
    (h : addD ah al ae bh bl be k = true) : ∃ s t e, IsD (asif_df_add a b) s t ∧ k s t e = true := by
  unfold addD at h
  rw [forceNat_eq, forceNat_eq] at h
  obtain ⟨s, sl, _, hs, h⟩ := twoP_sound ha.hi hb.hi h
  obtain ⟨t, tl, _, ht, h⟩ := twoP_sound ha.lo hb.lo h
  rw [forceInt_eq] at h
  obtain ⟨_, sm, h⟩ := rnd_sound h
  have l1 := add_is hs.lo ht.hi sm
  obtain ⟨s2, l2, _, h2, h⟩ := fastP_sound hs.hi l1 h
  rw [forceInt_eq] at h
  obtain ⟨_, sm, h⟩ := rnd_sound h
  exact fastP_sound h2.hi (add_is h2.lo ht.lo sm) h

/-- `asif_df_add_f`. -/
noncomputable def addW (ah al : Int) (ae : Nat) (b : Int) (be : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  forceNat (Nat.add (maxE ae be) 2) fun U =>
  twoP U ah b fun s sl _ => forceInt (sl+al) fun u => rnd 0 (Nat.sub U 24) u fun _ l _ => fastP U s l k

theorem addW_sound {a : DF} {ah al : Int} {ae be : Nat} {k : Int → Int → Nat → Bool} (ha : IsD a ah al) (hb : Is b y)
    (h : addW ah al ae y be k = true) : ∃ s t e, IsD (asif_df_add_f a b) s t ∧ k s t e = true := by
  unfold addW at h
  rw [forceNat_eq] at h
  obtain ⟨s, sl, _, hs, h⟩ := twoP_sound ha.hi hb h
  rw [forceInt_eq] at h
  obtain ⟨_, sm, h⟩ := rnd_sound h
  exact fastP_sound hs.hi (add_is hs.lo ha.lo sm) h

/-- `asif_df_2prod`. The low word also goes on in units of `2^-298`. -/
noncomputable def prodP (U : Nat) (a b : Int) (k : Int → Int → Int → Nat → Bool) : Bool :=
  forceInt (a*b) fun x => rnd 149 U x fun P p e => forceInt (x-P) fun d => rnd 149 (Nat.sub e 23) d fun Q q _ => k p q Q e

theorem prodP_sound {U : Nat} {k : Int → Int → Int → Nat → Bool} (fa : finite a) (ha : val a = x) (fb : finite b) (hb : val b = y)
    (h : prodP U x y k = true) : ∃ p q e, IsD (asif_df_2prod a b) p q ∧ k p q (q*2^149) e = true := by
  unfold prodP at h
  rw [forceInt_eq] at h
  obtain ⟨e, sm, h⟩ := rnd_sound h
  rw [forceInt_eq] at h
  obtain ⟨_, sm2, h⟩ := rnd_sound h
  have p := mul_is fa ha fb hb sm
  have q := fma_is fa ha fb hb p.neg (by rw [Int.neg_mul, ← Int.sub_eq_add_neg]; exact sm2)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg] at q
  exact ⟨_, _, e, ⟨p, q⟩, h⟩

/-- `asif_df_mul`. -/
noncomputable def mulD (ah al : Int) (ae : Nat) (bh bl : Int) (be : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  forceNat (Nat.add (Nat.add ae be) 2) fun U => forceNat (Nat.sub U 22) fun L =>
  prodP U ah bh fun p _ Q e => forceInt (al*bh + Q) fun u => rnd 149 L u fun Q _ _ =>
  forceInt (ah*bl + Q) fun u => rnd 149 L u fun _ l _ => fastP (Nat.sub e 147) p l k

theorem mulD_sound {a b : DF} {ah al bh bl : Int} {ae be : Nat} {k : Int → Int → Nat → Bool} (ha : IsD a ah al) (hb : IsD b bh bl)
    (h : mulD ah al ae bh bl be k = true) : ∃ s t e, IsD (asif_df_mul a b) s t ∧ k s t e = true := by
  unfold mulD at h
  rw [forceNat_eq, forceNat_eq] at h
  obtain ⟨p, q, _, hp, h⟩ := prodP_sound ha.hi.fin ha.hi.eq hb.hi.fin hb.hi.eq h
  rw [forceInt_eq] at h
  obtain ⟨_, sm, h⟩ := rnd_sound h
  rw [forceInt_eq] at h
  obtain ⟨_, sm2, h⟩ := rnd_sound h
  have l1 := fma_is ha.lo.fin ha.lo.eq hb.hi.fin hb.hi.eq hp.lo sm
  exact fastP_sound hp.hi (fma_is ha.hi.fin ha.hi.eq hb.lo.fin hb.lo.eq l1 sm2) h

/-- `asif_df_mul_f`. -/
noncomputable def mulW (ah al : Int) (ae : Nat) (b : Int) (be : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  forceNat (Nat.add (Nat.add ae be) 2) fun U =>
  prodP U ah b fun p _ Q e => forceInt (al*b + Q) fun u => rnd 149 (Nat.sub U 22) u fun _ l _ => fastP (Nat.sub e 147) p l k

theorem mulW_sound {a : DF} {ah al : Int} {ae be : Nat} {k : Int → Int → Nat → Bool} (ha : IsD a ah al) (fb : finite b) (hb : val b = y)
    (h : mulW ah al ae y be k = true) : ∃ s t e, IsD (asif_df_mul_f a b) s t ∧ k s t e = true := by
  unfold mulW at h
  rw [forceNat_eq] at h
  obtain ⟨p, q, _, hp, h⟩ := prodP_sound ha.hi.fin ha.hi.eq fb hb h
  rw [forceInt_eq] at h
  obtain ⟨_, sm, h⟩ := rnd_sound h
  exact fastP_sound hp.hi (fma_is ha.lo.fin ha.lo.eq fb hb hp.lo sm) h

/-- A product of two words. -/
noncomputable def mulV (a : Int) (ae : Nat) (b : Int) (be : Nat) (k : Int → Nat → Bool) : Bool :=
  forceInt (a*b) fun x => rnd 149 (Nat.add (Nat.add ae be) 2) x fun _ p e => forceNat (Nat.sub e 149) fun e => k p e

theorem mulV_sound {ae be : Nat} {k : Int → Nat → Bool} (fa : finite a) (ha : val a = x) (fb : finite b) (hb : val b = y)
    (h : mulV x ae y be k = true) : ∃ p e, Is (fmul a b) p ∧ k p e = true := by
  unfold mulV at h
  rw [forceInt_eq] at h
  obtain ⟨e, sm, h⟩ := rnd_sound h
  rw [forceNat_eq] at h
  exact ⟨_, _, mul_is fa ha fb hb sm, h⟩

noncomputable def addV (a b : Int) (U : Nat) (k : Int → Nat → Bool) : Bool :=
  forceInt (a+b) fun x => rnd 0 U x fun _ p e => k p e

theorem addV_sound {U : Nat} {k : Int → Nat → Bool} (ha : Is a x) (hb : Is b y) (h : addV x y U k = true) :
    ∃ p e, Is (fadd a b) p ∧ k p e = true := by
  unfold addV at h
  rw [forceInt_eq] at h
  obtain ⟨e, sm, h⟩ := rnd_sound h
  exact ⟨_, _, add_is ha hb sm, h⟩

/-! ### Polynomials -/

/-- A coefficient: the two words and the exponent of the first. -/
structure Coef where
  h : Int
  l : Int
  e : Nat

/-- Horner's scheme on pairs, from the coefficient before the last one down. -/
def horner (x : DF) : List DF → DF → DF
  | [], r => r
  | c::cs, r => horner x cs (asif_df_add (asif_df_mul r x) c)

/-- The words of the coefficients and their values. -/
inductive Coefs : List DF → List Coef → Prop
  | nil : Coefs [] []
  | cons {w : DF} {c : Coef} {ws : List DF} {cs : List Coef} (h : IsD w c.h c.l) (rest : Coefs ws cs) : Coefs (w::ws) (c::cs)

noncomputable def polyD (xh xl : Int) (xe : Nat) : List Coef → Int → Int → Nat → (Int → Int → Nat → Bool) → Bool
  | [], h, l, e, k => k h l e
  | c::cs, h, l, e, k => mulD h l e xh xl xe fun h l e => forceNat (Nat.sub e 0) fun e =>
      addD h l e c.h c.l c.e fun h l e => polyD xh xl xe cs h l e k

theorem polyD_sound {v : DF} {xh xl : Int} {xe : Nat} (hv : IsD v xh xl) : ∀ {ws : List DF} {cs : List Coef},
    Coefs ws cs → ∀ {r : DF} {h l : Int} {e : Nat} {k : Int → Int → Nat → Bool}, IsD r h l →
    polyD xh xl xe cs h l e k = true → ∃ s t e, IsD (horner v ws r) s t ∧ k s t e = true
  | _, _, .nil, _, _, _, _, _, hr, run => ⟨_, _, _, hr, run⟩
  | _, _, .cons hc rest, _, _, _, _, _, hr, run => by
    unfold polyD at run
    obtain ⟨_, _, _, h1, run⟩ := mulD_sound hr hv run
    rw [forceNat_eq] at run
    obtain ⟨_, _, _, h2, run⟩ := addD_sound h1 hc run
    exact polyD_sound hv rest h2 run

/-! ### Quotients -/

/-- The value of a quotient of words. The candidate is checked, see `roundBy`. -/
theorem sign_eq {w : W} (h : val w ≠ 0) : decide (F.sign ≤ w.toNat) = decide (val w < 0) := by
  have e := val_if w
  by_cases c : F.sign ≤ w.toNat
  · rw [decide_eq_true c, ite_eq_left rfl] at e
    rw [decide_eq_true c, decide_eq_true (by omega)]
  · rw [decide_eq_false c, ite_eq_right Bool.false_ne_true] at e
    rw [decide_eq_false c, decide_eq_false (by omega)]

noncomputable def divV (I : Nat) (a b : Int) (k : Int → Nat → Bool) : Bool :=
  forceNat b.natAbs fun d => forceNat (Nat.mul a.natAbs (Nat.pow 2 149)) fun z =>
  and (and (Nat.blt 0 d) (Nat.ble a.natAbs (Nat.mul d (Nat.pow 2 100))))
  (forceNat (roundBy I d z (quotientCode d z)) fun c => forceNat (value F.n c) fun v =>
  forceInt (cond (xor (decide (a < 0)) (decide (b < 0))) (Int.negOfNat v) (Int.ofNat v)) fun q =>
  and (Nat.ble v (Nat.pow 2 274)) (k q (Nat.add (Nat.div c 8388608) 22)))

theorem quot_is {w : W} {v : Nat} {s : Bool} (f : finite w) (e : val w = cond s (Int.negOfNat v) (Int.ofNat v)) (top : v ≤ 2^274) :
    Is w (cond s (Int.negOfNat v) (Int.ofNat v)) := by
  refine ⟨f, e, ?_⟩
  cases s with
  | true => rw [Bool.cond_true, Int.natAbs_negOfNat]; exact top
  | false => exact top

theorem quot_val {S : Nat} (hS : S = 2^149) (fa : finite a) (fb : finite b) (nb : val b ≠ 0)
    (sm : (val a).natAbs ≤ (val b).natAbs*2^100) : finite (fdiv a b) ∧ val (fdiv a b) =
      cond (xor (decide (val a < 0)) (decide (val b < 0))) (Int.negOfNat (value F.n (round F (val b).natAbs ((val a).natAbs*S))))
        (Int.ofNat (value F.n (round F (val b).natAbs ((val a).natAbs*S)))) := by
  have d0 := (word_ne nb).1
  have form := fdiv_form fa fb (word_ne nb).2
  rw [← val_mag] at d0
  rw [← val_mag a, ← val_mag b, show 2^F.q = S from hS.symm] at form
  have fin := quotient_fin d0 sm
  rw [show 2^F.q = S from hS.symm] at fin
  have r := pack_val form fin
  refine ⟨r.1, ?_⟩
  have e := r.2
  by_cases x0 : val a = 0
  · have z : value F.n (round F (val b).natAbs ((val a).natAbs*S)) = 0 := by
      have := round_exact F (d := (val b).natAbs) (i := 0) d0 (Nat.zero_le _)
      rw [show value F.n 0 = 0 by decide +kernel, Nat.mul_zero] at this
      rw [x0, Int.natAbs_zero, Nat.zero_mul, this]; decide +kernel
    rw [z] at e ⊢
    rw [e]
    cases xor (decide (val a < 0)) (decide (val b < 0)) <;> split <;> rfl
  · rw [sign_eq x0, sign_eq nb] at e
    rw [e]
    cases xor (decide (val a < 0)) (decide (val b < 0)) with
    | false => rw [ite_eq_right Bool.false_ne_true]; rfl
    | true => rw [ite_eq_left rfl, Bool.cond_true, Int.negOfNat_eq]; rfl

theorem divV_sound {I : Nat} {k : Int → Nat → Bool} (hI : I = F.inf) (ha : Is a x) (hb : Is b y) (h : divV I x y k = true) :
    ∃ q e, Is (fdiv a b) q ∧ k q e = true := by
  obtain ⟨S, hS⟩ : ∃ S : Nat, S = 2^149 := ⟨_, rfl⟩
  obtain ⟨fa, ea, _⟩ := ha
  obtain ⟨fb, eb, _⟩ := hb
  subst ea eb
  unfold divV at h
  rw [show Nat.pow 2 149 = S from hS.symm] at h
  simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨d0, sm⟩, top, h⟩ := h
  rw [roundBy_eq hI d0] at top h
  have q := quot_val hS fa fb (fun e => by rw [e] at d0; exact absurd d0 (by decide)) sm
  exact ⟨_, _, quot_is q.1 q.2 top, h⟩

end AsIf.BesselJ.Run
