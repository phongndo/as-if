import AsIfReal.LgammaSweep
import AsIfReal.Logf
import AsIf.MathCore.LgammaTinyHitsA
import AsIf.MathCore.LgammaTinyHitsB
import AsIf.MathCore.LgammaLows

/-! `log |Gamma x|` for `|x| < 2^-38`: `-log |x|` up to `0.6*|x|`. The walks of `logf` list the inputs next to a midpoint. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Stirling
open AsIf.Sweep
open AsIf.BesselJ.Run (Is)
open AsIf.Digamma (withLog ratio)
open AsIfReal.Digamma (Away rounds_pair)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x w : AsIf.MathCore.W} {L : Model} {P : ℕ} {p : ℤ}

/-! ### The value -/

theorem polyR_le {Q : ℕ} {r q : ℝ} {l : List ℤ} (hx : |r| ≤ 1/2^10) (hl : ∀ c ∈ l, c.natAbs ≤ 2^Q) (hq : |q| ≤ 2) : |polyR Q r l q| ≤ 2 := by
  induction l generalizing q with
  | nil => exact hq
  | cons c l ih =>
    refine ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) ?_
    have h1 : |(c:ℝ)/2^Q| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^Q by positivity), div_le_one (by positivity), ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hl c List.mem_cons_self
    have h2 : |r*q| ≤ 1 := by
      rw [abs_mul]
      calc |r| * |q| ≤ 1/2^10*2 := by gcongr
        _ ≤ 1 := by norm_num
    linarith [abs_add_le ((c:ℝ)/2^Q) (r*q)]

theorem nearOne_ends : nearOne = nearOne.dropLast.dropLast ++ [-749268770891330209180221291392637, 931753] ∧
    ∀ c ∈ nearOne.dropLast.dropLast, c.natAbs ≤ 2^110 := by decide +kernel

/-- `log |Gamma (1+r)|` next to 0, with a constant close to that of Euler. -/
theorem one_small {r : ℝ} (h : |r| ≤ 1/2^38) : |lgam (1+r)| ≤ 3/5*|r| + 1/2^79 := by
  have n := nearOne_near (x := r) (h.trans (by norm_num))
  rw [nearOne_ends.1, polyR_append] at n
  have q := polyR_le (q := 0) (h.trans (by norm_num)) nearOne_ends.2 (by norm_num)
  generalize polyR 110 r nearOne.dropLast.dropLast 0 = t at n q
  simp only [polyR] at n
  have a := abs_nonneg r
  have b : |((-749268770891330209180221291392637 : ℤ):ℝ)/2^110 + r*t| ≤ 3/5 := by
    have h2 : |r*t| ≤ 1/2^38*2 := by rw [abs_mul]; gcongr
    have h1 : |((-749268770891330209180221291392637 : ℤ):ℝ)/2^110| ≤ 578/1000 := by rw [abs_le]; constructor <;> norm_num
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (by norm_num))
  generalize ((-749268770891330209180221291392637 : ℤ):ℝ)/2^110 + r*t = u at b n
  have c : |r*u| ≤ |r| * (3/5) := by rw [abs_mul]; gcongr
  have d : |((931753 : ℤ):ℝ)/2^110| ≤ 1/2^80 := by rw [abs_le]; constructor <;> norm_num
  have e : (1:ℝ)/2^79 = 1/2^80 + 1/2^80 := by norm_num
  have f := abs_sub_abs_le_abs_sub (lgam (1+r)) (((931753 : ℤ):ℝ)/2^110 + r*u)
  have g := abs_add_le (((931753 : ℤ):ℝ)/2^110) (r*u)
  linarith

/-- The value is `-log |x|` up to `0.6*|x|`. -/
theorem tiny_value {r : ℝ} (h : |r| ≤ 1/2^38) (h0 : r ≠ 0) : |lgam r + log (|r|)| ≤ 3/5*|r| + 1/2^79 := by
  have one : (1:ℝ)/2^38 < 1 := by norm_num
  have a : -1 < r := by linarith [(abs_le.mp h).1]
  rw [lgam_near a h0, show -log |r| + lgam (1+r) + log |r| = lgam (1+r) by ring]
  exact one_small h

/-! ### The code -/

theorem right_pos (h0 : 0 < x.toNat) (h1 : x.toNat < 0x7c44af8e) (R : Rounds (lgam (real x)) (sum (asif_lgamma_pos_df ⟨x, 0#32⟩))) : Right x := by
  by_cases a : x ∈ hardWords
  · exact .inl a
  by_cases g : isRoot x = true
  · exact .inr (.inl g)
  refine .inr (.inr ?_)
  rwa [next_pos h0 h1 a (by simpa using g)]

theorem right_neg (s : 2^31 ≤ x.toNat) (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x4b000000) (ni : ∀ n : ℤ, real x ≠ n)
    (R : Rounds (lgam (real x)) (down x)) : Right x := by
  by_cases a : x ∈ hardWords
  · exact .inl a
  refine .inr (.inr ?_)
  rwa [next_neg s h0 h1 a ni]

/-- A finite input below `2^-38`, not a zero. -/
structure Tiny (x : AsIf.MathCore.W) : Prop where
  fin : finite x
  ne : val x ≠ 0
  small : |real x| < 1/2^38

theorem Tiny.word (h : Tiny x) : x.toNat % 2^31 ≠ 0 ∧ x.toNat % 2^31 < 0x3c000000 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v := (val_code x).1
  have a : |real x| = ((val x).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have b : (val x).natAbs < 2^111 := by
    have := h.small
    rw [a, div_lt_iff₀ T] at this
    have : ((val x).natAbs : ℝ) < 2^111 := this.trans_eq (by norm_num)
    exact_mod_cast this
  have e : value AsIf.EFT.Lane.F.n 0x3c000000 = 2^142 := by decide +kernel
  constructor
  · intro z
    rw [z, show value AsIf.EFT.Lane.F.n 0 = 0 by decide +kernel] at v
    exact h.ne (Int.natAbs_eq_zero.mp v)
  · by_contra c
    have := value_le.mpr (not_lt.mp c)
    rw [e, ← v] at this
    exact absurd (this.trans_lt b) (by norm_num)

theorem Tiny.no_int (h : Tiny x) (n : ℤ) : real x ≠ n := by
  intro e
  have s := h.small
  have T : (0:ℝ) < 2^149 := by positivity
  have r0 : real x ≠ 0 := by unfold real; exact div_ne_zero (by exact_mod_cast h.ne) T.ne'
  rw [e] at s r0
  have : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs (by exact_mod_cast r0 : n ≠ 0)
  have : (1:ℝ)/2^38 < 1 := by norm_num
  linarith

theorem smallTest_sound {neg : Bool} (hL : Two P L) (h : smallTest P L neg x p = true) (sg : neg = decide (val x < 0)) (hx : |real x| < 1)
    (hp : val w = p) : Rounds (lgam (real x)) w := by
  unfold smallTest at h
  simp only [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨A0, h⟩ := h
  obtain ⟨m, h, q⟩ := smallG_models hL (fun _ hx => nearOne_near hx) (Nat.pow_pos (by decide)) A0 h
  have T : (0:ℝ) < 2^149 := by positivity
  have a : ((val x).natAbs : ℝ)/2^149 = |real x| := by
    unfold real; rw [abs_div, abs_of_pos T, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have q := q 0 (by norm_num)
  rw [mul_zero, add_zero, Nat.cast_pow, Nat.cast_ofNat, a] at q
  have r0 : real x ≠ 0 := by unfold real; exact div_ne_zero (by exact_mod_cast (by omega : val x ≠ 0)) T.ne'
  have s : (if neg then -|real x| else |real x|) = real x := by
    by_cases c : val x < 0
    · have : real x < 0 := div_neg_of_neg_of_pos (by exact_mod_cast c) T
      rw [sg, decide_eq_true c, ite_eq_left rfl, abs_of_neg this, neg_neg]
    · have : 0 ≤ real x := div_nonneg (by exact_mod_cast not_lt.mp c) T.le
      rw [sg, decide_eq_false c, ite_eq_right Bool.false_ne_true, abs_of_nonneg this]
  beta_reduce at q
  rw [s, ← lgam_near (by linarith [(abs_lt.mp hx).1]) r0] at q
  exact lands_val h q hp

/-! ### The listed inputs -/

theorem lows_size : lows.length = 46 := by decide +kernel

theorem known_right (h : Tiny x) (k : known x = true) : Right x := by
  unfold known at k
  rw [Bool.or_eq_true, List.any_eq_true] at k
  rcases k with k | ⟨l, hl, e⟩
  · exact .inl (isHard_mem k)
  have e : at1 l 0#32 = x := eq_of_beq e
  obtain ⟨i, hi, g⟩ := List.mem_iff_getElem.mp hl
  have r := low_run i (by rw [← lows_size]; exact hi)
  rw [List.getD_eq_getElem _ _ hi, g, forceWord_eq, e] at r
  have v := low_value
  unfold withLog at v
  rw [AsIf.Digamma.ratioF_eq, List.all_eq_true] at v
  have v := v l hl
  rw [forceWord_eq, forceInt_eq, e] at v
  refine .inr (.inr ?_)
  rw [eq_of_beq r]
  exact smallTest_sound two_log v rfl (h.small.trans (by norm_num)) rfl

theorem both_right (hL : Two 100 L) (h : Tiny x) (b : bothOk 100 L (val x).natAbs = true) : Right x := by
  obtain ⟨n0, n1⟩ := h.word
  have one : |real x| < 1 := h.small.trans (by norm_num)
  unfold bothOk at b
  simp only [forceNat_eq, forceWord_eq, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true] at b
  generalize (Nat.log2 (val x).natAbs - 23) * 2^23 + _ = c at b
  obtain ⟨⟨hc, hp⟩, hn⟩ := b
  have cx : x.toNat % 2^31 = c := value_inj (by rw [← (val_code x).1, hc])
  have lt := x.isLt
  rcases Nat.lt_or_ge x.toNat (2^31) with g | g
  · have e : BitVec.ofNat 32 c = x := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    rw [e] at hp
    rcases hp with k | r
    · exact known_right h k
    obtain ⟨p, hp, t⟩ := upK_sound r
    have s : 0 ≤ val x := (val_code x).2.1 g
    exact right_pos (by omega) (by omega) (smallTest_sound hL t (by simp [not_lt.mpr s]) one hp.eq)
  · have e : BitVec.ofNat 32 (2^31+c) = x := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    rw [e] at hn
    rcases hn with k | r
    · exact known_right h k
    obtain ⟨p, hp, t⟩ := downK_sound r
    have s : val x < 0 := lt_of_le_of_ne ((val_code x).2.2 g) h.ne
    exact right_neg g n0 (by omega) h.no_int (smallTest_sound hL t (by simp [s]) one hp.eq)

theorem abs_real (x : AsIf.MathCore.W) : |real x| = ((val x).natAbs : ℝ)/2^149 := by
  unfold real
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem hit_right {t n : ℕ} {e : ℤ} (hL : Two 100 L) (h : Tiny x) (hx : |real x| = n*2^(e-23)) (low : n < 2^24 ∨ n % 2 = 0)
    (b : hitOk 100 L (t, n, e) = true) : Right x := by
  have T : (0:ℝ) < 2^149 := by positivity
  have hA : ((val x).natAbs : ℝ) = n*2^(e+126) := by
    rw [abs_real, div_eq_iff T.ne'] at hx
    rw [hx, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  unfold hitOk at b
  rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at b
  rcases b with b | b
  · dsimp only at b; omega
  cases c : decide (e < -126) <;> dsimp only at b <;> rw [c] at b
  · rw [Bool.cond_false] at b
    have c := of_decide_eq_false c
    refine both_right hL h ?_
    convert b using 1
    congr 1
    have : ((val x).natAbs : ℝ) = ((n*2^(e+126).toNat : ℕ):ℝ) := by
      rw [hA, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  · rw [Bool.cond_true, forceNat_eq] at b
    have c := of_decide_eq_true c
    have m : n = (val x).natAbs * 2^(-126-e).toNat := by
      have : ((n:ℕ):ℝ) = (((val x).natAbs * 2^(-126-e).toNat : ℕ):ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega), hA, mul_assoc, ← zpow_add₀ (by norm_num)]
        rw [show e + 126 + (-126 - e) = 0 by ring, zpow_zero, mul_one]
      exact_mod_cast this
    have s : 0 < 2^(-126-e).toNat := Nat.pow_pos (by decide)
    have d1 : n % 2^(-126-e).toNat = 0 := by rw [m, Nat.mul_mod_left]
    have d2 : n / 2^(-126-e).toNat = (val x).natAbs := by rw [m, Nat.mul_div_cancel _ s]
    rw [d1, d2] at b
    exact both_right hL h (by simpa using b)

/-- The walk with the values from `2^k` on. -/
def walk : ℕ → AsIf.Cross.Walk
  | 0 => walk4
  | 1 => walk5
  | _ => walk6

theorem walk_ok : ∀ j < 3, (walk j).fits (AsIf.Logf.downPowers.getD · ⟨0, 0⟩) (11+j) = true ∧ (walk j).blocks = (if j = 2 then 158 else 256) := by
  decide +kernel

theorem walk_clear : ∀ j < 3, (walk j).clear grain = true
  | 0, _ => walk4_clear
  | 1, _ => walk5_clear
  | 2, _ => walk6_clear
  | _+3, h => absurd h (by omega)

theorem part_mem' {α : Type} {l : List α} {a : α} {m n : ℕ} (hm : 0 < m) (h : a ∈ l) (size : l.length ≤ m*n) : ∃ i < n, a ∈ (l.drop (m*i)).take m := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  have dm := Nat.div_add_mod j m
  have md := Nat.mod_lt j hm
  refine ⟨j/m, Nat.div_lt_of_lt_mul (by omega), List.mem_iff_getElem.mpr ⟨j%m, ?_, ?_⟩⟩
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.getElem_take, List.getElem_drop]; congr 1

theorem walk_sizes : walk4.hits.length ≤ 40*7 ∧ walk5.hits.length ≤ 40*17 ∧ walk6.hits.length ≤ 40*17 := by decide +kernel

theorem walk_hits {j : ℕ} (hj : j < 3) {h : ℕ × ℕ × ℤ} (m : h ∈ (walk j).hits) : hitOk 100 (ratio (2^100) 2 1) h = true := by
  obtain ⟨s4, s5, s6⟩ := walk_sizes
  have key {u : AsIf.Cross.Walk} {n : ℕ} (ok : ∀ i < n, hitsOk u i = true) (s : u.hits.length ≤ 40*n) (m : h ∈ u.hits) :
      hitOk 100 (ratio (2^100) 2 1) h = true := by
    obtain ⟨i, hi, g⟩ := part_mem' (by decide) m s
    have o := ok i hi
    unfold hitsOk withLog at o
    rw [AsIf.Digamma.ratioF_eq, List.all_eq_true] at o
    exact o h g
  match j, hj with
  | 0, _ => exact key hits4 s4 m
  | 1, _ => exact key hits5 s5 m
  | 2, _ => exact key hits6 s6 m


/-! ### All inputs below `2^-38` -/

/-- The magnitude is `n*2^(-a-23)`. -/
theorem Tiny.normal (h : Tiny x) : ∃ n a : ℕ, 2^23 ≤ n ∧ n < 2^24 ∧ 39 ≤ a ∧ a ≤ 149 ∧ |real x| = n*2^(-(a:ℤ)-23) := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨n, e, n1, n2, e0, hA⟩ : ∃ (n : ℕ) (e : ℤ), 2^23 ≤ n ∧ n < 2^24 ∧ -149 ≤ e ∧ ((val x).natAbs : ℝ) = n*2^(e+126) := by
    obtain ⟨m, s, hm, m2, alt, -⟩ := mantissa h.fin
    have ne := h.ne
    by_cases m1 : 2^23 ≤ m
    · refine ⟨m, (s:ℤ)-126, m1, m2, by omega, ?_⟩
      rw [hm, sub_add_cancel, zpow_natCast]; push_cast; ring
    · have s0 : s = 0 := by omega
      subst s0
      rw [pow_zero, mul_one] at hm
      have m0 : m ≠ 0 := by omega
      have l1 := Nat.log2_self_le m0
      have l2 := Nat.lt_log2_self (n := m)
      generalize Nat.log2 m = l at l1 l2
      have l3 : l < 23 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt l1 (by omega))
      have p : 0 < 2^(23-l) := Nat.pow_pos (by decide)
      refine ⟨m*2^(23-l), (l:ℤ)-149, ?_, ?_, by omega, ?_⟩
      · calc 2^23 = 2^l*2^(23-l) := by rw [← pow_add]; congr 1; omega
          _ ≤ _ := Nat.mul_le_mul_right _ l1
      · calc m*2^(23-l) < 2^(l+1)*2^(23-l) := Nat.mul_lt_mul_of_pos_right l2 p
          _ = 2^24 := by rw [← pow_add]; congr 1; omega
      · rw [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc, ← zpow_add₀ (by norm_num), Nat.cast_sub l3.le]
        rw [show ((23:ℕ):ℤ) - (l:ℤ) + ((l:ℤ) - 149 + 126) = 0 by push_cast; ring, zpow_zero, mul_one]
  have hx : |real x| = n*2^(e-23) := by
    rw [abs_real, hA, div_eq_iff T.ne', mul_assoc, ← zpow_natCast (2:ℝ) 149, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  have up : (2:ℝ)^e < 2^(-38:ℤ) := by
    calc (2:ℝ)^e = 2^23*2^(e-23) := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      _ ≤ n*2^(e-23) := by gcongr; exact_mod_cast n1
      _ < 1/2^38 := by rw [← hx]; exact h.small
      _ = _ := by rw [zpow_neg]; norm_num
  have up := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp up
  exact ⟨n, (-e).toNat, n1, n2, by omega, by omega, by rw [hx]; congr 2; omega⟩

/-- The pair of the code next to 0. -/
theorem Tiny.cost (h : Tiny x) : ∃ r : DF, Is r (lgam (real x)) ((14*|lgam (real x)| + 9)/2^48) ∧ (Rounds (lgam (real x)) (sum r) → Right x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨n0, n1⟩ := h.word
  obtain ⟨o, d⟩ := word_ok h.fin
  have s := h.small
  have r0 : real x ≠ 0 := by unfold real; exact div_ne_zero (by exact_mod_cast h.ne) T.ne'
  have far : ¬ 1/2^6 ≤ |real x| := not_le.mpr (s.trans (by norm_num))
  have half : |real x| ≤ 1/2 := s.le.trans (by norm_num)
  have grid : |real x| < 1/2^6 := s.trans (by norm_num)
  have lt := x.isLt
  rcases Nat.lt_or_ge x.toNat (2^31) with g | g
  · have p : 0 ≤ real x := div_nonneg (by exact_mod_cast (val_code x).2.1 g) T.le
    refine ⟨asif_lgamma_pos_df ⟨x, 0#32⟩, ?_, right_pos (by omega) (by omega)⟩
    rw [at_small h.fin (by
      have := (abs_real x).symm.trans_lt s
      rw [div_lt_iff₀ T] at this
      have : ((val x).natAbs : ℝ) < 2^111 := this.trans_eq (by norm_num)
      have : (val x).natAbs < 2^111 := by exact_mod_cast this
      dsimp only; omega)]
    have c := cost_low (t := ⟨x, 0#32⟩) (w := x) (k := 9) o (by rwa [d]) (by rwa [d]) (by rw [d, abs_of_nonneg p]) le_rfl
      (fun l => by rw [d] at l; exact absurd l far) (fun _ => grid)
    rw [d] at c; simpa only [Cost, Nat.cast_ofNat] using c
  · have p : real x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (val_code x).2.2 g) T.le
    refine ⟨AsIf.Lgamma.small ⟨x, 0#32⟩ ⟨fneg x, 0#32⟩, ?_, fun R => right_neg g n0 (by omega) h.no_int ?_⟩
    · have c := cost_low (t := ⟨x, 0#32⟩) (w := fneg x) (k := 9) o (by rwa [d]) (by rwa [d]) (by rw [d, AsIfReal.Softsign.real_neg, abs_of_nonpos p]) le_rfl
        (fun l => by rw [d] at l; exact absurd l far) (fun _ => grid)
      rw [d] at c; simpa only [Cost, Nat.cast_ofNat] using c
    · unfold down; rwa [Nat.blt_eq.mpr (by omega), Bool.cond_true]

/-- **Every input with `0 < |x| < 2^-38` has the correct result.** -/
theorem tiny_right (h : Tiny x) : Right x := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨n, a, n1, n2, a1, a2, hx⟩ := h.normal
  obtain ⟨r, cost, done⟩ := h.cost
  have r0 : real x ≠ 0 := by unfold real; exact div_ne_zero (by exact_mod_cast h.ne) T.ne'
  have hv := tiny_value h.small.le r0
  have X0 : 0 < |real x| := abs_pos.mpr r0
  generalize lgam (real x) = y at hv cost done
  have pa : (0:ℝ) < 2^a := by positivity
  have hx' : |real x| = n/2^23/2^a := by
    rw [hx, show -(a:ℤ)-23 = -((a+23 : ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_add, div_div, div_eq_mul_inv, mul_comm ((2:ℝ)^23)]
  have X1 : 1/2^a ≤ |real x| := by
    rw [hx']; gcongr; rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast n1
  have X2 : |real x| ≤ 2/2^a := by
    rw [hx']; gcongr; rw [div_le_iff₀ (by positivity)]
    calc (n:ℝ) ≤ 2^24 := by exact_mod_cast n2.le
      _ = _ := by norm_num
  have X3 : |real x| ≤ 1/2^38 := h.small.le
  have l1 : -(a*log 2) ≤ log |real x| := by
    have := Real.log_le_log (by positivity) X1
    rwa [Real.log_div one_ne_zero pa.ne', Real.log_one, Real.log_pow, zero_sub] at this
  have l2 : log |real x| ≤ -(38*log 2) := by
    have := Real.log_le_log X0 X3
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow, zero_sub] at this
    exact_mod_cast this
  have c1 := Real.log_two_lt_d9
  have c2 := Real.log_two_gt_d9
  have a1' : (39:ℝ) ≤ a := by exact_mod_cast a1
  have a2' : (a:ℝ) ≤ 149 := by exact_mod_cast a2
  have l3 : (a:ℝ)*log 2 ≤ a*0.6931471808 := by gcongr
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  have tiny : 3/5*|real x| + 1/2^79 ≤ 1/2^38 := by
    have : (3:ℝ)/5*(1/2^38) + 1/2^79 ≤ 1/2^38 := by norm_num
    linarith
  have small : (1:ℝ)/2^38 ≤ 1/100000 := by norm_num
  have y1 : 26 ≤ y := by linarith
  have y2 : y ≤ a*0.6931471808 + 1/2^38 := by linarith
  have y3 : y ≤ 1032790/10000 := by linarith
  have ay : |y| = y := abs_of_nonneg (by linarith)
  rw [ay] at cost
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (14*y+9)/2^48 := ⟨_, rfl⟩
  rw [← hδ] at cost
  have hδ' : δ*2^48 = 14*y+9 := by rw [hδ]; field_simp
  have δs : δ ≤ 1/2^30 := by rw [hδ, div_le_iff₀ (by positivity)]; norm_num; linarith
  by_cases aw : Away δ y
  · refine done (rounds_pair cost aw le_rfl ?_ ?_)
    · rw [ay]; exact le_trans (by norm_num) y1
    · rw [ay, hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; norm_num; linarith
  -- The value is next to a midpoint.
  unfold Away at aw
  simp only [not_forall, not_lt] at aw
  obtain ⟨z, j, z1, z2, odd, near⟩ := aw
  rw [ay] at near
  obtain ⟨m1, m2⟩ := abs_le.mp near
  have δs' : (1:ℝ)/2^30 ≤ 1/1000000 := by norm_num
  have z1' : (2:ℝ)^24 ≤ z := by exact_mod_cast z1.le
  have z2' : (z:ℝ) ≤ 2^25 := by exact_mod_cast z2.le
  have pj : (0:ℝ) < 2^j := by positivity
  have j1 : j < -17 := by
    have : (2:ℝ)^(24+j) < 2^(7:ℤ) := by
      rw [zpow_add₀ (by norm_num)]
      calc (2:ℝ)^(24:ℤ)*2^j ≤ z*2^j := by gcongr; exact_mod_cast z1'
        _ < 2^(7:ℤ) := by norm_num; linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  have j2 : -21 < j := by
    have : (2:ℝ)^(4:ℤ) < 2^(25+j) := by
      rw [zpow_add₀ (by norm_num)]
      calc (2:ℝ)^(4:ℤ) < z*2^j := by norm_num; linarith
        _ ≤ (2:ℝ)^(25:ℤ)*2^j := by gcongr; exact_mod_cast z2'
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 3 ∧ j = (k:ℤ) - 20 := ⟨(j+20).toNat, by omega, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, z = 2^24 + 2*t + 1 := ⟨(z-2^24-1)/2, by omega⟩
  obtain ⟨fits, blocks⟩ := walk_ok k hk
  have ht : t < (walk k).blocks*2^15 := by
    rw [blocks]
    split
    · next e =>
      subst e
      have e : (2:ℝ)^(((2:ℕ):ℤ)-20) = 1/2^18 := by norm_num [zpow_neg]
      rw [e] at m1
      have : (((2^24+2*t+1 : ℕ)):ℝ) ≤ 27073990 := by
        generalize (((2^24+2*t+1 : ℕ)):ℝ) = Z at m1 ⊢
        norm_num at m1; linarith only [m1, y3, δs, δs']
      have : 2^24+2*t+1 ≤ 27073990 := by exact_mod_cast this
      omega
    · omega
  -- The reach of the walk.
  have reach : ∀ d : ℕ, d ≤ 1 → grain (-(a:ℤ)-d) ≤ 2^23 ∧ δ + (3/5*|real x| + 1/2^79) + 400/2^60 ≤ grain (-(a:ℤ)-d)/2^60 := by
    intro d hd
    have b : (-(a:ℤ)-d).natAbs = a+d := by omega
    have g : grain (-(a:ℤ)-d) = 39760*(a+d) + 47200 + 5*2^(59-(a+d)) := by
      unfold grain; rw [b, show Nat.blt (a+d) 39 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false]
    rw [g]
    constructor
    · rcases Nat.lt_or_ge (a+d) 50 with l | l
      · have : 2^(59-(a+d)) ≤ 2^20 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : 2^(59-(a+d)) ≤ 2^9 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · have q : (2:ℝ)^58/2^a ≤ ((2^(59-(a+d)) : ℕ):ℝ) := by
        rw [div_le_iff₀ pa]
        have : 2^58 ≤ 2^(59-(a+d))*2^a := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have q1 : |real x| * 2^60 ≤ 8*(2^58/2^a) := by
        calc |real x| * 2^60 ≤ 2/2^a*2^60 := by gcongr
          _ = _ := by ring
      have q0 : (0:ℝ) ≤ 2^58/2^a := by positivity
      rw [le_div_iff₀ (by positivity)]
      have e : (δ + (3/5*|real x| + 1/2^79) + 400/2^60)*2^60 = δ*2^48*2^12 + 3/5*(|real x| * 2^60) + 1/2^19 + 400 := by ring
      rw [e, hδ']
      have c : (1:ℝ)/2^19 ≤ 1 := by norm_num
      have c' : (1:ℝ)/2^38 ≤ 1/1000000 := by norm_num
      generalize 2^(59-(a+d)) = Q at q ⊢
      push_cast
      have d0 : (0:ℝ) ≤ d := by positivity
      linarith
  obtain ⟨g1, g2⟩ := reach 0 (by omega)
  obtain ⟨d, hd, mem⟩ := AsIfReal.Log.walk_lists (AsIfReal.Log.walk_fits fits) (walk_clear k hk) (s := -(1/2^31))
    (fun n hn => AsIfReal.Logf.down_powers (by omega)) (by rw [blocks]; split <;> omega) ht n1 n2 (e := -(a:ℤ))
    (δ := δ + (3/5*|real x| + 1/2^79)) (by
      rw [← hx, show (2^24 + 2*(t:ℝ) + 1)*2^(11+k)*-(1/2^31) = -(((2^24+2*t+1 : ℕ):ℝ)*2^((k:ℤ)-20)) by
        rw [zpow_sub₀ (by norm_num), zpow_natCast, pow_add]; push_cast; norm_num; ring]
      rw [sub_neg_eq_add]
      have := abs_add_le (y + log |real x|) (-(y - ((2^24+2*t+1 : ℕ):ℝ)*2^((k:ℤ)-20)))
      rw [abs_neg] at this
      rw [show log |real x| + ((2^24+2*t+1 : ℕ):ℝ)*2^((k:ℤ)-20) = y + log |real x| + -(y - ((2^24+2*t+1 : ℕ):ℝ)*2^((k:ℤ)-20)) by ring]
      exact (this.trans (add_le_add hv near)).trans_eq (add_comm _ _))
    (g2.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((grain (-(a:ℤ)-(0:ℕ)) : ℕ):ℝ) ≤ 2^23 := by exact_mod_cast g1
      calc _ ≤ (2:ℝ)^23*2^37 := by gcongr
        _ = _ := by norm_num)) reach
  refine hit_right two_log h ?_ ?_ (walk_hits hk mem)
  · rw [hx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; ring
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · left; omega
    · right; omega

end AsIfReal.Lgamma
