import AsIfReal.Nearest
import AsIf.MathCore.Log2Grid
import AsIf.MathCore.LogfCross
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
What the proofs of the logarithms share: rounding of a real number of either sign, the logarithm
of each table center to 98 bits, and the series of `log (1+z)`.
-/

namespace AsIfReal.Log
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.LogTools Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! Rounding. -/

/-- A real number within `2^-80` of `P/2^448` rounds to the word that the comparisons select. -/
theorem rounds_of_side {P : ℤ} {y : BitVec 32} (h : Side P y) {v : ℝ}
    (near : |v*2^448 - P| ≤ 2^368) : Rounds v y := by
  have go {P : ℤ} {y : BitVec 32} (h : Right P 31 0 0 y) {v : ℝ} (near : |v*2^448 - P| ≤ 2^368) :
      Nearest v y := by
    refine nearest_of_right h ?_
    rw [pow_zero, mul_one, mul_one, mul_one]
    exact near
  have b := abs_le.mp near
  rcases h with ⟨p, r⟩ | ⟨n, s, r⟩
  · have p : (2:ℝ)^368 < P := by exact_mod_cast p
    left
    refine ⟨?_, go r near⟩
    by_contra c
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp c) (show (0:ℝ) ≤ 2^448 by positivity)
    linarith [b.1]
  · have n : (P:ℝ) < -2^368 := by exact_mod_cast n
    right
    refine ⟨?_, s, go r ?_⟩
    · by_contra c
      have := mul_nonneg (not_lt.mp c) (show (0:ℝ) ≤ 2^448 by positivity)
      linarith [b.2]
    · rw [Int.cast_neg, show -v*2^448 - -(P:ℝ) = -(v*2^448 - P) by ring, abs_neg]
      exact near

/-- A nonzero word is the rounding of its own value. -/
theorem rounds_exact {y : BitVec 32} (fy : finite y) (ne : val y ≠ 0) : Rounds (real y) y := by
  have f : y.toNat % 2^31 < 0x7f800000 := by
    have := fy; unfold finite at this; rwa [F_sign, F_inf] at this
  have c := val_code y
  have two : (0:ℝ) < 2^149 := by positivity
  rcases lt_or_ge y.toNat (2^31) with l | l
  · rw [Nat.mod_eq_of_lt l] at f c
    have v : val y = value F.n y.toNat := by have := c.2.1 l; omega
    left
    have r : real y = (value F.n y.toNat : ℝ)/2^149 := by unfold real; rw [v, Int.cast_natCast]
    refine ⟨?_, nearest_exact f r⟩
    have : (0:ℝ) < val y := by exact_mod_cast (by omega : 0 < val y)
    unfold real; positivity
  · have v : val y = -(value F.n (y.toNat % 2^31) : ℤ) := by have := c.2.2 l; omega
    right
    refine ⟨?_, l, nearest_exact (by rw [mag_eq]; exact f) ?_⟩
    · have : (val y : ℝ) < 0 := by exact_mod_cast (by have := c.2.2 l; omega : val y < 0)
      unfold real; exact div_neg_of_neg_of_pos this two
    · unfold real; rw [mag_eq, v, Int.cast_neg, Int.cast_natCast]; ring

/-! Constants. -/

/-- `-log (I/256)` for the 65 table centers `I`, in units of `2^-100`. -/
def lnTable : List ℤ := [
  0, 19963414163270036054256140654, 40246256474942693924483083943, 55674243259058230942216528061,
  76541390997175768088589469961, 97757795872550767122630473399, 113906429545632485659512862361,
  130263438430858957408431501423, 146834270475946070473497664716, 169271150009787467764752465806,
  186363327157936878158669375810, 203689117596030146684335797188, 215372615971883639243387281296,
  233102284006099916916749169645, 251083445067671834131347668703, 269323336735352305041942133931,
  281630720790898596767108551726, 300318783083798174264984092294, 312932325962286164443686730944,
  332091138003825790538572322628, 345026460450034283736604390409, 358095139086064444129539880403,
  371299952240466181669825554335, 391368718624883765278597117297, 404926608293343764878366690391,
  418631072581869736752438459083, 432485315401937385134761653319, 446492646876285437320478809344,
  460656488086029317800062027158, 474980376085989992308058967217, 489467969206631234661752757373,
  504123052662487168142705727550, 511514622294347141427381271164, 526428330784299834740018375026,
  541519587592092862503514564179, 556792671143874358674654170113, 564498777551415301354396955278,
  580052967790284710197270887744, 587902222591657204517190924890, 603748061422685791139926775740,
  611745883537469269787010404999, 627894517210550988323892793961, 636046639197745562955458218439,
  652509865402589102696427401193, 660822358140864573137877596316, 677612677780687235397570337392,
  686091977624964071064000957882, 694628377561601104215181957441, 711875590556605321100378501480,
  720588000111033032738844285421, 729360703636802141907767212896, 747090371671018419581129101245,
  756049070443284836232480723745, 765071532732590336795727600303, 774158672722883272071189934813,
  783311424400270807706322065531, 792530742129094241094909674915, 811172998694686508274362415793,
  820597953637072775206236727822, 830093508150652040902630062122, 839660727904391063261942573665,
  849300702879559546061636110267, 859014548114952786400984322009, 868803404480888239096589333998,
  878668439483319573618263538048]

theorem table_sums : ∀ j < 65, |(∑ i ∈ Finset.range 104,
    (1 - ((AsIf.Log2.reciprocals.getD j 0 : ℕ) : ℚ)/256)^(i+1)/(i+1)) - (lnTable.getD j 0 : ℚ)/2^100| ≤
      1/2^100 := by decide +kernel

theorem reciprocal_range : ∀ j < 65, 128 ≤ AsIf.Log2.reciprocals.getD j 0 ∧
    AsIf.Log2.reciprocals.getD j 0 ≤ 256 := by decide +kernel

theorem table_near {j : ℕ} (h : j < 65) :
    |-log ((AsIf.Log2.reciprocals.getD j 0 : ℕ)/256) - (lnTable.getD j 0 : ℤ)/2^100| ≤ 1/2^99 := by
  have sum := table_sums j h
  obtain ⟨I1, I2⟩ := reciprocal_range j h
  generalize AsIf.Log2.reciprocals.getD j 0 = I at *
  generalize lnTable.getD j 0 = t at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have x0 : (0:ℝ) ≤ 1 - (I:ℝ)/256 := by linarith
  have x1 : 1 - (I:ℝ)/256 ≤ 1/2 := by linarith
  have h := abs_log_sub_add_sum_range_le (show |1 - (I:ℝ)/256| < 1 by
    rw [abs_of_nonneg x0]; linarith) 104
  have sum : |(∑ i ∈ Finset.range 104, (1 - (I:ℝ)/256)^(i+1)/(i+1)) - (t:ℝ)/2^100| ≤ 1/2^100 := by
    have := (Rat.cast_le (K := ℝ)).mpr sum
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_intCast, Rat.cast_one, Rat.cast_ofNat] at this
    exact this
  rw [abs_of_nonneg x0, show 1 - (1 - (I:ℝ)/256) = I/256 by ring] at h
  have e : (1 - (I:ℝ)/256)^(104+1)/(1-(1 - (I:ℝ)/256)) ≤ 1/2^100 := by
    calc _ ≤ (1/2:ℝ)^(104+1)/(1/2) := by gcongr; linarith
      _ ≤ _ := by norm_num
  rw [show 1 - (1 - (I:ℝ)/256) = I/256 by ring] at e
  generalize ∑ i ∈ Finset.range 104, (1 - (I:ℝ)/256)^(i+1)/(i+1) = s at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, sum.1, sum.2]

/-- `log 2`, in units of `2^-100`. -/
def ln2 : ℤ := 878668439483319573618263538048

theorem ln2_near : |log 2 - (ln2 : ℝ)/2^100| ≤ 1/2^99 := by
  have h := table_near (j := 64) (by norm_num)
  rw [show AsIf.Log2.reciprocals.getD 64 0 = 128 by decide, show lnTable.getD 64 0 = ln2 by decide] at h
  rwa [show ((128 : ℕ) : ℝ)/256 = 2⁻¹ by norm_num, log_inv, neg_neg] at h

/-! The series. -/

/-- A polynomial with coefficients in units of `2^-100`. -/
noncomputable def poly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::l, x => (c:ℝ)/2^100 + x*poly l x

/-- The first eleven terms of `log (1+z)`. -/
theorem log_series {z : ℝ} (h : |z| ≤ 77/2^13) :
    |log (1+z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11)| ≤
      1/2^80*(3/5) := by
  have s := abs_log_sub_add_sum_range_le (show |-z| < 1 by
    rw [abs_neg]; exact h.trans_lt (by norm_num)) 11
  rw [abs_neg, sub_neg_eq_add] at s
  have t : |z|^(11+1)/(1-|z|) ≤ 1/2^80*(3/5) := by
    calc _ ≤ (77/2^13:ℝ)^(11+1)/(1-77/2^13) := by gcongr
      _ ≤ _ := by norm_num
  have e : ∑ i ∈ Finset.range 11, (-z)^(i+1)/((i:ℝ)+1) =
      -(z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at s
  rw [show log (1+z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11) =
    -(z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11) + log (1+z) by ring]
  exact s.trans t

/-! Walks over midpoints. All bounds are for logarithms, so that errors of factors add up. -/

open AsIf.Cross

theorem log_close {a b B d : ℝ} (hB : 0 < B) (ha : B ≤ a) (hb : B ≤ b) (h : |a - b| ≤ d) :
    |log a - log b| ≤ d/B := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans h
  have go {a b : ℝ} (ha : B ≤ a) (hb : B ≤ b) (h : |a - b| ≤ d) : log a - log b ≤ d/B := by
    have pa := hB.trans_le ha
    have pb := hB.trans_le hb
    rw [← log_div pa.ne' pb.ne']
    calc log (a/b) ≤ a/b - 1 := log_le_sub_one_of_pos (by positivity)
      _ = (a-b)/b := by field_simp
      _ ≤ d/b := by gcongr; exact (le_abs_self _).trans h
      _ ≤ d/B := by gcongr
  rw [abs_le]
  constructor
  · have := go hb ha (by rwa [abs_sub_comm])
    linarith
  · exact go ha hb h

theorem log_two_pow (n : ℕ) : log ((2:ℝ)^n) = n*log 2 := log_pow 2 n

/-- The logarithm of a power in the table. -/
noncomputable def plog (p : Power) : ℝ := log p.M + (p.E - 128)*log 2

theorem squares_step {p q : Power} {l : List Power} (h : squares (p::q::l) = true) :
    |plog q - 2*plog p| ≤ 1/2^122 ∧ squares (q::l) = true := by
  simp only [squares, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨pM, f0⟩, near⟩, f1⟩, qM⟩, rest⟩ := h
  refine ⟨?_, rest⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ, 128+q.E-2*p.E = f := ⟨_, (Int.toNat_of_nonneg f0).symm⟩
  rw [hf, Int.toNat_natCast] at near qM
  have f1 : f ≤ 129 := by omega
  have p0 : (0:ℝ) < p.M := by exact_mod_cast lt_of_lt_of_le (by positivity) pM
  have q0 : (0:ℝ) < q.M := by
    rcases Nat.eq_zero_or_pos q.M with z | z
    · rw [z, Nat.zero_mul] at qM; exact absurd qM (by decide)
    · exact_mod_cast z
  have a : ((2:ℝ)^254) ≤ (p.M:ℝ)*p.M := by
    have := Nat.mul_le_mul pM pM
    rw [← pow_add] at this
    exact_mod_cast this
  have b : ((2:ℝ)^254) ≤ (q.M:ℝ)*2^f := by exact_mod_cast qM
  have d : |(q.M:ℝ)*2^f - p.M*p.M| ≤ 2^131 := by
    have near : |((q.M*2^f : ℕ) : ℤ) - (p.M*p.M : ℕ)| ≤ 4*2^f := by
      rw [abs_sub_comm, Int.abs_eq_natAbs]; exact_mod_cast near
    have near : |(q.M:ℝ)*2^f - p.M*p.M| ≤ 4*2^f := by exact_mod_cast near
    refine near.trans ?_
    calc (4:ℝ)*2^f ≤ 4*2^129 := by gcongr; norm_num
      _ = 2^131 := by norm_num
  have c := log_close (by positivity) b a d
  rw [log_mul q0.ne' (by positivity), log_mul p0.ne' p0.ne', log_two_pow] at c
  have e : plog q - 2*plog p = log q.M + f*log 2 - (log p.M + log p.M) := by
    have hf : (128:ℝ) + q.E - 2*p.E = f := by exact_mod_cast hf
    unfold plog; rw [← hf]; ring
  rw [e]
  exact c.trans (by norm_num)

theorem squares_drop {l : List Power} (h : squares l = true) (n : ℕ) : squares (l.drop n) = true := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
    match l, h with
    | [], _ => rfl
    | [_], _ => simp [squares]
    | p::q::l, h => exact ih (squares_step h).2

/-- Errors double from one power to the next. -/
theorem powers_up {l : List Power} (h : squares l = true) {s r : ℝ} (d : Power) (base : |plog (l.getD 0 d) - s| ≤ r)
    {n : ℕ} (hn : n < l.length) : |plog (l.getD n d) - 2^n*s| ≤ 2^n*(r + 1/2^122) := by
  induction n generalizing l s r with
  | zero =>
    rw [pow_zero, one_mul, one_mul]
    refine base.trans ?_
    have : (0:ℝ) ≤ 1/2^122 := by positivity
    linarith
  | succ n ih =>
    match l, h, base, hn with
    | [], _, _, hn => simp at hn
    | [_], _, _, hn => simp at hn
    | p::q::l, h, base, hn =>
      obtain ⟨st, rest⟩ := squares_step h
      rw [List.getD_cons_zero] at base
      have := ih rest (s := 2*s) (r := 2*r + 1/2^122) (by
        rw [List.getD_cons_zero]
        rw [abs_le] at *
        constructor <;> linarith [st.1, st.2, base.1, base.2]) (by simpa using hn)
      rw [List.getD_cons_succ, pow_succ]
      convert this using 1
      · congr 1; ring
      · ring

/-- Errors halve from one power to the one before it. -/
theorem powers_down {l : List Power} (h : squares l = true) {s r : ℝ} (d : Power) {n : ℕ} (hn : n < l.length)
    (last : |plog (l.getD n d) - 2^n*s| ≤ r) {i : ℕ} (hi : i ≤ n) : |plog (l.getD i d) - 2^i*s| ≤ r + 1/2^122 := by
  have pos : (0:ℝ) ≤ 1/2^122 := by positivity
  induction n generalizing l s i with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact last.trans (by linarith)
  | succ n ih =>
    match l, h, last, hn with
    | [], _, _, hn => simp at hn
    | [_], _, _, hn => simp at hn
    | p::q::l, h, last, hn =>
      obtain ⟨st, rest⟩ := squares_step h
      have go {i : ℕ} (hi : i ≤ n) := ih rest (s := 2*s) (i := i) (by simpa using hn) (by
        rw [List.getD_cons_succ, pow_succ] at last
        rwa [show 2^n*(2*s) = 2^n*2*s by ring]) hi
      cases i with
      | succ i =>
        rw [List.getD_cons_succ, pow_succ]
        rw [show 2^i*2*s = 2^i*(2*s) by ring]
        exact go (by omega)
      | zero =>
        have g := go (Nat.zero_le _)
        rw [List.getD_cons_zero, pow_zero, one_mul] at g ⊢
        have r0 := (abs_nonneg _).trans last
        rw [abs_le] at *
        constructor <;> linarith [st.1, st.2, g.1, g.2]

/-- Integer comparisons as real ones. The numbers stay symbolic, because the cast tactics are slow on literals. -/
theorem cast_near {a b d : ℕ} (h : ((a:ℤ) - b).natAbs ≤ d) : |(a:ℝ) - b| ≤ d := by
  have h : |(a:ℤ) - b| ≤ d := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr h

theorem cast_pow_le {a n : ℕ} (h : 2^a ≤ n) : (2:ℝ)^a ≤ n := by
  have := (Nat.cast_le (α := ℝ)).mpr h
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem cast_two (a : ℕ) : ((2^a : ℕ) : ℝ) = 2^a := by rw [Nat.cast_pow, Nat.cast_ofNat]

/-- A quotient that is rounded down. -/
theorem log_floor {n k w : ℕ} (hk : 0 < k) (hw : w = n/k) {B : ℝ} (hB : 0 < B) (big : B ≤ w) :
    |log w - log ((n:ℝ)/k)| ≤ 1/B := by
  have a := Nat.div_add_mod n k
  have b := Nat.mod_lt n hk
  rw [← hw] at a
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have a1 : (w:ℝ)*k ≤ n := by exact_mod_cast (by rw [Nat.mul_comm]; omega : w*k ≤ n)
  have a2 : (n:ℝ) ≤ (w+1)*k := by exact_mod_cast (by rw [Nat.add_mul, Nat.mul_comm w]; omega : n ≤ (w+1)*k)
  have w1 : (w:ℝ) ≤ n/k := by rwa [le_div_iff₀ k0]
  have w2 : (n:ℝ)/k ≤ w + 1 := by rwa [div_le_iff₀ k0]
  exact log_close hB big (big.trans w1) (by rw [abs_le]; constructor <;> linarith)

/-- A factor of 60 bits and its power in the table. -/
theorem factor_near {q : ℕ} {p : Power} (E0 : p.E = 0) (q59 : (2:ℝ)^59 ≤ q) (near : |(q:ℝ)*2^68 - p.M| ≤ 2^68) :
    |log q - 60*log 2 - plog p| ≤ 1/2^58 := by
  have q0 : (0:ℝ) < q := lt_of_lt_of_le (by positivity) q59
  have a : (2:ℝ)^127 ≤ q*2^68 := by
    calc (2:ℝ)^127 = 2^59*2^68 := by norm_num
      _ ≤ _ := by gcongr
  have b := (abs_le.mp near).2
  have n1 : (2:ℝ)^126 ≤ 2^127 - 2^68 := by norm_num
  have n2 : (2:ℝ)^126 ≤ 2^127 := by norm_num
  have f1 := log_close (B := 2^126) (by positivity) (n2.trans a) (by linarith) near
  rw [log_mul q0.ne' (by positivity), log_two_pow] at f1
  unfold plog
  rw [E0]
  have e : log q - 60*log 2 - (log p.M + (((0:ℤ):ℝ) - 128)*log 2) = log q + ((68:ℕ):ℝ)*log 2 - log p.M := by
    push_cast; ring
  rw [e]
  exact f1.trans (by norm_num)

theorem lane_near {P : ℕ → Power} {h : ℕ} {s : ℝ} {l : List ℕ} (ok : factorsOk P h l = true)
    (hP : ∀ j < l.length, |plog (P (h+j)) - 2^j*s| ≤ 1/2^80) (low : 2^59 ≤ bottom l) {i : ℕ}
    (hi : i < 2^l.length) : |log (lane l i) - 60*log 2 - i*s| ≤ l.length*(1/2^57) := by
  induction l generalizing i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    have : ((lane [] 0 : ℕ) : ℝ) = 2^60 := by unfold lane; norm_num
    rw [this, log_two_pow]
    simp
  | cons q l ih =>
    simp only [factorsOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨E0, near⟩, q59⟩, ok⟩ := ok
    have low' : 2^59 ≤ bottom l := low.trans (Nat.min_le_left _ _)
    have ih := fun {i : ℕ} (hi : i < 2^l.length) => ih ok (fun j hj => hP j (Nat.lt_succ_of_lt hj)) low' hi
    have pw := hP l.length (Nat.lt_succ_self _)
    have here := low.trans (bottom_le (q::l) i)
    have len : ((q::l).length : ℝ)*(1/2^57) = l.length*(1/2^57) + 1/2^57 := by
      rw [List.length_cons]; push_cast; ring
    rw [len]
    unfold lane at here ⊢
    by_cases lt : i < 2^l.length
    · rw [ite_eq_left lt]
      have : (0:ℝ) ≤ 1/2^57 := by positivity
      linarith [ih lt]
    · rw [ite_eq_right lt] at here ⊢
      have g := ih (i := i - 2^l.length) (by rw [List.length_cons, Nat.pow_succ] at hi; omega)
      have low2 := low'.trans (bottom_le l (i - 2^l.length))
      rw [Nat.cast_sub (not_lt.mp lt), Nat.cast_pow, Nat.cast_ofNat] at g
      have near' := cast_near near
      rw [Nat.cast_mul, cast_two] at near'
      have f1 := factor_near E0 (cast_pow_le q59) near'
      have f2 := log_floor (n := q*lane l (i - 2^l.length)) (k := 2^60) (by positivity) rfl
        (show (0:ℝ) < 2^59 by positivity) (cast_pow_le here)
      have pos {n : ℕ} (h : 2^59 ≤ n) : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have q0 := pos q59
      have v0 := pos low2
      clear near near' ok ih low low' here low2 q59 hP hi E0
      generalize lane l (i - 2^l.length) = v at *
      generalize q*v/2^60 = w at *
      rw [Nat.cast_mul, cast_two, log_div (mul_pos q0 v0).ne' (by positivity), log_mul q0.ne' v0.ne', log_two_pow,
        Nat.cast_ofNat] at f2
      have n1 : (1:ℝ)/2^58 + 1/2^80 + 1/2^59 ≤ 1/2^57 := by norm_num
      rw [abs_le] at *
      constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, pw.1, pw.2, g.1, g.2]

/-- The bounds of `Walk.fits`, for real numbers. -/
structure Fits (P : ℕ → Power) (h : ℕ) (u : Walk) : Prop where
  size : u.factors.length = 15
  facs : factorsOk P (h+1) u.factors = true
  step : |(u.step:ℝ)*2^28 - (P (h+16)).M| ≤ 2^28 ∧ (P (h+16)).E = 0
  step1 : 2^99+2^60 ≤ u.step
  step2 : u.step < 2^101
  start : ∃ f : ℕ, f ≤ 194 ∧ 194+u.e-(P (h+24)).E = f ∧ (P h).E = 0 ∧ (2:ℝ)^254 ≤ (P h).M*(P (h+24)).M ∧
    (2:ℝ)^254 ≤ u.c*2^f ∧ |(u.c:ℝ)*2^f - (P h).M*(P (h+24)).M| ≤ 2^f
  low1 : 2^62 ≤ u.low
  low2 : u.low ≤ u.c
  low3 : u.c < 2*u.low
  bot : 2^59 ≤ bottom u.factors
  range1 : 2^122 ≤ (u.low - u.low/2^36 - 2)*bottom u.factors
  range2 : 2*u.low*(top u.factors + top u.factors/2^36 + 65) ≤ 2^124
  top1 : top u.factors ≤ 2^61

theorem walk_fits {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : u.fits P h = true) : Fits P h u := by
  simp only [Walk.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, l1⟩, l2⟩, l3⟩, bo⟩, r1⟩, r2⟩, t⟩ := ok
  refine ⟨a, b, ⟨?_, c⟩, e, f, ?_, l1, l2, l3, bo, r1, r2, t⟩
  · have := cast_near d
    rwa [Nat.cast_mul, cast_two] at this
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, 194+u.e-(P (h+24)).E = n := ⟨_, (Int.toNat_of_nonneg h1).symm⟩
    rw [hn, Int.toNat_natCast] at h4 h5
    have h3 := cast_pow_le h3
    have h4 := cast_pow_le h4
    have h5 := cast_near h5
    rw [Nat.cast_mul] at h3 h4
    rw [Nat.cast_mul, Nat.cast_mul, cast_two] at h5
    rw [cast_two] at h4
    exact ⟨n, by omega, hn, g, h3, h4, h5⟩

theorem start_near {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) {s : ℝ}
    (p1 : |plog (P h) - 2^h*s| ≤ 1/2^80) (p2 : |plog (P (h+24)) - 2^(h+24)*s| ≤ 1/2^80) :
    |log u.c + (u.e - 62)*log 2 - (2^(h+24) + 2^h)*s| ≤ 2*(1/2^60) := by
  obtain ⟨f, f194, hf, E0, m1, m2, near⟩ := ok.start
  have c0 : (0:ℝ) < u.c := lt_of_lt_of_le (by positivity) (cast_pow_le (ok.low1.trans ok.low2))
  have big : (0:ℝ) < 2^254 := by positivity
  have M0 : (0:ℝ) < (P h).M := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun z => ?_
    rw [← z, zero_mul] at m1; linarith
  have M1 : (0:ℝ) < (P (h+24)).M := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun z => ?_
    rw [← z, mul_zero] at m1; linarith
  have c := log_close big m2 m1 (near.trans (show (2:ℝ)^f ≤ 2^194 by gcongr; norm_num))
  have hf : (194:ℝ) + u.e - (P (h+24)).E = f := by exact_mod_cast hf
  rw [log_mul c0.ne' (by positivity), log_mul M0.ne' M1.ne', log_two_pow, ← hf] at c
  unfold plog at p1 p2
  rw [E0, Int.cast_zero] at p1
  have n1 : (2:ℝ)^194/2^254 + 2*(1/2^80) ≤ 2*(1/2^60) := by norm_num
  clear m1 m2 near hf big ok
  generalize (2:ℝ)^(h+24) = x at *
  generalize (2:ℝ)^h = y at *
  rw [abs_le] at *
  constructor <;> linarith [c.1, c.2, p1.1, p1.2, p2.1, p2.2]

/-- One step of a position. -/
theorem next_near {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) {z : ℝ}
    (p : |plog (P (h+16)) - z| ≤ 1/2^80) {c : ℕ} {e : ℤ} (c1 : u.low ≤ c) (c2 : c < 2*u.low) :
    u.low ≤ (u.next (c, e)).1 ∧ (u.next (c, e)).1 < 2*u.low ∧
      |log (u.next (c, e)).1 + ((u.next (c, e)).2)*log 2 - (log c + e*log 2 + z)| ≤ 1/2^60 := by
  have low1 := ok.low1
  obtain ⟨st, E0⟩ := ok.step
  have s1 := ok.step1
  have s2 := ok.step2
  have C0 : (0:ℝ) < c := lt_of_lt_of_le (by positivity) (cast_pow_le (low1.trans c1))
  have s99 : (2:ℝ)^99 ≤ u.step := cast_pow_le (le_trans (Nat.le_add_right _ _) s1)
  have S0 : (0:ℝ) < u.step := lt_of_lt_of_le (by positivity) s99
  -- The step.
  have f1 : |log ((u.step:ℝ)*2^28) - log (P (h+16)).M| ≤ 2^28/2^126 := by
    have a : (2:ℝ)^127 ≤ u.step*2^28 := by
      calc (2:ℝ)^127 = 2^99*2^28 := by norm_num
        _ ≤ _ := by gcongr
    have b := (abs_le.mp st).2
    have n1 : (2:ℝ)^126 ≤ 2^127 - 2^28 := by norm_num
    have n2 : (2:ℝ)^126 ≤ 2^127 := by norm_num
    exact log_close (by positivity) (n2.trans a) (by linarith) st
  rw [log_mul S0.ne' (by positivity), log_two_pow, Nat.cast_ofNat] at f1
  have d1 : u.low ≤ 2*(u.step*c/2^100) := by
    have := Nat.mul_le_mul s1 c1
    rw [Nat.add_mul] at this
    omega
  have d2 : u.step*c/2^100 < 4*u.low := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc u.step*c < 2^101*(2*u.low) := Nat.mul_lt_mul'' s2 c2
      _ = _ := by ring
  have f2 := log_floor (n := u.step*c) (k := 2^100) (by positivity) rfl (show (0:ℝ) < 2^61 by positivity)
    (cast_pow_le (by omega))
  rw [Nat.cast_mul, cast_two, log_div (mul_pos S0 C0).ne' (by positivity), log_mul S0.ne' C0.ne', log_two_pow,
    Nat.cast_ofNat] at f2
  unfold plog at p
  rw [E0, Int.cast_zero] at p
  unfold Walk.next
  dsimp only
  clear s1 s2 st s99 S0 C0 ok
  generalize u.step*c/2^100 = d at *
  have n1 : (2:ℝ)^28/2^126 + 1/2^80 + 1/2^61 + 1/2^62 ≤ 1/2^60 := by norm_num
  have n2 : (0:ℝ) ≤ 1/2^62 := by positivity
  by_cases up : 2*u.low ≤ d
  · rw [ite_eq_left up]
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    have f3 := log_floor (n := d) (k := 2) (by norm_num) rfl (show (0:ℝ) < 2^62 by positivity)
      (cast_pow_le (by omega))
    have D0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [log_div D0.ne' (by norm_num), Nat.cast_ofNat] at f3
    dsimp only
    rw [Int.cast_add, Int.cast_one]
    clear up d1 d2 c1 c2 low1
    rw [abs_le] at *
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, p.1, p.2]
  · rw [ite_eq_right up]
    by_cases down : d < u.low
    · rw [ite_eq_left down]
      refine ⟨d1, by dsimp only; omega, ?_⟩
      have D0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      dsimp only
      rw [Int.cast_sub, Int.cast_one, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) D0.ne']
      clear up d1 d2 c1 c2 low1 down
      rw [abs_le] at *
      constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, p.1, p.2]
    · rw [ite_eq_right down]
      refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
      dsimp only
      clear up d1 d2 c1 c2 low1 down
      rw [abs_le] at *
      constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, p.1, p.2]

/-- The position at the start of every block. -/
theorem state_near {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) {s : ℝ}
    (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) (b : ℕ) :
    u.low ≤ (u.state b).1 ∧ (u.state b).1 < 2*u.low ∧
      |log (u.state b).1 + ((u.state b).2 - 62)*log 2 - (2^(h+24) + 2^h + b*2^(h+16))*s| ≤ (b+2)*(1/2^60) := by
  induction b with
  | zero =>
    refine ⟨ok.low2, ok.low3, ?_⟩
    have := start_near ok (hP h (by omega)) (hP (h+24) (by omega))
    rw [Nat.cast_zero, zero_mul, add_zero, zero_add]
    exact this
  | succ b ih =>
    obtain ⟨c1, c2, ih⟩ := ih
    have n := next_near ok (hP (h+16) (by omega)) (e := (u.state b).2) c1 c2
    change _ ≤ (u.next (u.state b)).1 ∧ (u.next (u.state b)).1 < _ ∧
      |log (u.next (u.state b)).1 + ((u.next (u.state b)).2 - 62)*log 2 - _| ≤ _
    refine ⟨n.1, n.2.1, ?_⟩
    have n := n.2.2
    generalize u.next (u.state b) = y at *
    generalize u.state b = x at *
    rw [Nat.cast_add, Nat.cast_one]
    generalize (2:ℝ)^(h+24) = p at *
    generalize (2:ℝ)^(h+16) = q at *
    generalize (2:ℝ)^h = r at *
    generalize (1:ℝ)/2^60 = ε at *
    rw [abs_le] at *
    constructor <;> linarith [n.1, n.2, ih.1, ih.2]

theorem shrink_near {g c : ℕ} (hg : g ≤ 2^23) (hc : 2^62 ≤ c) :
    (c:ℝ)*(1 - g/2^60) - 1 ≤ shrink g c ∧ (shrink g c : ℝ) ≤ c*(1 - g/2^60) ∧ 0 < shrink g c := by
  have a := Nat.div_add_mod (c*g) (2^60)
  have b := Nat.mod_lt (c*g) (show 0 < 2^60 by positivity)
  have m := Nat.mul_le_mul_left c hg
  have pos : c*g/2^60 + 1 < c := by omega
  unfold shrink
  have cast : ((c - c*g/2^60 - 1 : ℕ) : ℝ) = c - (c*g/2^60 : ℕ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have c0 : 0 < c - c*g/2^60 - 1 := by omega
  generalize c*g/2^60 = w at *
  clear m hc hg pos
  have k : (0:ℝ) < 2^60 := by positivity
  have a1 : (w:ℝ)*2^60 ≤ c*g := by
    have := (Nat.cast_le (α := ℝ)).mpr (show w*2^60 ≤ c*g by omega)
    rwa [Nat.cast_mul, Nat.cast_mul, cast_two] at this
  have a2 : (c:ℝ)*g ≤ (w+1)*2^60 := by
    have := (Nat.cast_le (α := ℝ)).mpr (show c*g ≤ (w+1)*2^60 by omega)
    rwa [Nat.cast_mul, Nat.cast_mul, cast_two, Nat.cast_add, Nat.cast_one] at this
  have e : (c:ℝ)*(1 - g/2^60) = c - c*g/2^60 := by ring
  rw [← le_div_iff₀ k] at a1
  rw [← div_le_iff₀ k] at a2
  rw [cast, e]
  exact ⟨by linarith, by linarith, c0⟩

theorem gain_near (g T : ℕ) : 2*(g/2^60)*(T:ℝ) + 63 ≤ gain g T := by
  have b := Nat.mod_lt (2*g*T) (show 0 < 2^60 by positivity)
  have a := Nat.div_add_mod (2*g*T) (2^60)
  unfold gain
  rw [Nat.cast_add]
  generalize 2*g*T/2^60 = w at *
  have k : (0:ℝ) < 2^60 := by positivity
  have a2 : (2:ℝ)*g*T ≤ (w+1)*2^60 := by
    have := (Nat.cast_le (α := ℝ)).mpr (show 2*g*T ≤ (w+1)*2^60 by omega)
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, cast_two, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
  rw [← div_le_iff₀ k] at a2
  have e : 2*((g:ℝ)/2^60)*T = 2*g*T/2^60 := by ring
  rw [e, Nat.cast_ofNat]
  linarith

/-- An input close to a midpoint lies between the lane and the raised lane of that midpoint. -/
theorem between {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) {s : ℝ}
    (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) {b i : ℕ} (hb : b < 256) (hi : i < 2^15) {X δ : ℝ}
    (X0 : 0 < X) (hX : |log X + ((u.state b).2 - 23)*log 2 - (2^24 + 2*(b*2^15+i) + 1)*2^h*s| ≤ δ)
    {g : ℕ} (hg : g ≤ 2^23) (room : δ + 400/2^60 ≤ g/2^60) :
    (shrink g (u.state b).1 : ℝ)*lane u.factors i < X*2^99 ∧
      X*2^99 ≤ shrink g (u.state b).1*(lane u.factors i + gain g (top u.factors)) := by
  obtain ⟨c1, c2, st⟩ := state_near ok hP b
  have ln := lane_near (s := 2^(h+1)*s) ok.facs (fun j hj => by
    have := hP (h+1+j) (by rw [ok.size] at hj; omega)
    rwa [pow_add _ (h+1) j, mul_comm ((2:ℝ)^(h+1)), mul_assoc] at this) ok.bot (i := i) (by rw [ok.size]; exact hi)
  rw [ok.size] at ln
  have c62 := ok.low1.trans c1
  have v1 := cast_pow_le (ok.bot.trans (bottom_le u.factors i))
  have v2 : (lane u.factors i : ℝ) ≤ top u.factors := Nat.cast_le.mpr (lane_le _ _)
  have v3 : (top u.factors : ℝ) ≤ 2^61 := by
    have := (Nat.cast_le (α := ℝ)).mpr ok.top1; rwa [cast_two] at this
  obtain ⟨s1, s2, s3⟩ := shrink_near hg c62
  have gn := gain_near g (top u.factors)
  have c0 := cast_pow_le c62
  generalize shrink g (u.state b).1 = S at *
  generalize gain g (top u.factors) = G at *
  generalize lane u.factors i = v at *
  generalize top u.factors = T at *
  generalize u.state b = x at *
  obtain ⟨c, e⟩ := x
  dsimp only at *
  clear ok hP c1 c2 c62
  have γ1 : (g:ℝ)/2^60 ≤ 1/2^37 := by
    have := (Nat.cast_le (α := ℝ)).mpr hg
    rw [cast_two] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (g:ℝ)*2^37 ≤ 2^23*2^37 := by gcongr
      _ = 1*2^60 := by norm_num
  have γ0 : (0:ℝ) ≤ g/2^60 := by positivity
  generalize (g:ℝ)/2^60 = γ at *
  have C0 : (0:ℝ) < c := lt_of_lt_of_le (by positivity) c0
  have V0 : (0:ℝ) < v := lt_of_lt_of_le (by positivity) v1
  have S0 : (0:ℝ) < S := by exact_mod_cast s3
  have n1 : (1:ℝ)/2^37 ≤ 1/2 := by norm_num
  have mid : (2^(h+24) + 2^h + (b:ℝ)*2^(h+16))*s + (i:ℝ)*(2^(h+1)*s) = (2^24 + 2*(b*2^15+i) + 1)*2^h*s := by
    rw [pow_add, pow_add, pow_add]; ring
  rw [← mid] at hX
  have b2 : ((b:ℝ)+2)*(1/2^60) ≤ 257*(1/2^60) := by
    have : (b:ℝ) ≤ 255 := by exact_mod_cast (by omega : b ≤ 255)
    gcongr; linarith
  have st := st.trans b2
  generalize (2^(h+24) + 2^h + (b:ℝ)*2^(h+16))*s = m1 at *
  generalize (i:ℝ)*(2^(h+1)*s) = m2 at *
  have n2 : ((15:ℕ):ℝ)*(1/2^57) = 120*(1/2^60) := by norm_num
  rw [n2] at ln
  have n3 : (400:ℝ)/2^60 = 400*(1/2^60) := by norm_num
  rw [n3] at room
  have lx : log (X*2^99) = log X + 99*log 2 := by
    rw [log_mul X0.ne' (by positivity), log_two_pow, Nat.cast_ofNat]
  clear mid b2 n2 n3 hb hi hg
  constructor
  · -- The lower number.
    rw [← log_lt_log_iff (mul_pos S0 V0) (mul_pos X0 (by positivity)), lx, log_mul S0.ne' V0.ne']
    have a : log S ≤ log c - γ := by
      calc log S ≤ log (c*(1-γ)) := log_le_log S0 s2
        _ = log c + log (1-γ) := log_mul C0.ne' (by linarith)
        _ ≤ log c - γ := by have := log_le_sub_one_of_pos (show 0 < 1-γ by linarith); linarith
    have ε0 : (0:ℝ) < 1/2^60 := by positivity
    generalize (1:ℝ)/2^60 = ε at *
    rw [abs_le] at *
    linarith [st.1, st.2, ln.1, ln.2, hX.1, hX.2]
  · -- The upper number.
    have w0 : 0 < v + (G:ℝ) := by positivity
    rw [← log_le_log_iff (mul_pos X0 (by positivity)) (mul_pos S0 w0), lx]
    set w := γ - 1/2^60 with hw
    have n4 : (1:ℝ)/2^60 ≤ 1/2^37 := by norm_num
    have big : c*v*(1+w) ≤ S*(v+G) := by
      have g1 : v*(1+2*γ) + 63 ≤ v + G := by
        have : γ*v ≤ γ*T := by gcongr
        linarith
      have f1 : 0 ≤ c*(1-γ) - 1 := by nlinarith
      calc c*v*(1+w) ≤ (c*(1-γ) - 1)*(v*(1+2*γ) + 63) := by
            have q1 : γ*γ ≤ 1/2^37*(1/2^37) := by gcongr
            have q2 : (1:ℝ)/2^37*(1/2^37)*2 ≤ 1/2^60 := by norm_num
            have q3 : 0 ≤ c*v*(1/2^60 - 2*(γ*γ)) := by
              have : 0 ≤ 1/2^60 - 2*(γ*γ) := by linarith
              positivity
            have q4 : v*(1+2*γ) + 63 ≤ 63*(c*(1-γ)) := by
              have h1 : v*(1+2*γ) ≤ 2^61*2 := by gcongr <;> linarith
              have h2 : (2:ℝ)^62*(1/2) ≤ c*(1-γ) := by gcongr; linarith
              have h3 : (2:ℝ)^61*2 + 63 ≤ 63*(2^62*(1/2)) := by norm_num
              linarith
            have : (c*(1-γ) - 1)*(v*(1+2*γ) + 63) - c*v*(1+w) =
                c*v*(1/2^60 - 2*(γ*γ)) + (63*(c*(1-γ)) - (v*(1+2*γ) + 63)) := by rw [hw]; ring
            linarith
        _ ≤ S*(v+G) := by gcongr
    have w1 : 0 < 1 + w := by linarith
    have a : w - 1/2^60 ≤ log (1+w) := by
      have := one_sub_inv_le_log_of_pos w1
      have e : 1 - (1+w)⁻¹ = w - w*w/(1+w) := by field_simp; ring
      have q : w*w/(1+w) ≤ 1/2^60 := by
        rw [div_le_iff₀ w1]
        have l1 : w ≤ 1/2^37 := by linarith
        have l2 : -(1/2^37) ≤ w := by linarith
        have : w*w ≤ 1/2^37*(1/2^37) := by nlinarith
        have : (1:ℝ)/2^37*(1/2^37) ≤ 1/2^60*(1/2) := by norm_num
        have : (1:ℝ)/2^60*(1/2) ≤ 1/2^60*(1+w) := by gcongr; linarith
        linarith
      linarith
    have l := log_le_log (by positivity) big
    rw [log_mul (by positivity) w1.ne', log_mul C0.ne' V0.ne'] at l
    refine le_trans ?_ l
    clear big l
    have ε0 : (0:ℝ) < 1/2^60 := by positivity
    generalize (1:ℝ)/2^60 = ε at *
    rw [abs_le] at *
    linarith [st.1, st.2, ln.1, ln.2, hX.1, hX.2]

/-- **An input close to a midpoint is in the list of the walk.** -/
theorem walk_lists {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) {G : ℤ → ℕ} (cl : u.clear G = true) {s : ℝ}
    (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) (few : u.blocks ≤ 256) {t : ℕ} (ht : t < u.blocks*2^15)
    {n : ℕ} {e : ℤ} (n1 : 2^23 ≤ n) (n2 : n < 2^24) {δ : ℝ}
    (near : |log (n*2^(e-23)) - (2^24 + 2*t + 1)*2^h*s| ≤ δ) (big : δ + 400/2^60 ≤ 1/2^37)
    (hG : ∀ d : ℕ, d ≤ 1 → G (e-d) ≤ 2^23 ∧ δ + 400/2^60 ≤ G (e-d)/2^60) :
    ∃ d : ℕ, d ≤ 1 ∧ (t, n*2^d, e-d) ∈ u.hits := by
  have hb : t/2^15 < 256 := by omega
  have hb' : t/2^15 < u.blocks := by omega
  have hi : t%2^15 < 2^15 := Nat.mod_lt _ (by positivity)
  have tt : t/2^15*2^15 + t%2^15 = t := by omega
  have snd := fun {N : ℕ} => u.clear_sound (N := N) cl hb' (i := t%2^15) (by rw [ok.size]; exact hi)
  have btw := fun {X δ : ℝ} (X0 : 0 < X) => between ok hP hb hi (δ := δ) X0
  obtain ⟨c1, c2, -⟩ := state_near ok hP (t/2^15)
  rw [ok.size, tt] at snd
  have ct : ((t/2^15 : ℕ) : ℝ)*2^15 + ((t%2^15 : ℕ) : ℝ) = t := by
    have := congrArg (Nat.cast (R := ℝ)) tt
    rwa [Nat.cast_add, Nat.cast_mul, cast_two] at this
  rw [ct] at btw
  clear hb hb' hi tt ct ht few
  generalize u.state (t/2^15) = x at *
  obtain ⟨c, e'⟩ := x
  dsimp only at *
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have X0 : (0:ℝ) < n*2^(e-e') := by positivity
  have hX : |log ((n:ℝ)*2^(e-e')) + ((e':ℝ) - 23)*log 2 - (2^24 + 2*t + 1)*2^h*s| ≤ δ := by
    rw [log_mul n0.ne' (by positivity), log_zpow] at near ⊢
    push_cast at near ⊢
    rwa [show log n + ((e:ℝ)-e')*log 2 + ((e':ℝ)-23)*log 2 = log n + ((e:ℝ)-23)*log 2 by ring]
  -- The exponent.
  have r := btw X0 hX (g := 2^23) (le_refl _) (big.trans (by rw [cast_two]; norm_num))
  have e1 : (2:ℝ)^122 < n*2^(e-e')*2^99 := by
    refine lt_of_le_of_lt ?_ r.1
    rw [← Nat.cast_mul]
    refine cast_pow_le (ok.range1.trans (Nat.mul_le_mul ?_ (bottom_le _ _)))
    have := ok.low1
    unfold shrink
    omega
  have e2 : (n:ℝ)*2^(e-e')*2^99 < 2^124 := by
    refine lt_of_le_of_lt r.2 ?_
    rw [← Nat.cast_add, ← Nat.cast_mul, ← cast_two]
    refine Nat.cast_lt.mpr (lt_of_lt_of_le ?_ ok.range2)
    refine Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt ?_ c2) ?_ (by omega)
    · unfold shrink; omega
    · have := lane_le u.factors (t%2^15)
      unfold gain
      rw [show 2*2^23*top u.factors/2^60 = top u.factors/2^36 by omega]
      omega
  clear r
  have n1' := cast_pow_le n1
  have n2' : (n:ℝ) < 2^24 := by
    have := (Nat.cast_lt (α := ℝ)).mpr n2; rwa [cast_two] at this
  have d0 : 0 ≤ e - e' := by
    by_contra c
    have : (2:ℝ)^(e-e') ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (n:ℝ)*2^(e-e')*2^99 ≤ 2^24*2^(-1:ℤ)*2^99 := by gcongr
    have : (2:ℝ)^24*2^(-1:ℤ)*2^99 = 2^122 := by norm_num
    linarith
  have d1 : e - e' ≤ 1 := by
    by_contra c
    have : (2:ℝ)^(2:ℤ) ≤ 2^(e-e') := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2:ℝ)^23*2^(2:ℤ)*2^99 ≤ n*2^(e-e')*2^99 := by gcongr
    have : (2:ℝ)^23*2^(2:ℤ)*2^99 = 2^124 := by norm_num
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, e - e' = d := ⟨_, (Int.toNat_of_nonneg d0).symm⟩
  obtain rfl : e' = e - d := by omega
  refine ⟨d, by omega, ?_⟩
  obtain ⟨g1, g2⟩ := hG d (by omega)
  have r := btw X0 hX g1 g2
  have cast : (n:ℝ)*2^(e-(e-d))*2^99 = ((n*2^d*2^99 : ℕ) : ℝ) := by
    rw [hd, zpow_natCast, Nat.cast_mul, Nat.cast_mul, cast_two, cast_two]
  rw [cast, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt, Nat.cast_le] at r
  exact snd r.1 r.2

end AsIfReal.Log
