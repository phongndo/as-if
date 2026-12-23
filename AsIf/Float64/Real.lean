import AsIf.Float64.Codes

/-!
Binary64 words as rational numbers. A result of at most `2^K` units, where a unit is `2^-320`, is
finite and within `2^(K-54)` units of the exact value: half of the distance between the words below
that power of two. Quotients, sums with an exact result and products with a power of two have
theorems of their own. The error analysis in `Program` uses these facts and nothing else.
-/

namespace AsIf.Float64
open Grid EFT EFT.Product

set_option exponentiation.threshold 4000

/-- The rational value of a finite word. -/
def rv (w : Word) : Rat := (val w : Rat) / 2^1074

/-- `|x| ≤ r`. -/
def Within (x r : Rat) : Prop := -r ≤ x ∧ x ≤ r

theorem Within.mono {x r s : Rat} (h : Within x r) (le : r ≤ s) : Within x s := by
  unfold Within at *; grind

/-- `v` is within `2^(K-54)` units of `2^-320` of `t`. -/
def Close (t v : Rat) (K : Nat) : Prop := Within (v - t) (2^K/2^374)

private theorem cast_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ b := Rat.intCast_le_intCast.mpr h

theorem rat_pow_cast (n : Nat) : ((2^n : Nat) : Rat) = 2^n := by push_cast; rfl

theorem rat_pow_pos (n : Nat) : (0:Rat) < 2^n := by
  rw [← rat_pow_cast]; exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)

theorem rat_pow_add (a b : Nat) : (2:Rat)^(a+b) = 2^a*2^b := by
  rw [← rat_pow_cast, ← rat_pow_cast, ← rat_pow_cast, Nat.pow_add]; push_cast; rfl

/-! The rounding error in integers. -/

/-- The gap below a number of at most `2n·2^k`. -/
theorem spacing_small (f : Format) {i k : Nat} (h : value f.n i < 2*f.n*2^k) :
    spacing f.n i ≤ 2^k := by
  apply Nat.pow_le_pow_right (by decide)
  apply Decidable.byContradiction
  intro no
  have z : i/f.n ≠ 0 := by omega
  have p : 2^(k+1) ≤ spacing f.n i := Nat.pow_le_pow_right (by decide) (by omega)
  have l : f.n*2^(k+1) ≤ value f.n i := by
    rw [value, ite_eq_right z]
    exact Nat.mul_le_mul (by omega) p
  rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm f.n 2] at l
  omega

/-- A rational of at most `2n·2^k` units is rounded with an error of at most half of `2^k`. -/
theorem round_half (f : Format) {d z k : Nat} (hd : 0 < d) (fin : round f d z < f.inf)
    (h : z ≤ d*(2*f.n*2^k)) : 2*distance (d*value f.n (round f d z)) z ≤ d*2^k := by
  have ⟨_, cut⟩ := round_correct f hd z
  generalize round f d z = m at *
  have up : ¬Above (d*value f.n m) (d*value f.n (m+1)) m z := mt (cut m fin).mpr (Nat.lt_irrefl m)
  unfold Above at up
  rw [step f.nt, Nat.mul_add] at up
  unfold distance
  by_cases c : d*value f.n m < z
  · have s := Nat.mul_le_mul_left d (spacing_small f (Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_lt_of_le c h)))
    omega
  · rcases Nat.eq_zero_or_pos m with rfl | pos
    · have : value f.n 0 = 0 := by simp [value]
      rw [this, Nat.mul_zero] at c ⊢
      omega
    · have lo := (cut (m-1) (by omega)).mp (by omega)
      unfold Above at lo
      have st := step f.nt (m-1)
      rw [Nat.sub_add_cancel pos] at lo st
      have sp := spacing_pos f.n (m-1)
      have dp := Nat.mul_pos hd sp
      simp only [st, Nat.mul_add] at lo c ⊢
      have s := Nat.mul_le_mul_left d (spacing_small f (Nat.lt_of_mul_lt_mul_left
        (Nat.lt_of_lt_of_le (show d*value f.n (m-1) < z by omega) h)))
      omega

/-- The error relative to the exact value, or half a unit for a small one. -/
theorem round_rel (f : Format) {d z : Nat} (hd : 0 < d) (fin : round f d z < f.inf) :
    2*f.n*distance (d*value f.n (round f d z)) z ≤ z + f.n*d := by
  have ⟨_, cut⟩ := round_correct f hd z
  generalize round f d z = m at *
  have gap (i : Nat) : f.n*spacing f.n i ≤ value f.n i + f.n := by
    by_cases h : i/f.n = 0
    · have : spacing f.n i = 1 := by simp [spacing, h]
      rw [this]; omega
    · rw [value, ite_eq_right h, Nat.add_mul]; omega
  have key (i : Nat) (lo : d*value f.n i ≤ z)
      (e : 2*distance (d*value f.n m) z ≤ d*spacing f.n i) :
      2*f.n*distance (d*value f.n m) z ≤ z + f.n*d := by
    have a := Nat.mul_le_mul_left f.n e
    have b := Nat.mul_le_mul_left d (gap i)
    rw [Nat.mul_add, Nat.mul_left_comm] at b
    rw [← Nat.mul_assoc, Nat.mul_comm f.n 2] at a
    rw [Nat.mul_comm d f.n] at b
    omega
  have up : ¬Above (d*value f.n m) (d*value f.n (m+1)) m z := mt (cut m fin).mpr (Nat.lt_irrefl m)
  unfold Above at up
  rw [step f.nt, Nat.mul_add] at up
  by_cases c : d*value f.n m ≤ z
  · exact key m c (by unfold distance; omega)
  · rcases Nat.eq_zero_or_pos m with rfl | pos
    · have : value f.n 0 = 0 := by simp [value]
      rw [this, Nat.mul_zero] at c
      omega
    · have lo := (cut (m-1) (by omega)).mp (by omega)
      unfold Above at lo
      have st := step f.nt (m-1)
      rw [Nat.sub_add_cancel pos] at lo st
      have dp := Nat.mul_pos hd (spacing_pos f.n (m-1))
      refine key (m-1) ?_ ?_
      · simp only [st, Nat.mul_add] at lo c; omega
      · unfold distance; simp only [st, Nat.mul_add] at lo c ⊢; omega

/-- The rounding error of a value of at most `2^(k+53)` units. -/
theorem rounded_half {x p : Int} (h : Rounded F x p) {k : Nat}
    (le : x.natAbs ≤ 2^1074*2^(k+53)) : 2*(x - 2^1074*p).natAbs ≤ 2^1074*2^k := by
  have e := round_half F (positive F) h.fin (k := k) (by
    rw [show 2*F.n*2^k = 2^(k+53) by rw [Nat.pow_add, Nat.mul_comm]; rfl]; exact le)
  rwa [h.gap] at e

theorem top_code : value F.n (2045*2^52) = 2^2096 := by decide +kernel

/-- Results of at most `2^1000` do not overflow. -/
theorem in_range {d z : Nat} (hd : 0 < d) (h : z ≤ d*2^2096) : round F d z < F.inf := by
  have := round_mono F (a := z) (b := d*value F.n (2045*2^52)) hd hd
    (Nat.mul_le_mul_left _ (by rw [top_code]; exact h))
  rw [round_exact F hd (by decide)] at this
  exact Nat.lt_of_le_of_lt this (by decide)

/-! One rounding of a rational number. The names stand for large numbers, which stay folded. -/

private theorem close_of {x p : Int} {U : Nat} {u : Rat} (hu : u = U) (pos : 0 < U) {k : Nat}
    (e : 2*(x - U*p).natAbs ≤ U*2^k) :
    Within ((p:Rat)/u - (x:Rat)/(u*u)) (2^k/(2*u)) := by
  have up : 0 < u := by rw [hu]; exact_mod_cast pos
  have h1 := cast_le (show 2*(x - U*p) ≤ U*2^k by
    have : ((U*2^k : Nat) : Int) = U*2^k := by push_cast; rfl
    omega)
  have h2 := cast_le (show 2*(U*p - x) ≤ U*2^k by
    have : ((U*2^k : Nat) : Int) = U*2^k := by push_cast; rfl
    omega)
  push_cast at h1 h2
  rw [← hu] at h1 h2
  generalize (2:Rat)^k = K at *
  generalize (x:Rat) = x at *
  generalize (p:Rat) = p at *
  have a : p/u - x/(u*u) = (u*p - x)/(u*u) := by grind
  have b : K/(2*u) = (u*K/2)/(u*u) := by grind
  rw [a, b]
  have uu := Rat.mul_pos up up
  generalize u*u = w at *
  have key {y z : Rat} (h : y ≤ z) : y/w ≤ z/w := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr uu))
  constructor
  · rw [show -(u*K/2/w) = (-(u*K/2))/w by grind]
    exact key (by grind)
  · exact key (by grind)

/-- `t = x/2^2148` is at most `2^K` units: then the word is finite and close. -/
theorem word_close {x : Int} {w : Word} (h : RoundedWord x w) {K : Nat} (hK : K ≤ 1320)
    (le : x.natAbs * 2^320 ≤ 2^2148*2^K) :
    finite w ∧ Close ((x:Rat)/(2^1074*2^1074)) (rv w) K := by
  have pow : (2:Nat)^2148*2^K = 2^320*(2^1074*2^(K+701+53)) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have le : x.natAbs ≤ 2^1074*2^(K+701+53) := by
    rw [pow, Nat.mul_comm] at le
    exact Nat.le_of_mul_le_mul_left le (Nat.pow_pos (by decide))
  have fin := h.iff.mpr (in_range (positive F) (Nat.le_trans le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (by omega)))))
  have e := rounded_half (h.spec fin) le
  have c := close_of (x := x) (p := val w) (U := 2^1074) (rat_pow_cast 1074).symm
    (Nat.pow_pos (by decide)) (k := K+701) (by rwa [Int.natCast_pow])
  refine ⟨fin, ?_⟩
  unfold Close rv
  have s : (2:Rat)^(K+701)/(2*2^1074) = 2^K/2^374 := by
    rw [rat_pow_add, show (2:Rat)*2^1074 = 2^701*2^374 by
      rw [← rat_pow_add, Rat.mul_comm, ← Rat.pow_succ]]
    have := rat_pow_pos 701
    have := rat_pow_pos 374
    generalize (2:Rat)^701 = a at *
    generalize (2:Rat)^374 = b at *
    grind
  rwa [s] at c

/-- A bound for a rational number is a bound for its integer numerator. -/
private theorem bound_of {x : Int} {K : Nat}
    (h : Within ((x:Rat)/(2^1074*2^1074)) (2^K/2^320)) : x.natAbs * 2^320 ≤ 2^2148*2^K := by
  have e : (2:Rat)^1074*2^1074 = 2^2148 := by rw [← rat_pow_add]
  rw [e] at h
  have a := rat_pow_pos 2148
  have b := rat_pow_pos 320
  have key : ((x.natAbs * 2^320 : Nat) : Rat) ≤ ((2^2148*2^K : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.natCast_mul, rat_pow_cast, rat_pow_cast, rat_pow_cast]
    generalize (2:Rat)^2148 = A at *
    generalize (2:Rat)^320 = B at *
    generalize (2:Rat)^K = C at *
    have h1 := Rat.mul_le_mul_of_nonneg_right h.1 (Rat.le_of_lt (Rat.mul_pos a b))
    have h2 := Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt (Rat.mul_pos a b))
    have s : (x.natAbs : Rat) = x ∨ (x.natAbs : Rat) = -x := by
      rcases Int.natAbs_eq x with p | p
      · left; rw [← Rat.intCast_natCast, ← p]
      · right
        have : (x.natAbs : Int) = -x := by omega
        rw [← Rat.intCast_natCast, this]; push_cast; rfl
    have e1 : (x:Rat)/A*(A*B) = x*B := by grind
    have e2 : C/B*(A*B) = A*C := by grind
    rw [Rat.neg_mul, e1, e2] at h1
    rw [e1, e2] at h2
    rcases s with s | s
    · rw [s]; exact h2
    · rw [s, Rat.neg_mul]; grind
  exact_mod_cast key

theorem word_near {x : Int} {w : Word} {t : Rat} (h : RoundedWord x w)
    (ht : (x:Rat)/(2^1074*2^1074) = t) {K : Nat} (hK : K ≤ 1320) (le : Within t (2^K/2^320)) :
    finite w ∧ Close t (rv w) K := by
  rw [← ht] at le ⊢
  exact word_close h hK (bound_of le)

variable {a b c : Word} {K : Nat}

private theorem scale_rat : ((scale F : Int) : Rat) = 2^1074 := by
  change (((2^1074 : Nat) : Int) : Rat) = _
  rw [Rat.intCast_natCast, rat_pow_cast]

theorem mul_form (a b : Word) :
    ((val a * val b : Int) : Rat)/(2^1074*2^1074) = rv a * rv b := by
  have p := rat_pow_pos 1074
  unfold rv; push_cast
  generalize (2:Rat)^1074 = u at *
  grind

theorem mul_close (ha : finite a) (hb : finite b) (hK : K ≤ 1320)
    (le : Within (rv a * rv b) (2^K/2^320)) :
    finite (mul a b) ∧ Close (rv a * rv b) (rv (mul a b)) K :=
  word_near (mul_result ha hb) (mul_form a b) hK le

theorem fused_close (ha : finite a) (hb : finite b) (hc : finite c) (hK : K ≤ 1320)
    (le : Within (rv a * rv b + rv c) (2^K/2^320)) :
    finite (fused a b c) ∧ Close (rv a * rv b + rv c) (rv (fused a b c)) K := by
  refine word_near (fused_result ha hb hc) ?_ hK le
  have p := rat_pow_pos 1074
  unfold rv
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, scale_rat]
  generalize (2:Rat)^1074 = u at *
  grind

theorem sum_word {x : Int} {w : Word} (h : Result x w) : RoundedWord (x * (scale F : Int)) w := by
  have same : round F (scale F) (x * (scale F : Int)).natAbs = round F 1 x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact cancel_scale F (positive F) _
  have pos : (0 : Int) < (scale F : Int) := Int.natCast_pos.mpr (positive F)
  constructor
  · rw [h.iff, same, Overflow]
    have := (round_correct F (by decide : 0 < 1) x.natAbs).1
    omega
  · intro fin
    have r := h.spec fin
    refine ⟨by rw [same]; exact r.fin, by rw [same]; exact r.mag, fun hx => r.pos ?_,
      fun hx => r.neg ?_⟩
    · exact Int.nonneg_of_mul_nonneg_left hx pos
    · exact Int.nonpos_of_mul_nonpos_left hx pos

theorem add_form (a b : Word) :
    (((val a + val b) * (scale F : Int) : Int) : Rat)/(2^1074*2^1074) = rv a + rv b := by
  have p := rat_pow_pos 1074
  unfold rv
  rw [Rat.intCast_mul, Rat.intCast_add, scale_rat]
  generalize (2:Rat)^1074 = u at *
  grind

theorem add_close (ha : finite a) (hb : finite b) (hK : K ≤ 1320)
    (le : Within (rv a + rv b) (2^K/2^320)) :
    finite (add a b) ∧ Close (rv a + rv b) (rv (add a b)) K := by
  exact word_near (sum_word (add_result ha hb)) (add_form a b) hK le

theorem rv_neg (a : Word) : rv (neg a) = -rv a := by
  unfold rv; rw [neg_val]; push_cast; grind

theorem sub_close (ha : finite a) (hb : finite b) (hK : K ≤ 1320)
    (le : Within (rv a - rv b) (2^K/2^320)) :
    finite (sub a b) ∧ Close (rv a - rv b) (rv (sub a b)) K := by
  have := add_close (K := K) ha (finite_neg hb) hK
  rw [rv_neg, ← Rat.sub_eq_add_neg] at this
  exact this le

/-- The error of a finite result relative to a bound for the exact value. -/
theorem word_rel {x : Int} {w : Word} {t B : Rat} (h : RoundedWord x w)
    (ht : (x:Rat)/(2^1074*2^1074) = t) (fin : finite w) (le : Within t B) :
    Within (rv w - t) (B/2^53 + 1/2^320) := by
  have r := h.spec fin
  have e := round_rel F (positive F) r.fin
  rw [r.gap] at e
  have n : 2*F.n = 2^53 := rfl
  have n' : F.n = 2^52 := rfl
  rw [n, n'] at e
  have cu := rat_pow_cast 1074
  have e1 : (2^53:Int)*(x - (scale F : Int)*val w) ≤ x.natAbs + 2^52*(scale F : Nat) := by omega
  have e2 : (2^53:Int)*((scale F : Int)*val w - x) ≤ x.natAbs + 2^52*(scale F : Nat) := by omega
  have e1 := cast_le e1
  have e2 := cast_le e2
  have small : (1:Rat)/(2*2^1074) ≤ 1/2^320 := by decide +kernel
  have up := rat_pow_pos 1074
  have s : ((x.natAbs : Int) : Rat) = x ∨ ((x.natAbs : Int) : Rat) = -x := by
    rcases Int.natAbs_eq x with p | p
    · left; rw [← p]
    · right
      have : (x.natAbs : Int) = -x := by omega
      rw [this]; push_cast; rfl
  rw [← ht] at le ⊢
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_mul,
    scale_rat] at e1 e2
  unfold rv
  generalize (val w : Rat) = p at *
  generalize ((x.natAbs : Int) : Rat) = y at *
  generalize (x:Rat) = x at *
  generalize (2:Rat)^1074 = u at *
  rw [show (((2^53:Int)):Rat) = 2^53 by push_cast; rfl, show (((2^52:Int)):Rat) = 2^52 by
    push_cast; rfl] at e1 e2
  have uu := Rat.mul_pos up up
  have top : y ≤ B*(u*u) := by
    have a : x/(u*u)*(u*u) = x := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_right le.1 (Rat.le_of_lt uu)
    have h2 := Rat.mul_le_mul_of_nonneg_right le.2 (Rat.le_of_lt uu)
    rw [a] at h1 h2
    rcases s with s | s <;> rw [s] <;> grind
  have key : Within (p/u - x/(u*u)) (B/2^53 + 1/(2*u)) := by
    have a : (p/u - x/(u*u))*(u*u) = u*p - x := by grind
    have b : (B/2^53 + 1/(2*u))*(u*u) = B*(u*u)/2^53 + u/2 := by grind
    constructor <;> apply Rat.le_of_mul_le_mul_right _ uu
    · rw [Rat.neg_mul, a, b]; grind
    · rw [a, b]; grind
  exact key.mono (by grind)

theorem add_rel {B : Rat} (ha : finite a) (hb : finite b) (fin : finite (add a b))
    (le : Within (rv a + rv b) B) : Within (rv (add a b) - (rv a + rv b)) (B/2^53 + 1/2^320) :=
  word_rel (sum_word (add_result ha hb)) (add_form a b) fin le

theorem sub_rel {B : Rat} (ha : finite a) (hb : finite b) (fin : finite (sub a b))
    (le : Within (rv a - rv b) B) : Within (rv (sub a b) - (rv a - rv b)) (B/2^53 + 1/2^320) := by
  have := add_rel (B := B) ha (finite_neg hb) fin
  rw [rv_neg, ← Rat.sub_eq_add_neg] at this
  exact this le

/-! Quotients. -/

private theorem within_sign {s p q e : Rat} (hs : s = 1 ∨ s = -1) (h : Within (p-q) e) :
    Within (s*p - s*q) e := by
  unfold Within at *
  rcases hs with rfl | rfl <;> grind

theorem div_close (ha : finite a) (hb : finite b) (nb : rv b ≠ 0) (hK : K ≤ 1320)
    (le : Within (rv a / rv b) (2^K/2^320)) :
    finite (div a b) ∧ Close (rv a / rv b) (rv (div a b)) K := by
  have vb : val b ≠ 0 := by rintro e; exact nb (by unfold rv; rw [e]; grind)
  obtain ⟨form, dp⟩ := div_code ha hb vb
  have up := rat_pow_pos 1074
  -- magnitudes and signs
  have mag (w : Word) : ((val w).natAbs = value F.n (w.toNat % F.sign)) ∧
      (val w = if F.sign ≤ w.toNat then -(value F.n (w.toNat % F.sign) : Int)
        else (value F.n (w.toNat % F.sign) : Int)) := by
    unfold val signedVal
    dsimp only
    split <;> omega
  generalize hd : value F.n (b.toNat % F.sign) = d at *
  generalize hn : value F.n (a.toNat % F.sign) = n at *
  have dpos : (0:Rat) < d := by exact_mod_cast dp
  let s : Rat := if (decide (F.sign ≤ a.toNat) ^^ decide (F.sign ≤ b.toNat)) then -1 else 1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have ratio : rv a / rv b = s*((n:Rat)/d) := by
    unfold rv
    rw [(mag a).2, (mag b).2, hd, hn]
    unfold s
    generalize (2:Rat)^1074 = u at *
    by_cases sa : F.sign ≤ a.toNat <;> by_cases sb : F.sign ≤ b.toNat <;>
      simp only [sa, sb, decide_true, decide_false, ↓reduceIte, Bool.xor_self, Bool.xor_true,
        Bool.xor_false, Bool.not_false, Bool.false_eq_true] <;>
      push_cast <;> grind
  have quot : Within ((n:Rat)/d) (2^K/2^320) := by
    rw [ratio] at le
    unfold Within at *
    rcases hs with h | h <;> rw [h] at le <;> grind
  have small : n*2^1074 ≤ d*2^(K+701+53) := by
    have h : (n:Rat)*2^320 ≤ d*2^K := by
      have h := quot.2
      have p := rat_pow_pos 320
      generalize (2:Rat)^320 = B at *
      generalize (2:Rat)^K = C at *
      have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos dpos p))
      grind
    have h : n*2^320 ≤ d*2^K := by exact_mod_cast h
    have e : 2^1074 = 2^320*2^754 := by rw [← Nat.pow_add]
    rw [e, show K+701+53 = K+754 by omega, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  have fin : round F d (n*2^F.q) < F.inf := in_range dp (Nat.le_trans small
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  have err := round_half F dp fin (k := K+701) (by
    rw [show 2*F.n*2^(K+701) = 2^(K+701+53) by rw [Nat.pow_add 2 (K+701), Nat.mul_comm]; rfl]
    exact small)
  have room := F.room
  generalize hr : round F d (n*2^F.q) = r at *
  obtain ⟨m1, m2⟩ := Format.packed (decide (F.sign ≤ a.toNat) ^^ decide (F.sign ≤ b.toNat))
    (Nat.lt_trans fin room)
  rw [← form] at m1 m2
  have result : rv (div a b) = s*((value F.n r : Rat)/2^1074) := by
    unfold rv
    rw [(mag (div a b)).2, m1]
    unfold s
    rw [← m2]
    by_cases sd : F.sign ≤ (div a b).toNat <;> simp [sd] <;> grind
  refine ⟨by unfold finite; rw [m1]; exact fin, ?_⟩
  unfold Close
  rw [result, ratio]
  have key : Within ((value F.n r : Rat)/2^1074 - (n:Rat)/d) (2^K/2^374) := by
    generalize value F.n r = k at *
    unfold distance at err
    have q : F.q = 1074 := rfl
    rw [q] at err
    have cu := rat_pow_cast 1074
    have cp := rat_pow_cast (K+701)
    generalize (2:Nat)^1074 = U at *
    generalize (2:Nat)^(K+701) = V at *
    have h1 : 2*(d*k) ≤ d*V + 2*(n*U) := by omega
    have h2 : 2*(n*U) ≤ d*V + 2*(d*k) := by omega
    have h1 := Rat.natCast_le_natCast.mpr h1
    have h2 := Rat.natCast_le_natCast.mpr h2
    push_cast at h1 h2
    rw [cu, cp] at h1 h2
    have s : (2:Rat)^(K+701)/(2*2^1074) = 2^K/2^374 := by
      rw [rat_pow_add, show (2:Rat)*2^1074 = 2^701*2^374 by
        rw [← rat_pow_add, Rat.mul_comm, ← Rat.pow_succ]]
      have := rat_pow_pos 701
      have := rat_pow_pos 374
      generalize (2:Rat)^701 = a at *
      generalize (2:Rat)^374 = b at *
      grind
    rw [← s]
    generalize (2:Rat)^(K+701) = P at *
    generalize (2:Rat)^1074 = u at *
    have w := Rat.mul_pos dpos up
    have two : (0:Rat) < 2 := by decide
    have ww := Rat.mul_pos two w
    have a : ((k:Rat)/u - (n:Rat)/d)*(2*(d*u)) = 2*(d*k) - 2*(n*u) := by grind
    have b : P/(2*u)*(2*(d*u)) = d*P := by grind
    constructor <;> apply Rat.le_of_mul_le_mul_right _ ww <;> grind
  exact within_sign hs key

/-! Exact results. -/

/-- The error of a product in range, against the pair of TwoProd. One unit is enough. -/
theorem prodError_close (ha : finite a) (hb : finite b) (hp : finite (mul a b)) :
    finite (prodError a b) ∧
      Within (rv (prodError a b) - (rv a * rv b - rv (mul a b))) (1/2^320) := by
  have r := product_result ha hb hp
  refine ⟨r.low, ?_⟩
  have c := r.closest
  unfold Closest at c
  have up := rat_pow_pos 1074
  have h1 := cast_le (show 2*(val a*val b - (scale F : Int)*(val (mul a b) + val (prodError a b))) ≤
    (scale F : Int) by omega)
  have h2 := cast_le (show -(scale F : Int) ≤
    2*(val a*val b - (scale F : Int)*(val (mul a b) + val (prodError a b))) by omega)
  rw [Rat.intCast_neg] at h2
  rw [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add,
    scale_rat] at h1 h2
  have big : (1:Rat)/(2*2^1074) ≤ 1/2^320 := by decide +kernel
  unfold rv
  generalize (val a : Rat) = x at *
  generalize (val b : Rat) = y at *
  generalize (val (mul a b) : Rat) = p at *
  generalize (val (prodError a b) : Rat) = e at *
  generalize (2:Rat)^1074 = u at *
  have w := Rat.mul_pos (show (0:Rat) < 2 by decide) (Rat.mul_pos up up)
  have a : (e/u - (x/u*(y/u) - p/u))*(2*(u*u)) = -((2:Int):Rat)*(x*y - u*(p+e)) := by
    push_cast; grind
  have b : 1/(2*u)*(2*(u*u)) = u := by grind
  have k1 : -(1/(2*u)) ≤ e/u - (x/u*(y/u) - p/u) := by
    apply Rat.le_of_mul_le_mul_right _ w; push_cast at a h1; grind
  have k2 : e/u - (x/u*(y/u) - p/u) ≤ 1/(2*u) := by
    apply Rat.le_of_mul_le_mul_right _ w; push_cast at a h2; grind
  constructor <;> grind

private theorem rat_abs (a : Word) : (rv a = ((val a).natAbs : Rat)/2^1074 ∧ 0 ≤ val a) ∨
    (rv a = -(((val a).natAbs : Rat)/2^1074) ∧ val a ≤ 0) := by
  unfold rv
  rcases Int.le_total 0 (val a) with h | h
  · left
    have : ((val a).natAbs : Int) = val a := by omega
    exact ⟨by rw [← Rat.intCast_natCast, this], h⟩
  · right
    have : ((val a).natAbs : Int) = -val a := by omega
    exact ⟨by rw [← Rat.intCast_natCast, this]; push_cast; grind, h⟩

/-- `|a| ≤ |b|` for the numerators follows from bounds of the values. -/
theorem order_of {L : Rat} (up : Within (rv a) L) (lo : L ≤ rv b ∨ L ≤ -rv b) :
    (val a).natAbs ≤ (val b).natAbs := by
  have p := rat_pow_pos 1074
  have key : ((val a).natAbs : Rat) ≤ (val b).natAbs := by
    have h : ((val a).natAbs : Rat)/2^1074 ≤ ((val b).natAbs : Rat)/2^1074 := by
      have na : (0:Rat) ≤ (val a).natAbs := by exact_mod_cast Nat.zero_le _
      have nb : (0:Rat) ≤ (val b).natAbs := by exact_mod_cast Nat.zero_le _
      have na : 0 ≤ ((val a).natAbs : Rat)/2^1074 := by
        rw [Rat.div_def]; exact Rat.mul_nonneg na (Rat.le_of_lt (Rat.inv_pos.mpr p))
      have nb : 0 ≤ ((val b).natAbs : Rat)/2^1074 := by
        rw [Rat.div_def]; exact Rat.mul_nonneg nb (Rat.le_of_lt (Rat.inv_pos.mpr p))
      unfold Within at up
      rcases rat_abs a with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases rat_abs b with ⟨g, -⟩ | ⟨g, -⟩ <;>
        rw [e] at up <;> rw [g] at lo <;> grind
    generalize (2:Rat)^1074 = u at *
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
    grind
  exact_mod_cast key

theorem rv_zero : rv 0 = 0 := by decide +kernel

theorem finite_zero : finite 0 := by unfold finite; decide

theorem val_of_rv (h : rv a = 0) : val a = 0 := by
  have p := rat_pow_pos 1074
  unfold rv at h
  generalize (2:Rat)^1074 = u at *
  have : (val a : Rat) = 0 := by grind
  exact_mod_cast this

private theorem rv_sum {w : Word} {x y : Int} (h : val w = x + y) :
    rv w = (x:Rat)/2^1074 + (y:Rat)/2^1074 := by
  unfold rv; rw [h]; push_cast; grind

/-- A sum with a zero is exact. -/
theorem add_zero_exact (ha : finite a) (hb : finite b) (z : rv a = 0 ∨ rv b = 0) :
    finite (add a b) ∧ rv (add a b) = rv a + rv b := by
  have fit : Fits F (val a + val b) := by
    rcases z with z | z <;> rw [val_of_rv z]
    · rw [Int.zero_add]; exact fits hb
    · rw [Int.add_zero]; exact fits ha
  obtain ⟨f, v⟩ := (add_result ha hb).exact fit
  exact ⟨f, rv_sum v⟩

/-- **Sterbenz.** A sum that is no larger than each operand is exact. -/
theorem add_cancel_exact (ha : finite a) (hb : finite b)
    (h1 : (val a + val b).natAbs ≤ (val a).natAbs) (h2 : (val a + val b).natAbs ≤ (val b).natAbs) :
    finite (add a b) ∧ rv (add a b) = rv a + rv b := by
  have fit : Fits F (val a + val b) := by
    obtain ⟨i, hi, vi⟩ := fits ha
    obtain ⟨j, hj, vj⟩ := fits hb
    obtain ⟨k, hk, vk⟩ := EFT.sterbenz F hi hj (by omega) (by omega)
    exact ⟨k, hk, by rw [vk, vi, vj]; unfold distance; omega⟩
  obtain ⟨f, v⟩ := (add_result ha hb).exact fit
  exact ⟨f, rv_sum v⟩

/-- **A product with a power of two** is within one unit of the exact value, also when it is a
subnormal number. -/
theorem mul_pow_close (ha : finite a) (hb : finite b) {s : Nat} (pow : (val b).natAbs = 2^s)
    (hK : K ≤ 1320) (le : Within (rv a * rv b) (2^K/2^320)) :
    finite (mul a b) ∧ Within (rv (mul a b) - rv a * rv b) (1/2^320) := by
  have hp := (mul_close ha hb hK le).1
  refine ⟨hp, ?_⟩
  have r := (mul_result ha hb).spec hp
  obtain ⟨i, hi, vi⟩ := fits ha
  rw [← mul_form] at le
  have room := bound_of le
  have form : (val a*val b).natAbs =
      ((if i/F.n = 0 then 0 else F.n) + i%F.n)*2^(i/F.n-1+s) := by
    rw [Int.natAbs_mul, pow, ← vi, value, spacing, Nat.mul_assoc, ← Nat.pow_add]
  have small := mant_small F i
  generalize (if i/F.n = 0 then 0 else F.n) + i%F.n = m at *
  generalize i/F.n-1+s = t at *
  have err : 2*(val a*val b - 2^1074*val (mul a b)).natAbs ≤ 2^1074 := by
    rcases Nat.lt_or_ge t 1074 with lt | ge
    · have := rounded_half r (k := 0) (by
        rw [form, Nat.mul_comm (2^1074)]
        exact Nat.mul_le_mul (Nat.le_of_lt (by exact small))
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)))
      rwa [Nat.pow_zero, Nat.mul_one] at this
    · obtain ⟨j, rfl⟩ : ∃ j, t = 1074 + j := ⟨t-1074, by omega⟩
      have e : (val a*val b).natAbs = scale F*(m*2^j) := by
        rw [form, Nat.pow_add, Nat.mul_left_comm]
        rfl
      have top : m*2^j ≤ value F.n (F.inf-1) := by
        have l1 : 2^1074*2^320*(m*2^j) ≤ 2^1074*2^320*2^2074 := by
          have f : 2^1074*2^320*(m*2^j) = (val a*val b).natAbs*2^320 := by
            rw [e, Nat.mul_right_comm]; rfl
          rw [f]
          refine Nat.le_trans room ?_
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have l2 := Nat.le_of_mul_le_mul_left l1 (Nat.mul_pos (Nat.pow_pos (by decide))
          (Nat.pow_pos (by decide)))
        exact Nat.le_trans l2 (by decide +kernel)
      obtain ⟨k, hk, vk⟩ := exists_code_of_mant F small top
      have g := r.gap
      have ex : round F (scale F) (val a*val b).natAbs = k := by
        rw [e, ← vk, round_exact F (positive F) (Nat.le_of_lt hk)]
      rw [ex, e, vk] at g
      unfold distance at g
      have : (val a*val b - (scale F : Int)*val (mul a b)).natAbs = 0 := by omega
      have : (val a*val b - 2^1074*val (mul a b)).natAbs = 0 := this
      omega
  rw [← mul_form a b]
  have c := close_of (x := val a*val b) (p := val (mul a b)) (U := 2^1074) (rat_pow_cast 1074).symm
    (Nat.pow_pos (by decide)) (k := 0) (by rw [Int.natCast_pow, Nat.pow_zero, Nat.mul_one]; exact err)
  have big : (2:Rat)^0/(2*2^1074) ≤ 1/2^320 := by decide +kernel
  unfold rv Within at *
  constructor <;> grind

end AsIf.Float64
