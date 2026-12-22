import AsIf.MathCore.ExpNear
import AsIf.MathCore.ExpLink

/-!
**The core `asif_exp_df_scaled` on words.** The real exponential enters in `AsIfReal.ExpCore`.
-/

namespace AsIf.Exp
open Real32 Model Model.Model Program EFT EFT.Lane MathCore Grid
open Exp2 (series coeffs entry)

/-- `v` is a normalized pair for `2^x` and `k` its binary exponent, up to an error `d` of `x`.
With `x = n/64 + r`, the pair is close to a table entry `T` for `2^((n%64)/64)` times the series
of `2^r`. -/
structure Power (x d : Rat) (v : DF) (k : W) : Prop where
  pair : Pair v.hi v.lo
  parts : ∃ (n : Int) (r T : Rat), n.natAbs ≤ 2^15 ∧ k.toInt = n/64 ∧
    Within (x - n/64 - r) d ∧ Within r (258/2^15) ∧
    Within (T - (entry (n%64).toNat : Rat)/2^100) (31/2^54) ∧
    Within (rv v.hi + rv v.lo - T*series coeffs r) (1/2^44)

theorem get_table (l : List W) (n : Int) :
    at1 l (BitVec.ofInt 32 n &&& 63#32) = l.getD (n%64).toNat 0 := by
  unfold at1
  rw [low_part]

/-- The table entry as rational numbers. -/
theorem table_rat {n : Int} : ∃ hi lo : W,
    hi = at1 ASIF_EXP2_HI (BitVec.ofInt 32 n &&& 63#32) ∧
    lo = at1 ASIF_EXP2_LO (BitVec.ofInt 32 n &&& 63#32) ∧ finite hi ∧ finite lo ∧
    (1 ≤ rv hi ∧ rv hi ≤ 2) ∧ Within (rv lo) (1/2^24) ∧
    Within (rv hi + rv lo - (entry (n%64).toNat : Rat)/2^100) (31/2^54) := by
  have j : (n%64).toNat < 64 := by omega
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [get_table, get_table]
  obtain ⟨f1, f2, h1, h2, l2, near⟩ := Exp2.table j
  generalize ASIF_EXP2_HI.getD (n%64).toNat 0 = hi at *
  generalize ASIF_EXP2_LO.getD (n%64).toNat 0 = lo at *
  generalize entry (n%64).toNat = E at *
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · have a := Rat.intCast_le_intCast.mpr h1
    have b := Rat.intCast_le_intCast.mpr h2
    push_cast at a b
    unfold rv
    constructor <;> grind
  · have := rv_bound l2
    rwa [show (2:Rat)^125/2^149 = 1/2^24 by decide +kernel] at this
  · have near := natAbs_rat near
    push_cast at near
    unfold rv
    unfold Within at *
    constructor <;> grind

/-- From the remainder on. -/
theorem power_of_rest {t : DF} {n : Int} (int : toInt (whole t.hi) = BitVec.ofInt 32 n)
    (bound : n.natAbs ≤ 2^15) (s1 : finite (get (rest t) 6)) (s2 : finite (get (rest t) 8))
    (s4 : Within (rv (get (rest t) 6)) (257/2^15)) (s5 : Within (rv (get (rest t) 8)) (1/2^30))
    {x d : Rat} (near : Within (x - n/64 - (rv (get (rest t) 6) + rv (get (rest t) 8))) d) :
    Power x d (power t) (scaleOf t) := by
  obtain ⟨hi, lo, e1, e2, f1, f2, ht, lt, entry⟩ := table_rat (n := n)
  have ek : scaleOf t = (BitVec.ofInt 32 n - (BitVec.ofInt 32 n &&& 63#32)).sshiftRight 6 := by
    unfold scaleOf; rw [int]
  unfold power registers
  rw [int, ← e1, ← e2, ek]
  clear e1 e2 ek int
  generalize get (rest t) 6 = rh at *
  generalize get (rest t) 8 = rl at *
  have tail : Pair (get (run program [rh, rl, hi, lo]) 87) (get (run program [rh, rl, hi, lo]) 89) ∧ _ :=
    tail_near s1 s4 s2 s5 f1 ht f2 lt
  generalize get (run program [rh, rl, hi, lo]) 87 = x at *
  generalize get (run program [rh, rl, hi, lo]) 89 = y at *
  refine ⟨tail.1, n, rv rh + rv rl, rv hi + rv lo, bound, high_part (by omega), near, ?_, entry, tail.2⟩
  unfold Within at *
  constructor <;> grind

/-- `2^t` for a normalized pair `t`. -/
theorem power_spec {t : DF} (p : Pair t.hi t.lo) (h : (val t.hi).natAbs ≤ 2^157) :
    Power (rv t.hi + rv t.lo) 0 (power t) (scaleOf t) := by
  obtain ⟨n, int, fq, vq, fit, small, bound⟩ := multiple p.hi h
  have low : (val t.lo).natAbs ≤ 2^133 := by have := p.ratio; omega
  have s : finite (get (rest t) 6) ∧ finite (get (rest t) 8) ∧
      val (get (rest t) 6) + val (get (rest t) 8) = val t.hi + val t.lo - n*2^143 ∧
      Within (rv (get (rest t) 6)) (257/2^15) ∧ Within (rv (get (rest t) 8)) (1/2^30) :=
    shift_spec p fq vq fit small h low
  refine power_of_rest int bound s.1 s.2.1 s.2.2.2.1 s.2.2.2.2 ?_
  have := congrArg (fun n : Int => (n:Rat)) s.2.2.1
  push_cast at this
  unfold rv
  constructor <;> grind

/-- `2^t` for tiny words, normalized or not. -/
theorem power_tiny {t : DF} (fh : finite t.hi) (fl : finite t.lo)
    (hh : Within (rv t.hi*unit) (2^104 : Nat)) (hl : Within (rv t.lo*unit) (2^104 : Nat)) :
    Power 0 (1/2^51) (power t) (scaleOf t) := by
  have up := unit_pos
  have c : ((2^104 : Nat) : Rat) = 2^93/2^149*unit := by decide +kernel
  have bh : (val t.hi).natAbs ≤ 2^93 := by
    apply bound_rv
    rw [c] at hh
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind
  obtain ⟨n, int, fq, vq, -, small, -⟩ := multiple fh (Nat.le_trans bh (by decide +kernel))
  have n0 : n = 0 := by omega
  subst n0
  have rq : rv (back t.hi) = 0 := by
    unfold rv
    rw [show val (back t.hi) = 0 by rw [show val (back t.hi) = _ from vq]; simp]
    decide +kernel
  have fq : finite (back t.hi) := fq
  have int : toInt (whole t.hi) = BitVec.ofInt 32 0 := int
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => rv t.hi*unit/2^104
    | 1 => rv t.lo*unit/2^104
    | _ => 0
  have c : ((2^104 : Nat) : Rat) = 2^104 := by decide +kernel
  rw [c] at hh hl
  have b : Bounded ρ₀ := by
    intro i
    match i with
    | 0 => simp only [ρ₀]; unfold Within at *; constructor <;> grind
    | 1 => simp only [ρ₀]; unfold Within at *; constructor <;> grind
    | i+2 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [t.hi, t.lo, back t.hi]) (2^90) shift _ b (by
      intro ρ _ agree
      have e0 : ρ 0 = rv t.hi*unit/2^104 := agree 0 (by simp)
      have e1 : ρ 1 = rv t.lo*unit/2^104 := agree 1 (by simp)
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fh, ?_⟩
        change Holds ρ ⟨[(2^104, 1)], [], 0⟩ (rv t.hi)
        simp only [Holds, poly, sum, m0, e0]
        push_cast
        exact within_of_eq (by grind) 0
      | 1 =>
        refine ⟨fl, ?_⟩
        change Holds ρ ⟨[(2^104, 64)], [], 0⟩ (rv t.lo)
        simp only [Holds, poly, sum, m1, e1]
        push_cast
        exact within_of_eq (by grind) 0
      | 2 =>
        refine ⟨fq, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv (back t.hi))
        rw [rq]
        exact within_of_eq (by simp only [poly, sum]; grind) 0
      | i+3 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) shift_small
  have g6 := f.2 6
  have g8 := f.2 8
  change finite (get (rest t) 6) ∧ _ at g6
  change finite (get (rest t) 8) ∧ _ at g8
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at last
  have h6 := (size_sound bρ g6.2).mono (Rat.natCast_le_natCast.mpr last.1)
  have h8 := (size_sound bρ g8.2).mono (Rat.natCast_le_natCast.mpr last.2)
  change Within (rv (get (rest t) 6)*unit) _ at h6
  change Within (rv (get (rest t) 8)*unit) _ at h8
  rw [show ((2^108 : Nat) : Rat) = 1/2^52*unit by decide +kernel] at h6 h8
  have cut {x : Rat} (h : Within (x*unit) (1/2^52*unit)) : Within x (1/2^52) :=
    ⟨Rat.le_of_mul_le_mul_right (by have := h.1; grind) up, Rat.le_of_mul_le_mul_right h.2 up⟩
  have h6 := cut h6
  have h8 := cut h8
  refine power_of_rest int (by decide) g6.1 g8.1 (h6.mono (by decide +kernel))
    (h8.mono (by decide +kernel)) ?_
  unfold Within at *
  constructor <;> grind

/-- What callers may assume: finite words, the low one at most `2^-24` of the high one (every
normalized pair, every `(x, 0)`), and `|arg.hi| ≤ 2^e` for some `e ≤ 7`. -/
structure Valid (a : DF) (e : Nat) : Prop where
  hi : finite a.hi
  lo : finite a.lo
  ratio : 2^24*(val a.lo).natAbs ≤ (val a.hi).natAbs
  top : e ≤ 7
  size : (val a.hi).natAbs ≤ 2^(149+e)

/-- The argument `(x, 0)`. -/
theorem Valid.word {x : W} {e : Nat} (fx : finite x) (top : e ≤ 7)
    (size : (val x).natAbs ≤ 2^(149+e)) : Valid ⟨x, 0#32⟩ e := by
  have z : val (0#32 : W) = 0 := by decide +kernel
  have f : finite (0#32 : W) := by unfold finite; decide
  exact ⟨fx, f, by rw [z]; simp, top, size⟩

/-- A normalized pair. -/
theorem Valid.of_pair {a : DF} {e : Nat} (p : Pair a.hi a.lo) (top : e ≤ 7)
    (size : (val a.hi).natAbs ≤ 2^(149+e)) : Valid a e :=
  ⟨p.hi, p.lo, p.ratio, top, size⟩

/-- The product `t` with `1/ln 2`, for arguments that are not tiny. -/
theorem product_spec {a : DF} {e : Nat} (v : Valid a e) (big : 2^89 < (val a.hi).natAbs) :
    Pair (product a).hi (product a).lo ∧ (val (product a).hi).natAbs ≤ 2^157 ∧
      Within (rv (product a).hi + rv (product a).lo - (rv a.hi + rv a.lo)*((rate:Rat)/2^100))
        (7*2^e/2^48) := by
  obtain ⟨fa, fb, ratio, top, size⟩ := v
  -- The binade of `a.hi`, in units of `2^-160`.
  have ne : (val a.hi).natAbs - 1 ≠ 0 := by omega
  have l1 := Nat.log2_self_le ne
  have l2 : (val a.hi).natAbs - 1 < _ := Nat.lt_log2_self
  generalize ((val a.hi).natAbs - 1).log2 = L at *
  have L1 : 89 ≤ L := by
    have := Nat.lt_of_le_of_lt (show 2^89 ≤ (val a.hi).natAbs - 1 by omega) l2
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp this
    omega
  have L2 : L < 149+e := by
    refine (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt l1 ?_)
    omega
  have ok := List.all_eq_true.mp products (L-88) (List.mem_range.mpr (by omega))
  rw [show 100+(L-88) = L+12 by omega, productOk, Bool.and_eq_true] at ok
  have p1 : (2:Int)^(L+12-1) = ((2^L : Nat) : Int)*2^11 := by
    rw [show L+12-1 = L+11 by omega, Int.pow_add]; push_cast; rfl
  have p2 : (2:Int)^(L+12) = ((2^(L+1) : Nat) : Int)*2^11 := by
    rw [show L+12 = L+1+11 by omega, Int.pow_add]; push_cast; rfl
  have r : Pair (product a).hi (product a).lo ∧ Within (rv (product a).hi*unit) ((2^(L+12+1) : Nat) : Rat) ∧
      Within ((rv (product a).hi + rv (product a).lo - (rv a.hi + rv a.lo)*((rate : Rat)/2^100))*unit)
        ((7*2^(L+12-48) : Nat) : Rat) := by
    by_cases s : val a.hi < 0
    · exact product_signed true fa fb ratio (by omega) ok.2
        (by rw [p1, Bool.cond_true]; omega) (by rw [p2, Bool.cond_true]; omega)
    · exact product_signed false fa fb ratio (by omega) ok.1
        (by rw [p1, Bool.cond_false]; omega) (by rw [p2, Bool.cond_false]; omega)
  have up := unit_pos
  refine ⟨r.1, ?_, ?_⟩
  · apply bound_rv
    have h := r.2.1.mono (Rat.natCast_le_natCast.mpr
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show L+12+1 ≤ 168 by omega)))
    rw [show ((2^168 : Nat) : Rat) = 2^157/2^149*unit by decide +kernel] at h
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind
  · have h := r.2.2.mono (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left 7
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show L+12-48 ≤ e+112 by omega))))
    have c : ((7*2^(e+112) : Nat) : Rat) = 7*2^e/2^48*unit := by
      rw [Nat.pow_add]; push_cast; unfold unit; grind
    rw [c] at h
    generalize (7*2^e/2^48 : Rat) = g at *
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

/-- The product for tiny arguments. -/
theorem product_tiny {a : DF} (fa : finite a.hi) (fb : finite a.lo)
    (ha : (val a.hi).natAbs ≤ 2^89) (hb : (val a.lo).natAbs ≤ 2^89) :
    finite (product a).hi ∧ finite (product a).lo ∧
      Within (rv (product a).hi*unit) (2^104 : Nat) ∧ Within (rv (product a).lo*unit) (2^104 : Nat) := by
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => rv a.hi*unit/2^100
    | 1 => rv a.lo*unit/2^100
    | _ => 0
  have ha := rv_bound ha
  have hb := rv_bound hb
  have c : (2^89/2^149 : Rat)*unit = 2^100 := by decide +kernel
  have up := unit_pos
  have b : Bounded ρ₀ := by
    intro i
    match i with
    | 0 => simp only [ρ₀]; unfold Within unit at *; constructor <;> grind
    | 1 => simp only [ρ₀]; unfold Within unit at *; constructor <;> grind
    | i+2 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [a.hi, a.lo]) (2^90) reduction _ b (by
      intro ρ _ agree
      have e0 : ρ 0 = rv a.hi*unit/2^100 := agree 0 (by simp)
      have e1 : ρ 1 = rv a.lo*unit/2^100 := agree 1 (by simp)
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fa, ?_⟩
        change Holds ρ ⟨[(2^100, 1)], [], 0⟩ (rv a.hi)
        simp only [Holds, poly, sum, m0, e0]
        push_cast
        exact within_of_eq (by grind) 0
      | 1 =>
        refine ⟨fb, ?_⟩
        change Holds ρ ⟨[(2^100, 64)], [], 0⟩ (rv a.lo)
        simp only [Holds, poly, sum, m1, e1]
        push_cast
        exact within_of_eq (by grind) 0
      | i+2 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) product_small
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at last
  exact ⟨(f.2 9).1, (f.2 11).1, (size_sound bρ (f.2 9).2).mono (Rat.natCast_le_natCast.mpr last.1),
    (size_sound bρ (f.2 11).2).mono (Rat.natCast_le_natCast.mpr last.2)⟩

/-- **The core on words.** The result is a normalized pair for `2^x` with `x` within `7*2^e/2^48`
of `(arg.hi + arg.lo)/ln 2`, and the exponent is exact. -/
theorem core_words {a : DF} {e : Nat} (v : Valid a e) :
    Power ((rv a.hi + rv a.lo)*((rate:Rat)/2^100)) (7*2^e/2^48)
      (asif_exp_df_scaled a).1 (asif_exp_df_scaled a).2 := by
  rw [core_eq]
  by_cases big : 2^89 < (val a.hi).natAbs
  · obtain ⟨p, top, near⟩ := product_spec v big
    obtain ⟨pair, n, r, T, h1, h2, h3, h4⟩ := power_spec p top
    refine ⟨pair, n, r, T, h1, h2, ?_, h4⟩
    generalize (7*2^e/2^48 : Rat) = g at *
    unfold Within at *
    constructor <;> grind
  · have low : (val a.lo).natAbs ≤ 2^89 := by have := v.ratio; omega
    obtain ⟨f1, f2, h1, h2⟩ := product_tiny v.hi v.lo (by omega) low
    obtain ⟨pair, n, r, T, h1, h2, h3, h4⟩ := power_tiny f1 f2 h1 h2
    refine ⟨pair, n, r, T, h1, h2, ?_, h4⟩
    have ba := rv_bound (show (val a.hi).natAbs ≤ 2^89 by omega)
    have bb := rv_bound low
    have c : (2^89/2^149 : Rat) = 1/2^60 := by decide +kernel
    rw [c] at ba bb
    have big : (7/2^48 : Rat) ≤ 7*2^e/2^48 := by
      have : ((1:Nat):Rat) ≤ ((2^e : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.pow_pos (by decide))
      push_cast at this
      generalize (2:Rat)^e = E at *
      grind
    have bq : Within ((rate:Rat)/2^100) 2 := by constructor <;> decide +kernel
    generalize (7*2^e/2^48 : Rat) = g at *
    generalize (rate:Rat)/2^100 = q at *
    have s : Within ((rv a.hi + rv a.lo)*q) ((1/2^60+1/2^60)*2) := (ba.add bb).mul bq
    unfold Within at *
    constructor <;> grind

end AsIf.Exp
