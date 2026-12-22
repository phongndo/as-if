import AsIf.MathCore.Exp2Agree

/-!
The core of `exp2f` and its scaling step, for every input whose reduced argument is not in the
table of hard cases.
-/

namespace AsIf.Exp2
open Poly Program MathCore EFT EFT.Lane Real32 Model

/-- A large word is a multiple of a large power of two. -/
theorem grain {x : W} (fx : finite x) {e : Nat} (h : 2^(e+23) ≤ (val x).natAbs) :
    2^e ∣ (val x).natAbs := by
  obtain ⟨m, s, eq, hm, -, -⟩ := mantissa fx
  rw [eq] at h ⊢
  have : e ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have a := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (n := s) (show 0 < 2 by decide))
    have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s+1+23 ≤ e+23 by omega)
    rw [Nat.pow_add, Nat.pow_succ] at b
    omega
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 this) m

theorem dvd_rest {a b n : Int} {d N : Nat} (h : d ∣ a.natAbs) (hN : d ∣ N) (e : b = a - n*(N:Int)) :
    d ∣ b.natAbs := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs] at h ⊢
  rw [e]
  exact Int.dvd_sub h (Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hN))

/-- The numbers of `2^-7` between 0 and any input in the cell, and the grid for that size. -/
def room (j : Nat) (neg : Bool) : Nat := min (2*j - neg.toNat) (2*(64-j) - (!neg).toNat)
def grid (j : Nat) (neg : Bool) : Nat := 30 - (room j neg).log2

theorem cell_runs : ((List.range 64).all fun j => [false, true].all fun neg => j == 0 ||
    (cells.any fun u => u.j == j && u.neg == neg && u.g == grid j neg && u.m0 == 0 &&
      decide (2^(grid j neg - 7) < u.blocks*2^15)) &&
    decide (room j neg ≠ 0 ∧ (room j neg).log2 ≤ 5)) = true := by decide +kernel

theorem binade_runs : ((List.range 18).all fun i => [false, true].all fun neg =>
    binades.any fun u => u.j == 0 && u.neg == neg && u.g == 31+i && u.m0 == 2^23 &&
      u.blocks == 257) = true := by decide +kernel

theorem cell_run {j : Nat} (h0 : j ≠ 0) (h : j < 64) (neg : Bool) :
    (∃ u ∈ cells, u.j = j ∧ u.neg = neg ∧ u.g = grid j neg ∧ u.m0 = 0 ∧
      2^(grid j neg - 7) < u.blocks*2^15) ∧ room j neg ≠ 0 ∧ (room j neg).log2 ≤ 5 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp cell_runs j (List.mem_range.mpr h)) neg
    (by cases neg <;> decide)
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
    h0, false_or] at this
  obtain ⟨⟨u, m, ⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, r⟩ := this
  exact ⟨⟨u, m, a, b, c, d, e⟩, r⟩

theorem binade_run {g : Nat} (lo : 31 ≤ g) (hi : g ≤ 48) (neg : Bool) :
    ∃ u ∈ binades, u.j = 0 ∧ u.neg = neg ∧ u.g = g ∧ u.m0 = 2^23 ∧ u.blocks = 257 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp binade_runs (g-31)
    (List.mem_range.mpr (by omega))) neg (by cases neg <;> decide)
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at this
  obtain ⟨u, m, ⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := this
  exact ⟨u, m, a, b, by omega, d, e⟩

/-! The size of the polynomial. -/

theorem entry_sizes : ((List.range 64).all fun j => decide (2^100 ≤ entry j) && (j == 0 ||
    decide (128*2^100 ≤ 127*entry j)) && decide (129*entry j ≤ 256*2^100)) = true := by
  decide +kernel

theorem entry_size {j : Nat} (h : j < 64) :
    2^100 ≤ entry j ∧ (j ≠ 0 → 128*2^100 ≤ 127*entry j) ∧ 129*entry j ≤ 256*2^100 := by
  have := List.all_eq_true.mp entry_sizes j (List.mem_range.mpr h)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, fun n => this.1.2.resolve_left n, this.2⟩

/-- The slope of the series lies between 0 and 1. -/
theorem slope {x : Rat} (h : Within x (1/2^7)) :
    ∃ y, series coeffs x = 1 + x*y ∧ 0 ≤ y ∧ y ≤ 1 := by
  refine ⟨series coeffs.tail x, by simp only [coeffs, List.tail, series]; congr 1; decide +kernel, ?_⟩
  have t := h.mul (series_bound h (coeffs.tail.tail) (by decide))
  have e : series coeffs.tail x = 878668439483319573618263538048/2^100 +
      x*series coeffs.tail.tail x := rfl
  rw [e]
  generalize x*series coeffs.tail.tail x = z at *
  unfold Within at t
  constructor <;> grind

theorem line_size {j : Nat} (hj : j < 64) {neg : Bool} {g m : Nat} (hm : 128*m ≤ 2^g) :
    let P := eval (line j neg g) m
    let U := ((2^(200+8*g) : Nat) : Int)
    127*U ≤ 128*P ∧ P ≤ 2*U ∧ (j ≠ 0 ∨ neg = false → U ≤ P) ∧ (j = 0 → neg = true → P ≤ U) := by
  obtain ⟨x, hx⟩ : ∃ x : Rat, x*2^g = signed neg m :=
    ⟨signed neg m / 2^g, by have := pow_two_pos g; grind⟩
  have G := pow_two_pos g
  have m0 : (0:Rat) ≤ m := by exact_mod_cast Nat.zero_le m
  have m1 : (128:Rat)*m ≤ 2^g := by exact_mod_cast hm
  have hs : (signed neg m : Rat) = if neg then -(m:Rat) else m := by
    unfold signed; cases neg <;> simp [Rat.intCast_natCast]
  rw [hs] at hx
  -- `x` as a multiple of the unit.
  have cmp {a b : Rat} (h : a*2^g ≤ b*2^g) : a ≤ b := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_lt_mul_of_pos_right lt G
    grind
  have w : Within x (1/2^7) := by
    constructor <;> apply cmp <;> cases neg <;> simp at hx <;> grind
  have sg : (neg = false → 0 ≤ x) ∧ (neg = true → x ≤ 0) := by
    constructor <;> intro n <;> apply cmp <;> simp [n] at hx <;> grind
  obtain ⟨y, sy, y0, y1⟩ := slope w
  have ev := eval_line j neg g m (x := x) (by rw [hx, hs])
  rw [sy] at ev
  have U := pow_two_pos (200+8*g)
  obtain ⟨e0, e1, e2⟩ := entry_size hj
  have e0 : (2:Rat)^100 ≤ entry j := by exact_mod_cast e0
  have e1 : j ≠ 0 → 128*(2:Rat)^100 ≤ 127*entry j := fun h => by exact_mod_cast e1 h
  have e2 : 129*(entry j : Rat) ≤ 256*2^100 := by exact_mod_cast e2
  -- The factor of the unit is between these bounds.
  have xy : Within (x*y) (1/2^7) := by
    have a := Rat.mul_nonneg (show 0 ≤ x + 1/2^7 by unfold Within at w; grind) y0
    have b := Rat.mul_nonneg (show 0 ≤ 1/2^7 - x by unfold Within at w; grind) y0
    unfold Within
    constructor <;> grind
  have xp : 0 ≤ x → 0 ≤ x*y := fun h => Rat.mul_nonneg h y0
  have xn : x ≤ 0 → x*y ≤ 0 := fun h => by
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) y0
    grind
  generalize x*y = t at *
  generalize hE : (entry j : Rat)/2^100 = E at *
  have E0 : 1 ≤ E := by grind
  have E1 : j ≠ 0 → 128 ≤ 127*E := fun h => by have := e1 h; grind
  have E2 : 129*E ≤ 256 := by grind
  have E3 : j = 0 → E = 1 := fun h => by
    subst h; rw [← hE]; decide +kernel
  have f1 : 127 ≤ 128*(E*(1+t)) := by
    have := Rat.mul_nonneg (show 0 ≤ E-1 by grind) (show 0 ≤ 1+t by unfold Within at xy; grind)
    unfold Within at xy; grind
  have f2 : E*(1+t) ≤ 2 := by
    have := Rat.mul_nonneg (show 0 ≤ E by grind) (show 0 ≤ 1/2^7-t by unfold Within at xy; grind)
    grind
  have f3 : j ≠ 0 ∨ neg = false → 1 ≤ E*(1+t) := by
    intro h
    by_cases n : neg = false
    · have := Rat.mul_nonneg (show 0 ≤ E by grind) (xp (sg.1 n))
      grind
    · have jn := h.resolve_right n
      have := E1 jn
      have := Rat.mul_nonneg (show 0 ≤ E by grind) (show 0 ≤ t+1/2^7 by unfold Within at xy; grind)
      grind
  have f4 : j = 0 → neg = true → E*(1+t) ≤ 1 := by
    intro h n
    rw [E3 h]
    have := xn (sg.2 n)
    grind
  dsimp only
  generalize E*(1+t) = f at *
  generalize eval (line j neg g) m = P at *
  generalize hu : 2^(200+8*g) = u
  have hu : (2:Rat)^(200+8*g) = (u:Rat) := by rw [← hu]; push_cast; rfl
  rw [hu] at ev U
  have back {a b : Int} (h : (a:Rat) ≤ b) : a ≤ b := by exact_mod_cast h
  have scale {a b : Rat} (h : a ≤ b) : u*a ≤ u*b := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt U)
  refine ⟨?_, ?_, fun h => ?_, fun h n => ?_⟩ <;> apply back <;> push_cast <;> rw [ev]
  · have := scale f1; grind
  · have := scale f2; grind
  · have := scale (f3 h); grind
  · have := scale (f4 h n); grind

/-- A sum close to the polynomial is close to 1. -/
theorem size_of_near {V P : Int} {g : Nat}
    (near : (V*((2^(51+8*g) : Nat) : Int) - P).natAbs + 2^(120+8*g) < margin g)
    (z1 : 127*((2^(200+8*g) : Nat) : Int) ≤ 128*P) (z2 : P ≤ 2*((2^(200+8*g) : Nat) : Int)) :
    2^147 < V ∧ V < 2^151 := by
  have hG : 0 < 2^(8*g) := Nat.pow_pos (by decide)
  unfold margin at near
  rw [Nat.pow_add 2 51, Nat.pow_add 2 120, Nat.pow_add 2 152] at near
  rw [Nat.pow_add] at z1 z2
  generalize 2^(8*g) = G at *
  have e : V*((2^51*G : Nat) : Int) = 2^51*(V*(G:Int)) := by
    rw [Int.natCast_mul, Int.mul_left_comm]; rfl
  rw [e] at near
  have cancel {a b : Int} (h : a*G < b*G) : a < b := Int.lt_of_mul_lt_mul_right h (by omega)
  constructor <;> apply cancel <;> omega

/-- The side conditions of `right_normal`. -/
theorem normal_sides {V P : Int} {g a : Nat} (near : (V - P).natAbs + 2^(120+8*g) < margin g)
    (z1 : 127*((2^(200+8*g) : Nat) : Int) ≤ 128*P) (z2 : P ≤ 2*((2^(200+8*g) : Nat) : Int))
    (h : (a = 24 ∧ ((2^(200+8*g) : Nat) : Int) ≤ P) ∨ (a = 25 ∧ P ≤ ((2^(200+8*g) : Nat) : Int))) :
    (2^25-1)*((2^(200+8*g-a) : Nat) : Int) + 2*((2^(120+8*g) : Nat) : Int) < 2*P ∧
    (2^25-1)*((2^(200+8*g-a) : Nat) : Int) < 2*V ∧
    P < (2^25+1)*((2^(200+8*g-a) : Nat) : Int) := by
  have hG : 0 < 2^(8*g) := Nat.pow_pos (by decide)
  unfold margin at near
  rw [Nat.pow_add 2 120, Nat.pow_add 2 152] at near
  rw [Nat.pow_add 2 200] at z1 z2 h
  rw [Nat.pow_add 2 120]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [show 200+8*g-24 = 176+8*g by omega, Nat.pow_add 2 176]
    generalize 2^(8*g) = G at *
    omega
  · rw [show 200+8*g-25 = 175+8*g by omega, Nat.pow_add 2 175]
    generalize 2^(8*g) = G at *
    omega

/-- The scaled result for a reduced argument in cell `j`. -/
abbrev scaled (r : W) (j : Nat) (k : W) : W :=
  asif_mc_scale_df_pow2 ⟨get (regs r j) 83, get (regs r j) 85⟩ k

/-- The scaling step, once the polynomial and the unrounded result are known to be close. -/
theorem finish {j : Nat} (hj : j < 64) {r k : W} {K : Int} (fr : finite r)
    (small : 2*(val r).natAbs ≤ 2^143) (hk : k.toInt = K) (k1 : -200 ≤ K) (k2 : K ≤ 200)
    {neg : Bool} {g m : Nat} (hg : g ≤ 149) (hm : 128*m ≤ 2^g)
    (e : val r = signed neg (m*2^(149-g))) :
    ∃ v : Nat, total (regs r j) g = ((v*2^(51+8*g) : Nat) : Int) ∧
      (scaled r j k).toNat = Grid.round F (2^(-K).toNat) (v*2^K.toNat) ∧
      (((v*2^(51+8*g) : Nat) : Int) - eval (line j neg g) m).natAbs + 2^(120+8*g) < margin g := by
  obtain ⟨fh, fl, sum, near⟩ := near_line hj fr small hg e
  obtain ⟨z1, z2, -, -⟩ := line_size (neg := neg) hj hm
  generalize eval (line j neg g) m = P at *
  unfold total at near ⊢
  unfold scaled
  generalize get (regs r j) 83 = h at *
  generalize get (regs r j) 85 = l at *
  obtain ⟨v1, v2⟩ := size_of_near near z1 z2
  have ab : ((val h + val l).natAbs : Int) = val h + val l := by omega
  refine ⟨(val h + val l).natAbs, ?_, ?_, ?_⟩
  · rw [Int.natCast_mul, ab]
  · exact scale_near fh fl sum (by omega) (by omega) (by omega) (by omega) (by omega)
  · rwa [Int.natCast_mul, ab]

theorem run_right {u : Run} (hu : u ∈ cells ++ binades) (hj : u.j < 64) {r k : W} {K : Int}
    (fr : finite r) (small : 2*(val r).natAbs ≤ 2^143) (hk : k.toInt = K) (k1 : -200 ≤ K)
    (k2 : K ≤ 200) {n : Nat} (hn : n < u.blocks*2^15) (hg : u.g ≤ 149)
    (hm : 128*(u.m0+n) ≤ 2^u.g) (e : val r = signed u.neg ((u.m0+n)*2^(149-u.g)))
    (soft : hardPairs.contains (u.j, r) = false)
    (normal : -126 ≤ K ∧ (u.j = 0 → u.neg = true → -125 ≤ K)) :
    Right (eval (line u.j u.neg u.g) (u.m0+n : Nat)) u.g K.toNat (-K).toNat (scaled r u.j k) := by
  obtain ⟨v, tot, y, near⟩ := finish hj fr small hk k1 k2 hg hm e
  have agree := fun z hz => agree_run hu hj hg hn fr small e soft (z := z) hz
  obtain ⟨z1, z2, z3, z4⟩ := line_size (neg := u.neg) hj hm
  rw [tot] at agree
  have a : (half u = 24 ∧ (u.j ≠ 0 ∨ u.neg = false)) ∨ (half u = 25 ∧ u.j = 0 ∧ u.neg = true) := by
    unfold half
    by_cases h : u.j = 0 <;> cases n : u.neg <;> simp [h]
  obtain ⟨s1, s2, s3⟩ := normal_sides (a := half u) near z1 z2 (by
    rcases a with ⟨a, h⟩ | ⟨a, h, n⟩
    · exact .inl ⟨a, z3 h⟩
    · exact .inr ⟨a, z4 h n⟩)
  refine right_normal y (by omega) ?_ agree s1 s2 s3
  rcases a with ⟨a, h⟩ | ⟨a, h, n⟩
  · omega
  · have := normal.2 h n
    omega

theorem low_right {j : Nat} (hj : j < 64) {r k : W} {K : Int} (fr : finite r)
    (small : 2*(val r).natAbs ≤ 2^143) (hk : k.toInt = K) (k1 : -200 ≤ K) {neg : Bool} {m : Nat}
    (hm : m ≤ 2^10) (pos : j = 0 → m ≠ 0) (e : val r = signed neg (m*2^132))
    (low : K ≤ -127 ∨ (K = -126 ∧ j = 0 ∧ neg = true)) :
    Right (eval (line j neg 17) m) 17 K.toNat (-K).toNat (scaled r j k) := by
  obtain ⟨v, tot, y, near⟩ := finish (neg := neg) (g := 17) hj fr small hk k1 (by omega) (by decide)
    (show 128*m ≤ 2^17 by omega) e
  have agree := agree_low hj hm pos fr small e
  dsimp only at agree
  rw [tot] at agree
  have a : (half (lowRun j neg) = 24 ∧ (j ≠ 0 ∨ neg = false)) ∨
      (half (lowRun j neg) = 25 ∧ j = 0 ∧ neg = true) := by
    unfold half lowRun
    by_cases h : j = 0 <;> cases n : neg <;> simp [h]
  refine right_low (a := half (lowRun j neg)) y (by omega) ?_ ?_
  · rcases a with ⟨a, h⟩ | ⟨a, h, n⟩
    · rcases low with l | ⟨-, h1, h2⟩
      · omega
      · simp [h1, h2] at h
    · omega
  · intro z
    dsimp only
    rw [show 201+8*17-half (lowRun j neg) = 337-half (lowRun j neg) by omega,
      show 120+8*17 = 256 by decide]
    exact agree z

/-- **The core of `exp2f` and its scaling step.** The result is the word that all comparisons of
midpoints with the polynomial select, and the polynomial is not close to any midpoint. -/
theorem core_right {x r k : W} {n : Int} (fx : finite x) (red : Reduced x n r)
    (big : 2^124 ≤ (val x).natAbs) (lo : -150*2^149 < val x) (hi : val x < 128*2^149)
    (frac : val x % 2^149 ≠ 0) (soft : hardPairs.contains ((n%64).toNat, r) = false)
    (hk : k.toInt = n/64) :
    ∃ neg g m, g ≤ 149 ∧ 128*m ≤ 2^g ∧ val r = signed neg (m*2^(149-g)) ∧
      Right (eval (line (n%64).toNat neg g) m) g (n/64).toNat (-(n/64)).toNat
        (scaled r (n%64).toNat k) := by
  obtain ⟨-, fr, rest, small, -⟩ := red
  have split := Int.mul_ediv_add_emod n 64
  have j0 := Int.emod_nonneg n (show (64:Int) ≠ 0 by decide)
  have j1 := Int.emod_lt_of_pos n (show (0:Int) < 64 by decide)
  generalize hj : (n%64).toNat = j at *
  generalize n/64 = K at *
  have ej : n % 64 = j := by omega
  rw [ej] at split j0 j1
  have j64 : j < 64 := by omega
  clear j0 j1 ej hj
  have k1 : -200 ≤ K := by omega
  have k2 : K ≤ 200 := by omega
  obtain ⟨neg, sr, s1, s2⟩ : ∃ neg : Bool, val r = signed neg (val r).natAbs ∧
      (neg = true → val r < 0) ∧ (neg = false → 0 ≤ val r) := by
    refine ⟨decide (val r < 0), ?_, by simp, by simp⟩
    unfold signed
    by_cases h : val r < 0
    · simp [h]; omega
    · simp [h]; omega
  have zero : j = 0 → (val r).natAbs ≠ 0 := by
    intro h z
    subst h
    omega
  by_cases low : K ≤ -127 ∨ (K = -126 ∧ j = 0 ∧ neg = true)
  · have large : 2^(132+23) ≤ (val x).natAbs := by
      rcases low with l | ⟨l, h, n⟩
      · omega
      · have := s1 n; omega
    have d := grain fx large
    have d : 2^132 ∣ (val r).natAbs := by omega
    obtain ⟨m, hm⟩ := d
    rw [Nat.mul_comm] at hm
    rw [hm] at sr zero
    refine ⟨neg, 17, m, by decide, by omega, sr, ?_⟩
    exact low_right j64 fr small hk k1 (by omega) (fun h z => zero h (by simp [z])) sr low
  have normal : -126 ≤ K ∧ (j = 0 → neg = true → -125 ≤ K) := by
    constructor
    · omega
    · intro h n
      by_cases e : K = -126
      · exact absurd (.inr ⟨e, h, n⟩) low
      · omega
  by_cases h0 : j = 0
  · -- Around 0, use the significand of the reduced argument.
    subst h0
    have nz := zero rfl
    have size : 2^124 ≤ (val r).natAbs := by
      by_cases z : K = 0
      · omega
      · have := grain (e := 125) fx (by omega)
        omega
    obtain ⟨M, s, eq, m24, m23, -⟩ := mantissa fr
    have small' := small
    rw [eq] at sr small size nz
    have s101 : 101 ≤ s := by
      apply Nat.le_of_not_lt
      intro lt
      have := Nat.mul_le_mul (show M ≤ 2^24-1 by omega)
        (Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ 100 by omega))
      omega
    have m23 : 2^23 ≤ M := by omega
    have s119 : s ≤ 119 := by
      apply Nat.le_of_not_lt
      intro lt
      have := Nat.mul_le_mul m23 (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 120 ≤ s by omega))
      omega
    by_cases top : s = 119
    · subst top
      have M23 : M = 2^23 := by omega
      subst M23
      obtain ⟨u, mem, uj, un, ug, um, ub⟩ := binade_run (g := 31) (by decide) (by decide) neg
      have := run_right (u := u) (n := 2^23) (r := r) (k := k) (K := K) (List.mem_append_right _ mem)
        (by omega) fr small' hk k1 k2 (by omega) (by omega) (by rw [um, ug]; decide)
        (by rw [um, un, ug, sr]) (by rw [uj]; exact soft) (by rw [uj, un]; exact normal)
      rw [uj, un, ug, um] at this
      exact ⟨neg, 31, 2^23+2^23, by decide, by decide, by rw [sr], this⟩
    · obtain ⟨u, mem, uj, un, ug, um, ub⟩ := binade_run (g := 149-s) (by omega) (by omega) neg
      have hm : 128*M ≤ 2^(149-s) := by
        have : 128*M*2^s ≤ 2^(149-s)*2^s := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega), Nat.mul_assoc]; omega
        exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos (by decide))
      have e : val r = signed neg ((2^23+(M-2^23))*2^(149-(149-s))) := by
        rw [sr, show 2^23+(M-2^23) = M by omega, show 149-(149-s) = s by omega]
      have := run_right (u := u) (n := M-2^23) (r := r) (k := k) (K := K)
        (List.mem_append_right _ mem) (by omega) fr small' hk k1 k2 (by omega) (by omega)
        (by rw [um, ug]; omega) (by rw [um, un, ug]; exact e) (by rw [uj]; exact soft)
        (by rw [uj, un]; exact normal)
      rw [uj, un, ug, um] at this
      exact ⟨neg, 149-s, 2^23+(M-2^23), by omega, by omega, e, this⟩
  · -- Elsewhere, the size of `x` bounds the bits of the reduced argument.
    obtain ⟨⟨u, mem, uj, un, ug, um, ub⟩, r0, r5⟩ := cell_run h0 j64 neg
    have le := Nat.log2_self_le r0
    have size : room j neg*2^142 ≤ (val x).natAbs := by
      unfold room
      cases neg
      · have := s2 rfl
        simp only [Bool.toNat_false, Bool.not_false, Bool.toNat_true]
        rcases Int.lt_or_le K 0 with h | h <;> omega
      · have := s1 rfl
        simp only [Bool.toNat_false, Bool.not_true, Bool.toNat_true]
        rcases Int.lt_or_le K 0 with h | h <;> omega
    have hgrid : grid j neg = 30 - (room j neg).log2 := rfl
    rw [hgrid] at ug ub
    generalize (room j neg).log2 = l at *
    have d := grain (e := l+119) fx (by
      rw [show l+119+23 = l+142 from rfl, Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_right _ le) size)
    have d : 2^(l+119) ∣ (val r).natAbs :=
      dvd_rest d (Nat.pow_dvd_pow 2 (show l+119 ≤ 143 by omega)) (n := n) (by omega)
    obtain ⟨m, hm⟩ := d
    rw [Nat.mul_comm] at hm
    have top : 128*m ≤ 2^(30-l) := by
      have : 128*m*2^(l+119) ≤ 2^(30-l)*2^(l+119) := by
        rw [← Nat.pow_add, show 30-l+(l+119) = 149 by omega, Nat.mul_assoc, ← hm]; omega
      exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos (by decide))
    have e : val r = signed neg ((0+m)*2^(149-(30-l))) := by
      rw [sr, hm, Nat.zero_add, show 149-(30-l) = l+119 by omega]
    have fit : m < u.blocks*2^15 := by
      have : 2^(30-l) = 128*2^(30-l-7) := by
        rw [show (128:Nat) = 2^7 by decide, ← Nat.pow_add]; congr 1; omega
      omega
    have := run_right (u := u) (n := m) (r := r) (k := k) (K := K) (List.mem_append_left _ mem)
      (by omega) fr small hk k1 k2 fit (by omega) (by rw [um, ug]; omega)
      (by rw [um, un, ug]; exact e) (by rw [uj]; exact soft) (by rw [uj, un]; exact normal)
    rw [uj, un, ug, um] at this
    exact ⟨neg, 30-l, 0+m, by omega, by omega, e, this⟩

end AsIf.Exp2
