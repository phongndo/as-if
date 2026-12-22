import AsIf.MathCore.TanpiDiv
import AsIf.MathCore.TanpiFar

/-! The unrounded quotient is within the margin of the function of the tile. -/

namespace AsIf.Tanpi
open MathCore Stage Real32 Model Poly Sincos EFT.Lane Alg

set_option exponentiation.threshold 500

/-! ### Errors of a quotient, in integers -/

theorem mul_abs {x y A B : Int} (hx : -A ≤ x ∧ x ≤ A) (hy : -B ≤ y ∧ y ≤ B) :
    -(A*B) ≤ x*y ∧ x*y ≤ A*B := by
  have a : x.natAbs ≤ A.toNat := by omega
  have b : y.natAbs ≤ B.toNat := by omega
  have := Nat.mul_le_mul a b
  rw [← Int.natAbs_mul] at this
  have e : ((A.toNat*B.toNat : Nat) : Int) = A*B := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  omega

/-- `a` and `b` are close to `N` and `M`, `V` is close to `a/b*K`, and `P*G` to `N/M*K`. -/
theorem near_all {K κ N M a b V P Nb Mb G F Δ Y dn dm : Int} (κ0 : 0 ≤ κ) (K0 : 0 < K)
    (n0 : 0 ≤ dn) (m0 : 0 ≤ dm) (ha : -dn ≤ a-N ∧ a-N ≤ dn) (hb : -dm ≤ b-M ∧ b-M ≤ dm)
    (hN0 : 0 ≤ N) (hN : N ≤ Nb) (hM : Mb ≤ M) (hd : dm < Mb) (Y0 : 0 ≤ Y)
    (hY : (Nb+dn)*(K+κ) < Y*(Mb-dm)) (last : Y*dm + κ*(Nb+dn) + dn*K < (Δ-F-G)*Mb)
    (G0 : 0 ≤ G) (div : -(κ*(Nb+dn)) ≤ V*b - a*K ∧ V*b - a*K ≤ κ*(Nb+dn))
    (p1 : P*G*M ≤ N*K) (p2 : N*K < P*G*M + G*M) : -(Δ-F) < V - P*G ∧ V - P*G < Δ-F := by
  have hA : -(Nb+dn) ≤ a ∧ a ≤ Nb+dn := by omega
  have aK := mul_abs hA (show -K ≤ K ∧ K ≤ K by omega)
  have eA : (Nb+dn)*(K+κ) = (Nb+dn)*K + κ*(Nb+dn) := by grind
  have hV : -Y ≤ V ∧ V ≤ Y := by
    have b1 : Y*(Mb-dm) ≤ Y*b := Int.mul_le_mul_of_nonneg_left (by omega) Y0
    constructor
    · apply Int.not_lt.mp
      intro lt
      have := Int.mul_lt_mul_of_pos_right (show Y < -V by omega) (show 0 < b by omega)
      rw [Int.neg_mul] at this
      omega
    · apply Int.not_lt.mp
      intro lt
      have := Int.mul_lt_mul_of_pos_right lt (show 0 < b by omega)
      omega
  have e1 := mul_abs hV hb
  have e3 := mul_abs ha (show -K ≤ K ∧ K ≤ K by omega)
  have Mb0 : 0 < Mb := by omega
  have pos : 0 < Δ-F-G := by
    have a := Int.mul_nonneg Y0 m0
    have b := Int.mul_nonneg κ0 (show 0 ≤ Nb+dn by omega)
    have c := Int.mul_nonneg n0 (Int.le_of_lt K0)
    exact Int.pos_of_mul_pos_left (show 0 < (Δ-F-G)*Mb by omega) Mb0
  have up := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt pos)
  have GM := Int.mul_nonneg G0 (show 0 ≤ M by omega)
  have eD : (Δ-F-G)*M = (Δ-F)*M - G*M := by grind
  have key : (V - P*G)*M = -(V*(b-M)) + (V*b - a*K) + (a-N)*K + (N*K - P*G*M) := by grind
  constructor
  · apply Int.lt_of_mul_lt_mul_right (a := M) _ (by omega)
    rw [key, Int.neg_mul]
    omega
  · apply Int.lt_of_mul_lt_mul_right (a := M) _ (by omega)
    rw [key]
    omega

/-! ### The pairs -/

theorem low_of {h l : W} (fh : finite h) (fl : finite l) (n : fadd h l = h) :
    2^24*(val l).natAbs ≤ (val h).natAbs := by
  have r := rn_error (fadd_rn fh fl (by rw [n]; exact fh))
  rw [n] at r
  omega

/-- The division of pairs of moderate size, in integers. -/
theorem div_int {a b : DF} (f1 : finite a.hi) (f2 : finite a.lo) (f3 : finite b.hi)
    (f4 : finite b.lo) (la : 2^24*(val a.lo).natAbs ≤ (val a.hi).natAbs)
    (lb : 2^24*(val b.lo).natAbs ≤ (val b.hi).natAbs)
    (a0 : 2^111 ≤ (val a.hi + val a.lo).natAbs) (a1 : (val a.hi + val a.lo).natAbs ≤ 2^151)
    (b0 : 2^111 ≤ (val b.hi + val b.lo).natAbs) (b1 : (val b.hi + val b.lo).natAbs ≤ 2^151) :
    let r := asif_df_div a b
    finite r.hi ∧ finite r.lo ∧
      ((val r.hi + val r.lo)*(val b.hi + val b.lo) - (val a.hi + val a.lo)*2^149).natAbs ≤
        17*2^101*(val a.hi + val a.lo).natAbs := by
  have c {a b : Int} (h : a ≤ b) : (a:Rat) ≤ b := Rat.intCast_le_intCast.mpr h
  have k1 : ((2^110:Int) : Rat) = 2^110 := by decide +kernel
  have k2 : ((2^152:Int) : Rat) = 2^152 := by decide +kernel
  have k3 : ((2^149:Int) : Rat) = 2^149 := by decide +kernel
  have k4 : ((2^105:Int) : Rat) = 2^105 := by decide +kernel
  -- The magnitude of the numerator.
  have ax : ∃ A : Int, (val a.hi).natAbs = A ∧ (rv a.hi = (A:Rat)/2^149 ∨ rv a.hi = -((A:Rat)/2^149)) := by
    unfold rv
    rcases Int.le_total 0 (val a.hi) with h | h
    · exact ⟨val a.hi, by omega, .inl rfl⟩
    · exact ⟨-val a.hi, by omega, .inr (by rw [Rat.intCast_neg]; grind)⟩
  obtain ⟨A, hA, sA⟩ := ax
  have A0 := c (show 2^110 ≤ A by omega)
  have A1 := c (show A ≤ 2^152 by omega)
  have B1 := c (show val b.hi ≤ 2^152 by omega)
  have B2 := c (show -val b.hi ≤ 2^152 by omega)
  have away : 1/2^40 ≤ rv b.hi ∨ rv b.hi ≤ -(1/2^40) := by
    unfold rv
    rcases Int.le_total 0 (val b.hi) with h | h
    · have := c (show 2^110 ≤ val b.hi by omega)
      rw [k1] at this
      left; grind
    · have := c (show 2^110 ≤ -val b.hi by omega)
      rw [k1, Rat.intCast_neg] at this
      right; grind
  rw [k1] at A0
  rw [k2] at A1 B1 B2
  rw [Rat.intCast_neg] at B2
  have d := div_near f1 f2 f3 f4 la lb sA (by grind) (by grind)
    (by unfold rv Within; constructor <;> grind) away
  dsimp only at d ⊢
  generalize asif_df_div a b = r at *
  refine ⟨d.1, d.2.1, ?_⟩
  have d := d.2.2
  generalize hD : (val r.hi + val r.lo)*(val b.hi + val b.lo) - (val a.hi + val a.lo)*2^149 = D
  have e : (rv r.hi + rv r.lo)*(rv b.hi + rv b.lo) - (rv a.hi + rv a.lo) = (D:Rat)/2^298 := by
    rw [← hD, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_add,
      Rat.intCast_add, k3]
    unfold rv; grind
  rw [e] at d
  unfold Within at d
  have d1 : ((-(A*2^105) : Int) : Rat) ≤ D := by
    rw [Rat.intCast_neg, Rat.intCast_mul, k4]; grind
  have d2 : (D:Rat) ≤ ((A*2^105 : Int) : Rat) := by rw [Rat.intCast_mul, k4]; grind
  have d1 := Rat.intCast_le_intCast.mp d1
  have d2 := Rat.intCast_le_intCast.mp d2
  omega

/-! ### On a tile -/

/-- The quotient that `tanpif` adds up: `tan (π*t)`, or `-cot (π*t)`. -/
def tanOf (flip : Bool) (t : W) : DF :=
  let r := asif_mc_sincos_reduced (argOf false t)
  if flip then asif_df_div ⟨fneg r.2.hi, fneg r.2.lo⟩ r.1 else asif_df_div r.1 r.2

/-- The sign of the quotient for an input with sign `s`. -/
def signOf (flip : Bool) (s : Int) : Int := if flip then -s else s

/-- Its value without the sign, in units of `2^-t.unit`. -/
def sumOf (t : Tile) (s : Int) (x : W) : Int :=
  signOf t.flip s*(val (tanOf t.flip x).hi + val (tanOf t.flip x).lo)*((2^(51+24*t.g) : Nat) : Int)

/-- The checks of a tile that do not concern midpoints. -/
structure Good (t : Tile) : Prop where
  ins : t.inside = true
  topLow : 2^(t.unit-38) + (t.errTop:Int) ≤ t.top t.least
  botLow : 2^(t.unit-38) + (t.errBot:Int) ≤ t.bot t.most
  topHigh : t.top t.most + t.errTop ≤ 2^(t.unit+2)
  botHigh : t.bot t.least + t.errBot ≤ 2^(t.unit+2)
  small : Tile.small t.unit (2^(120+24*t.g+t.p)) (2^t.p) (t.margin*2^t.p) (t.top t.most) (t.bot t.most)
    t.errTop t.errBot = true
  low : ((2^25-1)*t.half + 2*t.margin + 4)*t.bot t.least ≤ 2*(t.top t.least*2^(t.unit-t.p))
  high : t.top t.most*2^(t.unit-t.p) < (2^25+1)*t.half*t.bot t.most
  waves : ∀ cos, Ranged (t.wave cos)

theorem ranged_of {u : Run} (c : u.rangeCheck = true) : Ranged u := by
  unfold Run.rangeCheck Run.shape at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := c
  refine ⟨fun s hs => ?_, fun s hs => ?_, e, f⟩
  · rcases hs with h | h <;> rw [h]
    · exact a
    · exact b
  · rcases hs with h | h <;> rw [h]
    · exact c
    · exact d

theorem good_of {t : Tile} (h : t.shape = true) (r : t.ranges = true) : Good t := by
  unfold Tile.shape at h
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ins, ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  simp only [Tile.ranges, Bool.and_eq_true] at r
  exact ⟨ins, a, b, c, d, e, f, g, fun cos => by cases cos; exact ranged_of r.1; exact ranged_of r.2⟩

/-- Two pairs with signs `α` and `β` that are close to a numerator and a denominator. -/
theorem quotient_near {a b : DF} {α β : Int} {t : Tile} {m : Nat} (g : Good t) (lo : t.m0 ≤ m)
    (hi : m < t.m1) (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1)
    (f1 : finite a.hi) (f2 : finite a.lo) (f3 : finite b.hi) (f4 : finite b.lo)
    (la : 2^24*(val a.lo).natAbs ≤ (val a.hi).natAbs)
    (lb : 2^24*(val b.lo).natAbs ≤ (val b.hi).natAbs)
    (na : (α*(val a.hi + val a.lo)*((2^(51+24*t.g) : Nat) : Int) - t.top m).natAbs ≤ t.errTop)
    (nb : (β*(val b.hi + val b.lo)*((2^(51+24*t.g) : Nat) : Int) - t.bot m).natAbs ≤ t.errBot) :
    let r := asif_df_div a b
    let V := α*β*(val r.hi + val r.lo)*((2^(51+24*t.g) : Nat) : Int)
    finite r.hi ∧ finite r.lo ∧ (V - t.target m*2^t.p).natAbs + 2^(120+24*t.g+t.p) <
      t.margin*2^t.p := by
  obtain ⟨g1, g2, -, m0, -, p100, -, -, -, -⟩ := Tile.inside_spec g.ins
  obtain ⟨t1, t2, b1, b2⟩ := Tile.mono g.ins lo hi
  have tl := g.topLow
  have bl := g.botLow
  have th := g.topHigh
  have bh := g.botHigh
  have sm := g.small
  have U : t.unit = 149 + (51+24*t.g) := by unfold Tile.unit; omega
  have S0 : (0:Int) < 2^(51+24*t.g) := Int.pow_pos (by decide)
  have cS : ((2^(51+24*t.g) : Nat) : Int) = 2^(51+24*t.g) := by push_cast; rfl
  have q1 : (2:Int)^(t.unit-38) = 2^111*2^(51+24*t.g) := by rw [← Int.pow_add]; congr 1; omega
  have q2 : (2:Int)^(t.unit+2) = 2^151*2^(51+24*t.g) := by rw [← Int.pow_add]; congr 1; omega
  have q3 : (2:Int)^t.unit = 2^149*2^(51+24*t.g) := by rw [← Int.pow_add]; congr 1
  have q4 : (2:Int)^(t.unit-48) = 2^101*2^(51+24*t.g) := by rw [← Int.pow_add]; congr 1; omega
  have pow : (2:Int)^(t.unit-t.p)*2^t.p = 2^t.unit := by
    rw [← Int.pow_add]; congr 1; unfold Tile.unit; omega
  rw [cS] at na nb ⊢
  -- The sums have moderate size.
  have mag {σ x : Int} (h : σ = 1 ∨ σ = -1) (lo : 2^111*2^(51+24*t.g) ≤ σ*x*2^(51+24*t.g))
      (hi : σ*x*2^(51+24*t.g) ≤ 2^151*2^(51+24*t.g)) : 2^111 ≤ x.natAbs ∧ x.natAbs ≤ 2^151 := by
    have a := Int.le_of_mul_le_mul_right lo S0
    have b := Int.le_of_mul_le_mul_right hi S0
    rcases h with h | h <;> subst h <;> omega
  rw [q1] at tl bl
  rw [q2] at th bh
  have ma := mag hα (x := val a.hi + val a.lo) (by omega) (by omega)
  have mb := mag hβ (x := val b.hi + val b.lo) (by omega) (by omega)
  clear mag
  have d := div_int f1 f2 f3 f4 la lb ma.1 ma.2 mb.1 mb.2
  dsimp only at d ⊢
  generalize asif_df_div a b = r at *
  obtain ⟨d1, d2, d⟩ := d
  refine ⟨d1, d2, ?_⟩
  have s := Tile.target_spec (t := t) (m := m) (by omega)
  unfold Tile.small at sm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at sm
  generalize t.target m = P at *
  generalize t.top m = N at *
  generalize t.bot m = M at *
  generalize t.top t.most = Nb at *
  generalize t.bot t.most = Mb at *
  have dn0 : (0:Int) ≤ t.errTop := Int.natCast_nonneg _
  have dm0 : (0:Int) ≤ t.errBot := Int.natCast_nonneg _
  have na : -(t.errTop:Int) ≤ α*(val a.hi + val a.lo)*2^(51+24*t.g) - N ∧
    α*(val a.hi + val a.lo)*2^(51+24*t.g) - N ≤ t.errTop := by omega
  have nb : -(t.errBot:Int) ≤ β*(val b.hi + val b.lo)*2^(51+24*t.g) - M ∧
    β*(val b.hi + val b.lo)*2^(51+24*t.g) - M ≤ t.errBot := by omega
  generalize (t.errTop:Int) = dn at *
  generalize (t.errBot:Int) = dm at *
  generalize val a.hi + val a.lo = A at *
  generalize val b.hi + val b.lo = B at *
  generalize val r.hi + val r.lo = R at *
  have cF : ((2^(120+24*t.g+t.p) : Nat) : Int) = 2^(120+24*t.g+t.p) := by push_cast; rfl
  have cG : ((2^t.p : Nat) : Int) = 2^t.p := by push_cast; rfl
  have G0 : (0:Int) < 2^t.p := Int.pow_pos (by decide)
  rw [q3, q4] at sm
  rw [Int.natCast_mul, cF, cG] at sm
  have goal : -((t.margin:Int)*2^t.p - 2^(120+24*t.g+t.p)) < α*β*R*2^(51+24*t.g) - P*2^t.p ∧
      α*β*R*2^(51+24*t.g) - P*2^t.p < (t.margin:Int)*2^t.p - 2^(120+24*t.g+t.p) := by
    generalize (2:Int)^(51+24*t.g) = S at *
    have S1 : (0:Int) < 2^149*S := by omega
    have S2 : (0:Int) ≤ 17*(2^101*S) := by omega
    have hY := Int.lt_ediv_add_one_mul_self ((Nb+dn)*(2^149*S + 17*(2^101*S))) (show 0 < Mb-dm by omega)
    generalize (Nb+dn)*(2^149*S + 17*(2^101*S))/(Mb-dm) + 1 = Y at *
    have scaled : α*A*S*(2^149*S) = α*((A*2^149)*(S*S)) := by grind
    have mult : α*β*R*S*(β*B*S) = α*((R*B)*(S*S)) := by
      have : β*β = 1 := by rcases hβ with h | h <;> subst h <;> rfl
      have : α*β*R*S*(β*B*S) = (β*β)*(α*((R*B)*(S*S))) := by grind
      rw [this, ‹β*β = 1›, Int.one_mul]
    have pa : N*2^(t.unit-t.p)*2^t.p = N*(2^149*S) := by rw [Int.mul_assoc, pow, q3]
    have p1 := Int.mul_le_mul_of_nonneg_right s.1 (Int.le_of_lt G0)
    have p2 := Int.mul_lt_mul_of_pos_right s.2 G0
    rw [pa] at p1 p2
    refine near_all (Y := Y) (dn := dn) (dm := dm) (Nb := Nb) (Mb := Mb) (N := N) (M := M)
      (K := 2^149*S) (κ := 17*(2^101*S)) (a := α*A*S) (b := β*B*S) S2 S1 dn0 dm0 na nb (by omega)
      (by omega) (by omega) (by omega) sm.1 hY sm.2 (Int.le_of_lt G0) ?_ ?_ ?_
    · rw [mult, scaled, ← Int.mul_sub, ← Int.sub_mul]
      -- `|A|*S` is at most the bound of the numerator.
      have top : (A.natAbs:Int)*S ≤ Nb+dn := by
        have : (A.natAbs:Int)*S = α*A*S ∨ (A.natAbs:Int)*S = -(α*A*S) := by
          rcases hα with h | h <;> subst h <;> rcases Int.natAbs_eq A with e | e <;>
            generalize A.natAbs = n at * <;> subst e <;> grind
        omega
      have t2 := Int.mul_le_mul_of_nonneg_left top S2
      have d' : ((R*B - A*2^149).natAbs:Int) ≤ 17*2^101*(A.natAbs:Int) := by omega
      have SS : 0 ≤ S*S := Int.mul_nonneg (by omega) (by omega)
      have t3 := Int.mul_le_mul_of_nonneg_right d' SS
      have e3 : 17*2^101*(A.natAbs:Int)*(S*S) = 17*(2^101*S)*((A.natAbs:Int)*S) := by grind
      have t4 : (α*((R*B - A*2^149)*(S*S))).natAbs = ((R*B - A*2^149).natAbs:Int)*(S*S) := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        have : α.natAbs = 1 := by rcases hα with h | h <;> subst h <;> rfl
        rw [this, Nat.one_mul, Int.natCast_mul]
        congr 1
        omega
      omega
    · have : P*2^t.p*M = P*M*2^t.p := by grind
      omega
    · have : P*2^t.p*M + 2^t.p*M = (P*M+M)*2^t.p := by grind
      omega
  have : (((2^(120+24*t.g+t.p) : Nat) : Int)) = 2^(120+24*t.g+t.p) := cF
  have : (((t.margin*2^t.p : Nat) : Int)) = (t.margin:Int)*2^t.p := by rw [Int.natCast_mul, cG]
  omega

theorem eval_shift (cos : Bool) (g j m : Nat) :
    eval (line cos (g+j)) (m*2^j : Nat) = eval (line cos g) m*2^(24*j) := by
  apply Rat.intCast_inj.mp
  have p : (0:Rat) < 2^j := Rat.pow_pos (by decide)
  have q : (0:Rat) < 2^g := Rat.pow_pos (by decide)
  have e : ((m*2^j : Nat) : Int) = ((m:Int)*2^j) := by push_cast; rfl
  have k : ∀ n, ((2^n : Int) : Rat) = 2^n := fun n => by rw [Rat.intCast_pow]; rfl
  have a : (((m*2^j : Nat) : Int) : Rat)/2^(g+j) = (m:Int)/2^g := by
    rw [e, Rat.intCast_mul, k, two_pow]; grind
  have b : (2:Rat)^(200+24*(g+j)) = 2^(200+24*g)*2^(24*j) := by
    rw [← two_pow]; congr 1; omega
  rw [Rat.intCast_mul, k, eval_line, eval_line, a, b]
  grind

/-- The errors of the sine and the cosine on a tile. -/
theorem wave_near {t : Tile} (g : Good t) (cos : Bool) {m : Nat} {s : Int} {x : W}
    (hs : s = 1 ∨ s = -1) (fx : finite x) (lo : t.m0 ≤ m) (hi : m < t.m1)
    (e : val x = s*(m*2^(149-t.g) : Nat)) :
    let o := result false cos x
    finite o.hi ∧ finite o.lo ∧ fadd o.hi o.lo = o.hi ∧
      (Sincos.total o cos s t.g - eval (line cos t.g) m).natAbs ≤
        (if cos then t.dc else t.ds)*2^(t.unit-(if cos then t.ec else t.es)) := by
  obtain ⟨-, g48, -, m0, -, -, -, -, es, ec⟩ := Tile.inside_spec g.ins
  have p : 0 < 2^t.sh := Nat.pow_pos (by decide)
  have first : (t.wave cos).first ≤ m*2^t.sh := by
    change max (t.m0*2^t.sh) 1 ≤ _
    have a := Nat.mul_le_mul_right (2^t.sh) lo
    have b := Nat.mul_le_mul_right (2^t.sh) (show 1 ≤ m by omega)
    omega
  have a := value_near (g.waves cos) hs false fx first (by
      have := Nat.mul_le_mul_right (2^t.sh) (show m ≤ t.m1-1 by omega)
      change _ < _ + 1
      omega) (by
      change val x = s*((m*2^t.sh)*2^(149-(t.g+t.sh)) : Nat)
      rw [e, Nat.mul_assoc, ← Nat.pow_add, show t.sh+(149-(t.g+t.sh)) = 149-t.g by omega])
  dsimp only at a ⊢
  change finite (result false cos x).hi ∧ finite (result false cos x).lo ∧
    fadd (result false cos x).hi (result false cos x).lo = (result false cos x).hi ∧
    (Sincos.total (result false cos x) cos s (t.g+t.sh) -
      eval (line cos (t.g+t.sh)) (m*2^t.sh : Nat)).natAbs + 2^(120+24*(t.g+t.sh)) <
      (if cos then t.dc else t.ds)*2^(200+24*(t.g+t.sh)-(if cos then t.ec else t.es)) at a
  generalize result false cos x = o at *
  refine ⟨a.1, a.2.1, a.2.2.1, ?_⟩
  have near := a.2.2.2
  have S : ((2^(51+24*(t.g+t.sh)) : Nat) : Int) = ((2^(51+24*t.g) : Nat) : Int)*2^(24*t.sh) := by
    rw [show 51+24*(t.g+t.sh) = 51+24*t.g + 24*t.sh by omega, Nat.pow_add]; push_cast; rfl
  have l : (if cos then t.ec else t.es) ≤ 200 := by split <;> assumption
  rw [eval_shift] at near
  unfold Sincos.total at near ⊢
  rw [S, ← Int.mul_assoc, ← Int.sub_mul, Int.natAbs_mul,
    show 200+24*(t.g+t.sh)-(if cos then t.ec else t.es) =
      t.unit-(if cos then t.ec else t.es) + 24*t.sh by unfold Tile.unit; omega,
    Nat.pow_add 2 (t.unit-(if cos then t.ec else t.es)) (24*t.sh), ← Nat.mul_assoc, Int.natAbs_pow] at near
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) near))
    (Nat.pow_pos (by decide))

/-- The unrounded quotient for `t = s*m/2^g`. -/
theorem tile_near {t : Tile} (g : Good t) {m : Nat} {s : Int} {x : W} (hs : s = 1 ∨ s = -1)
    (fx : finite x) (lo : t.m0 ≤ m) (hi : m < t.m1) (e : val x = s*(m*2^(149-t.g) : Nat)) :
    finite (tanOf t.flip x).hi ∧ finite (tanOf t.flip x).lo ∧
      (sumOf t s x - t.target m*2^t.p).natAbs + 2^(120+24*t.g+t.p) < t.margin*2^t.p := by
  have a := wave_near g false hs fx lo hi e
  have b := wave_near g true hs fx lo hi e
  dsimp only [result, pick] at a b
  simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at a b
  unfold sumOf tanOf
  generalize argOf false x = r at *
  generalize asif_mc_sincos_reduced r = v at *
  obtain ⟨sv, cv⟩ := v
  dsimp only at a b ⊢
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  have la := low_of a1 a2 a3
  have lb := low_of b1 b2 b3
  have one : ∀ y : Int, 1*y = y := Int.one_mul
  unfold Sincos.total sigma at a4 b4
  simp only [Bool.false_eq_true, ↓reduceIte] at a4 b4
  have key := @quotient_near
  unfold Tile.top Tile.bot Tile.errTop Tile.errBot at key
  cases hf : t.flip with
  | false =>
    have := key (a := sv) (b := cv) (α := s) (β := 1) g lo hi hs (.inl rfl) a1 a2 b1 b2 la lb
      (by simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]; omega)
    dsimp only at this
    rw [Int.mul_one] at this
    simpa only [signOf, Bool.false_eq_true, ↓reduceIte] using this
  | true =>
    have nh : val (fneg cv.hi) = -val cv.hi := neg_val _
    have nl : val (fneg cv.lo) = -val cv.lo := neg_val _
    have := key (a := ⟨fneg cv.hi, fneg cv.lo⟩) (b := sv) (α := -1) (β := s) g lo hi (.inr rfl) hs
      (finite_neg b1) (finite_neg b2) a1 a2 (by dsimp only; rw [nh, nl]; omega) la
      (by
        simp only [hf, ↓reduceIte, nh, nl]
        rw [show -1*(-val cv.hi + -val cv.lo) = 1*(val cv.hi + val cv.lo) by omega]
        omega)
      (by simp only [hf, ↓reduceIte, Bool.not_true]; omega)
    dsimp only at this
    rw [show -1*s = -s by omega] at this
    simpa only [signOf, ↓reduceIte] using this

end AsIf.Tanpi
