import AsIf.MathCore.Scale

/-!
From one binade to all exponents. The sweeps of an exponential function cover results in one
binade. These lemmas carry the comparison with midpoints to `2^k` times the result.
-/

namespace AsIf.MathCore
open Grid Fused EFT EFT.Lane

/-- `P` lies on one side of `z*H`, by more than `d`, and `V` lies on the same side. If `V` is
equal to `z*H`, the tie to even goes to that side. The upper neighbor is even when `z % 4 = 3`. -/
def Agree (P V H d z : Int) : Prop :=
  (z*H < V ∧ z*H + d < P) ∨ (V < z*H ∧ P + d < z*H) ∨
    (V = z*H ∧ ((z % 4 = 3 ∧ z*H + d < P) ∨ (z % 4 = 1 ∧ P + d < z*H)))

theorem Agree.scale {P V H d z B : Int} (h : Agree P V H d z) (hB : 0 < B) :
    Agree (P*B) (V*B) (H*B) (d*B) z := by
  have lt {a b : Int} (h : a < b) : a*B < b*B := Int.mul_lt_mul_of_pos_right h hB
  unfold Agree at *
  rw [show z*(H*B) = z*H*B from (Int.mul_assoc _ _ _).symm, ← Int.add_mul, ← Int.add_mul]
  rcases h with h | h | ⟨e, h | h⟩
  · exact .inl ⟨lt h.1, lt h.2⟩
  · exact .inr (.inl ⟨lt h.1, lt h.2⟩)
  · exact .inr (.inr ⟨by rw [e], .inl ⟨h.1, lt h.2⟩⟩)
  · exact .inr (.inr ⟨by rw [e], .inr ⟨h.1, lt h.2⟩⟩)

/-- The midpoint between the words `i` and `i+1`, in units of `2^-150`. -/
def mid (i : Nat) : Nat := value F.n i + value F.n (i+1)

theorem mid_spec (i : Nat) : ∃ M E : Nat, mid i = (2*M+1)*2^E ∧ M < 2^24 ∧ M % 2 = i % 2 ∧
    (E = 0 ∨ 2^23 ≤ M) := by
  unfold mid
  by_cases h : i < 2^23
  · refine ⟨i, 0, ?_, by omega, rfl, .inl rfl⟩
    rw [value_low (by omega), value_low (by omega)]
    omega
  · refine ⟨2^23 + i % 2^23, i/2^23 - 1, ?_, by omega, by omega, .inr (by omega)⟩
    rw [step (by decide), value_fields (by omega)]
    unfold spacing
    rw [F_n]
    generalize 2^(i/2^23 - 1) = s
    generalize 2^23 + i % 2^23 = M
    grind

theorem mid_mono {i j : Nat} (h : i ≤ j) : mid i ≤ mid j :=
  Nat.add_le_add (value_le.mpr h) (value_le.mpr (by omega))

/-- `P*2^p/2^q`, in units of `2^-(200+8*g)`, is separated from every midpoint by `2^-80` of
its scale, and `y` is the word that these comparisons select. -/
def Right (P : Int) (g p q : Nat) (y : BitVec 32) : Prop := y.toNat ≤ 0x7f800000 ∧ ∀ i < 0x7f800000,
  (i < y.toNat ∧ ((mid i*2^(q+50+8*g) : Nat) : Int) + ((2^(120+8*g+p) : Nat) : Int) < P*(2^p : Nat)) ∨
  (y.toNat ≤ i ∧ P*(2^p : Nat) + ((2^(120+8*g+p) : Nat) : Int) < ((mid i*2^(q+50+8*g) : Nat) : Int))

variable {P : Int} {v g p q a : Nat} {y : BitVec 32}

/-- Rounding `v*2^p/2^q` compares it with midpoints, in the units of `Right`. -/
theorem round_cut (hy : y.toNat = round F (2^q) (v*2^p)) {i : Nat} (hi : i < 0x7f800000) :
    i < y.toNat ↔ mid i*2^(q+50+8*g) < v*2^(51+8*g)*2^p ∨
      (mid i*2^(q+50+8*g) = v*2^(51+8*g)*2^p ∧ i % 2 = 1) := by
  rw [hy, (round_correct F (Nat.pow_pos (by decide)) _).2 i (by rwa [F_inf])]
  unfold Above mid
  rw [← Nat.mul_add]
  generalize value F.n i + value F.n (i+1) = m
  have l : m*2^(q+50+8*g) = 2^q*m*2^(50+8*g) := by
    rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm (2^q) m, Nat.mul_assoc]
  have r : v*2^(51+8*g)*2^p = 2*(v*2^p)*2^(50+8*g) := by
    rw [show 51+8*g = 50+8*g+1 by omega, Nat.pow_succ]
    generalize 2^(50+8*g) = G
    grind
  have pos : 0 < 2^(50+8*g) := Nat.pow_pos (by decide)
  rw [l, r, Nat.mul_lt_mul_right pos, Nat.mul_left_inj (by omega)]

/-- A normal result: the midpoints near it are the odd multiples of `2^(200+8*g-a)`. -/
theorem right_normal (hy : y.toNat = round F (2^q) (v*2^p)) (a200 : a ≤ 150) (exp : q + a ≤ 150 + p)
    (agree : ∀ z : Int, z % 2 = 1 → Agree P ((v*2^(51+8*g) : Nat) : Int) ((2^(200+8*g-a) : Nat) : Int)
      ((2^(120+8*g) : Nat) : Int) z)
    (low : (2^25-1)*((2^(200+8*g-a) : Nat) : Int) + 2*((2^(120+8*g) : Nat) : Int) < 2*P)
    (lowV : (2^25-1)*((2^(200+8*g-a) : Nat) : Int) < 2*((v*2^(51+8*g) : Nat) : Int))
    (high : P < (2^25+1)*((2^(200+8*g-a) : Nat) : Int)) : Right P g p q y := by
  refine ⟨by rw [hy, ← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1, ?_⟩
  intro i hi
  have cut := round_cut (g := g) hy hi
  obtain ⟨M, E, em, m24, par, m23⟩ := mid_spec i
  have B : (0:Int) < (2^p : Nat) := by exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)
  have agree' := fun z hz => (agree z hz).scale B
  have low' := Int.mul_lt_mul_of_pos_right low B
  have lowV' := Int.mul_lt_mul_of_pos_right lowV B
  have high' := Int.mul_lt_mul_of_pos_right high B
  have d : ((2^(120+8*g) : Nat) : Int)*(2^p : Nat) = ((2^(120+8*g+p) : Nat) : Int) := by
    rw [Nat.pow_add 2 (120+8*g) p]; push_cast; rfl
  have h : ((2^(200+8*g-a) : Nat) : Int)*(2^p : Nat) = ((2^(200+8*g-a+p) : Nat) : Int) := by
    rw [Nat.pow_add 2 (200+8*g-a) p]; push_cast; rfl
  have t : ((v*2^(51+8*g) : Nat) : Int)*(2^p : Nat) = ((v*2^(51+8*g)*2^p : Nat) : Int) := by
    push_cast; rfl
  rw [Int.mul_assoc, h] at high'
  rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, h, d] at low'
  rw [Int.mul_assoc, Int.mul_assoc, h, t] at lowV'
  simp only [h, d, t] at agree'
  clear agree low lowV high h d t B
  have eA : mid i*2^(q+50+8*g) = (2*M+1)*2^(E+(q+50+8*g)) := by
    rw [em, Nat.pow_add 2 E, Nat.mul_assoc]
  rw [eA] at cut ⊢
  generalize v*2^(51+8*g)*2^p = V at *
  generalize P*((2^p : Nat) : Int) = P at *
  generalize 2^(120+8*g+p) = d at *
  rcases Nat.lt_trichotomy (E+q+a) (150+p) with lt | eq | gt
  · -- The midpoint belongs to a lower binade.
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt lt
    have e : 200+8*g-a+p = E+(q+50+8*g)+s+1 := by omega
    have : 2*((2*M+1)*2^(E+(q+50+8*g))) ≤ (2^25-1)*2^(200+8*g-a+p) := by
      rw [e, Nat.pow_succ 2 (E+(q+50+8*g)+s), Nat.pow_add 2 (E+(q+50+8*g)) s]
      have := Nat.mul_le_mul (show 2*M+1 ≤ 2^25-1 by omega)
        (Nat.le_mul_of_pos_right (2^(E+(q+50+8*g))) (Nat.pow_pos (n := s) (show 0 < 2 by decide)))
      omega
    left; omega
  · have e : 200+8*g-a+p = E+(q+50+8*g) := by omega
    have := agree' (2*M+1) (by omega)
    rw [e] at this
    unfold Agree at this
    push_cast at this ⊢
    generalize hA : (2*M+1)*2^(E+(q+50+8*g)) = A at *
    have : ((2*(M:Int)+1)*2^(E+(q+50+8*g))) = (A:Int) := by rw [← hA]; push_cast; rfl
    simp only [this] at *
    omega
  · -- The midpoint belongs to a higher binade.
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt gt
    have e : E+(q+50+8*g) = 200+8*g-a+p+s+1 := by omega
    have big : 2^23 ≤ M := by omega
    have top := agree' (2^25+1) (by decide)
    unfold Agree at top
    have : (2^25+2)*2^(200+8*g-a+p) ≤ (2*M+1)*2^(E+(q+50+8*g)) := by
      rw [e, Nat.pow_succ 2 (200+8*g-a+p+s), Nat.pow_add 2 (200+8*g-a+p) s, ← Nat.mul_assoc]
      have := Nat.mul_le_mul (show 2^24+1 ≤ 2*M+1 by omega)
        (Nat.le_mul_of_pos_right (2^(200+8*g-a+p)) (Nat.pow_pos (n := s) (show 0 < 2 by decide)))
      omega
    have : 0 < 2^(200+8*g-a+p) := Nat.pow_pos (by decide)
    generalize (2*M+1)*2^(E+(q+50+8*g)) = A at *
    generalize 2^(200+8*g-a+p) = H at *
    right; omega

/-- A subnormal result: every midpoint near it is a multiple of `2^(201+8*g-a)`. -/
theorem right_low (hy : y.toNat = round F (2^q) (v*2^p)) (a200 : a ≤ 150) (exp : 151 + p ≤ q + a)
    (agree : ∀ z : Int, let H := ((2^(201+8*g-a) : Nat) : Int)
      let V := ((v*2^(51+8*g) : Nat) : Int)
      (z*H < V ∧ z*H + ((2^(120+8*g) : Nat) : Int) < P) ∨
        (V < z*H ∧ P + ((2^(120+8*g) : Nat) : Int) < z*H)) : Right P g p q y := by
  refine ⟨by rw [hy, ← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1, ?_⟩
  intro i hi
  have cut := round_cut (g := g) hy hi
  obtain ⟨M, E, em, -, -, -⟩ := mid_spec i
  have B : (0:Int) < (2^p : Nat) := by exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 151+p ≤ E+q+a by omega)
  have eA : ((mid i*2^(q+50+8*g) : Nat) : Int) =
      ((2*M+1)*2^s : Nat)*((2^(201+8*g-a) : Nat) : Int)*(2^p : Nat) := by
    have : mid i*2^(q+50+8*g) = (2*M+1)*2^s*2^(201+8*g-a)*2^p := by
      rw [em, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
        ← Nat.pow_add]
      congr 2; omega
    rw [this]; push_cast; rfl
  have d : ((2^(120+8*g+p) : Nat) : Int) = ((2^(120+8*g) : Nat) : Int)*(2^p : Nat) := by
    rw [Nat.pow_add 2 (120+8*g) p]; push_cast; rfl
  have t : ((v*2^(51+8*g)*2^p : Nat) : Int) = ((v*2^(51+8*g) : Nat) : Int)*(2^p : Nat) := by
    push_cast; rfl
  have lt {a b : Int} (h : a < b) : a*(2^p : Nat) < b*(2^p : Nat) := Int.mul_lt_mul_of_pos_right h B
  have := agree (((2*M+1)*2^s : Nat) : Int)
  dsimp only at this
  rw [eA, d, ← Int.add_mul, ← Int.add_mul]
  generalize ((((2*M+1)*2^s : Nat) : Int))*((2^(201+8*g-a) : Nat) : Int) = A at *
  rcases this with h | h
  · refine .inl ⟨cut.mpr (.inl ?_), lt h.2⟩
    have := lt h.1
    omega
  · refine .inr ⟨Nat.le_of_not_lt fun c => ?_, lt h.2⟩
    have := lt h.1
    have := cut.mp c
    omega

theorem round_between {T b c : Nat} (hb : value F.n b ≤ T) (hc : T ≤ value F.n c) (ci : c < F.inf) :
    b ≤ round F 1 T ∧ round F 1 T ≤ c := by
  have ⟨_, cut⟩ := round_correct F (show 0 < 1 by decide) T
  unfold Above at cut
  simp only [Nat.one_mul] at cut
  have bc := value_le.mp (Nat.le_trans hb hc)
  constructor
  · rcases Nat.eq_zero_or_pos b with z | pos
    · omega
    · have := (cut (b-1) (by omega)).mpr (.inl (by
        have := value_strict (show b-1 < b by omega)
        rw [show b-1+1 = b by omega]
        omega))
      omega
  · apply Nat.le_of_not_lt
    intro lt
    have := (cut c ci).mp lt
    have := value_strict (show c < c+1 by omega)
    omega

/-- The scaling step on a sum near 1. -/
theorem scale_near {h l k : W} {p q : Nat} (fh : finite h) (fl : finite l) (n : fadd h l = h)
    (lo : 2^147 ≤ val h + val l) (hi : val h + val l ≤ 2^151)
    (hk : k.toInt = (p:Int) - q) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    (asif_mc_scale_df_pow2 ⟨h, l⟩ k).toNat = round F (2^q) ((val h + val l).natAbs*2^p) := by
  have code : h.toNat = round F 1 (val h + val l).natAbs := by
    have := congrArg BitVec.toNat n
    rw [show fadd h l = add h l from rfl, add_val fh fl, stored] at this
    rw [← this]
    unfold negative
    simp only [Format.pack]
    rw [ite_eq_right]
    simp
    omega
  have := round_between (T := (val h + val l).natAbs) (b := 125*2^23) (c := 129*2^23)
    (by rw [value_fields (by decide)]; simp; omega) (by rw [value_fields (by decide)]; simp; omega)
    (by decide)
  rw [← code] at this
  rw [scale_spec fh fl n (by omega) (by omega) hk k1 k2, Nat.div_eq_of_lt (by omega)]
  omega

/-- Two comparisons settle all of them. -/
theorem right_of_check (top : y.toNat ≤ 0x7f800000) (pos : 0 < y.toNat)
    (low : ((mid (y.toNat-1)*2^(q+50+8*g) : Nat) : Int) + ((2^(120+8*g+p) : Nat) : Int) < P*(2^p : Nat))
    (high : P*(2^p : Nat) + ((2^(120+8*g+p) : Nat) : Int) < ((mid y.toNat*2^(q+50+8*g) : Nat) : Int)) :
    Right P g p q y := by
  refine ⟨top, fun i _ => ?_⟩
  by_cases h : i < y.toNat
  · have := Nat.mul_le_mul_right (2^(q+50+8*g)) (mid_mono (show i ≤ y.toNat-1 by omega))
    left; omega
  · have := Nat.mul_le_mul_right (2^(q+50+8*g)) (mid_mono (show y.toNat ≤ i by omega))
    right; omega

end AsIf.MathCore
