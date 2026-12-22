import AsIf.MathCore.SincosAgree
import AsIf.MathCore.TanpiAll

/-!
On every tile, the last addition of `tanpif` rounds the quotient of the polynomials correctly,
except for the hard cases of the table.
-/

namespace AsIf.Tanpi
open MathCore Stage Program EFT EFT.Lane Real32 Model Poly Sincos Grid Fused

/-- `right_normal` for a sum `V` in units of `2^-149`, when `P` is a value times `2^-p`. -/
theorem right_scaled {P : Int} {V g p a : Nat} {y : W} (hy : y.toNat = round F 1 V) (a150 : a ≤ 150)
    (agree : ∀ z : Int, z % 2 = 1 → Agree (P*((2^p : Nat) : Int)) ((V*2^(51+8*g) : Nat) : Int)
      ((2^(200+8*g-a+p) : Nat) : Int) ((2^(120+8*g+p) : Nat) : Int) z)
    (low : (2^25-1)*((2^(200+8*g-a+p) : Nat) : Int) + 2*((2^(120+8*g+p) : Nat) : Int) <
      2*(P*((2^p : Nat) : Int)))
    (lowV : (2^25-1)*((2^(200+8*g-a+p) : Nat) : Int) < 2*((V*2^(51+8*g) : Nat) : Int))
    (high : P*((2^p : Nat) : Int) < (2^25+1)*((2^(200+8*g-a+p) : Nat) : Int)) : Right P g p 0 y := by
  refine ⟨by rw [hy, ← F_inf]; exact (round_correct F (by decide) _).1, ?_⟩
  intro i hi
  have cut := round_cut (g := g) (q := 0) (p := 0) (v := V) (by simpa using hy) hi
  obtain ⟨M, E, em, m24, par, m23⟩ := mid_spec i
  rw [Nat.pow_zero, Nat.mul_one] at cut
  have eA : mid i*2^(0+50+8*g) = (2*M+1)*2^(E+(0+50+8*g)) := by
    rw [em, Nat.pow_add 2 E, Nat.mul_assoc]
  rw [eA] at cut ⊢
  generalize V*2^(51+8*g) = V at *
  generalize P*((2^p : Nat) : Int) = P at *
  generalize 2^(120+8*g+p) = d at *
  rcases Nat.lt_trichotomy (E+a) (150+p) with lt | eq | gt
  · -- The midpoint belongs to a lower binade.
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt lt
    have e : 200+8*g-a+p = E+(0+50+8*g)+s+1 := by omega
    have : 2*((2*M+1)*2^(E+(0+50+8*g))) ≤ (2^25-1)*2^(200+8*g-a+p) := by
      rw [e, Nat.pow_succ 2 (E+(0+50+8*g)+s), Nat.pow_add 2 (E+(0+50+8*g)) s]
      have := Nat.mul_le_mul (show 2*M+1 ≤ 2^25-1 by omega)
        (Nat.le_mul_of_pos_right (2^(E+(0+50+8*g))) (Nat.pow_pos (n := s) (show 0 < 2 by decide)))
      omega
    left; omega
  · have e : 200+8*g-a+p = E+(0+50+8*g) := by omega
    have := agree (2*M+1) (by omega)
    rw [e] at this
    unfold Agree at this
    push_cast at this ⊢
    generalize hA : (2*M+1)*2^(E+(0+50+8*g)) = A at *
    have : ((2*(M:Int)+1)*2^(E+(0+50+8*g))) = (A:Int) := by rw [← hA]; push_cast; rfl
    simp only [this] at *
    omega
  · -- The midpoint belongs to a higher binade.
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt gt
    have e : E+(0+50+8*g) = 200+8*g-a+p+s+1 := by omega
    have big : 2^23 ≤ M := by omega
    have top := agree (2^25+1) (by decide)
    unfold Agree at top
    have : (2^25+2)*2^(200+8*g-a+p) ≤ (2*M+1)*2^(E+(0+50+8*g)) := by
      rw [e, Nat.pow_succ 2 (200+8*g-a+p+s), Nat.pow_add 2 (200+8*g-a+p) s, ← Nat.mul_assoc]
      have := Nat.mul_le_mul (show 2^24+1 ≤ 2*M+1 by omega)
        (Nat.le_mul_of_pos_right (2^(200+8*g-a+p)) (Nat.pow_pos (n := s) (show 0 < 2 by decide)))
      omega
    have : 0 < 2^(200+8*g-a+p) := Nat.pow_pos (by decide)
    generalize (2*M+1)*2^(E+(0+50+8*g)) = A at *
    generalize 2^(200+8*g-a+p) = H at *
    right; omega

/-- `N/M` increases with `N` and decreases with `M`. The first bound allows for the remainder. -/
theorem quotient_bounds {N M Na Ma Nb Mb S P L R : Int} (S0 : 0 < S) (na : 0 < Na) (mb : 0 < Mb)
    (n1 : Na ≤ N) (n2 : N ≤ Nb) (m1 : Mb ≤ M) (m2 : M ≤ Ma) (p1 : P*M ≤ N*S) (p2 : N*S < P*M+M)
    (low : (L+4)*Ma ≤ 2*(Na*S)) (high : Nb*S < R*Mb) : L < 2*P ∧ P < R := by
  have M0 : 0 < M := by omega
  have Ma0 : 0 < Ma := by omega
  constructor
  · have a := Int.mul_le_mul_of_nonneg_right low (Int.le_of_lt M0)
    have b := Int.mul_le_mul n1 m2 (Int.le_of_lt M0) (show 0 ≤ N by omega)
    have b := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt S0)
    have c := Int.mul_lt_mul_of_pos_right p2 Ma0
    have d : (L+4)*(Ma*M) < (2*P+2)*(Ma*M) := by grind
    have := Int.lt_of_mul_lt_mul_right d (Int.le_of_lt (Int.mul_pos Ma0 M0))
    omega
  · have a := Int.mul_lt_mul_of_pos_right high M0
    have b := Int.mul_le_mul n2 m1 (Int.le_of_lt mb) (show 0 ≤ Nb by omega)
    have b := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt S0)
    have c := Int.mul_le_mul_of_nonneg_right p1 (Int.le_of_lt mb)
    have d : P*(Mb*M) < R*(Mb*M) := by grind
    exact Int.lt_of_mul_lt_mul_right d (Int.le_of_lt (Int.mul_pos mb M0))

/-- The binade of the target. -/
theorem binade {t : Tile} (g : Good t) {m : Nat} (lo : t.m0 ≤ m) (hi : m < t.m1) :
    (2^25-1)*t.half + 2*t.margin < 2*t.target m ∧ t.target m < (2^25+1)*t.half := by
  obtain ⟨t1, t2, b1, b2⟩ := Tile.mono g.ins lo hi
  have p : (0:Int) < 2^(t.unit-38) := Int.pow_pos (by decide)
  have tl := g.topLow
  have bl := g.botLow
  have e1 : (0:Int) ≤ t.errTop := Int.natCast_nonneg _
  have e2 : (0:Int) ≤ t.errBot := Int.natCast_nonneg _
  have s := Tile.target_spec (t := t) (m := m) (by omega)
  exact quotient_bounds (Int.pow_pos (by decide)) (by omega) (by omega) t1 t2 b1 b2 s.1 s.2 g.low g.high

variable {i : Nat} {s : Int} {x : W} {m : Nat}

theorem argOf_fin {t : Tile} (g : Good t) (hs : s = 1 ∨ s = -1) (fx : finite x) (lo : t.m0 ≤ m)
    (hi : m < t.m1) (e : val x = s*(m*2^(149-t.g) : Nat)) : finite (argOf false x).hi := by
  obtain ⟨-, g48, -, m0, -⟩ := Tile.inside_spec g.ins
  refine (arg_near (m := m*2^t.sh) (g.waves true) hs false fx ?_ ?_ ?_).fh
  · change max (t.m0*2^t.sh) 1 ≤ _
    have a := Nat.mul_le_mul_right (2^t.sh) lo
    have b := Nat.mul_le_mul_right (2^t.sh) (show 1 ≤ m by omega)
    have : 0 < 2^t.sh := Nat.pow_pos (by decide)
    omega
  · have := Nat.mul_le_mul_right (2^t.sh) (show m ≤ t.m1-1 by omega)
    change _ < _ + 1
    omega
  · change val x = s*((m*2^t.sh)*2^(149-(t.g+t.sh)) : Nat)
    rw [e, Nat.mul_assoc, ← Nat.pow_add, show t.sh+(149-(t.g+t.sh)) = 149-t.g by omega]

theorem agree_tile (h : i < 127) (hs : s = 1 ∨ s = -1) (fx : finite x) (lo : (tile i).m0 ≤ m)
    (hi : m < (tile i).m1) (e : val x = s*(m*2^(149-(tile i).g) : Nat))
    (cov : s = 1 ∨ signed (tile i) m = true)
    (soft : m ∈ (tile i).points → (hardOf (tile i).flip).contains (x.toNat % 2^31) = false)
    {z : Int} (hz : z % 2 = 1) : let t := tile i
    Agree (t.target m*2^t.p) (sumOf t s x) (t.half*2^t.p) ((2^(120+24*t.g+t.p) : Nat) : Int) z := by
  have g := good i h
  have far := far_tile h
  have points := points_tile h
  generalize tile i = t at *
  obtain ⟨-, -, -, m0, -⟩ := Tile.inside_spec g.ins
  have p0 : (0:Int) < 2^t.p := Int.pow_pos (by decide)
  dsimp only
  by_cases mem : m ∈ t.points
  · have soft := soft mem
    have ok := List.all_eq_true.mp points _ mem
    have inside : Nat.ble t.m1 m = false := by
      rw [Bool.eq_false_iff]; intro b; have := Nat.le_of_ble_eq_true b; omega
    simp only [pointOk, forceNat_eq, forceInt_eq, inside, Bool.false_or, Bool.and_eq_true,
      Nat.blt_eq, Nat.beq_eq] at ok
    obtain ⟨⟨v, small⟩, ok⟩ := ok
    generalize codeOf 23 t.g m = c at *
    have w := word_of_code hs small (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) e v
    have code : x.toNat % 2^31 = c := by
      rw [← w, BitVec.toNat_ofNat]; split <;> omega
    rw [code] at soft
    rw [soft, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at ok
    have fin := argOf_fin g hs fx lo hi e
    have all : signPoint t s c (t.target m*2^t.p) = true := by
      rcases hs with h | h <;> subst h
      · exact ok.1
      · rcases ok.2 with n | n
        · rcases cov with c | c
          · exact absurd c (by decide)
          · rw [c] at n; exact absurd n (by decide)
        · exact n
    exact signPoint_sound w fin all hz
  · have f := Tile.far_sound g.ins (by
      have p : (0:Int) < 2^(t.unit-38) := Int.pow_pos (by decide)
      have bl := g.botLow
      have e2 : (0:Int) ≤ t.errBot := Int.natCast_nonneg _
      omega) far lo hi mem hz
    have near := (tile_near g hs fx lo hi e).2.2
    have f' : ((t.margin*2^t.p : Nat) : Int) ≤ (t.target m*2^t.p - z*(t.half*2^t.p)).natAbs := by
      rw [show t.target m*2^t.p - z*(t.half*2^t.p) = (t.target m - z*t.half)*2^t.p by grind,
        Int.natAbs_mul, Int.natAbs_pow]
      exact_mod_cast Nat.mul_le_mul_right (2^t.p) f
    have := agree_of_far (P := t.target m*2^t.p) (V := sumOf t s x) (H := t.half*2^t.p) (z := z)
      (d := ((2^(120+24*t.g+t.p) : Nat) : Int)) (D := t.margin*2^t.p) (Int.natCast_nonneg _)
      (by exact_mod_cast near) (by exact_mod_cast f')
    unfold Agree
    rcases this with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- `y` is the correctly rounded quotient, and the last addition returns it with the sign of the
quotient. -/
theorem tile_right (h : i < 127) (hs : s = 1 ∨ s = -1) (fx : finite x) (lo : (tile i).m0 ≤ m)
    (hi : m < (tile i).m1) (e : val x = s*(m*2^(149-(tile i).g) : Nat))
    (cov : s = 1 ∨ signed (tile i) m = true)
    (soft : m ∈ (tile i).points → (hardOf (tile i).flip).contains (x.toNat % 2^31) = false) :
    let t := tile i
    let o := tanOf t.flip x
    ∃ y : W, Right (t.target m) (3*t.g) t.p 0 y ∧
      (fadd o.hi o.lo).toNat = y.toNat + (if signOf t.flip s = 1 then 0 else 2^31) := by
  have agree := fun z hz => agree_tile (z := z) h hs fx lo hi e cov soft hz
  have g := good i h
  generalize tile i = t at *
  dsimp only at agree ⊢
  obtain ⟨fh, fl, near⟩ := tile_near g hs fx lo hi e
  obtain ⟨b1, b2⟩ := binade g lo hi
  obtain ⟨g1, g2, -, m0, -, p100, h150, -⟩ := Tile.inside_spec g.ins
  have hsig : signOf t.flip s = 1 ∨ signOf t.flip s = -1 := by
    unfold signOf; split <;> omega
  unfold sumOf at agree near
  generalize tanOf t.flip x = o at *
  have H0 := Tile.half_pos (t := t)
  have gg : 24*t.g = 8*(3*t.g) := by omega
  have cP : ((2^t.p : Nat) : Int) = 2^t.p := by push_cast; rfl
  have p0 : (0:Int) < 2^t.p := Int.pow_pos (by decide)
  have half : t.half*2^t.p = ((2^(200+8*(3*t.g)-t.h+t.p) : Nat) : Int) := by
    unfold Tile.half Tile.unit
    rw [gg, Nat.pow_add]; push_cast; rfl
  have q1 := Int.mul_lt_mul_of_pos_right b1 p0
  have q2 := Int.mul_lt_mul_of_pos_right b2 p0
  have q1 : (2^25-1)*(t.half*2^t.p) + 2*((t.margin*2^t.p : Nat) : Int) < 2*(t.target m*2^t.p) := by
    rw [Int.natCast_mul, cP]; grind
  have q2 : t.target m*2^t.p < (2^25+1)*(t.half*2^t.p) := by grind
  have hp0 := Int.mul_pos H0 p0
  rw [half] at agree q1 q2 hp0
  rw [gg] at agree near
  rw [← cP] at agree near q1 q2
  generalize t.target m = P at *
  have p51 : (0:Int) < ((2^(51+8*(3*t.g)) : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)
  have d0 : (0:Int) ≤ ((2^(120+8*(3*t.g)+t.p) : Nat) : Int) := Int.natCast_nonneg _
  have vpos : 0 < signOf t.flip s*(val o.hi + val o.lo) := by
    apply Int.lt_of_not_ge
    intro h
    have := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt p51)
    omega
  have mag : ((val o.hi + val o.lo).natAbs : Int) = signOf t.flip s*(val o.hi + val o.lo) := by
    rcases hsig with h | h <;> rw [h] at vpos ⊢ <;> omega
  have V : signOf t.flip s*(val o.hi + val o.lo)*((2^(51+8*(3*t.g)) : Nat) : Int) =
      (((val o.hi + val o.lo).natAbs*2^(51+8*(3*t.g)) : Nat) : Int) := by
    rw [← mag]; push_cast; rfl
  have top : round F 1 (val o.hi + val o.lo).natAbs ≤ F.inf :=
    (round_correct F (show 0 < 1 by decide) _).1
  have code : (BitVec.ofNat 32 (round F 1 (val o.hi + val o.lo).natAbs)).toNat =
      round F 1 (val o.hi + val o.lo).natAbs := by
    rw [F_inf] at top; rw [BitVec.toNat_ofNat]; omega
  refine ⟨BitVec.ofNat 32 (round F 1 (val o.hi + val o.lo).natAbs), ?_, ?_⟩
  · rw [V] at near agree
    refine right_scaled (V := (val o.hi + val o.lo).natAbs) (a := t.h) code h150 agree ?_ ?_ q2
    all_goals
      generalize ((val o.hi + val o.lo).natAbs*2^(51+8*(3*t.g)) : Nat) = X at *
      generalize 2^(200+8*(3*t.g)-t.h+t.p) = H at *
      generalize 2^(120+8*(3*t.g)+t.p) = E at *
      generalize P*((2^t.p : Nat) : Int) = Q at *
      omega
  · rw [add_word fh fl (by intro z; rw [z, Int.mul_zero] at vpos; omega), code]
    congr 1
    rcases hsig with h | h <;> rw [h] at vpos ⊢
    · rw [ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by decide)]

end AsIf.Tanpi
