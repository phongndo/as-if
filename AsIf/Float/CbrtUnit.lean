import AsIf.Float.CbrtCore
import AsIf.Float.CbrtGap

/-!
The core returns the nearest word to the cube root of `X = m*2^r/2^23`. Away from
the midpoints this follows from the error bound and the separation. The other
inputs are evaluated.
-/

namespace AsIf.CbrtUnit
open Grid Packed Real32 Model Program EFT EFT.Lane EFT.Product CbrtCore CbrtGap

set_option exponentiation.threshold 500

def unitWord (m r : Nat) : Word := BitVec.ofNat 32 (0x3f000000 + m + r*2^23)

/-- The result of the core for `z = m/2^23` and `X = z*2^r`. -/
def core (r m : Nat) : Word := get (exec (run (program r) [unitWord m 0, unitWord m r]) last) 0

/-- `n/2^23` is the nearest value: the root lies strictly between the midpoints. -/
def Right (r m n : Nat) : Prop :=
  (core r m).toNat = 0x3f000000 + n ∧ 0 < n ∧
    (2*n-1)*(2*n-1)*(2*n-1) < m*2^(r+49) ∧ m*2^(r+49) < (2*n+1)*(2*n+1)*(2*n+1)

theorem value_unit {m r : Nat} (lo : 2^23 ≤ m) (hi : m < 2^24) (hr : r < 3) :
    value F.n (0x3f000000 + m + r*2^23) = m*2^(126+r) := by
  unfold value spacing
  have n : F.n = 2^23 := rfl
  rw [n]
  have a : (0x3f000000 + m + r*2^23)/2^23 = 127+r := by omega
  have b : (0x3f000000 + m + r*2^23)%2^23 = m-2^23 := by omega
  rw [a, b, ite_eq_right (by omega), show 127+r-1 = 126+r by omega,
    show 2^23 + (m-2^23) = m by omega]

theorem unitWord_spec {m r : Nat} (lo : 2^23 ≤ m) (hi : m < 2^24) (hr : r < 3) :
    finite (unitWord m r) ∧ rv (unitWord m r) = ((m*2^r : Nat) : Rat)/2^23 := by
  have s : F.sign = 2^31 := rfl
  have i : F.inf = 0x7f800000 := by decide
  have e : (unitWord m r).toNat = 0x3f000000 + m + r*2^23 := by
    unfold unitWord; rw [BitVec.toNat_ofNat]; omega
  constructor
  · unfold finite; rw [e, s, i]; omega
  · unfold rv val signedVal
    rw [e, s, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), value_unit lo hi hr,
      show m*2^(126+r) = 2^126*(m*2^r) by rw [Nat.pow_add]; ac_rfl, Rat.intCast_natCast,
      Rat.natCast_mul]
    generalize ((m*2^r : Nat) : Rat) = y
    rw [show ((2^126 : Nat) : Rat) = 2^126 by decide +kernel]
    grind

/-- Rounding `x` in units of `2^-298` between two midpoints around `n/2^23`. -/
theorem nearest {x : Int} {w : Word} {n : Nat} (h : RoundedWord x w) (lo : 2^23 ≤ n)
    (hi : n ≤ 2^24) (above : (2*n-1)*2^274 < x) (below : x < (2*n+1)*2^274)
    (one : 2^298 - 2^272 < x) : w.toNat = 0x3f000000 + n := by
  have v0 : value F.n (0x3f000000 + n) = n*2^126 := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · simpa using value_unit lo lt (r := 0) (by decide)
    · decide +kernel
  have v1 : (n+1)*2^126 ≤ value F.n (0x3f000000 + n + 1) := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · rcases Nat.lt_or_eq_of_le (show n+1 ≤ 2^24 from lt) with lt | eq
      · have := value_unit (m := n+1) (r := 0) (by omega) lt (by decide)
        rw [show 0x3f000000 + n + 1 = 0x3f000000 + (n+1) + 0*2^23 by omega, this]
        exact Nat.le_refl _
      · rw [show n = 2^24-1 by omega]; decide +kernel
    · decide +kernel
  have v2 : 2^149*(value F.n (0x3f000000 + n - 1) + n*2^126) < 2*x := by
    rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · have := value_unit (m := n-1) (r := 0) (by omega) (by omega) (by decide)
      rw [show 0x3f000000 + n - 1 = 0x3f000000 + (n-1) + 0*2^23 by omega, this]
      omega
    · rw [show value F.n (0x3f000000 + 2^23 - 1) = (2^24-1)*2^125 by decide +kernel]
      omega
  have code : round F (scale F) x.natAbs = 0x3f000000 + n := by
    have ⟨bound, cut⟩ := round_correct F (positive F) x.natAbs
    have i : F.inf = 0x7f800000 := by decide
    have s : scale F = 2^149 := rfl
    have up := (cut (0x3f000000 + n - 1) (by omega)).mpr (.inl (by
      rw [show 0x3f000000 + n - 1 + 1 = 0x3f000000 + n by omega, v0, s]
      omega))
    have down := (not_congr (cut (0x3f000000 + n) (by omega))).mpr (by
      unfold Above
      rw [v0, s]
      omega)
    omega
  have fin : finite w := h.iff.mpr (by rw [code]; have : F.inf = 0x7f800000 := by decide
                                       omega)
  have r := h.spec fin
  have mag := r.mag
  rw [code, v0] at mag
  have pos : 0 < val w := by have := r.pos (by omega); omega
  obtain ⟨_, eq, _⟩ := code_of_pos (a := w) (by
    unfold rv
    have : ((0:Int) : Rat) < val w := Rat.intCast_lt_intCast.mpr pos
    have : (0:Rat) < val w := this
    grind)
  have same : value F.n w.toNat = value F.n (0x3f000000 + n) := by rw [v0]; omega
  rcases Nat.lt_trichotomy w.toNat (0x3f000000 + n) with lt | e | gt
  · have := increasing F.nt lt; omega
  · exact e
  · have := increasing F.nt gt; omega

theorem le_of_cube {x y : Rat} (h : x*x*x ≤ y*y*y) : x ≤ y := by
  apply Rat.not_lt.mp
  intro lt
  have d : 0 < x-y := by grind
  have a := Rat.mul_pos (Rat.mul_pos d d) d
  have sq : 0 ≤ (x+y)*(x+y) := by
    rcases Rat.le_total (a := 0) (b := x+y) with p | p
    · exact Rat.mul_nonneg p p
    · have := Rat.mul_nonneg (show 0 ≤ -(x+y) by grind) (show 0 ≤ -(x+y) by grind)
      grind
  have b := Rat.mul_nonneg (Rat.le_of_lt d) sq
  grind

theorem cube_lt {x y : Int} (h : x < y) : x*x*x < y*y*y := by
  have d : 0 < y-x := by omega
  have a := Int.mul_pos (Int.mul_pos d d) d
  have sq : 0 ≤ (x+y)*(x+y) := by
    rcases Int.le_total 0 (x+y) with p | p
    · exact Int.mul_nonneg p p
    · exact Int.mul_nonneg_of_nonpos_of_nonpos p p
  have b := Int.mul_nonneg (Int.le_of_lt d) sq
  grind

theorem below_of_scaled {a y p g : Int} (hp : 0 < p) (hg : 0 < g)
    (h : (a*p+g)*(a*p+g)*(a*p+g) ≤ p*p*p*y) : a*a*a < y := by
  have c := cube_lt (show a*p < a*p+g by omega)
  have q := Int.mul_pos (Int.mul_pos hp hp) hp
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt q)
  grind

theorem above_of_scaled {a y p g : Int} (hp : 0 < p) (hg : 0 < g)
    (h : p*p*p*y ≤ (a*p-g)*(a*p-g)*(a*p-g)) : y < a*a*a := by
  have c := cube_lt (show a*p-g < a*p by omega)
  have q := Int.mul_pos (Int.mul_pos hp hp) hp
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt q)
  grind

/-- The separation proved by `CbrtGap`, in units of `2^-86`. -/
def far : Nat := 2^46 - 2^41

/-- The value `x/2^298` is strictly on the same side of an odd multiple of `2^-24` as
the root, and the root is at least `far/2^86` away from it. -/
theorem sides {K m : Nat} {x : Int} (sep : Far 62 far K m)
    (above : let v : Rat := x/2^298 - (31*2^115-1)/2^160; v*v*v ≤ ((K*m : Nat) : Rat)/2^258)
    (below : let v : Rat := x/2^298 + (31*2^115-1)/2^160; ((K*m : Nat) : Rat)/2^258 ≤ v*v*v) :
    (∀ z : Int, z % 2 = 1 → z*2^274 ≤ x → z*2^274 < x ∧
      (z*2^62+far)*(z*2^62+far)*(z*2^62+far) ≤ ((K*m : Nat) : Int)) ∧
    (∀ z : Int, z % 2 = 1 → x ≤ z*2^274 → x < z*2^274 ∧
      ((K*m : Nat) : Int) ≤ (z*2^62-far)*(z*2^62-far)*(z*2^62-far)) := by
  unfold Far at sep
  rw [← Int.natCast_mul] at sep
  generalize K*m = k at *
  dsimp only at sep above below
  have f : ((far : Int) : Rat) = 31*2^41 := by decide +kernel
  have cast (z : Int) : ((z*2^274 : Int) : Rat) = z*2^274 := by
    rw [Rat.intCast_mul, show ((2^274 : Int) : Rat) = 2^274 by decide +kernel]
  have up {z : Int} (h : (z*2^62+far)*(z*2^62+far)*(z*2^62+far) ≤ (k:Int)) :
      (z:Rat)/2^24 + 31*2^41/2^86 ≤ x/2^298 + (31*2^115-1)/2^160 := by
    apply le_of_cube
    refine Rat.le_trans ?_ below
    have h := Rat.intCast_le_intCast.mpr h
    push_cast [f] at h
    grind
  have down {z : Int} (h : (k:Int) ≤ (z*2^62-far)*(z*2^62-far)*(z*2^62-far)) :
      (x:Rat)/2^298 - (31*2^115-1)/2^160 ≤ z/2^24 - 31*2^41/2^86 := by
    apply le_of_cube
    refine Rat.le_trans above ?_
    have h := Rat.intCast_le_intCast.mpr h
    push_cast [f] at h
    grind
  constructor
  · intro z hz le
    rcases sep z hz with h | h
    · refine ⟨?_, h⟩
      have := up h
      apply Rat.intCast_lt_intCast.mp
      rw [cast]; grind
    · have := down h
      have := Rat.intCast_le_intCast.mpr le
      rw [cast] at this
      grind
  · intro z hz le
    rcases sep z hz with h | h
    · have := up h
      have := Rat.intCast_le_intCast.mpr le
      rw [cast] at this
      grind
    · refine ⟨?_, h⟩
      have := down h
      apply Rat.intCast_lt_intCast.mp
      rw [cast]; grind

theorem right_of_near {r m : Nat} (lo : 2^23 ≤ m) (hi : m < 2^24) (hr : r < 3)
    (near : Near r m (unitWord m 0) (unitWord m r)) (sep : Far 62 far (2^(r+235)) m) :
    ∃ n, Right r m n := by
  obtain ⟨fa, fb, fc, pos, above, below⟩ := near
  have res := fused_result fa fb fc
  have eq : exact (run (program r) [unitWord m 0, unitWord m r]) last =
      ((val (get (run (program r) [unitWord m 0, unitWord m r]) 34) *
        val (get (run (program r) [unitWord m 0, unitWord m r]) 29) +
        val (get (run (program r) [unitWord m 0, unitWord m r]) 18) * (scale F : Int) : Int) : Rat)
      / 2^298 := by
    change rv _ * rv _ + rv _ = _
    unfold rv
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
      show ((scale F : Int) : Rat) = 2^149 by decide +kernel]
    grind
  rw [eq] at pos above below
  change RoundedWord _ (core r m) at res
  generalize val _ * val _ + val _ * (scale F : Int) = x at *
  have g : (gap:Rat)/unit = (31*2^115-1)/2^160 := by decide +kernel
  rw [g] at pos above below
  dsimp only at above below
  -- `X`, the scaled radicand
  have hX : ((m*2^r : Nat) : Rat)/2^23 = ((2^(r+235)*m : Nat) : Rat)/2^258 := by
    rw [show 2^(r+235)*m = 2^235*(m*2^r) by rw [Nat.pow_add]; ac_rfl]
    generalize m*2^r = y
    rw [Rat.natCast_mul, show ((2^235 : Nat) : Rat) = 2^235 by decide +kernel]
    grind
  rw [hX] at above below
  have size : 2^258 ≤ 2^(r+235)*m := by
    have : 2^235 ≤ 2^(r+235) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul this lo
    omega
  have top : 2^(r+235)*m < 2^261 := by
    have a : 2^(r+235) ≤ 2^237 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul a (show m ≤ 2^24-1 by omega)
    omega
  have shape : 2^(r+235)*m = 2^186*(m*2^(r+49)) := by
    rw [show r+235 = 186+(r+49) by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm m]
  have ⟨lower, upper⟩ := sides sep above below
  have big : (2^298 - 2^272 : Int) < x := by
    have one : (1:Rat) ≤ x/2^298 + (31*2^115-1)/2^160 := by
      apply le_of_cube
      refine Rat.le_trans ?_ below
      have := Rat.natCast_le_natCast.mpr size
      rw [show ((2^258 : Nat) : Rat) = 2^258 by decide +kernel] at this
      generalize ((2^(r+235)*m : Nat) : Rat) = k at *
      grind
    apply Rat.intCast_lt_intCast.mp
    rw [show ((2^298 - 2^272 : Int) : Rat) = 2^298 - 2^272 by decide +kernel]
    grind
  clear above below hX eq g pos sep
  rw [shape] at size top lower upper
  unfold Right
  generalize m*2^(r+49) = y at *
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n:Int) = (x + 2^274)/2^275 := ⟨((x + 2^274)/2^275).toNat, by omega⟩
  have ⟨l1, l2⟩ := lower (2*n-1) (by omega) (by omega)
  have ⟨u1, u2⟩ := upper (2*n+1) (by omega) (by omega)
  have n0 : 0 < n := by omega
  have f : (far : Int) = 31*2^41 := by decide
  rw [f] at l2 u2
  -- cubes of the midpoints
  rw [Int.natCast_mul, show ((2^186 : Nat) : Int) = 2^62*2^62*2^62 by decide +kernel] at l2 u2
  have c1 := below_of_scaled (by decide) (by decide) l2
  have c2 := above_of_scaled (by decide) (by decide) u2
  have e : ((2*n-1 : Nat) : Int) = 2*n-1 := by omega
  have c1 : (2*n-1)*(2*n-1)*(2*n-1) < y := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_mul, Int.natCast_mul, e]
    exact c1
  have c2 : y < (2*n+1)*(2*n+1)*(2*n+1) := by
    apply Int.ofNat_lt.mp
    push_cast
    exact c2
  have lo' : 2^23 ≤ n := by
    apply Decidable.byContradiction
    intro no
    have a := Nat.mul_le_mul (Nat.mul_le_mul (show 2*n+1 ≤ 2^24 by omega)
      (show 2*n+1 ≤ 2^24 by omega)) (show 2*n+1 ≤ 2^24 by omega)
    omega
  have hi' : n ≤ 2^24 := by
    apply Decidable.byContradiction
    intro no
    have a := Nat.mul_le_mul (Nat.mul_le_mul (show 2^25 ≤ 2*n-1 by omega)
      (show 2^25 ≤ 2*n-1 by omega)) (show 2^25 ≤ 2*n-1 by omega)
    omega
  exact ⟨n, nearest res lo' hi' l1 u1 big, n0, c1, c2⟩

/-! The three facts that the kernel evaluates in `CbrtCases`. -/

noncomputable def rightAt (r m : Nat) : Bool :=
  forceNat (core r m).toNat fun w =>
  forceNat (w - 0x3f000000) fun n =>
  Nat.beq w (0x3f000000 + n) && Nat.blt 0 n &&
    Nat.blt ((2*n-1)*(2*n-1)*(2*n-1)) (m*2^(r+49)) &&
    Nat.blt (m*2^(r+49)) ((2*n+1)*(2*n+1)*(2*n+1))

theorem rightAt_sound {r m : Nat} (h : rightAt r m = true) : ∃ n, Right r m n := by
  simp only [rightAt, forceNat_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  exact ⟨_, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

def powers : Moments := moments 80 13

theorem powers_of : powers.Of 80 (2*4096) := by
  have h : 2*4096 = 2^13 := by decide
  rw [h]
  exact moments_of 80 13

/-! The significands come in 8 parts of 2^20, part `j` from `2^23 + j*2^20` on. Each fact
about a part is one theorem, because the kernel frees no memory before its end. -/

def inPart (j m : Nat) : Bool := Nat.beq (m / 2^20) (8+j)

/-- `x` is where the first root starts. -/
noncomputable def gaps (r j x : Nat) (l : List Nat) : Bool :=
  force powers.s0 fun s0 => force powers.s1 fun s1 =>
  force powers.s2 fun s2 => force powers.s3 fun s3 =>
  blocks ⟨s0, s1, s2, s3⟩ 80 62 (2^46) (2^(r+235)) (2^41) 4096 128 (2^23 + j*2^20) x
    (l.filter (inPart j))

noncomputable def errors (r j : Nat) : Bool :=
  List.all (List.range 2) fun i => block (2^110) r (2^23 + 2^18 + (2*j+i)*2^19) (2^18)

noncomputable def points (r j : Nat) (l : List Nat) : Bool := (l.filter (inPart j)).all (rightAt r)

/-- The three facts about part `j`, with the exceptions `l`. -/
def Part (r : Nat) (l : List Nat) (j : Nat) : Prop :=
  (∃ x, gaps r j x l = true) ∧ errors r j = true ∧ points r j l = true

seal powers in
theorem right_of {r m : Nat} {l : List Nat} (hr : r < 3) (all : ∀ j < 8, Part r l j)
    (lo : 2^23 ≤ m) (hi : m < 2^24) : ∃ n, Right r m n := by
  have ⟨⟨_, g⟩, e, p⟩ := all ((m-2^23)/2^20) (by omega)
  by_cases mem : m ∈ l
  · exact rightAt_sound (List.all_eq_true.mp p m (List.mem_filter.mpr
      ⟨mem, by simp only [inPart, Nat.beq_eq]; omega⟩))
  · simp only [gaps, force_eq] at g
    have sep := blocks_sound powers_of g (i := m) (by omega) (by omega) fun h =>
      mem (List.mem_filter.mp h).1
    have err := List.all_eq_true.mp e ((m-2^23)/2^19 % 2) (List.mem_range.mpr (by omega))
    have ⟨fz, vz⟩ := unitWord_spec lo hi (show 0 < 3 by decide)
    have ⟨fX, vX⟩ := unitWord_spec lo hi hr
    exact right_of_near lo hi hr (block_sound err fz fX (by decide) (by omega) (by omega)
      (by simpa using vz) vX) sep

end AsIf.CbrtUnit
