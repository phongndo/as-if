import AsIfReal.ErfTools
import AsIf.MathCore.ErfcfOnce

/-!
`piece_between` and `piece_nearest` of `ErfTools.lean` for every test of a piece: they need only `Piece.Fine`.
-/

namespace AsIfReal.BesselI
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.Poly Softsign AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- No midpoint lies between the polynomial, `f m` and `V`, so they round alike. -/
theorem fine_between {L : List ℤ} {U need : ℕ} {o E : ℤ} {u : Piece} (ok : u.Fine L U o E need) {f : ℕ → ℝ}
    {e1 e2 : ℝ} (near : ∀ m, u.band.lo ≤ m → m < u.band.lo+u.band.n → |ev L ((m:ℤ)-o : ℤ)/2^U - f m| ≤ e1)
    (room : e1 + e2 ≤ need/2^(60+u.g)) {m : ℕ} (lo : u.band.lo ≤ m) (hi : m < u.band.lo+u.band.n)
    (skip : m ∉ u.band.skip) (least : f u.band.lo ≤ f m ∨ f u.band.last ≤ f m)
    (most : f m ≤ f u.band.lo ∨ f m ≤ f u.band.last ∨ f m*2^u.j ≤ 2)
    {V : ℝ} (hV : |V - f m| ≤ e2) {y : BitVec 32} (N : Nearest (2^E*V) y) : Nearest (2^E*f m) y := by
  obtain ⟨h, j28, n0, big, small, a, b, eU, hU, clear⟩ := ok
  simp only [AsIf.Erf.between, Bool.and_eq_true, decide_eq_true_eq] at a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have far := fun z hz => clear lo hi skip (z := z) hz
  have e10 : 0 ≤ e1 := (abs_nonneg _).trans (near m lo hi)
  have e20 : 0 ≤ e2 := (abs_nonneg _).trans hV
  have PU : (0:ℝ) < 2^U := by positivity
  have PJ : (0:ℝ) < 2^u.j := by positivity
  have s28 : (need:ℝ)/2^(60+u.g)*2^u.j ≤ 1/2^28 := by
    have : (need:ℝ)*2^(u.j+28) ≤ 2^(60+u.g) := by exact_mod_cast small
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add, one_mul]
    exact this
  -- The ends of the piece.
  have low {a : ℤ} (h : (2^28-1)*((2^(U-u.j-28) : ℕ) : ℤ) ≤ a) : 1-1/2^28 ≤ (a:ℝ)/2^U*2^u.j := by
    have h : ((2:ℝ)^28-1)*2^(U-u.j-28) ≤ a := by exact_mod_cast h
    rw [div_mul_eq_mul_div, le_div_iff₀ PU]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h PJ.le)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le j28
    rw [show u.j+28+d-u.j-28 = d by omega, pow_add, pow_add]
    ring
  have high {a : ℤ} (h : a ≤ (2^28+1)*((2^(U-u.j-27) : ℕ) : ℤ)) : (a:ℝ)/2^U*2^u.j ≤ 2*(1+1/2^28) := by
    have h : (a:ℝ) ≤ ((2:ℝ)^28+1)*2^(U-u.j-27) := by exact_mod_cast h
    rw [div_mul_eq_mul_div, div_le_iff₀ PU]
    refine (mul_le_mul_of_nonneg_right h PJ.le).trans (le_of_eq ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le j28
    rw [show u.j+28+d-u.j-27 = d+1 by omega, pow_add, pow_add, pow_add]
    ring
  have scaled {k : ℕ} (h : |ev L ((k:ℤ)-o : ℤ)/2^U - f k| ≤ e1) :
      |(eval L ((k:ℤ)-o) : ℝ)/2^U*2^u.j - f k*2^u.j| ≤ 1/2^28 := by
    rw [ev_int] at h
    rw [← sub_mul, abs_mul, abs_of_pos PJ]
    refine (mul_le_mul_of_nonneg_right (h.trans ?_) PJ.le).trans s28
    linarith
  have na := abs_le.mp (scaled (near u.band.lo le_rfl (by omega)))
  have nb := abs_le.mp (scaled (near u.band.last (by unfold Band.last; omega) (by unfold Band.last; omega)))
  have nm := near m lo hi
  rw [ev_int] at nm
  have a1 := low a1
  have a2 := high a2
  have b1 := low b1
  have b2 := high b2
  have both : 1-1/2^27 ≤ f m*2^u.j ∧ f m*2^u.j ≤ 2*(1+1/2^27) := by
    obtain ⟨na1, na2⟩ := na
    obtain ⟨nb1, nb2⟩ := nb
    clear near scaled low high s28 room
    constructor
    · rcases least with p | p <;> have p := mul_le_mul_of_nonneg_right p PJ.le <;> linarith
    · rcases most with p | p | p
      · have p := mul_le_mul_of_nonneg_right p PJ.le; linarith
      · have p := mul_le_mul_of_nonneg_right p PJ.le; linarith
      · linarith
  have hV2 : |V*2^u.j - f m*2^u.j| ≤ 1/2^28 := by
    rw [← sub_mul, abs_mul, abs_of_pos PJ]
    refine (mul_le_mul_of_nonneg_right (hV.trans ?_) PJ.le).trans s28
    linarith
  have hV2 := abs_le.mp hV2
  have split (v : ℝ) : (2:ℝ)^E*v = 2^(E-u.j)*(v*2^u.j) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; field_simp
  rw [split] at N ⊢
  refine nearest_of_sides N (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by norm_num at *; linarith) fun z hz => ?_
  have f := far z hz
  have f : (u.band.D:ℝ)*2^(U-u.band.e) ≤ |(eval L ((m:ℤ)-o) : ℝ) - z*2^(U-u.band.h)| := by
    have := (Int.ofNat_le.mpr f)
    rw [Int.natCast_natAbs] at this
    exact_mod_cast this
  have g1 : (2:ℝ)^U = 2^(U-u.band.e)*2^u.band.e := by rw [← pow_add]; congr 1; omega
  have g2 : (2:ℝ)^U = 2^(U-u.band.h)*2^u.band.h := by rw [← pow_add]; congr 1; omega
  have f : (u.band.D:ℝ)/2^u.band.e ≤ |(eval L ((m:ℤ)-o) : ℝ)/2^U - z/2^u.band.h| := by
    have e : (eval L ((m:ℤ)-o) : ℝ)/2^U - z/2^u.band.h = ((eval L ((m:ℤ)-o) : ℝ) - z*2^(U-u.band.h))/2^U := by
      rw [sub_div]; congr 1; rw [g2]; field_simp
    rw [e, abs_div, abs_of_pos PU]
    calc (u.band.D:ℝ)/2^u.band.e = u.band.D*2^(U-u.band.e)/2^U := by rw [g1]; field_simp
      _ ≤ _ := by gcongr
  have room : e1 + e2 < (u.band.D:ℝ)/2^u.band.e := by
    refine lt_of_le_of_lt room ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast big
  -- The midpoint in the units of the piece.
  have e : (z:ℝ)*half (E-u.j) = z/2^u.band.h*2^u.j := by
    rw [AsIfReal.Erf.half_eq, show (2:ℝ)^24 = 2^u.band.h*2^(-126-(E-u.j)).toNat/2^u.j by
      rw [← pow_add, h, pow_add]; field_simp]
    field_simp
  rw [e]
  have nm := abs_le.mp nm
  have hV := abs_le.mp hV
  rcases le_total 0 ((eval L ((m:ℤ)-o) : ℝ)/2^U - z/2^u.band.h) with pos | neg
  · rw [abs_of_nonneg pos] at f
    left
    constructor <;> apply mul_lt_mul_of_pos_right _ PJ <;> linarith [nm.1, nm.2, hV.1, hV.2]
  · rw [abs_of_nonpos neg] at f
    right; left
    constructor <;> apply mul_lt_mul_of_pos_right _ PJ <;> linarith [nm.1, nm.2, hV.1, hV.2]

/-- The same for a monotone function. -/
theorem fine_nearest {L : List ℤ} {U need : ℕ} {o E : ℤ} {u : Piece} (ok : u.Fine L U o E need) {f : ℕ → ℝ}
    {e1 e2 : ℝ} (near : ∀ m, u.band.lo ≤ m → m < u.band.lo+u.band.n → |ev L ((m:ℤ)-o : ℤ)/2^U - f m| ≤ e1)
    (room : e1 + e2 ≤ need/2^(60+u.g)) {m : ℕ} (lo : u.band.lo ≤ m) (hi : m < u.band.lo+u.band.n)
    (skip : m ∉ u.band.skip) (mono : (f u.band.lo ≤ f m ∧ f m ≤ f u.band.last) ∨ (f u.band.last ≤ f m ∧ f m ≤ f u.band.lo))
    {V : ℝ} (hV : |V - f m| ≤ e2) {y : BitVec 32} (N : Nearest (2^E*V) y) : Nearest (2^E*f m) y :=
  fine_between ok near room lo hi skip (mono.imp And.left And.left)
    (by rcases mono with h | h; exacts [.inr (.inl h.2), .inl h.2]) hV N

end AsIfReal.BesselI
