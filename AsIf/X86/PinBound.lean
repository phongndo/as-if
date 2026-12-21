import AsIf.Optimizations.NVMinimal
import AsIf.X86.Pins

/-!
Binary32 accumulator bits in the discarded half lanes of the Pins slice.

Start at +0 and apply the nearest-even FMA of `NVMinimal.Group.step`.
Each group has its own scales and up to sixteen signed products. There is
no sparsity or length restriction. Counts below use units of 2⁻¹⁴⁹.

The only machine premise is the low dword of the merge source at the two
insertions. The result classifies the discarded converter inputs. It does
not model an intervening loop, MXCSR flags, traps or the later multiply.
-/

namespace AsIf.X86.PinBound
open Format Grid Optimizations.NVScale Optimizations.NVMinimal

/-- Exact criterion for an interval of magnitudes to be invariant under
nearest-even rounding after increments of magnitude at most `d`. Only the
spacing *above* the endpoint matters, including at a power of two. -/
theorem round_cap_iff (f : Format) {i : Nat} (hi : i < f.inf) (d : Nat) :
    (∀ z ≤ value f.n i + d, round f 1 z ≤ i) ↔
      2*d < spacing f.n i ∨ (2*d = spacing f.n i ∧ i % 2 = 0) := by
  have atMax : round f 1 (value f.n i + d) ≤ i ↔
      2*d < spacing f.n i ∨ (2*d = spacing f.n i ∧ i % 2 = 0) := by
    have cut := (round_correct f (by decide : 0 < 1) (value f.n i + d)).2 i hi
    rw [Nat.one_mul, Nat.one_mul, Grid.step f.nt] at cut
    unfold Above at cut
    omega
  rw [← atMax]
  exact ⟨fun h => h _ (Nat.le_refl _), fun h _ hz =>
    Nat.le_trans (round_mono f (by decide) (by decide) (Nat.mul_le_mul_left 1 hz)) h⟩

private theorem round_point (f : Format) {i : Nat} (hi : i < f.inf) :
    round f 1 (value f.n i) = i := by
  simpa only [Nat.one_mul] using round_exact f (by decide : 0 < 1) (Nat.le_of_lt hi)

/-- Rounding preserves a power-of-two lattice. Below the binade with
spacing 2^e the value is exact. From there on every spacing is a multiple
of 2^e. The condition on the binade ensures it exists in the format. -/
theorem round_lattice (f : Format) {e z : Nat} (fits : f.n * (e + 1) < f.inf)
    (h : 2^e ∣ z) : 2^e ∣ value f.n (round f 1 z) := by
  have edge : value f.n (f.n * (e + 1)) = f.n * 2^e := by
    simp [value, spacing, Nat.mul_div_cancel_left _ f.nt]
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_comm (2^e)]
  rcases Nat.lt_or_ge m f.n with lt | ge
  · have hi := monotone f.nt (Nat.le_sub_one_of_lt fits)
    rw [edge] at hi
    obtain ⟨k, fin, hk⟩ := EFT.exists_code_of_mant f (m := m) (by omega)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt lt)) hi)
    rw [← hk, round_point f fin, hk]
    exact Nat.dvd_mul_left _ _
  · have cmp := round_mono f (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_right (2^e) ge))
    rw [← edge, round_point f fits] at cmp
    have div := Nat.div_le_div_right (c := f.n) cmp
    rw [Nat.mul_div_cancel_left _ f.nt] at div
    rw [value, spacing]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (Nat.dvd_mul_left ..)

private abbrev F := binary32

/-- The maximal raw dot, E4M3FN scale and binary16 scale already suffice
for a strict bound of 2³⁹ in real units. -/
theorem group_bounds (g : Group) :
    (2 : Int)^115 ∣ total g.terms ∧ (total g.terms).natAbs < 2^188 := by
  rw [g.sum, productUnits]
  constructor
  · rw [Int.natCast_mul, Int.natCast_pow]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_left ..)
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hs := monotone (n := 8) (by decide) (show g.s.val ≤ 126 by omega)
    have hd := monotone binary16.nt (Nat.le_sub_one_of_lt g.d.isLt)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul g.bound
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hd))) (by decide)

/-- The positive endpoint 0x5f000000 encodes 2⁶³, with upward spacing
2⁴⁰. A group cannot push the rounded magnitude past this endpoint. -/
private theorem cap {z : Nat} (h : z ≤ 2^212 + 2^188) :
    round F 1 z ≤ 0x5f000000 :=
  (round_cap_iff F (i := 0x5f000000) (by decide) (2^188)).mpr (by decide) z h

private theorem rn_abs (v : Int) :
    (rn v).natAbs = value F.n (round F 1 v.natAbs) := by
  have hs := Nat.lt_of_le_of_lt (round_correct F (by decide : 0 < 1) v.natAbs).1 F.room
  rw [rn, word, EFT.signedVal_pack F _ hs]
  split <;> simp

/-- Witness the accumulator by the exact sum just before its last rounding. -/
def Bounded (w : Nat) : Prop :=
  ∃ v : Int, w = word v ∧ (2 : Int)^115 ∣ v ∧ v.natAbs ≤ 2^212 + 2^188

private theorem word_zero : word 0 = 0 := by
  simpa [word, pack, value, F] using round_point F (i := 0) (by decide)

theorem Bounded.zero : Bounded 0 := ⟨0, word_zero.symm, by decide, by decide⟩

/-- The decoded accumulator is a multiple of 2⁻³⁴ and has magnitude at
most 2⁶³, even when the last FMA was inexact. -/
theorem Bounded.decoded {w : Nat} (h : Bounded w) :
    (2 : Int)^115 ∣ EFT.signedVal binary32 w ∧
    (EFT.signedVal binary32 w).natAbs ≤ 2^212 := by
  obtain ⟨v, rfl, grid, hi⟩ := h
  change (2 : Int)^115 ∣ rn v ∧ (rn v).natAbs ≤ 2^212
  rw [← Int.natAbs_dvd_natAbs, rn_abs]
  exact ⟨round_lattice F (e := 115) (by decide) (Int.natAbs_dvd_natAbs.mpr grid),
    monotone F.nt (cap hi)⟩

theorem Bounded.step {w : Nat} (h : Bounded w) (nan : Nat) (g : Group) :
    Bounded (g.step nan w) := by
  obtain ⟨grid, hi⟩ := h.decoded
  obtain ⟨v, rfl, _, hv⟩ := h
  obtain ⟨ggrid, ghi⟩ := group_bounds g
  refine ⟨total g.terms + rn v, g.step_word nan (Nat.le_trans hv (by decide)),
    Int.dvd_add ggrid grid, ?_⟩
  rw [Nat.add_comm (2^212)]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (Nat.le_of_lt ghi) hi)

/-- Left to right within one accumulator lane, before any horizontal sum. -/
def run (nan : Nat) (gs : List Group) : Nat :=
  gs.foldl (fun w g => g.step nan w) 0

theorem bounded (nan : Nat) (gs : List Group) : Bounded (run nan gs) :=
  gs.foldlRecOn (motive := Bounded) (fun w g => g.step nan w) Bounded.zero
    (fun _ h g _ => h.step nan g)

/-- The accumulator is +0 or has magnitude code between the encodings
of 2⁻³⁴ and 2⁶³. The sign bit is unrestricted for nonzero values. -/
theorem Bounded.range {w : Nat} (h : Bounded w) :
    w < 2^32 ∧ (w = 0 ∨ (0x2e800000 ≤ w % 0x80000000 ∧ w % 0x80000000 ≤ 0x5f000000)) := by
  obtain ⟨v, rfl, grid, hi⟩ := h
  have top := cap hi
  have hs := Nat.lt_of_le_of_lt top (show 0x5f000000 < F.sign by decide)
  constructor
  · change (if decide (v < 0) then 0x80000000 + round F 1 v.natAbs else
      round F 1 v.natAbs) < 2^32
    split <;> omega
  · by_cases z : v = 0
    · left
      rw [z, word_zero]
    right
    have lo : value F.n 0x2e800000 ≤ v.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr z) (Int.natAbs_dvd_natAbs.mpr grid)
    have low := round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left 1 lo)
    rw [round_point F (by decide)] at low
    change 0x2e800000 ≤ word v % F.sign ∧ word v % F.sign ≤ 0x5f000000
    rw [word, (Format.packed _ hs).1]
    exact ⟨low, top⟩

private theorem step_zero (g : Group) (nan : Nat) :
    g.step nan 0 = word (total g.terms) := by
  have eq := g.step_word nan (v := 0) (by decide)
  have zero : rn 0 = 0 := by rw [rn, word_zero]; rfl
  rw [word_zero, zero, Int.add_zero] at eq
  exact eq

/-- One half unit with the least nonzero scale codes, both subnormal. -/
def leastGroup : Group := ⟨1, ⟨1, by decide⟩, [⟨1, 1, by decide⟩], by decide⟩

private theorem least_word : word ((2 : Int)^115) = 0x2e800000 := by
  have point := round_point F (i := 0x2e800000) (by decide)
  rw [show value F.n 0x2e800000 = 2^115 by decide] at point
  simp only [word, pack, show decide ((2 : Int)^115 < 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, show ((2 : Int)^115).natAbs = 2^115 by decide]
  exact point

/-- The lower endpoint is attained in a single update. -/
theorem lower_endpoint (nan : Nat) : run nan [leastGroup] = 0x2e800000 := by
  have exactValue : total leastGroup.terms = (2 : Int)^115 := by decide
  simp only [run, List.foldl_cons, List.foldl_nil, step_zero, exactValue, least_word]

/-- Reinterpret the upper 16 bits, without a floating-point conversion. -/
theorem high_word {v : Zmm} {i : Nat} (h : Bounded (v.dword i).toNat) :
    (v (2*i+1)).toNat = 0 ∨
      (0x2e80 ≤ (v (2*i+1)).toNat % 0x8000 ∧ (v (2*i+1)).toNat % 0x8000 ≤ 0x5f00) := by
  have := h.range.2
  rw [Pins.upper_word]
  omega

/-- The register equality is enough even when all other dwords are
arbitrary. Packing the prefix into 32 bits loses no information. -/
theorem prefix_bounded (nan : Nat) (gs : List Group) (k : Nat) {v : Zmm}
    (h : v.dword 0 = BitVec.ofNat 32 (run nan (gs.take k))) :
    Bounded (v.dword 0).toNat := by
  have b := bounded nan (gs.take k)
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.range.1]
  exact b

def NormalOrZero (w : Word) : Prop :=
  w.toNat = 0 ∨ (0x0400 ≤ w.toNat % 0x8000 ∧ w.toNat % 0x8000 < 0x7c00)

/-- Both discarded converter inputs are +0 or normal binary16 words.
The inserted words themselves are unrestricted. -/
theorem discarded (nan : Nat) (gs : List Group) (k : Nat) {a : Zmm}
    (h : a.dword 0 = BitVec.ofNat 32 (run nan (gs.take k))) (x y : Word) :
    let v := Pins.unpcklwd (Pins.pinsrw a x 0) (Pins.pinsrw a y 0)
    NormalOrZero (v 2) ∧ NormalOrZero (v 3) := by
  have hi : NormalOrZero (a 1) := by
    have bound := high_word (prefix_bounded nan gs k h)
    simp only [Nat.mul_zero, Nat.zero_add] at bound
    unfold NormalOrZero
    omega
  exact ⟨hi, hi⟩

theorem discarded_finite (nan : Nat) (gs : List Group) (k : Nat) {a : Zmm}
    (h : a.dword 0 = BitVec.ofNat 32 (run nan (gs.take k))) (x y : Word) :
    let v := Pins.unpcklwd (Pins.pinsrw a x 0) (Pins.pinsrw a y 0)
    (v 2).toNat % 0x8000 < 0x7c00 ∧ (v 3).toNat % 0x8000 < 0x7c00 := by
  apply (Pins.discarded_finite_iff a x y).mpr
  have := (prefix_bounded nan gs k h).range.2
  omega

end AsIf.X86.PinBound
