import AsIf.Optimizations.OddFMA
import AsIf.Optimizations.BF16Lift

/-!
One lane of the directed FMA sequence. The two FMAs use independent
binary32 NaN encodings. The low-bit test is on the raw downward result.
For BF16 we also derive exact widening from a shift and instantiate
narrowing with the corrected x86 conversion.
-/

namespace AsIf.Odd
open Grid Fused X86

def selectOdd (l u : DWord) := if l &&& 1 == 0 then u else l

theorem bits (l u : DWord) :
    (selectOdd l u).toNat = pick l.toNat u.toNat := by
  simp only [selectOdd, beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and, pick]
  change (if l.toNat &&& 1 = 0 then u else l).toNat = _
  rw [Nat.and_one_is_mod]
  split <;> split <;> omega

def run (lo hi : DWord) (a b c : Exact) : DWord :=
  selectOdd (BitVec.ofNat 32 (fma .binary32 .downward lo.toNat a b c))
            (BitVec.ofNat 32 (fmaUp .binary32 hi.toNat a b c))

def wideNaN (x : DWord) := 0x7f800000 < x.toNat % 0x80000000

theorem run_eq {f : Format} (h : Extension f .binary32) {lo hi : DWord}
    (hl : wideNaN lo) (hu : wideNaN hi) (nan : Nat) (a b c : Exact) :
    shrink h nan (run lo hi (a.scale h.gap) (b.scale h.gap) (c.scale h.gap)).toNat =
      fma f .nearest nan a b c := by
  have low (a b c : Exact) : fma .binary32 .downward lo.toNat a b c < 2^32 :=
    write_bound (f := .binary32) lo.isLt _ _
  have high (a b c : Exact) : fmaUp .binary32 hi.toNat a b c < 2^32 :=
    up_bound (g := .binary32) hi.isLt _
  rw [run, bits, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (low ..),
    Nat.mod_eq_of_lt (high ..)]
  exact scaled h hl hu nan a b c

def halfLane (na nb nc lo hi : DWord) (nan : Word) (a b c : Word) :=
  let cvt n x := read .binary32 (widen half n x)
  shrink half nan.toNat
    (run lo hi (cvt na.toNat a.toNat) (cvt nb.toNat b.toNat) (cvt nc.toNat c.toNat)).toNat

theorem half_correct {na nb nc lo hi : DWord} (ha : wideNaN na) (hb : wideNaN nb)
    (hc : wideNaN nc) (hl : wideNaN lo) (hu : wideNaN hi) (nan a b c : Word) :
    halfLane na nb nc lo hi nan a b c =
      fma .binary16 .nearest nan.toNat (read .binary16 a.toNat)
        (read .binary16 b.toNat) (read .binary16 c.toNat) := by
  simp only [halfLane, read_widen half ha, read_widen half hb, read_widen half hc]
  exact run_eq half hl hu nan.toNat _ _ _

def shiftIn (x : Word) : DWord := x.setWidth 32 <<< 16

theorem shiftIn_nat (x : Word) : (shiftIn x).toNat = 65536 * x.toNat := by
  have bound : x.toNat < 65536 := x.isLt
  rw [shiftIn, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  change (x.toNat % 4294967296 * 65536) % 4294967296 = _
  omega

theorem read_shift (x : Word) :
    read .binary32 (shiftIn x).toNat = (read .bfloat16 x.toNat).scale bfloat.gap := by
  have bound : x.toNat < 65536 := x.isLt
  have v (m : Nat) : value 0x800000 (65536*m) = 65536 * value 128 m := by
    rw [refine_value 128 65536 _, Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_mod_right, Nat.zero_mul, Nat.add_zero]
  rw [shiftIn_nat]
  let dec (n inf : Nat) (s : Bool) (m : Nat) : Exact :=
    if inf < m then .nan else if m = inf then .infinity s
    else .finite (if s then -↑(value n m) else ↑(value n m)) s
  change dec 0x800000 0x7f800000 (decide (2147483648 ≤ 65536 * x.toNat))
      (65536 * x.toNat % 2147483648) =
    (dec 128 0x7f80 (decide (32768 ≤ x.toNat)) (x.toNat % 32768)).scale 16
  rw [show 65536 * x.toNat % 2147483648 = 65536 * (x.toNat % 32768) by omega,
    show decide (2147483648 ≤ 65536 * x.toNat) = decide (32768 ≤ x.toNat) by
      apply Bool.eq_iff_iff.mpr; simp; omega]
  unfold dec
  simp only [v,
    show (2139095040 < 65536 * (x.toNat % 32768)) = (32640 < x.toNat % 32768) by
      apply propext; omega,
    show (65536 * (x.toNat % 32768) = 2139095040) = (x.toNat % 32768 = 32640) by
      apply propext; omega]
  split
  · rfl
  split
  · rfl
  split <;> simp only [Exact.scale, Int.natCast_mul, Int.mul_neg, show 2^16 = 65536 from rfl,
    Int.mul_comm]

private theorem nearest (x : DWord) (hx : x.toNat % 0x80000000 < 0x7f800000) :
    round .bfloat16 65536 (value 0x800000 (x.toNat % 0x80000000)) =
      BF16.spec x % 0x8000 := by
  have ⟨_, b, cut⟩ := BF16.finite x hx
  let r := round .bfloat16 65536 (value 0x800000 (x.toNat % 0x80000000))
  have ⟨bound, mid⟩ := round_correct .bfloat16 (by decide : 0 < 65536)
    (value 0x800000 (x.toNat % 0x80000000))
  have same (i : Nat) (hi : i < 0x7f80) : i < r ↔ i < BF16.spec x % 0x8000 :=
    (mid i hi).trans (cut i).symm
  change r ≤ 0x7f80 at bound
  change r = _
  rcases Nat.lt_trichotomy r (BF16.spec x % 0x8000) with l | e | g
  · exact False.elim (Nat.lt_irrefl _ ((same _ (by omega)).mpr l))
  · exact e
  · exact False.elim (Nat.lt_irrefl _ ((same _ (by omega)).mp g))

def packOut (x : DWord) := BF16.restore (BF16.tiny x) (neBF16 (BF16.raiseTiny x))

theorem packOut_correct (x : DWord) :
    ∃ nan : Word, 0x7fc0 ≤ nan.toNat % 0x8000 ∧
      (packOut x).toNat = shrink bfloat nan.toNat x.toNat := by
  rw [packOut, BF16.lift_correct]
  have bound : x.toNat < 0x100000000 := x.isLt
  have sign : x.toNat / 0x80000000 ≤ 1 := by omega
  change ∃ n : Word, 0x7fc0 ≤ n.toNat % 0x8000 ∧
    BF16.spec x = if 0x7f800000 < x.toNat % 0x80000000 then n.toNat
      else if x.toNat % 0x80000000 = 0x7f800000 then
        Format.bfloat16.pack (decide (0x80000000 ≤ x.toNat)) 0x7f80
      else Format.bfloat16.pack (decide (0x80000000 ≤ x.toNat))
        (round .bfloat16 65536 (value 0x800000 (x.toNat % 0x80000000)))
  rcases Nat.lt_trichotomy (x.toNat % 0x80000000) 0x7f800000 with lt | eq | gt
  · refine ⟨0x7fc0, by decide, ?_⟩
    have := (BF16.finite x lt).1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), nearest x lt]
    simp only [Format.pack, decide_eq_true_eq, show Format.bfloat16.sign = 0x8000 from rfl]
    split <;> omega
  · refine ⟨0x7fc0, by decide, ?_⟩
    rw [BF16.infinity x eq, ite_eq_right (by omega), ite_eq_left eq]
    simp only [Format.pack, decide_eq_true_eq, show Format.bfloat16.sign = 0x8000 from rfl]
    split <;> omega
  · refine ⟨BitVec.ofNat 16 (BF16.spec x), ?_, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BF16.fits x), BF16.nan x gt]
      omega
    · rw [ite_eq_left gt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BF16.fits x)]

def bfloatLane (lo hi : DWord) (a b c : Word) :=
  let ext x := read .binary32 (shiftIn x).toNat
  packOut (run lo hi (ext a) (ext b) (ext c))

theorem bfloat_correct {lo hi : DWord} (hl : wideNaN lo) (hu : wideNaN hi)
    (a b c : Word) :
    ∃ nan : Word, 0x7fc0 ≤ nan.toNat % 0x8000 ∧
      (bfloatLane lo hi a b c).toNat =
        fma .bfloat16 .nearest nan.toNat (read .bfloat16 a.toNat)
          (read .bfloat16 b.toNat) (read .bfloat16 c.toNat) := by
  simp only [bfloatLane, read_shift]
  obtain ⟨n, hn, eq⟩ := packOut_correct (run lo hi
    ((read .bfloat16 a.toNat).scale bfloat.gap)
    ((read .bfloat16 b.toNat).scale bfloat.gap)
    ((read .bfloat16 c.toNat).scale bfloat.gap))
  exact ⟨n, hn, eq.trans (run_eq bfloat hl hu n.toNat _ _ _)⟩

/-- Tempting, cheaper replacement: use one wide nearest-even FMA. -/
def viaNearest {f g : Format} (h : Extension f g) (a b c : Nat) :=
  let ext x := read g (widen h (g.inf+1) x)
  shrink h (f.inf+1) (fma g .nearest (g.inf+1) (ext a) (ext b) (ext c))

set_option exponentiation.threshold 2048 in
def bfloat64 : Extension .bfloat16 .binary64 :=
  ⟨941, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem double_rounding_bfloat :
    fma .bfloat16 .nearest 0x7fc0 (read .bfloat16 0x3fc0)
      (read .bfloat16 0x3f83) (read .bfloat16 0x1780) = 0x3fc5 ∧
    viaNearest bfloat 0x3fc0 0x3f83 0x1780 = 0x3fc4 ∧
    viaNearest bfloat64 0x3fc0 0x3f83 0x1780 = 0x3fc4 := by decide +kernel

theorem double_rounding_half :
    fma .binary16 .nearest 0x7e00 (read .binary16 0x6e00)
      (read .binary16 0x3c03) (read .binary16 0x0400) = 0x6e05 ∧
    viaNearest half 0x6e00 0x3c03 0x0400 = 0x6e04 := by decide +kernel

end AsIf.Odd
