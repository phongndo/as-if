import AsIf.Machine.Math32.Cases
import AsIf.MathCore.Source

/-!
The reduced argument of the binary32 circular functions is at most `2^26` and no NaN, for every
argument of `asif_mc_trig_reduce` and of `asif_bessel_payne_hanek`. The true bound is near `pi/4`.
The condition of `asif_mc_sincos_reduced` needs only that `20.37 * hi` fits in an integer of 32
bits.
-/

namespace AsIf.Machine.TrigRange

open AsIf.MathCore

/-- The magnitudes up to `2^26`. -/
local notation "small" => ([(0, 0x4c800000), (0x80000000, 0xcc800000)] : List (Nat × Nat))

/-- The end of `asif_mc_payne_hanek`: the fraction `f` of a quarter turn as a pair of floats, times
`pi/2`. -/
def frac (f : W64) (n : W) : DF :=
  let fhi_u : W := (BitVec.setWidth 32 (f >>> 32))
  let flo_u : W := (BitVec.setWidth 32 f)
  let a0 : W := (fmul (ofUInt (fhi_u >>> 16)) 0x37800000#32)
  let a1 : W := (fmul (ofUInt (fhi_u &&& 0xffff#32)) 0x2f800000#32)
  let a2 : W := (fmul (ofUInt (flo_u >>> 16)) 0x27800000#32)
  let a3 : W := (fmul (ofUInt (flo_u &&& 0xffff#32)) 0x1f800000#32)
  let fdf : DF := (asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3))
  let fdf : DF := cond (n != 0) ⟨fneg fdf.hi, fneg fdf.lo⟩ fdf
  asif_df_add_f (asif_df_mul fdf (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)) (fmul fdf.hi 0xa6f72ced#32)

theorem frac_hi (f : W64) (n : W) : Span.Is (frac f n).hi small := by
  unfold frac
  cases n != 0 <;> simp only [Bool.cond_true, Bool.cond_false, Cases.askSpan]

theorem payne_frac (x : W) : ∃ f n, (asif_mc_payne_hanek x).2 = frac f n := by
  unfold asif_mc_payne_hanek
  dsimp only
  generalize ((_ : W64) >>> (63 : Nat) != 0 : Bool) = c
  generalize (x >>> 31 != 0 : Bool) = s
  cases c <;> cases s <;> exact ⟨_, _, rfl⟩

theorem payne_hi (x : W) : Span.Is (asif_mc_payne_hanek x).2.hi small := by
  obtain ⟨f, n, e⟩ := payne_frac x
  rw [e]
  exact frac_hi f n

/-- The middle branch of `asif_mc_trig_reduce`. -/
def middle (x : W) : DF :=
  let kf : W := (rintf (fmul x 0x3f22f983#32))
  let p0 : DF := (asif_df_2prod (fneg kf) 0x3fc90fdb#32)
  let p1 : DF := (asif_df_2prod (fneg kf) 0xb33bbd2e#32)
  let p2 : W := (fmul (fneg kf) 0xa6f72ced#32)
  asif_df_add_f (asif_df_add (asif_df_add_f p0 x) p1) p2

theorem middle_hi {x : W} (h : Span.Is x [(0x3f490fdb, 0x46ffffff), (0xbf490fdb, 0xc6ffffff)]) :
    Span.Is (middle x).hi small := by
  unfold middle
  simp only [Cases.askSpan]

theorem trig_reduce_hi (x : W) : Span.Is (asif_mc_trig_reduce x).2.hi small := by
  unfold asif_mc_trig_reduce
  dsimp only
  cases a : BitVec.ult (x &&& 0x7fffffff#32) 0x3f490fdb#32 with
  | true =>
    rw [Bool.cond_true]
    show Span.Is x small
    simp only [BitVec.ult, decide_eq_true_eq, Range32.abs_toNat, BitVec.toNat_ofNat] at a
    show Span.mem x.toNat small = true
    simp only [Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff]
    have := x.isLt
    omega
  | false =>
    rw [Bool.cond_false]
    cases b : BitVec.ule 0x47000000#32 (x &&& 0x7fffffff#32) with
    | true =>
      rw [Bool.cond_true]
      exact payne_hi x
    | false =>
      rw [Bool.cond_false]
      refine middle_hi ?_
      simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, Range32.abs_toNat,
        BitVec.toNat_ofNat] at a b
      show Span.mem x.toNat _ = true
      simp only [Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff]
      have := x.isLt
      omega

/-- The end of `asif_bessel_payne_hanek`: the same with a scale `2^-sh`. -/
def scaled (f : W64) (sh n : W) : DF :=
  let fhi_u : W := (BitVec.setWidth 32 (f >>> 32))
  let flo_u : W := (BitVec.setWidth 32 f)
  let a0 : W := (fmul (ofUInt (fhi_u >>> 16)) 0x37800000#32)
  let a1 : W := (fmul (ofUInt (fhi_u &&& 0xffff#32)) 0x2f800000#32)
  let a2 : W := (fmul (ofUInt (flo_u >>> 16)) 0x27800000#32)
  let a3 : W := (fmul (ofUInt (flo_u &&& 0xffff#32)) 0x1f800000#32)
  let fdf : DF := (asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3))
  let sc : W := ((127#32 - sh) <<< 23)
  let fdf : DF := cond (BitVec.slt 0#32 sh) ⟨fmul fdf.hi sc, fmul fdf.lo sc⟩ fdf
  let fdf : DF := cond (n != 0) ⟨fneg fdf.hi, fneg fdf.lo⟩ fdf
  asif_df_add_f (asif_df_mul fdf (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)) (fmul fdf.hi 0xa6f72ced#32)

theorem scaled_hi (f : W64) {sh : W} (n : W) (h : sh.toNat ≤ 64) :
    Span.Is (scaled f sh n).hi small := by
  have s : Span.Is ((127#32 - sh) <<< 23) [(0, 0x3f800000)] := by
    have e : ((127#32 - sh) <<< 23).toNat = (127 - sh.toNat) * 2^23 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    show Span.mem ((127#32 - sh) <<< 23).toNat _ = true
    simp only [Span.mem, Bool.or_false, Span.within_iff, e]
    omega
  unfold scaled
  dsimp only
  generalize (127#32 - sh) <<< 23 = sc at s ⊢
  cases BitVec.slt 0#32 sh <;> cases n != 0 <;>
    simp only [Bool.cond_true, Bool.cond_false, Cases.askSpan]

theorem clzll_le (a : W64) : (clzll a).toNat ≤ 64 := by
  unfold clzll
  rw [BitVec.toNat_ofNat]
  omega

/-- `asif_bessel_payne_hanek` behind its loops, first the distance to the next quarter turn. -/
def borrow (b1 b2 b3 b4 : W) : W × W × W × W × W :=
  let f0 : W := (b1 &&& 0x3fffffff#32)
  let f1 : W := b2
  let f2 : W := b3
  let f3 : W := b4
  let neg_r : W := 0#32
  cond ((f0 &&& 0x20000000#32) != 0)
    (let f0 := (f0 &&& 0x1fffffff#32)
    (f0, neg_r, f3, f2, f1))
    (let neg_r := 1#32
    let t3 : W64 := (0#64 - (BitVec.setWidth 64 f3))
    let f3 := (BitVec.setWidth 32 t3)
    let c := (t3 >>> 63)
    let t2 : W64 := ((0#64 - (BitVec.setWidth 64 f2)) - c)
    let f2 := (BitVec.setWidth 32 t2)
    let c := (t2 >>> 63)
    let t1 : W64 := ((0#64 - (BitVec.setWidth 64 f1)) - c)
    let f1 := (BitVec.setWidth 32 t1)
    let c := (t1 >>> 63)
    let f0 := (BitVec.setWidth 32 ((0x20000000#64 - (BitVec.setWidth 64 f0)) - c))
    (f0, neg_r, f3, f2, f1))

/-- The first 64 bits of the fraction from its first one bit, and the place of that bit. -/
def shifted (top64 bot62 : W64) : W64 × W :=
  let sh : W := 0#32
  cond (top64 == 0#64)
    (let top64 := (bot62 <<< 2)
    let sh := 64#32
    (top64, sh))
    (let lz : W := (clzll top64)
    let (top64, sh) :=
      cond (BitVec.slt 0#32 lz)
        (let top64 := ((top64 <<< lz.toNat) ||| (bot62 >>> (62#32 - lz).toNat))
        let sh := lz
        (top64, sh))
        ((top64, sh))
    (top64, sh))

def behind (b1 b2 b3 b4 : W) : W × DF :=
  let q : W := ((b1 >>> 30) &&& 3#32)
  let (f0, neg_r, f3, f2, f1) := borrow b1 b2 b3 b4
  let top64 : W64 := ((((BitVec.setWidth 64 f0) <<< 34) ||| ((BitVec.setWidth 64 f1) <<< 2)) |||
    (BitVec.setWidth 64 (f2 >>> 30)))
  let bot62 : W64 := (((BitVec.setWidth 64 (f2 &&& 0x3fffffff#32)) <<< 32) |||
    (BitVec.setWidth 64 f3))
  let (top64, sh) := shifted top64 bot62
  (q, scaled top64 sh neg_r)

theorem bessel_behind (x : W) :
    ∃ b1 b2 b3 b4, asif_bessel_payne_hanek x = behind b1 b2 b3 b4 := ⟨_, _, _, _, rfl⟩

theorem shifted_le (t b : W64) : (shifted t b).2.toNat ≤ 64 := by
  unfold shifted
  dsimp only
  cases t == 0#64 with
  | true => exact Nat.le_refl 64
  | false =>
    dsimp only [Bool.cond_false]
    cases BitVec.slt 0#32 (clzll t) with
    | true => exact clzll_le t
    | false => exact Nat.zero_le 64

theorem behind_scaled (b1 b2 b3 b4 : W) :
    ∃ f sh n, sh.toNat ≤ 64 ∧ (behind b1 b2 b3 b4).2 = scaled f sh n := by
  unfold behind
  generalize borrow b1 b2 b3 b4 = p
  obtain ⟨f0, n, f3, f2, f1⟩ := p
  dsimp only
  generalize h : shifted _ _ = s
  obtain ⟨t, sh⟩ := s
  have k : (shifted _ _).2 = sh := congrArg Prod.snd h
  exact ⟨t, sh, n, k ▸ shifted_le _ _, rfl⟩

/-- The reduced argument of `asif_bessel_payne_hanek` is at most `2^26` and no NaN. -/
theorem bessel_hi (x : W) : Span.Is (asif_bessel_payne_hanek x).2.hi small := by
  obtain ⟨b1, b2, b3, b4, k⟩ := bessel_behind x
  obtain ⟨f, sh, n, h, e⟩ := behind_scaled b1 b2 b3 b4
  rw [k, e]
  exact scaled_hi f n h

end AsIf.Machine.TrigRange
