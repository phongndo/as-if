import AsIf.MathCore.AtanpiMain
import AsIf.MathCore.AtanpiRuns

/-!
Arguments below `2^-25`: `atanpif` rounds `x/π`. With `x = M/2^(23+K)` the product `M/2^23/π` lies in
`[0.3, 0.7)`, and one sweep of `M` covers every `K`. The units are `2^-224`.
-/

namespace AsIf.Atanpi
open MathCore EFT EFT.Lane Alg Packed Sweep Grid Poly

set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option Elab.async false

/-- `M*rate` is `M/2^23/π`. -/
def rate : Nat := 2*invPi

/-- The product of the stored pair with the significand `M/2^23`. -/
def scaled (M : Nat) : DF := asif_df_mul_f invPair (BitVec.ofNat 32 (0x3f800000 + (M - 2^23)))

/-- Significands from `m0` up to `m1`. The results are compared with the odd multiples of
`half = 2^(224-a)`, or, for subnormal results, with the even ones. -/
structure Tiny where
  m0 : Nat
  m1 : Nat
  blocks : Nat
  a : Nat
  low : Bool
  skip : List Nat

/-- The significand of `π/2`: the products reach `1/2` there. -/
def cross : Nat := 13176795

def tinies : List Tiny := [
  ⟨8388608, 13176795, 147, 26, false, [2020191, 2306793, 2593395]⟩,
  ⟨13176795, 16777216, 110, 25, false, [2794656]⟩,
  ⟨8388608, 13176795, 147, 26, true, [2163492, 2450094]⟩,
  ⟨13176795, 16777216, 110, 25, true, [2508054, 3081258]⟩]

/-- The room for `arctan x - x`. -/
def roomOf (M : Nat) : Nat := if M < cross then 27*2^166 else 2^172

namespace Tiny

def half (u : Tiny) : Nat := 2^(224-u.a)
def offset (u : Tiny) : Int := if u.low then 0 else u.half

def range (u : Tiny) : Bool :=
  Nat.ble (2^23) u.m0 && Nat.ble u.m1 (2^24) && Nat.ble u.m1 (u.m0 + u.blocks*2^15) && Nat.ble 25 u.a &&
  Nat.ble u.a 26 && Nat.ble (2^222 + 2^177) (rate*u.m0) && decide ((2^25-1)*u.half + 2*2^177 < 2*(rate*u.m0)) &&
  decide (rate*(u.m1-1) + 2^177 < (2^25+1)*u.half)

noncomputable def clear (u : Tiny) : Bool :=
  forceMoments (moments 118 15) fun s =>
  sweep s 118 15 (153-u.a) 71 (2^177) u.blocks
    [rate*u.m0 + (if u.low then (u.half:Int) else 0), rate, 0, 0] u.skip

/-- The largest boundary `c` up to `V` is below `P`, and the next one is above `P`. A tie goes up. -/
def inside (P V per off : Int) (tie : Bool) (room : Nat) : Bool :=
  let q := (V-off)/per
  (decide (q*per+off < V) || (tie && decide (q%2 = 1))) && decide (q*per+off + room < P) &&
    decide (P + room < q*per+off + per)

noncomputable def pointOk (u : Tiny) (n : Nat) : Bool :=
  forceNat (u.m0+n) fun M => Nat.ble u.m1 M || dfMulWordF invPair (BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) fun r =>
  forceInt ((val r.hi + val r.lo)*2^75) fun V => forceInt (rate*M) fun P =>
  inside P V (2*u.half) u.offset (!u.low) (roomOf M + 2^144)

end Tiny

theorem tiny_range : (tinies.all Tiny.range) = true := by decide +kernel
theorem tiny_clear : (tinies.all Tiny.clear) = true := by decide +kernel
theorem tiny_points : (tinies.all fun u => u.skip.all u.pointOk) = true := by decide +kernel

/-- `Agree` for the boundary number `z`, where only a tie at an odd significand is allowed. -/
def Side (P V per off : Int) (tie : Bool) (z : Int) : Prop :=
  (z*per+off < V ∧ z*per+off + 2^144 < P) ∨ (V < z*per+off ∧ P + 2^144 < z*per+off) ∨
    (tie = true ∧ z%2 = 1 ∧ V = z*per+off ∧ z*per+off + 2^144 < P)

theorem inside_sound {P P' V per off : Int} {tie : Bool} {room : Nat} (pos : 0 < per)
    (h : Tiny.inside P V per off tie (room + 2^144) = true) (near : (P' - P).natAbs ≤ room) (z : Int) :
    Side P' V per off tie z := by
  unfold Tiny.inside at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  have up := Int.lt_ediv_add_one_mul_self (V-off) pos
  have down := Int.ediv_mul_le (V-off) (show per ≠ 0 by omega)
  generalize (V-off)/per = q at *
  rw [Int.add_mul, Int.one_mul] at up
  unfold Side
  rcases Int.lt_trichotomy z q with hz | hz | hz
  · have := Int.mul_le_mul_of_nonneg_right (show z+1 ≤ q by omega) (Int.le_of_lt pos)
    rw [Int.add_mul, Int.one_mul] at this
    left; omega
  · subst hz
    rcases a with a | ⟨t, a⟩
    · left; omega
    · by_cases l : z*per+off < V
      · left; omega
      · right; right; exact ⟨t, a, by omega, by omega⟩
  · have := Int.mul_le_mul_of_nonneg_right (show q+1 ≤ z by omega) (Int.le_of_lt pos)
    rw [Int.add_mul, Int.one_mul] at this
    right; left; omega

theorem room_small (M : Nat) : roomOf M + 2^144 < 2^177 := by
  unfold roomOf; split <;> decide

/-- Every boundary is on the same side of the unrounded product and of all numbers near `x/π`. -/
theorem tiny_side {u : Tiny} (hu : u ∈ tinies) {M : Nat} (lo : u.m0 ≤ M) (hi : M < u.m1) {P : Int}
    (near : ((val (scaled M).hi + val (scaled M).lo)*2^75 - (rate*M : Nat)).natAbs < 2^177)
    (hP : (P - (rate*M : Nat)).natAbs ≤ roomOf M) (z : Int) :
    Side P ((val (scaled M).hi + val (scaled M).lo)*2^75) (2*u.half) u.offset (!u.low) z := by
  have r := List.all_eq_true.mp tiny_range u hu
  have c := List.all_eq_true.mp tiny_clear u hu
  have p := List.all_eq_true.mp tiny_points u hu
  have half0 : (0:Int) < u.half := by unfold Tiny.half; exact_mod_cast Nat.pow_pos (by decide)
  have small := room_small M
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le lo
  unfold Tiny.range at r
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, count⟩, a25⟩, a26⟩, -⟩, -⟩, -⟩ := r
  by_cases mem : n ∈ u.skip
  · have ok := List.all_eq_true.mp p n mem
    unfold Tiny.pointOk at ok
    have inside : Nat.ble u.m1 (u.m0+n) = false := by
      rw [Bool.eq_false_iff]; intro b; have := Nat.le_of_ble_eq_true b; omega
    rw [forceNat_eq, inside, Bool.false_or, dfMulWordF_eq, forceInt_eq, forceInt_eq] at ok
    exact inside_sound (by omega) ok (by rw [← Int.natCast_mul]; exact hP) z
  · unfold Tiny.clear at c
    rw [forceMoments_eq] at c
    have ev : eval [rate*u.m0 + (if u.low then (u.half:Int) else 0), rate, 0, 0] n =
        (rate*(u.m0 + n) : Nat) + (if u.low then (u.half:Int) else 0) := by
      simp only [eval]; push_cast; grind
    have H : (2:Int)^(153-u.a+71) = u.half := by
      unfold Tiny.half; rw [show 224-u.a = 153-u.a+71 by omega]; push_cast; rfl
    have far := sweep_sound (moments_of 118 15) c (show n < u.blocks*2^15 by omega) mem (z := 2*z+1) (by omega)
    rw [ev, H] at far
    unfold Side Tiny.offset
    generalize (val (scaled (u.m0+n)).hi + val (scaled (u.m0+n)).lo)*2^75 = V at *
    generalize ((rate*(u.m0 + n) : Nat) : Int) = Q at *
    cases low : u.low
    · rw [low, ite_eq_right (by decide), show (2*z+1)*(u.half:Int) = z*(2*u.half) + u.half by grind] at far
      rw [ite_eq_right (by decide)]
      generalize z*(2*(u.half:Int)) = Z at *
      omega
    · rw [low, ite_eq_left rfl, show (2*z+1)*(u.half:Int) = z*(2*u.half) + u.half by grind] at far
      rw [ite_eq_left rfl]
      generalize z*(2*(u.half:Int)) = Z at *
      omega

/-- **The tiny branch**: scaling the product by `2^-K` rounds everything close to `M*rate`. -/
theorem tiny_right {u : Tiny} (hu : u ∈ tinies) {M K : Nat} (lo : u.m0 ≤ M) (hi : M < u.m1) {P : Int} {k : W}
    (fh : finite (scaled M).hi) (fl : finite (scaled M).lo)
    (n : fadd (scaled M).hi (scaled M).lo = (scaled M).hi) (hk : k.toInt = -(K:Int)) (k149 : K ≤ 149)
    (near : ((val (scaled M).hi + val (scaled M).lo)*2^75 - (rate*M : Nat)).natAbs < 2^177)
    (hP : (P - (rate*M : Nat)).natAbs ≤ roomOf M)
    (kind : if u.low then 151 ≤ K + u.a else K + u.a ≤ 150) :
    Right P 3 0 K (asif_mc_scale_df_pow2 (scaled M) k) := by
  have side := tiny_side hu lo hi near hP
  have r := List.all_eq_true.mp tiny_range u hu
  unfold Tiny.range at r
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨⟨⟨⟨m23, m24⟩, -⟩, a25⟩, a26⟩, floor⟩, bottom⟩, top⟩ := r
  have small := room_small M
  have b1 := Nat.mul_le_mul_left rate lo
  have b2 := Nat.mul_le_mul_left rate (show M ≤ u.m1 - 1 by omega)
  have half : u.half = 2^198 ∨ u.half = 2^199 := by
    unfold Tiny.half
    rcases (show u.a = 26 ∨ u.a = 25 by omega) with e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr rfl
  have hh : 2^(200+8*3-u.a) = u.half := by unfold Tiny.half; rfl
  unfold Tiny.offset at side
  generalize u.half = H at *
  generalize rate*M = Q at *
  generalize rate*u.m0 = Q0 at *
  generalize rate*(u.m1-1) = Q1 at *
  generalize roomOf M = R at *
  generalize scaled M = r at *
  have size : 2^147 ≤ val r.hi + val r.lo ∧ val r.hi + val r.lo ≤ 2^151 := by
    rcases half with e | e <;> subst e <;> constructor <;> omega
  obtain ⟨v, hv⟩ : ∃ v : Nat, val r.hi + val r.lo = v := ⟨(val r.hi + val r.lo).toNat, by omega⟩
  have y := scale_near (h := r.hi) (l := r.lo) (k := k) (p := 0) (q := K) fh fl n size.1 size.2
    (by omega) (by omega) (by omega)
  rw [hv, Int.natAbs_natCast] at y
  rw [hv] at side near
  change (asif_mc_scale_df_pow2 r k).toNat = _ at y
  generalize asif_mc_scale_df_pow2 r k = w at *
  have cast : ((v*2^(51+8*3) : Nat) : Int) = v*2^75 := by
    rw [Int.natCast_mul, show ((2^(51+8*3) : Nat) : Int) = 2^75 by decide +kernel]
  by_cases low : u.low = true
  · rw [ite_eq_left low] at kind
    refine right_low (a := u.a) y (by omega) (by omega) fun z => ?_
    have h2 : ((2^(201+8*3-u.a) : Nat) : Int) = 2*H := by
      rw [show 201+8*3-u.a = 200+8*3-u.a+1 by omega, Nat.pow_succ, hh]; push_cast; omega
    have s := side z
    unfold Side at s
    rw [low, ite_eq_left rfl] at s
    dsimp only
    rw [h2, cast]
    generalize z*(2*(H:Int)) = Z at *
    generalize (v:Int)*2^75 = V at *
    rcases s with s | s | ⟨t, -⟩
    · left; exact ⟨by omega, by omega⟩
    · right; exact ⟨by omega, by omega⟩
    · cases t
  · have low : u.low = false := Bool.eq_false_iff.mpr low
    rw [low, ite_eq_right (by decide)] at kind
    have d0 : ((2^(120+8*3) : Nat) : Int) = 2^144 := by decide +kernel
    refine right_normal (a := u.a) y (by omega) (by omega) (fun z hz => ?_) ?_ ?_ ?_ <;> rw [hh]
    · have s := side (z/2)
      unfold Side at s
      rw [low, ite_eq_right (by decide)] at s
      have e : z/2*(2*(H:Int)) + H = z*H := by
        have : z = 2*(z/2)+1 := by omega
        generalize z/2 = q at *
        subst this; grind
      rw [e] at s
      unfold Agree
      rw [d0, cast]
      rcases s with s | s | ⟨-, t, s1, s2⟩
      · exact .inl s
      · exact .inr (.inl s)
      · exact .inr (.inr ⟨s1, .inl ⟨by omega, s2⟩⟩)
    · rw [d0]; omega
    · rw [cast]; omega
    · omega

end AsIf.Atanpi
