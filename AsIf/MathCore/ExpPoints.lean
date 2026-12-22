import AsIf.MathCore.ExpCoreWords
import AsIf.MathCore.ExpGrid
import AsIf.MathCore.Exp2Points

/-!
The inputs that the sweeps of the exponentials skip, and the tables of hard cases. The kernel runs
the arithmetic on each of them and compares the unrounded result with a polynomial of degree 10.
-/

namespace AsIf.Exp
open Poly Program MathCore EFT EFT.Lane Grid
open Exp2 (entry between)

/-! The words of `power`, computed once each. -/

noncomputable def storeFast (x : Int) (z : Bool) : W :=
  BitVec.ofNat 32 (writeFast ((Fused.Exact.finite x z).scale 149))

theorem storeFast_eq (x : Int) (z : Bool) : storeFast x z = store x z := by
  unfold storeFast store; rw [writeFast_eq]; rfl

/-- Pass the integer `n` and the pair for `2^t` to `f`. The answer is `false` for a `t` that is
out of range. -/
noncomputable def powerFast (th tl : W) (f : Int → W → W → Bool) : Bool :=
  forceWord (mulFast th 0x42800000#32) fun m =>
  Nat.blt (m.toNat % F.sign) F.inf &&
  forceInt (nearestInt (val m) (2^149)) fun n =>
  Nat.ble n.natAbs 32768 &&
  forceWord (storeFast (n*2^149) (decide (F.sign ≤ m.toNat))) fun kf =>
  forceWord (mulFast (EFT.Lane.neg kf) 0x3c800000#32) fun q =>
  runFast 6 8 shift [q, tl, th] 3 fun rh rl =>
  forceNat (n%64).toNat fun j =>
  runFast 87 89 program [ASIF_EXP2_LO.getD j 0, ASIF_EXP2_HI.getD j 0, rl, rh] 4 fun h l => f n h l

theorem powerFast_sound {t : DF} {f : Int → W → W → Bool} (h : powerFast t.hi t.lo f = true) :
    ∃ n : Int, n.natAbs ≤ 2^15 ∧ (scaleOf t).toInt = n/64 ∧ f n (power t).hi (power t).lo = true := by
  simp only [powerFast, forceWord_eq, forceInt_eq, forceNat_eq, mulFast_eq, storeFast_eq,
    Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨fm, small, h⟩ := h
  have fm : finite (fmul t.hi 0x42800000#32) := fm
  change (nearestInt (val (fmul t.hi 0x42800000#32)) (2^149)).natAbs ≤ _ at small
  have shape : whole t.hi = store (nearestInt (val (fmul t.hi 0x42800000#32)) (2^149)*2^149)
      (decide (F.sign ≤ (fmul t.hi 0x42800000#32).toNat)) := by
    unfold whole rintf integral ofInteger
    exact ite_eq_left fm
  rw [show EFT.Lane.mul (EFT.Lane.neg (store (nearestInt (val (EFT.Lane.mul t.hi 0x42800000#32)) (2^149)*2^149)
      (decide (F.sign ≤ (EFT.Lane.mul t.hi 0x42800000#32).toNat)))) 0x3c800000#32 = back t.hi by
    unfold back; rw [shape]; rfl] at h
  generalize hn : nearestInt (val (fmul t.hi 0x42800000#32)) (2^149) = n at *
  have fit : Fits F (n*2^149) := fits_of n.natAbs 149 (by rw [Int.natAbs_mul]; rfl) (by omega) (by decide)
  have v := (store_result (n*2^149) (decide (F.sign ≤ (fmul t.hi 0x42800000#32).toNat))).exact fit
  rw [← shape] at v
  have int : toInt (whole t.hi) = BitVec.ofInt 32 n := by
    unfold toInt; rw [v.2, Int.mul_tdiv_cancel _ (by decide)]
  have c1 : (shift.map width).sum = 6 := by decide +kernel
  have c2 : (program.map width).sum = 86 := by decide +kernel
  rw [runFast_eq (n := 3) shift _ rfl (by decide +kernel) (by simp [run_length, c1])
    (by simp [run_length, c1]), show [back t.hi, t.lo, t.hi].reverse = [t.hi, t.lo, back t.hi] from rfl,
    show run shift [t.hi, t.lo, back t.hi] = rest t from rfl] at h
  refine ⟨n, by omega, ?_, ?_⟩
  · unfold scaleOf; rw [int]; exact high_part (by omega)
  · unfold power registers
    rw [int, get_table, get_table]
    generalize get (rest t) 6 = rh at *
    generalize get (rest t) 8 = rl at *
    rw [show nearestInt (val (EFT.Lane.mul t.hi 0x42800000#32)) (2^149) = n from hn] at h
    generalize ASIF_EXP2_HI.getD (n%64).toNat 0 = hi at *
    generalize ASIF_EXP2_LO.getD (n%64).toNat 0 = lo at *
    rw [runFast_eq (n := 4) program _ rfl (by decide +kernel) (by simp [run_length, c2])
      (by simp [run_length, c2]), show [lo, hi, rl, rh].reverse = [rh, rl, hi, lo] from rfl] at h
    dsimp only at h ⊢
    exact h

/-! The polynomial. -/

/-- `ln 2` in units of `2^-100`. -/
def LN2 : Nat := 878668439483319573618263538048

/-- `10!/i!`, as coefficients of `D^i` for `D` in units of `2^-160`. The value is in units of
`2^-1600/10!`. -/
def fine : List Int := [3628800*2^1600, 3628800*2^1440, 1814400*2^1280, 604800*2^1120, 151200*2^960,
  30240*2^800, 5040*2^640, 720*2^480, 90*2^320, 10*2^160, 1]

/-- The units below: `10! * 2^e`. -/
def units (e : Nat) : Int := 3628800*((2^e : Nat) : Int)

/-- The distance of the exponent from the centre of cell `c`, in units of `2^-160`, for the input
`s/2^g`. One unit of the input is `base/2^100` of the exponent. -/
def offset (base g : Nat) (s c : Int) : Int := s*((base*2^(60-g) : Nat) : Int) - (2*c+1)*((LN2*2^54 : Nat) : Int)

/-- The offset lies in the cell, up to `2^-30`. -/
def inCell (D : Int) : Bool := Nat.ble D.natAbs (LN2*2^54 + 2^130)

/-- `x = s/2^g` in cell `c`: the value relative to `2^(c/32)`, in units of `2^-1700/10!`. -/
def precise (base g : Nat) (s c : Int) : Int :=
  (entry (2*(c%32).toNat+1) : Int)*eval fine (offset base g s c)

/-- The encoding of `s/2^g`. -/
def wordOf (g : Nat) (s : Int) : W :=
  BitVec.ofNat 32 (cond (decide (s < 0)) (2^31) 0 + (149-g)*2^23 + s.natAbs)

/-- The unrounded result `h + l`, scaled by `2^(n/64)`, lies between the same midpoints as the
polynomial. -/
def pairOk (P K : Int) (n : Int) (h l : W) : Bool :=
  decide (0 ≤ 1551 + n/64 - K) &&
  between P ((val h + val l)*units (1551 + n/64 - K).toNat) (units (1152 + gapOf K)) (units 1615)

/-- The cell of an input. Nothing has to be proved about it. -/
def cellOf (base g : Nat) (s : Int) : Int := s*((base*2^(60-g) : Nat) : Int) / ((2*LN2*2^54 : Nat) : Int)

/-- A skipped input that is not in the table of hard cases. `t` computes the argument of
`power`. -/
noncomputable def pointOk (base : Nat) (hard : List W) (t : W → (W → W → Bool) → Bool) (g : Nat)
    (s : Int) : Bool :=
  forceWord (wordOf g s) fun x =>
  hard.contains x ||
  forceInt (cellOf base g s) fun c =>
  inCell (offset base g s c) && forceInt (precise base g s c) fun P =>
  t x fun th tl => powerFast th tl (pairOk P (c/32))

/-- The points `i, ..., i+n-1` of the list of a run. A block of the sweep may pass the end of the
run, and a skipped lane there is no input. The kernel needs about 30 MiB for a point, so a theorem
covers at most 60. -/
noncomputable def pointRange (base : Nat) (hard : List W) (t : W → (W → W → Bool) → Bool) (r : Run)
    (i n : Nat) : Bool :=
  ((r.skip.drop i).take n).all fun m =>
    decide (r.hi ≤ r.lo + (m : Int)) || pointOk base hard t r.g (r.lo + (m : Int))

theorem pointRange_join {base : Nat} {hard : List W} {t : W → (W → W → Bool) → Bool} {r : Run}
    {i n j m k : Nat} (h : pointRange base hard t r i n = true) (g : pointRange base hard t r j m = true)
    (ej : j = i+n) (ek : k = n+m) : pointRange base hard t r i k = true := by
  subst ej ek
  unfold pointRange at *
  rw [List.take_add, List.all_append, h, List.drop_drop, g]
  rfl

theorem of_pointRange {base : Nat} {hard : List W} {t : W → (W → W → Bool) → Bool} {r : Run}
    (h : pointRange base hard t r 0 r.skip.length = true) {m : Nat} (hm : m ∈ r.skip)
    (hi : r.lo + (m : Int) < r.hi) :
    pointOk base hard t r.g (r.lo + (m : Int)) = true := by
  unfold pointRange at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h m hm
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

/-- A comparison of midpoints with the value itself, for an input `x` whose result is `y`. -/
def hardOk (base : Nat) (x y : W) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let s : Int := if 2^31 ≤ x.toNat then -(m : Int) else (m : Int)
  let c := cellOf base g s
  let P := precise base g s c
  let K := c/32
  decide (g ≤ 60) && decide (wordOf g s = x) && inCell (offset base g s c) &&
  decide (y.toNat ≤ 0x7f800000) && decide (0 < y.toNat) && decide (-200 ≤ K) && decide (K ≤ 200) &&
  decide ((mid (y.toNat-1) : Int)*units (1550-K).toNat + units 1615 < P) &&
  decide (P + units 1615 < (mid y.toNat : Int)*units (1550-K).toNat)

end AsIf.Exp
