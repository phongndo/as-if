import AsIf.MathCore.Log10p1Core
import AsIf.MathCore.Log10p1Tiny
import AsIf.MathCore.Log1pMain
import AsIf.MathCore.SoftplusMain

/-!
The branches of the C function `as_if_log10p1f_cr`, and its value on one input in a form that the kernel evaluates. The polynomial
near 0 and the pair `1 + x` are those of `log2p1f`.
-/

namespace AsIf.Log10p1
open MathCore EFT EFT.Lane Grid Alg Sigmoid1 Poly
open AsIf.Sweep (forceNat forceNat_eq)
open Log2p1 (p1C p2C pairOf huge inMain inMainB downWord)
open Erf (inside)
open Arc (lineFrom)

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

/-- The result from `2^-51` to 1/8. -/
def small (x : W) : W := fadd (smallC x).hi (smallC x).lo

/-- The result of the arithmetic from `2^-51` on. -/
def outcome (x : W) : W := cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32) (small x) (mainC x)

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG10P1.map fun l => at1 l 0#32

/-- The function with `o` for the result of the arithmetic. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (x &&& 0x7fffffff#32 == 0#32) x <|
  cond (BitVec.ult 0xbf800000#32 x) 0x7fc00000#32 <|
  cond (x == 0xbf800000#32) 0xff800000#32 <|
  cond (x == 0x7f800000#32) x <|
  cond ((((ASIF_BLOOM1_LOG10P1 >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_LOG10P1 >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG10P1 (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_LOG10P1 (BitVec.ofNat 32 k)) 1#32)) none) 48 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) :
    as_if_log10p1f_cr x = body x (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32) (tinyOf x) (outcome x)) := by
  unfold as_if_log10p1f_cr body outcome tinyOf Sincos.splitOf small smallC resC p2C p1C Log2p1.stepC Log2p1.ptC mainC mainPair pairOf
    huge log10eDF lg2DF
  rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_log10p1f_cr x = fadd x x := by
  rw [unfolded, body, (Log1p.tests x).1, decide_eq_true h, cond_t]

/-- `±0` give themselves. -/
theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_log10p1f_cr x = x := by
  obtain ⟨c1, c2, -⟩ := Log1p.tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

/-- `x < -1`, `-inf` included: the NaN `0x7fc00000`. -/
theorem of_below {x : W} (h1 : 0xbf800000 < x.toNat) (h2 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_log10p1f_cr x = 0x7fc00000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := Log1p.tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_true h1, cond_t]

theorem of_minus_one : as_if_log10p1f_cr 0xbf800000#32 = 0xff800000#32 := by decide +kernel
theorem of_infinity : as_if_log10p1f_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

/-- The finite inputs above -1 that are not in the table. -/
theorem ordinary {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x7f800000) (h2 : x.toNat < 0xbf800000)
    (soft : x ∉ hardWords) :
    as_if_log10p1f_cr x = cond (BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32) (tinyOf x) (outcome x) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := Log1p.tests x
  have none := Alg.table_none (t := ASIF_HARD_LOG10P1) 48 soft (by decide +kernel)
  rw [unfolded]
  generalize cond (BitVec.ult (x &&& 0x7fffffff#32) 0x26000000#32) (tinyOf x) (outcome x) = o
  rw [body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false h0, cond_f, c3, decide_eq_false (by omega), cond_f, c4,
    decide_eq_false (by omega), cond_f, c5, decide_eq_false (by omega), cond_f, none]
  exact Bool.cond_self _ o

theorem of_tiny {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x26000000) (h2 : x.toNat < 0xbf800000)
    (soft : x ∉ hardWords) : as_if_log10p1f_cr x = tinyOf x := by
  rw [ordinary h0 (by omega) h2 soft, BitVec.ult, mag_eq, decide_eq_true (by exact h1), cond_t]

theorem of_ordinary {x : W} (h1 : 0x26000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x7f800000) (h3 : x.toNat < 0xbf800000)
    (soft : x ∉ hardWords) : as_if_log10p1f_cr x = outcome x := by
  rw [ordinary (by omega) h2 h3 soft, BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x26000000; omega), cond_f]

theorem outcome_small {x : W} (h : x.toNat % 2^31 ≤ 0x3e000000) : outcome x = small x := by
  rw [outcome, BitVec.ule, mag_eq, decide_eq_true (by exact h), cond_t]

theorem outcome_main {x : W} (h : 0x3e000000 < x.toNat % 2^31) : outcome x = mainC x := by
  rw [outcome, BitVec.ule, mag_eq, decide_eq_false (by change ¬ _ ≤ 0x3e000000; omega), cond_f]

/-! Fast versions for the kernel. -/

noncomputable def polyF (x : W) (f : DF → Bool) : Bool :=
  fmaF x 0xbd924925#32 0x3d9d89d9#32 fun p => fmaF x p 0xbdaaaaab#32 fun p => fmaF x p 0x3dba2e8c#32 fun p =>
  fmaF x p 0xbdcccccd#32 fun p => fmaF x p 0x3de38e39#32 fun p => mulF x p fun p =>
  dfAddWordF ⟨0xbe000000#32, 0x00000000#32⟩ p fun p => Log1p.stepF ⟨0x3e124925#32, 0xb1db6db7#32⟩ p x fun p =>
  Log1p.stepF ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ p x fun p => Log1p.stepF ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ p x fun p =>
  Log1p.stepF ⟨0xbe800000#32, 0x00000000#32⟩ p x fun p => Log1p.stepF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p x fun p =>
  Log1p.stepF ⟨fneg 0x3f000000#32, 0x00000000#32⟩ p x f

theorem polyF_eq (x : W) (f : DF → Bool) : polyF x f = f (p2C x (p1C x)) := by
  simp only [polyF, fmaF_eq, mulF_eq, dfAddWordF_eq, Log1p.stepF_eq]; rfl

noncomputable def smallF (x : W) (f : W → Bool) : Bool :=
  polyF x fun p => twoProdF x x fun s => dfMulF s p fun d => dfAddF ⟨x, 0x00000000#32⟩ d fun l => dfMulF l log10eDF fun r =>
  addF r.hi r.lo f

theorem smallF_eq (x : W) (f : W → Bool) : smallF x f = f (small x) := by
  simp only [smallF, polyF_eq, twoProdF_eq, dfMulF_eq, dfAddF_eq, addF_eq]; rfl

/-- `asif_mc_log2_df` for a normal `y.hi`. -/
noncomputable def log2F (y : DF) (f : DF → Bool) : Bool :=
  forceNat (y.hi.toNat/2^23) fun k => Nat.ble 1 k && Nat.ble k 254 && forceNat (y.hi.toNat%2^23) fun m =>
  forceNat ((m+2^16)/2^17) fun j => forceWord (downWord ((k : Int) - 127)) fun d => mulF y.lo d fun l =>
  forceWord (Log2.significand m) fun h => forceWord (Log2.expWord ((k : Int) - 127)) fun e => Softplus.restF ⟨h, l⟩ j e f

theorem log2F_sound {y : DF} {f : DF → Bool} (h : log2F y f = true) : f (asif_mc_log2_df y) = true := by
  simp only [log2F, forceNat_eq, forceWord_eq, mulF_eq, Softplus.restF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨k1, k2⟩, h⟩ := h
  rw [Log2p1.log2_main (y := y) (E := ((y.hi.toNat/2^23 : Nat) : Int) - 127) (m := y.hi.toNat%2^23) (by omega)
    (Nat.mod_lt _ (by decide)) (by omega) (by omega)]
  exact h

noncomputable def mainF (x : W) (f : W → Bool) : Bool :=
  cond (huge x) (log2F ⟨x, 0x00000000#32⟩ fun l => dfMulF l lg2DF fun r => addF r.hi r.lo f)
    (twoSumF 0x3f800000#32 x fun y => log2F y fun l => dfMulF l lg2DF fun r => addF r.hi r.lo f)

theorem mainF_sound {x : W} {f : W → Bool} (h : mainF x f = true) : f (mainC x) = true := by
  unfold mainF at h
  unfold mainC mainPair pairOf
  cases c : huge x
  · rw [c, cond_f, twoSumF_eq] at h
    have h := log2F_sound h
    rwa [dfMulF_eq, addF_eq] at h
  · rw [c, cond_t] at h
    have h := log2F_sound h
    rwa [dfMulF_eq, addF_eq] at h

/-! The result, seen from the inputs. -/

/-- `log 10` in units of `2^-100`. -/
def ln10N : Nat := 2918873375210475425442079017697

/-- `10^t` at the midpoint `t` after the code `c`, or at `-t`, is above or below `v/2^149`. The error 700 is for `t < 40`. -/
noncomputable def edge (neg : Bool) (c : Nat) (v : Int) (over : Bool) : Bool :=
  forceNat (mid c) fun M => Nat.beq (M % 2^50) 0 && Nat.ble M (40*2^150) && forceNat (M/2^50*ln10N/2^100) fun A =>
  Near.exp 0 1 12 ⟨[cond neg (-(A : Int)) (A : Int)], 700⟩ fun m k =>
    let h := m.p.headD 0
    Nat.ble m.p.length 1 && decide (0 ≤ k + 249) &&
    cond over (decide (v*((2^200 : Nat) : Int) < (h - m.e)*((2^(k+249).toNat : Nat) : Int)))
      (decide ((h + m.e)*((2^(k+249).toNat : Nat) : Int) < v*((2^200 : Nat) : Int)))

/-- `y` is `log10(1 + x)`, rounded to nearest: `1 + x` lies between the powers of ten at the midpoints next to `y`. -/
noncomputable def backOk (x y : W) : Bool :=
  forceInt (2^149 + val x) fun v => forceNat (y.toNat % 2^31) fun c => Nat.blt 0 c && Nat.blt c 0x7f800000 &&
  cond (BitVec.ult x 0x80000000#32) (Nat.blt y.toNat (2^31) && edge false (c-1) v false && edge false c v true)
    (Nat.ble (2^31) y.toNat && edge true c v false && edge true (c-1) v true)

/-- `log10 e` in units of `2^-100`. -/
def lgE : Nat := 550533660660465090951150130557

/-- The coefficients of `log10(1+x)`, or of `-log10(1-x)` when `neg`, up to `x^20` in units of `2^-100`. -/
def coeffs (neg : Bool) : List Int :=
  0 :: (List.range 20).map fun i : Nat => (if !neg && i % 2 = 1 then -1 else 1) * ((lgE/(i+1) : Nat) : Int)

/-- For `x = ±m/2^g` up to 1/8 the result `y` has the sign of `x` and lies between the midpoints next to the Taylor polynomial, which
is within `2^-(41+g)` of the function. -/
noncomputable def nearOk (x y : W) : Bool :=
  forceNat (x.toNat % 2^31) fun c => forceNat (150 - c/2^23) fun g => forceNat (2^23 + c%2^23) fun m =>
  (decide (2^31 ≤ y.toNat) == decide (2^31 ≤ x.toNat)) &&
  forceInt (eval (lineFrom g 20 (coeffs (decide (2^31 ≤ x.toNat)))) m) fun P =>
  inside (100+20*g) P ((2^(59+19*g) : Nat) : Int) (y.toNat % 2^31)

/-- `y` is the rounded value of the function at `x`, `2^-51 ≤ |x|`. -/
noncomputable def checkOk (x y : W) : Bool :=
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32) (nearOk x y) (backOk x y)

/-- The arithmetic is right at `x`, or `x` is in the table. -/
noncomputable def pointOk (x : W) : Bool := hardWords.contains x ||
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32) (smallF x (checkOk x)) (mainF x (checkOk x))

theorem point_check {x : W} (h : pointOk x = true) (soft : x ∉ hardWords) : checkOk x (outcome x) = true := by
  unfold pointOk at h
  rw [show hardWords.contains x = false by rw [Bool.eq_false_iff]; intro t; exact soft (List.contains_iff_mem.mp t),
    Bool.false_or] at h
  unfold outcome
  cases c : BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32
  · rw [c, cond_f] at h
    exact mainF_sound h
  · rw [c, cond_t, smallF_eq] at h
    exact h

/-! The walks beyond 1/8. -/

/-- The reach of the walks at the exponent `e` of a position, in units of `2^-60`: the error of the arithmetic for `1 + x` from `2^e`
to `2^(e+3)`, as a natural logarithm, and 400 units for the errors of the walk. -/
def grain (e : Int) : Nat := (if 0 ≤ e then e.toNat + 4 else (2-e).toNat)*28295 + 94800

/-- An entry `(t, N, e)` of a walk: if its grid point is an input beyond 1/8, then the function is right there. -/
noncomputable def hitOk (h : Nat × Nat × Int) : Bool :=
  forceInt (Log1p.gridValue h.2.1 h.2.2) fun V => forceWord (Logf.sumCode V) fun x =>
  !(decide (val x = V) && inMainB x) || pointOk x

theorem hit_sound {t N : Nat} {e : Int} {x : W} (h : hitOk (t, N, e) = true) (hx : inMain x)
    (v : val x = Log1p.gridValue N e) : pointOk x = true := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; unfold inMain at hx; omega
  have ne : val x ≠ 0 := by
    have c := (val_code x).1
    intro z; rw [z] at c
    have : value F.n 0x3e000000 < value F.n (x.toNat % 2^31) :=
      value_strict (by unfold inMain at hx; omega)
    omega
  simp only [hitOk, forceInt_eq, forceWord_eq] at h
  rw [← v, Log2p1.sum_self fx ne] at h
  simpa only [decide_true, Log2p1.inMainB_iff.mpr hx, Bool.and_self, Bool.not_true, Bool.false_or] using h

/-- Part of the entries of a walk. -/
noncomputable def settled (u : Cross.Walk) (i n : Nat) : Bool := ((u.hits.drop i).take n).all hitOk

theorem settled_join {u : Cross.Walk} {i n j p k : Nat} (h : settled u i n = true) (h' : settled u j p = true)
    (ej : j = i+n) (ek : k = n+p) : settled u i k = true := by
  subst ej ek
  unfold settled at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

theorem settled_all {u : Cross.Walk} {n : Nat} (h : settled u 0 n = true) (len : u.hits.length ≤ n) :
    ∀ x ∈ u.hits, hitOk x = true := by
  unfold settled at h
  rw [List.drop_zero, List.take_of_length_le len] at h
  exact List.all_eq_true.mp h

end AsIf.Log10p1
