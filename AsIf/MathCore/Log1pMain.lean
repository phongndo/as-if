import AsIf.MathCore.AsinhLog
import AsIf.MathCore.Expm1Eval
import AsIf.MathCore.Sigmoid1Model
import AsIf.MathCore.LogfGrid
import AsIf.MathCore.Log2p1Input
import AsIf.MathCore.Log2p1Stages

/-!
The branches of the C function `as_if_log1pf_cr`, and its value on one input in a form that the kernel evaluates. The polynomial
near 0 and the pair `1 + x` are those of `log2p1f`.
-/

namespace AsIf.Log1p
open MathCore EFT EFT.Lane Grid Alg Sigmoid1
open AsIf.Sweep (forceNat forceNat_eq)
open Log2p1 (p1C p2C stepC ptC pairOf huge inMainB)

set_option maxRecDepth 100000

/-- `x^2*p(x)`, the difference between `log(1+x)` and `x` for `|x| ≤ 1/8`. -/
def delta (x : W) : DF := asif_df_mul (asif_df_2prod x x) (p2C x (p1C x))

/-- The result up to 1/8. -/
def small (x : W) : W :=
  asif_mc_rto_add3 (asif_df_2sum x (delta x).hi).hi (asif_df_2sum x (delta x).hi).lo (delta x).lo

/-- The result beyond 1/8. -/
def far (x : W) : W := fadd (asif_log_df (pairOf x) 0#32).hi (asif_log_df (pairOf x) 0#32).lo

def outcome (x : W) : W := cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32) (small x) (far x)

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG1P.map fun l => at1 l 0#32

/-- The function with `o` for the result of the arithmetic. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (x &&& 0x7fffffff#32 == 0#32) x <|
  cond (BitVec.ult 0xbf800000#32 x) 0x7fc00000#32 <|
  cond (x == 0xbf800000#32) 0xff800000#32 <|
  cond (x == 0x7f800000#32) x <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32) x <|
  cond ((((ASIF_BLOOM1_LOG1P >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_LOG1P >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG1P (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_LOG1P (BitVec.ofNat 32 k)) 1#32)) none) 37 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_log1pf_cr x = body x (outcome x) := by
  unfold as_if_log1pf_cr body outcome small far delta p2C p1C stepC ptC pairOf huge
  rfl

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    (x &&& 0x7fffffff#32 == 0#32) = decide (x.toNat % 2^31 = 0) ∧
    BitVec.ult 0xbf800000#32 x = decide (0xbf800000 < x.toNat) ∧
    (x == 0xbf800000#32) = decide (x.toNat = 0xbf800000) ∧
    (x == 0x7f800000#32) = decide (x.toNat = 0x7f800000) := by
  have same (a b : W) : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [same, mag_eq]; rfl
  · rw [BitVec.ult]; rfl
  · exact same _ _
  · exact same _ _

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_log1pf_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

/-- `±0` give themselves. -/
theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_log1pf_cr x = x := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

/-- `x < -1`, `-inf` included: the NaN `0x7fc00000`. -/
theorem of_below {x : W} (h1 : 0xbf800000 < x.toNat) (h2 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_log1pf_cr x = 0x7fc00000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_true h1, cond_t]

theorem of_minus_one : as_if_log1pf_cr 0xbf800000#32 = 0xff800000#32 := by decide +kernel
theorem of_infinity : as_if_log1pf_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

/-- Finite inputs above -1. -/
theorem inside {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x7f800000) (h2 : x.toNat < 0xbf800000) (o : W) :
    body x o = cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32) x
      (cond ((((ASIF_BLOOM1_LOG1P >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
        (ASIF_BLOOM2_LOG1P >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG1P (BitVec.ofNat 32 k)) 0#32)
          (some (at1 (at2 ASIF_HARD_LOG1P (BitVec.ofNat 32 k)) 1#32)) none) 37 with
        | some r => r
        | none => o) o) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests x
  rw [body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false h0, cond_f, c3, decide_eq_false (by omega), cond_f, c4,
    decide_eq_false (by omega), cond_f, c5, decide_eq_false (by omega), cond_f]

/-- Below `2^-25` the result is the input. -/
theorem of_tiny {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x33000000) (h2 : x.toNat < 0xbf800000) :
    as_if_log1pf_cr x = x := by
  rw [unfolded, inside h0 (by omega) h2, BitVec.ult, mag_eq, decide_eq_true (by exact h1), cond_t]

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h1 : 0x33000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x7f800000) (h3 : x.toNat < 0xbf800000)
    (soft : x ∉ hardWords) : as_if_log1pf_cr x = outcome x := by
  have none := Alg.table_none (t := ASIF_HARD_LOG1P) 37 soft (by decide +kernel)
  rw [unfolded, inside (by omega) h2 h3, BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x33000000; omega), cond_f, none]
  exact Bool.cond_self _ (outcome x)

theorem outcome_small {x : W} (h : x.toNat % 2^31 ≤ 0x3e000000) : outcome x = small x := by
  rw [outcome, BitVec.ule, mag_eq, decide_eq_true (by exact h), cond_t]

theorem outcome_far {x : W} (h : 0x3e000000 < x.toNat % 2^31) : outcome x = far x := by
  rw [outcome, BitVec.ule, mag_eq, decide_eq_false (by change ¬ _ ≤ 0x3e000000; omega), cond_f]

/-! Fast versions for the kernel. -/

noncomputable def stepF (c p : DF) (x : W) (f : DF → Bool) : Bool := dfMulWordF p x fun q => dfAddF c q f

theorem stepF_eq (c p : DF) (x : W) (f : DF → Bool) : stepF c p x f = f (stepC c p x) := by
  simp only [stepF, dfMulWordF_eq, dfAddF_eq]; rfl

noncomputable def deltaF (x : W) (f : DF → Bool) : Bool :=
  fmaF x 0xbd924925#32 0x3d9d89d9#32 fun p => fmaF x p 0xbdaaaaab#32 fun p => fmaF x p 0x3dba2e8c#32 fun p =>
  fmaF x p 0xbdcccccd#32 fun p => fmaF x p 0x3de38e39#32 fun p => mulF x p fun p =>
  dfAddWordF ⟨0xbe000000#32, 0x00000000#32⟩ p fun p => stepF ⟨0x3e124925#32, 0xb1db6db7#32⟩ p x fun p =>
  stepF ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ p x fun p => stepF ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ p x fun p =>
  stepF ⟨0xbe800000#32, 0x00000000#32⟩ p x fun p => stepF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p x fun p =>
  stepF ⟨fneg 0x3f000000#32, 0x00000000#32⟩ p x fun p => twoProdF x x fun s => dfMulF s p f

theorem deltaF_eq (x : W) (f : DF → Bool) : deltaF x f = f (delta x) := by
  simp only [deltaF, fmaF_eq, mulF_eq, dfAddWordF_eq, stepF_eq, twoProdF_eq, dfMulF_eq]; rfl

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool := cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32)
  (deltaF x fun d => twoSumF x d.hi fun s => Hyp.rtoF s.hi s.lo d.lo f)
  (cond (huge x) (Asinh.logF ⟨x, 0x00000000#32⟩ 0#32 fun r => addF r.hi r.lo f)
    (twoSumF 0x3f800000#32 x fun y => Asinh.logF y 0#32 fun r => addF r.hi r.lo f))

theorem outcomeF_eq (x : W) (f : W → Bool) : outcomeF x f = f (outcome x) := by
  unfold outcomeF outcome
  simp only [deltaF_eq, twoSumF_eq, Hyp.rtoF_eq, Asinh.logF_eq, addF_eq]
  unfold small far pairOf
  cases BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32 <;> cases huge x <;> rfl

/-! The result, seen from the inputs. -/

/-- `e^t` at the midpoint `t` after the code `c`, or at `-t`, is above or below `v/2^149`. -/
noncomputable def edge (neg : Bool) (c : Nat) (v : Int) (over : Bool) : Bool :=
  forceNat (mid c) fun M => Nat.beq (M % 2^50) 0 &&
  (const (cond neg (-((M/2^50 : Nat) : Int)) ((M/2^50 : Nat) : Int))).exp 0 1 12 fun m k =>
    let h := m.p.headD 0
    Nat.ble m.p.length 1 && decide (0 ≤ k + 249) &&
    cond over (decide (v*((2^200 : Nat) : Int) < (h - m.e)*((2^(k+249).toNat : Nat) : Int)))
      (decide ((h + m.e)*((2^(k+249).toNat : Nat) : Int) < v*((2^200 : Nat) : Int)))

/-- `y` is `log(1 + x)`, rounded to nearest: `1 + x` lies between the exponentials of the midpoints next to `y`. -/
noncomputable def backOk (x y : W) : Bool :=
  forceInt (2^149 + val x) fun v => forceNat (y.toNat % 2^31) fun c => Nat.blt 0 c && Nat.blt c 0x7f800000 &&
  cond (BitVec.ult x 0x80000000#32) (Nat.blt y.toNat (2^31) && edge false (c-1) v false && edge false c v true)
    (Nat.ble (2^31) y.toNat && edge true c v false && edge true (c-1) v true)

/-- The arithmetic is right at `x`, or `x` is in the table. -/
noncomputable def pointOk (x : W) : Bool := hardWords.contains x || outcomeF x (backOk x)

theorem point_back {x : W} (h : pointOk x = true) (soft : x ∉ hardWords) : backOk x (outcome x) = true := by
  unfold pointOk at h
  rw [show hardWords.contains x = false by rw [Bool.eq_false_iff]; intro t; exact soft (List.contains_iff_mem.mp t),
    Bool.false_or, outcomeF_eq] at h
  exact h

/-! The walks beyond 1/8. -/

/-- The reach of the walks at the exponent `e` of a position, in units of `2^-60`: the error of the logarithm for `1 + x` from `2^e`
to `2^(e+2)`, and 401 units for the errors of the walk. -/
def reachOf (e : Int) : Nat := 30720*e.natAbs + 156049

/-- `1 + x` is a multiple of `2^(e-23+a-99)`, for `|x| > 1/8` and `1 + x` from `2^e` to `2^(e+2)`. -/
def fineA (e : Int) : Nat :=
  if e = 0 then 96 else if e = -1 then 97 else if e = -2 ∨ 1 ≤ e ∧ e ≤ 24 then 98 else 99

/-- `1 + x` with `x` a multiple of `2^(e-23)`: the shift by 1, in units of `2^-99`, rounded up. -/
def shiftS (e : Int) : Nat := if e ≤ 24 then 0 else if e ≤ 122 then 2^(122-e).toNat else 1

/-- The input of a grid point, in units of `2^-149`. -/
def gridValue (N : Nat) (e : Int) : Int :=
  cond (decide (e ≤ 24)) ((N : Int)*2^(fineA e + 27 + e).toNat - 2^149) ((N : Int)*2^(e+126).toNat)

/-- An entry `(t, N, e)` of a walk: if its grid point is an input beyond 1/8, then the function is right there. -/
noncomputable def hitOk (h : Nat × Nat × Int) : Bool :=
  forceInt (gridValue h.2.1 h.2.2) fun V => forceWord (Logf.sumCode V) fun x =>
  !(decide (val x = V) && inMainB x) || pointOk x

theorem hit_sound {t N : Nat} {e : Int} {x : W} (h : hitOk (t, N, e) = true) (hx : Log2p1.inMain x)
    (v : val x = gridValue N e) : pointOk x = true := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; unfold Log2p1.inMain at hx; omega
  have ne : val x ≠ 0 := by
    have c := (val_code x).1
    intro z; rw [z] at c
    have : value F.n 0x3e000000 < value F.n (x.toNat % 2^31) :=
      value_strict (by unfold Log2p1.inMain at hx; omega)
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

end AsIf.Log1p
