import AsIf.MathCore.TanhDerivRuns
import AsIf.MathCore.TanhDerivMain
import AsIf.MathCore.SigmoidDerivBranch

/-!
The table of `as_if_tanh_derivf_cr`, and the ranges of its inputs. The derivative at `x` is `4*sigmoid'(2x)`, so the
ranges are ranges of the doubled argument: spans are needed only where `sigmoid'` is subnormal.
-/

namespace AsIf.TanhDeriv
open MathCore Real32 EFT EFT.Lane Grid Hyp AsIf.Quot
open AsIf.Exp (wordOf)

/-! The table. -/

/-- `y` is the rounded value at the positive word `x`. The scale `g-1` belongs to `2x`. -/
noncomputable def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat / 2^23
  let s : Int := (2^23 + x.toNat % 2^23 : Nat)
  decide (val x = s*2^(149-g)) && decide (18 ≤ g ∧ g ≤ 60) && (slope 2).right (g-1) s y.toNat

theorem entries_ok : (hardMags.all fun x => hardOk x (as_if_tanh_derivf_cr x) &&
    (as_if_tanh_derivf_cr (x + 0x80000000#32) == as_if_tanh_derivf_cr x)) = true := by decide +kernel

/-- An input whose double is a hard case of `sigmoid'` with a normal result is in this table. -/
theorem hard_double : (SigmoidDeriv.hardMags.all fun b =>
    hardMags.contains (b - 0x00800000#32) || decide (0x42ae8000 ≤ b.toNat)) = true := by decide +kernel

/-! The ranges. -/

/-- The separation at the scale 17. -/
def rate : Nat := 2807

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Quot.Span) : Bool :=
  r.g == 17 && r.r1 == rate && r.p == 46 && decide (0 < r.lo) && decide (r.hi ≤ 2^24)

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- The first doubled argument of the spans, `87.25`, and the first with the result 0. -/
def start : Int := 11436032
def limit : Int := 13809533

theorem spans_cover : covers (spans.map fun r => (r.lo, r.hi)) start limit = true := by decide +kernel

theorem find_span {s : Int} (s1 : start ≤ s) (s2 : s < limit) : ∃ r ∈ spans, r.g = 17 ∧ r.lo ≤ s ∧ s < r.hi := by
  obtain ⟨r, mem, a, b⟩ := covers_sound spans_cover s1 s2
  have fit := List.all_eq_true.mp spans_fit r mem
  simp only [spanFits, Bool.and_eq_true, beq_iff_eq] at fit
  exact ⟨r, mem, fit.1.1.1.1, a, b⟩

/-- The value at `limit` is below `2^-150`. -/
theorem limit_low : positive ⟨1, 0, 0⟩ (neg ((slope 2).mix 17 limit (2^20 - 1) 170)) 17 limit = true := by decide +kernel

/-- The value at `start` is above `2^-126`, so the results below it are normal. -/
theorem start_high : positive ⟨1, 0, 0⟩ ((slope 0).mix 17 start 17 130) 17 start = true := by decide +kernel

/-! The doubled argument. -/

/-- The product with `-2` is exact. -/
theorem doubled {a : W} (h1 : 0x00800000 ≤ a.toNat) (h2 : a.toNat < 0x7f000000) :
    (a + 0x00800000#32).toNat = a.toNat + 2^23 ∧ val (a + 0x00800000#32) = 2*val a ∧
      fmul (fneg 0x40000000#32) a = fneg (a + 0x00800000#32) := by
  have w : (a + 0x00800000#32).toNat = a.toNat + 2^23 := by
    rw [BitVec.toNat_add, show (0x00800000#32 : W).toNat = 2^23 by rfl]; omega
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite (a + 0x00800000#32) := by unfold finite; rw [F_sign, F_inf]; omega
  have ca := val_code a
  have cb := val_code (a + 0x00800000#32)
  have v : value F.n (a.toNat + 2^23) = 2*value F.n a.toNat := by
    rw [value_fields (by omega), value_fields (by omega), show (a.toNat + 2^23) % 2^23 = a.toNat % 2^23 by omega,
      show (a.toNat + 2^23)/2^23 - 1 = (a.toNat/2^23 - 1) + 1 by omega, Nat.pow_succ]
    grind
  rw [Nat.mod_eq_of_lt (by omega)] at ca
  rw [Nat.mod_eq_of_lt (by omega), w, v] at cb
  have two : val (a + 0x00800000#32) = 2*val a := by
    have := ca.2.1 (by omega)
    have := cb.2.1 (by omega)
    omega
  refine ⟨w, two, ?_⟩
  have fn : finite (fneg (a + 0x00800000#32)) := finite_neg fb
  have e : val (fneg (a + 0x00800000#32)) = -(2*val a) := by rw [← two]; exact neg_val _
  obtain ⟨fp, vp⟩ := mul_exact (a := fneg 0x40000000#32) (b := a) (y := val (fneg (a + 0x00800000#32)))
    (by unfold finite; decide) fa (by rw [e, show val (fneg 0x40000000#32) = -2^150 by decide +kernel]; grind) (fits fn)
  have big := value_le.mpr h1
  rw [show value F.n 0x00800000 = 2^23 by decide +kernel, ← ca.1] at big
  change mul _ a = _
  rw [← word_of_store fp (z := false) (fun z => by omega), vp, word_of_store fn (z := false) (fun z => by omega)]

theorem fle_nat {a b : W} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) :
    fle a b = decide (a.toNat ≤ b.toNat) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite b := by unfold finite; rw [F_sign, F_inf]; omega
  have ca := val_code a
  have cb := val_code b
  rw [Nat.mod_eq_of_lt (by omega)] at ca cb
  have a0 := ca.2.1 (by omega)
  have b0 := cb.2.1 (by omega)
  rw [Bool.eq_iff_iff, fle_iff fa fb, decide_eq_true_eq, ← value_le]
  omega

theorem outcome_eq {a : W} (h1 : 0x00800000 ≤ a.toNat) (h2 : a.toNat < 0x7f000000) :
    outcome a = SigmoidDeriv.power 2#32 (a + 0x00800000#32) := by
  obtain ⟨w, -, e⟩ := doubled h1 h2
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite (a + 0x00800000#32) := by unfold finite; rw [F_sign, F_inf]; omega
  have t : fle 0x41900000#32 a = fle 0x42100000#32 (a + 0x00800000#32) := by
    rw [fle_nat (by decide) (by omega), fle_nat (by decide) (by omega), w, decide_eq_decide,
      show (0x41900000#32 : W).toNat = 0x41900000 from rfl, show (0x42100000#32 : W).toNat = 0x42100000 from rfl]
    omega
  unfold outcome SigmoidDeriv.power
  rw [e, t]

end AsIf.TanhDeriv
