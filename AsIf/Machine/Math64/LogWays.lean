import AsIf.Machine.Proof
import AsIf.Machine.Math64.LogExact
import AsIf.Math64.Source.Log
import AsIf.Math64.Source.Log2
import AsIf.Math64.Source.Log10

/-!
The ways through `as_if_log_cr`, `as_if_log2_cr` and `as_if_log10_cr`, in the terms of the machine
code: the special values, the exact values, and the test of the sum that calls `asif_m64_log_exact`.
-/

namespace AsIf.Machine.Math64.LogWays

open AsIf.Machine.Sym AsIf.Math64 Range PowerRound

/-! ### The arguments with a finite logarithm -/

/-- The test of the source for the other words. -/
abbrev special (x : W64) : Bool := BitVec.ule 0x7fefffffffffffff#64 (x - 1#64)

theorem inside_x86 (x : W64) :
    BitVec.ult (x - 1#64) 0x7fefffffffffffff#64 = !special x := by
  rw [special, BitVec.ule_eq_not_ult, Bool.not_not]

theorem inside_arm (x : W64) :
    (BitVec.ult x 0x7ff0000000000000#64 && !x == 0#64) = !special x := by
  have e : (x == 0#64) = decide (x.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  have s : special x = decide (x.toNat = 0 ∨ 0x7ff0000000000000 ≤ x.toNat) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact special_iff x
  rw [e, s, ult_toNat, ← decide_not, ← decide_not, Bool.eq_iff_iff, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- What `normalize` and `ln` ask for. -/
theorem inside {x : W64} (h : special x = false) :
    (0 < x.toNat ∧ x.toNat < 9223372036854775808) ∧
    4503599627370496 ≤ (asif_m64_normalize x).m.toNat ∧
      (asif_m64_normalize x).m.toNat < 9007199254740992 := by
  have := mt (special_iff x).mpr (by rw [show BitVec.ule _ _ = _ from h]; decide)
  exact ⟨by omega, (Defined.normalize_significand h).2⟩

/-! ### The test of the sum -/

/-- The bound on the error of the sum, at most `k`. -/
def cap (k hi : W64) : W64 :=
  cond (dlt k (dmul (dabs hi) 0x3bf0000000000000#64)) k (dmul (dabs hi) 0x3bf0000000000000#64)

/-- The rest of the three functions after the sum `hi + lo`. -/
def tail (n : Nat) (k hi lo : W64) (s : Sscaled) (mb : W64) (eb : W) : Option W64 :=
  cond (deq (dadd hi (dsub lo (cap k hi))) (dadd hi (dadd lo (cap k hi))))
    (some (dadd hi (dsub lo (cap k hi)))) (asif_m64_log_exact n hi lo s mb eb)

theorem tail_mono (k hi lo : W64) (s : Sscaled) (mb : W64) (eb : W) :
    Mono fun n => tail n k hi lo s mb eb :=
  Mono.cond (Mono.some _) (log_exact_mono ..)

/-- What `machine_goal` leaves at the call of `log_exact` that ends a function `g`. `B` is the
condition on the mantissa of the base, for the constant of `g`. -/
abbrev Slow (B : Prop) (g : Nat → Option W64) (hi lo : W64) (s : Sscaled) (mb : W64) (eb : W) :
    Prop :=
  isNaN64 hi = false ∧ isNaN64 lo = false ∧
    ((2^52 ≤ s.m.toNat ∧ s.m.toNat < 2^53) ∧ B ∧
      Ends fun n => asif_m64_log_exact n hi lo s mb eb) ∧
    (limit fun n => asif_m64_log_exact n hi lo s mb eb) = limit g

theorem tail_ways {g : Nat → Option W64} {k hi lo mb : W64} {s : Sscaled} {eb : W}
    (eq : ∀ n, g n = tail n k hi lo s mb eb) (h : Ends g)
    (f : isNaN64 hi = false ∧ isNaN64 lo = false)
    (m : 2^52 ≤ s.m.toNat ∧ s.m.toNat < 2^53) {B : Prop} (hb : B) :
    (deq (dadd hi (dsub lo (cap k hi))) (dadd hi (dadd lo (cap k hi))) = true →
      dadd hi (dsub lo (cap k hi)) = limit g) ∧
    (deq (dadd hi (dsub lo (cap k hi))) (dadd hi (dadd lo (cap k hi))) = false →
      Slow B g hi lo s mb eb) := by
  obtain rfl : g = fun n => tail n k hi lo s mb eb := funext eq
  unfold tail at h ⊢
  generalize dadd hi (dsub lo (cap k hi)) = r at *
  generalize deq r _ = p at *
  cases p
  · exact ⟨nofun, fun _ => ⟨f.1, f.2, ⟨m, hb, h⟩, rfl⟩⟩
  · exact ⟨fun _ => (limit_some fun _ => rfl).symm, nofun⟩

/-- The test of AArch64: `fcmp` and `b.eq`. -/
theorem tail_arm {g : Nat → Option W64} {k hi lo mb : W64} {s : Sscaled} {eb : W}
    (eq : ∀ n, g n = tail n k hi lo s mb eb) (h : Ends g)
    (f : isNaN64 hi = false ∧ isNaN64 lo = false)
    (m : 2^52 ≤ s.m.toNat ∧ s.m.toNat < 2^53) {B : Prop} (hb : B) :
    let a := dadd hi (dsub lo (cap k hi))
    if* deq a (dadd hi (dadd lo (cap k hi))) then a = limit g else Slow B g hi lo s mb eb :=
  let ⟨one, two⟩ := tail_ways eq h f m hb
  ⟨one, two⟩

/-- The test of x86: `ucomisd`, `jne` and `jp`. -/
theorem tail_x86 {g : Nat → Option W64} {k hi lo mb : W64} {s : Sscaled} {eb : W}
    (eq : ∀ n, g n = tail n k hi lo s mb eb) (h : Ends g)
    (f : isNaN64 hi = false ∧ isNaN64 lo = false)
    (m : 2^52 ≤ s.m.toNat ∧ s.m.toNat < 2^53) {B : Prop} (hb : B) :
    let a := dadd hi (dsub lo (cap k hi))
    let b := dadd hi (dadd lo (cap k hi))
    if* dlt a b || dlt b a then Slow B g hi lo s mb eb else
      if* isNaN64 a || isNaN64 b then Slow B g hi lo s mb eb else a = limit g := by
  intro a b
  obtain ⟨one, two⟩ : (deq a b = true → a = limit g) ∧ (deq a b = false → Slow B g hi lo s mb eb) :=
    tail_ways eq h f m hb
  cases n : isNaN64 a || isNaN64 b with
  | false =>
    obtain ⟨n0, n1⟩ := (Bool.or_eq_false_iff ..).mp n
    rw [deq_flags n0 n1] at one two
    exact ⟨fun c => two (by rw [c]; rfl), fun c => ⟨nofun, fun _ => one (by rw [c]; rfl)⟩⟩
  | true =>
    have d : deq a b = false := Bool.eq_false_iff.mpr fun e => by
      obtain ⟨n0, n1, -⟩ := deq_key.mp e
      rw [n0, n1] at n
      cases n
    exact ⟨fun _ => two d, fun _ => ⟨fun _ => two d, nofun⟩⟩

/-! ### The three functions -/

theorem log_eq (n : Nat) (x : W64) : as_if_log_cr n x =
    cond (special x) (some (asif_m64_log_special x)) (cond (x == 0x3ff0000000000000#64)
      (some 0#64) (tail n 0x3b80000000000000#64 (asif_m64_ln (asif_m64_normalize x)).hi
        (asif_m64_ln (asif_m64_normalize x)).lo (asif_m64_normalize x) 0#64 0#32)) := rfl

/-- The product with `c + c'`, for a sum of two doubles. -/
def scaleH (y : Sdd) (c : W64) : W64 := dmul y.hi c
def scaleL (y : Sdd) (c c' : W64) : W64 :=
  dfma y.hi c' (dfma y.lo c (dfma y.hi c (dneg (dmul y.hi c))))

theorem log2_eq (n : Nat) (x : W64) : as_if_log2_cr n x =
    cond (special x) (some (asif_m64_log_special x))
      (cond ((asif_m64_normalize x).m == 0x10000000000000#64)
        (some (i64d ((asif_m64_normalize x).e - 0x432#64)))
        (tail n 0x3b90000000000000#64
          (scaleH (asif_m64_ln (asif_m64_normalize x)) 0x3ff71547652b82fe#64)
          (scaleL (asif_m64_ln (asif_m64_normalize x)) 0x3ff71547652b82fe#64 0x3c7777d0ffda0d24#64)
          (asif_m64_normalize x) 0x200000000000000#64 1#32)) := rfl

theorem log10_eq (n : Nat) (x : W64) : as_if_log10_cr n x =
    cond (special x) (some (asif_m64_log_special x)) (cond (x == 0x3ff0000000000000#64)
      (some 0#64) (tail n 0x3b80000000000000#64
        (scaleH (asif_m64_ln (asif_m64_normalize x)) 0x3fdbcb7b1526e50e#64)
        (scaleL (asif_m64_ln (asif_m64_normalize x)) 0x3fdbcb7b1526e50e#64 0x3c695355baaafad3#64)
        (asif_m64_normalize x) 0x280000000000000#64 3#32)) := rfl

/-- More steps do not change a result of a function with this shape. -/
theorem mono_of {f : Nat → Option W64} {p q : Bool} {a b k hi lo mb : W64} {s : Sscaled} {eb : W}
    (eq : ∀ n, f n = cond p (some a) (cond q (some b) (tail n k hi lo s mb eb))) : Mono f := by
  obtain rfl : f = fun n => cond p (some a) (cond q (some b) (tail n k hi lo s mb eb)) := funext eq
  exact Mono.cond (Mono.some _) (Mono.cond (Mono.some _) (tail_mono ..))

/-- The three ways of a function with this shape. -/
theorem ways_of {f : Nat → Option W64} {p q : Bool} {a b k hi lo mb : W64} {s : Sscaled} {eb : W}
    (eq : ∀ n, f n = cond p (some a) (cond q (some b) (tail n k hi lo s mb eb))) :
    (p = true → a = limit f) ∧ (p = false → (q = true → b = limit f) ∧
      (q = false → ∀ n, f n = tail n k hi lo s mb eb)) := by
  refine ⟨fun hp => ?_, fun hp => ⟨fun hq => ?_, fun hq n => ?_⟩⟩
  · exact (limit_some fun n => by rw [eq, hp]; rfl).symm
  · exact (limit_some fun n => by rw [eq, hp, hq]; rfl).symm
  · rw [eq, hp, hq]; rfl

/-! ### Their sums are numbers -/

section
variable {s : Sscaled} (h : 2^52 ≤ s.m.toNat ∧ s.m.toNat < 2^53)
include h

theorem ln_num : isNaN64 (asif_m64_ln s).hi = false ∧ isNaN64 (asif_m64_ln s).lo = false := by
  obtain ⟨a, b⟩ := (Places.ln h.1 h.2).finite (by decide)
  have := In.of_finite a
  have := In.of_finite b
  exact ⟨by num64_range, by num64_range⟩

theorem log2_num :
    isNaN64 (scaleH (asif_m64_ln s) 0x3ff71547652b82fe#64) = false ∧
    isNaN64 (scaleL (asif_m64_ln s) 0x3ff71547652b82fe#64 0x3c7777d0ffda0d24#64) = false := by
  obtain ⟨a, b⟩ := Places.ln h.1 h.2
  exact ⟨by num64_range [scaleH], by num64_range [scaleL]⟩

theorem log10_num :
    isNaN64 (scaleH (asif_m64_ln s) 0x3fdbcb7b1526e50e#64) = false ∧
    isNaN64 (scaleL (asif_m64_ln s) 0x3fdbcb7b1526e50e#64 0x3c695355baaafad3#64) = false := by
  obtain ⟨a, b⟩ := Places.ln h.1 h.2
  exact ⟨by num64_range [scaleH], by num64_range [scaleL]⟩

end

end LogWays

open AsIf.Machine.Sym AsIf.Math64

/-! ### More steps do not change a result -/

theorem log_mono (x : W64) : Mono (as_if_log_cr · x) := LogWays.mono_of (LogWays.log_eq · x)
theorem log2_mono (x : W64) : Mono (as_if_log2_cr · x) := LogWays.mono_of (LogWays.log2_eq · x)
theorem log10_mono (x : W64) : Mono (as_if_log10_cr · x) := LogWays.mono_of (LogWays.log10_eq · x)

end AsIf.Machine.Math64
