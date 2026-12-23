import AsIf.MathCore.LogCauchyMain
import AsIf.MathCore.LogCauchyRuns
import AsIf.MathCore.LogCauchyWalks

/-! The checks of listed inputs of `log_cauchy_pdff`: the kernel runs the arithmetic and compares it with the exact result. -/

namespace AsIf.LogCauchy
open MathCore EFT EFT.Lane Alg Grid Packed Sweep

set_option maxRecDepth 10000

/-- `P` is between the midpoints next to `y`, with room for its error. -/
def inside (y P : Nat) : Bool :=
  Nat.blt 0 y && Nat.blt y 0x7f800000 && Nat.blt (mid (y-1) + 2^72) (P*2^50) && Nat.blt (P*2^50 + 2^72) (mid y)

/-- The word with exponent field `b` and significand `m`. -/
def codeOf (b m : Nat) : Nat := b*2^23 + (m-2^23)

/-- The exact result for the word with code `c`. -/
def exactAt (c : Nat) : Nat := exact (c/2^23) (2^23 + c%2^23)
def exactAtOk (c : Nat) : Bool := exactOk (c/2^23) (2^23 + c%2^23)

noncomputable def exactF (c : Nat) (f : Nat → Bool) : Bool :=
  forceNat (c/2^23) fun b => forceNat (2^23 + c%2^23) fun m => forceNat (square b m) fun S =>
  forceNat (scale b) fun n => forceNat (double b) fun e => logF S n e fun v => forceNat (logPi+v) f

attribute [local irreducible] value good logPi in
theorem exactF_sound {c : Nat} {f : Nat → Bool} (h : exactF c f = true) : exactAtOk c = true ∧ f (exactAt c) = true := by
  unfold exactF logF at h
  simp only [forceNat_eq] at h
  have v := valueF_sound h
  unfold exactAtOk exactAt exactOk exact
  exact v

noncomputable def runOk (c : Nat) : Bool := exactF c fun P => sumF (BitVec.ofNat 32 c) fun y => inside y.toNat P

theorem runOk_sound {c : Nat} (h : runOk c = true) :
    exactAtOk c = true ∧ inside (sum (BitVec.ofNat 32 c)).toNat (exactAt c) = true := by
  have := exactF_sound h
  rwa [sumF_eq] at this

/-- The input is in the table, or the arithmetic is right. -/
def known (c : Nat) : Bool := ASIF_HARD_LOG_CAUCHY_PDF.any fun l => Nat.beq (at1 l 0#32).toNat c
noncomputable def pointOk (c : Nat) : Bool := known c || runOk c

/-- The listed inputs of the runs of one binade. -/
noncomputable def skipsOk (b : Nat) : Bool := (runs.filter fun u => Nat.beq u.b b).all fun u =>
  u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) || pointOk (codeOf b m)

/-- The input `n*2^(e-23)`. -/
noncomputable def placeOk (n : Nat) (e : Int) : Bool := decide (127 < e) || forceNat (codeOf (e+127).toNat n) pointOk

/-- A hit of a walk is an input or twice an input. -/
noncomputable def hitOk (h : Nat × Nat × Int) : Bool :=
  cond (Nat.blt h.2.1 (2^24)) (placeOk h.2.1 h.2.2) (Nat.beq (h.2.1%2) 1 || placeOk (h.2.1/2) (h.2.2+1))

/-- The rows of the table. The stored results are negative. -/
theorem table_ok : (ASIF_HARD_LOG_CAUCHY_PDF.all fun l =>
    exactF ((at1 l 0#32).toNat%2^31) fun P => inside ((at1 l 1#32).toNat%2^31) P &&
      Nat.ble (2^31) (at1 l 1#32).toNat && Nat.ble 0x39000000 ((at1 l 0#32).toNat%2^31) &&
      Nat.blt ((at1 l 0#32).toNat%2^31) 0x7f800000) = true := by decide +kernel

/-- The table has both signs of each input. -/
theorem table_both : (ASIF_HARD_LOG_CAUCHY_PDF.all fun l =>
    ASIF_HARD_LOG_CAUCHY_PDF.any fun k => at1 k 0#32 == (at1 l 0#32 ||| 0x80000000#32)) = true := by decide +kernel

theorem table_even {x : W} (h : known (x.toNat % 2^31) = true) : x ∈ hardWords := by
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp h
  have e := Nat.beq_eq.mp e
  by_cases s : x.toNat < 2^31
  · exact List.mem_map.mpr ⟨l, hl, by apply BitVec.eq_of_toNat_eq; omega⟩
  · obtain ⟨k, hk, c⟩ := List.any_eq_true.mp (List.all_eq_true.mp table_both l hl)
    refine List.mem_map.mpr ⟨k, hk, ?_⟩
    rw [eq_of_beq c, BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [or_eq_add (k := 31) (by omega) (by decide), show (0x80000000#32 : W).toNat = 2^31 by decide]
    omega

/-- Below `2^-13` the result is `log π`, rounded. -/
theorem tiny_ok : mid (0x3f928682-1) + 2^72 < logPi*2^50 ∧ (logPi + 2^74)*2^50 + 2^72 < mid 0x3f928682 := by
  decide +kernel

end AsIf.LogCauchy
