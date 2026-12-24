import AsIf.Machine.Math32.Binades
import AsIf.MathCore.ExpNear
import AsIf.MathCore.Source

/-!
Facts about the results of `asif_exp_df_scaled`, for the functions that take a logarithm or another
exponential of them. The function subtracts the nearest multiple of 1/64, which is exact, and the
interval analysis does not see that. The integer `ki` is a variable for the part after it, so its
range is cut at multiples of 64, where the exponent changes.
-/

namespace AsIf.Machine.ExpFacts

open AsIf.MathCore Range32

/-- The interval of a finite word, from its value. -/
theorem has_val {w : W} (f : EFT.Lane.finite w) {a b : Int} (h0 : num a ≤ EFT.Lane.val w)
    (h1 : EFT.Lane.val w ≤ num b) : (Abs.num a b).Has w := by
  have k := finite_iff.mp f
  rw [val_key, num_le] at h0 h1
  exact ⟨nan_iff.mpr ⟨by omega, by omega⟩, h0, h1⟩

/-- What is left of `t` after the nearest multiple of 1/64 is at most 1/128. -/
@[machine_range] theorem left_64th {t : W}
    (h : Span.Is t [(0, 0x43800000), (0x80000000, 0xc3800000)]) :
    Span.Is (fadd t (fmul (fneg (rintf (fmul t 0x42800000#32))) 0x3c800000#32))
      [(0, 0x3c000000), (0x80000000, 0xbc000000)] := by
  have a := hull_has h
  rw [show hull [(0, 0x43800000), (0x80000000, 0xc3800000)] = .num (-0x43800000) 0x43800000 by
    decide +kernel] at a
  obtain ⟨-, a0, a1⟩ := a
  have ft : EFT.Lane.finite t := finite_iff.mpr (by unfold top; omega)
  rw [← num_le, ← val_key] at a0 a1
  have e0 : num (-0x43800000) = -2^157 := by decide +kernel
  have e1 : num 0x43800000 = 2^157 := by decide +kernel
  rw [e0] at a0
  rw [e1] at a1
  have c : ((2^157 : Nat) : Int) = 2^157 := by decide +kernel
  obtain ⟨n, -, fq, vq, fit, small, -⟩ := Exp.multiple ft (by
    generalize (2:Int)^157 = B at *
    generalize (2:Nat)^157 = C at *
    omega)
  have r := EFT.Lane.add_result ft fq
  have e : EFT.Lane.val t +
      EFT.Lane.val (fmul (fneg (rintf (fmul t 0x42800000#32))) 0x3c800000#32) =
      EFT.Lane.val t - n*2^143 := by rw [vq, Int.neg_mul, ← Int.sub_eq_add_neg]
  rw [e] at r
  obtain ⟨fr, vr⟩ := r.exact fit
  have d0 : num (-0x3c000000) = -2^142 := by decide +kernel
  have d1 : num 0x3c000000 = 2^142 := by decide +kernel
  have two : ((2^143 : Nat) : Int) = 2 * 2^142 := by decide +kernel
  have g : -2^142 ≤ EFT.Lane.val t - n*2^143 ∧ EFT.Lane.val t - n*2^143 ≤ 2^142 := by
    generalize EFT.Lane.val t - n*2^143 = v at *
    generalize (2:Int)^142 = B at *
    generalize (2:Nat)^143 = C at *
    omega
  have w : (Abs.num (-0x3c000000) 0x3c000000).Has
      (fadd t (fmul (fneg (rintf (fmul t 0x42800000#32))) 0x3c800000#32)) :=
    has_val fr (by rw [d0]; exact Int.le_trans g.1 (Int.le_of_eq vr.symm))
      (by rw [d1]; exact Int.le_trans (Int.le_of_eq vr) g.2)
  exact w.span

/-- The remainder after the reduction. -/
def left (a : DF) : DF :=
  let t : DF := (asif_df_mul (DF.mk 0x3fb8aa3b#32 0x32a57060#32) a)
  let kf : W := (rintf (fmul t.hi 0x42800000#32))
  (asif_df_add_f t (fmul (fneg kf) 0x3c800000#32))

/-- The integer of the reduction. -/
def turn (a : DF) : W :=
  let t : DF := (asif_df_mul (DF.mk 0x3fb8aa3b#32 0x32a57060#32) a)
  toInt (rintf (fmul t.hi 0x42800000#32))

/-- The part of `asif_exp_df_scaled` after the reduction. -/
def rest (r : DF) (ki : W) : DF × W :=
  let j : W := (ki &&& 63#32)
  let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
  let rh : W := r.hi
  let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
  let pt := (fmaf rh pt 0x3c1d955b#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
  let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
  let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
  let p := (asif_df_mul p r)
  ((asif_df_add T (asif_df_mul T p)), (ki - j).sshiftRight 6)

theorem split (a : DF) : asif_exp_df_scaled a = rest (left a) (turn a) := rfl

/-- Up to 128 in size. -/
abbrev arg : Span := [(0, 0x43000000), (0x80000000, 0xc3000000)]
/-- Up to `2^-16` in size. -/
abbrev tail : Span := [(0, 0x37800000), (0x80000000, 0xb7800000)]
abbrev small : Span := [(0, 0x3c010000), (0x80000000, 0xbc010000)]
abbrev tiny : Span := [(0, 0x32000000), (0x80000000, 0xb2000000)]
/-- A signed integer up to 12000 in size. -/
abbrev whole : Span := [(0, 12000), (0xffffd120, 0xffffffff)]

variable {a l : W}

theorem left_hi (h : Span.Is a arg) (g : Span.Is l tail) : Span.Is (left ⟨a, l⟩).hi small := by
  unfold left
  dsimp only
  by_span
theorem left_lo (h : Span.Is a arg) (g : Span.Is l tail) : Span.Is (left ⟨a, l⟩).lo tiny := by
  unfold left
  dsimp only
  by_span
theorem turn_whole (h : Span.Is a arg) (g : Span.Is l tail) : Span.Is (turn ⟨a, l⟩) whole := by
  unfold turn
  dsimp only
  by_span
/-- From -38 to -1/16. -/
theorem turn_low (h : Span.Is a [(0xbd800000, 0xc2180000)]) (g : Span.Is l tail) :
    Span.Is (turn ⟨a, l⟩) [(0xfffff000, 0xfffffffa)] := by
  unfold turn
  dsimp only
  by_span
/-- From -38 to 0. -/
theorem turn_neg (h : Span.Is a [(0, 0), (0x80000000, 0xc2180000)]) (g : Span.Is l tail) :
    Span.Is (turn ⟨a, l⟩) [(0, 0), (0xfffff000, 0xffffffff)] := by
  unfold turn
  dsimp only
  by_span

/-- From 1/16 to `ln 2`. -/
theorem turn_high (h : Span.Is a [(0x3d800000, 0x3f317218)]) (g : Span.Is l tail) :
    Span.Is (turn ⟨a, l⟩) [(6, 64)] := by
  unfold turn
  dsimp only
  by_span

section
variable {rh rl ki : W} (h : Span.Is rh small) (g : Span.Is rl tiny)
include h g

theorem rest_hi (_ : Span.Is ki whole) :
    Span.Is (rest ⟨rh, rl⟩ ki).1.hi [(0x3f700000, 0x40020000)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_lo (_ : Span.Is ki whole) :
    Span.Is (rest ⟨rh, rl⟩ ki).1.lo [(0, 0x34800000), (0x80000000, 0xb4800000)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_low_hi (_ : Span.Is ki [(0xfffff000, 0xfffffffa)]) :
    Span.Is (fmul (rest ⟨rh, rl⟩ ki).1.hi (((rest ⟨rh, rl⟩ ki).2 + 127#32) <<< 23))
      [(0, 0x3f740000)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_neg_hi (_ : Span.Is ki [(0, 0), (0xfffff000, 0xffffffff)]) :
    Span.Is (fmul (rest ⟨rh, rl⟩ ki).1.hi (((rest ⟨rh, rl⟩ ki).2 + 127#32) <<< 23))
      [(0, 0x3f820000)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_neg_lo (_ : Span.Is ki [(0, 0), (0xfffff000, 0xffffffff)]) :
    Span.Is (fmul (rest ⟨rh, rl⟩ ki).1.lo (((rest ⟨rh, rl⟩ ki).2 + 127#32) <<< 23))
      [(0, 0x34800000), (0x80000000, 0xb4800000)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_high_hi (_ : Span.Is ki [(6, 64)]) :
    Span.Is (fmul (rest ⟨rh, rl⟩ ki).1.hi (((rest ⟨rh, rl⟩ ki).2 + 127#32) <<< 23))
      [(0x3f870000, 0x40020000)] := by
  unfold rest
  dsimp only
  by_span
end

theorem rest_low_expo {r : DF} {ki : W} (k : Span.Is ki [(0xfffff000, 0xfffffffa)]) :
    Span.Is (rest r ki).2 [(0xffffffc0, 0xffffffff)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_neg_expo {r : DF} {ki : W} (k : Span.Is ki [(0, 0), (0xfffff000, 0xffffffff)]) :
    Span.Is (rest r ki).2 [(0, 0), (0xffffffc0, 0xffffffff)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_expo {r : DF} {ki : W} (k : Span.Is ki whole) :
    Span.Is (rest r ki).2 [(0, 187), (0xffffff44, 0xffffffff)] := by
  unfold rest
  dsimp only
  by_span

@[machine_range] theorem exp_hi (h : Span.Is a arg) (g : Span.Is l tail) :
    Span.Is (asif_exp_df_scaled ⟨a, l⟩).1.hi [(0x3f700000, 0x40020000)] :=
  rest_hi (left_hi h g) (left_lo h g) (turn_whole h g)

@[machine_range] theorem exp_lo (h : Span.Is a arg) (g : Span.Is l tail) :
    Span.Is (asif_exp_df_scaled ⟨a, l⟩).1.lo [(0, 0x34800000), (0x80000000, 0xb4800000)] :=
  rest_lo (left_hi h g) (left_lo h g) (turn_whole h g)

@[machine_range] theorem exp_expo (h : Span.Is a arg) (g : Span.Is l tail) :
    Span.Is (asif_exp_df_scaled ⟨a, l⟩).2 [(0, 187), (0xffffff44, 0xffffffff)] :=
  rest_expo (turn_whole h g)

/-- `e^a` for `a` from -38 to -1/16 is below 1. -/
@[machine_range] theorem exp_low (h : Span.Is a [(0xbd800000, 0xc2180000)]) (g : Span.Is l tail) :
    Span.Is (fmul (asif_exp_df_scaled ⟨a, l⟩).1.hi
      (((asif_exp_df_scaled ⟨a, l⟩).2 + 127#32) <<< 23)) [(0, 0x3f740000)] :=
  have w : Span.Is a arg := h.sub (by decide +kernel)
  rest_low_hi (left_hi w g) (left_lo w g) (turn_low h g)

/-- `e^a` for `a` from -38 to 0 is hardly above 1. -/
@[machine_range] theorem exp_neg (h : Span.Is a [(0, 0), (0x80000000, 0xc2180000)])
    (g : Span.Is l tail) : Span.Is (fmul (asif_exp_df_scaled ⟨a, l⟩).1.hi
      (((asif_exp_df_scaled ⟨a, l⟩).2 + 127#32) <<< 23)) [(0, 0x3f820000)] :=
  have w : Span.Is a arg := h.sub (by decide +kernel)
  rest_neg_hi (left_hi w g) (left_lo w g) (turn_neg h g)

@[machine_range] theorem exp_neg_lo (h : Span.Is a [(0, 0), (0x80000000, 0xc2180000)])
    (g : Span.Is l tail) : Span.Is (fmul (asif_exp_df_scaled ⟨a, l⟩).1.lo
      (((asif_exp_df_scaled ⟨a, l⟩).2 + 127#32) <<< 23))
      [(0, 0x34800000), (0x80000000, 0xb4800000)] :=
  have w : Span.Is a arg := h.sub (by decide +kernel)
  rest_neg_lo (left_hi w g) (left_lo w g) (turn_neg h g)

@[machine_range] theorem exp_neg_expo (h : Span.Is a [(0, 0), (0x80000000, 0xc2180000)])
    (g : Span.Is l tail) :
    Span.Is (asif_exp_df_scaled ⟨a, l⟩).2 [(0, 0), (0xffffffc0, 0xffffffff)] :=
  rest_neg_expo (turn_neg h g)

@[machine_range] theorem exp_low_expo (h : Span.Is a [(0xbd800000, 0xc2180000)])
    (g : Span.Is l tail) :
    Span.Is (asif_exp_df_scaled ⟨a, l⟩).2 [(0xffffffc0, 0xffffffff)] :=
  rest_low_expo (turn_low h g)

/-- `e^a` for `a` from 1/16 to `ln 2` is above 1. -/
@[machine_range] theorem exp_high (h : Span.Is a [(0x3d800000, 0x3f317218)])
    (g : Span.Is l tail) : Span.Is (fmul (asif_exp_df_scaled ⟨a, l⟩).1.hi
      (((asif_exp_df_scaled ⟨a, l⟩).2 + 127#32) <<< 23)) [(0x3f870000, 0x40020000)] :=
  have w : Span.Is a arg := h.sub (by decide +kernel)
  rest_high_hi (left_hi w g) (left_lo w g) (turn_high h g)

end AsIf.Machine.ExpFacts
