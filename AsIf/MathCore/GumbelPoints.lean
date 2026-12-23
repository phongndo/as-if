import AsIf.MathCore.GumbelFast
import AsIf.MathCore.GumbelRuns

/-! The checks of listed inputs of `gumbel_cdff`: the kernel runs the arithmetic and compares it with the exact result. -/

namespace AsIf.Gumbel
open MathCore EFT EFT.Lane Alg Packed Sweep

set_option exponentiation.threshold 600

/-- `exp (-E/2^100)` is between the midpoints next to `y`, with room for its error. -/
def inside (y E : Nat) : Bool :=
  Nat.blt y 0x7f800000 &&
  (Nat.beq y 0 || Nat.blt (MathCore.mid (y-1)*2^fallQ E + (fallM E*2^50/2^80 + 1)) (fallM E*2^50)) &&
  Nat.blt (fallM E*2^50 + (fallM E*2^50/2^80 + 1)) (MathCore.mid y*2^fallQ E)

noncomputable def insideF (y E : Nat) : Bool :=
  fallF E fun M q => forceNat (M*2^50) fun A => forceNat (A/2^80 + 1) fun s => forceNat (2^q) fun Q =>
  Nat.blt y 0x7f800000 && (Nat.beq y 0 || Nat.blt (MathCore.mid (y-1)*Q + s) A) && Nat.blt (A + s) (MathCore.mid y*Q)

theorem insideF_eq (y E : Nat) : insideF y E = inside y E := by
  simp only [insideF, fallF_eq, forceNat_eq]; rfl

/-- The code of an input, and the exact rate of the input with the code `c`. -/
def codeOf (neg : Bool) (b m : Nat) : Nat := cond neg (2^31) 0 + (b*2^23 + (m-2^23))
def rateAt (c : Nat) : Nat := rate (Nat.ble (2^31) c) (c%2^31/2^23) (2^23 + c%2^23)

/-- The size of a word is moderate. -/
def moderate (c : Nat) : Bool := Nat.ble (val (BitVec.ofNat 32 c)).natAbs (2^275)

noncomputable def runOk (c : Nat) : Bool :=
  Nat.blt (c%2^31) 0x7f800000 && (moderate c &&
  forceNat ((2^23 + c%2^23)*step (c%2^31/2^23)) fun Z => expoF (Nat.ble (2^31) c) Z fun E =>
  forceNat (val (BitVec.ofNat 32 c) + (Lam.B:Int)).toNat fun x => nextK x fun y => insideF y E)

theorem runOk_sound {c : Nat} (h : runOk c = true) : inside (next (BitVec.ofNat 32 c)).toNat (rateAt c) = true := by
  unfold runOk at h
  rw [Bool.and_eq_true, Nat.blt_eq, Bool.and_eq_true, forceNat_eq, expoF_eq, forceNat_eq] at h
  obtain ⟨h1, h2, h⟩ := h
  have h2 := Nat.ble_eq.mp h2
  have big := Lam.B_big
  have le : 2^275 < 2^278 := by decide +kernel
  have h := nextK_sound (x := BitVec.ofNat 32 c) ⟨by
      unfold finite; rw [F_sign, F_inf, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]; exact h1,
    by generalize 2^275 = P at *; generalize 2^278 = R at *; omega, h2⟩ h
  rw [insideF_eq] at h
  exact h

/-- The input is in the table, or the arithmetic is right. -/
def known (c : Nat) : Bool := ASIF_HARD_GUMBEL_CDF.any fun l => Nat.beq (at1 l 0#32).toNat c
noncomputable def pointOk (c : Nat) : Bool := runOk c || known c

theorem known_hard {x : W} (h : known x.toNat = true) : x ∈ hardWords := by
  obtain ⟨l, hl, e⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨l, hl, BitVec.eq_of_toNat_eq (Nat.beq_eq.mp e)⟩

/-- The listed inputs of a run. -/
noncomputable def skipsOk (u : Run) : Bool :=
  u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) || pointOk (codeOf u.neg u.b m)

/-- The rows of the table. -/
theorem table_ok : (ASIF_HARD_GUMBEL_CDF.all fun l => insideF (at1 l 1#32).toNat (rateAt (at1 l 0#32).toNat) &&
    Nat.ble 0x31800000 ((at1 l 0#32).toNat%2^31) && Nat.blt ((at1 l 0#32).toNat%2^31) 0x7f800000) = true := by
  decide +kernel

/-- Between `-2^-28` and `2^-28` the result is `1/e`, rounded. -/
theorem tiny_ok : insideF 0x3ebc5ab2 (expo true (2^72)) = true ∧ insideF 0x3ebc5ab2 (expo false (2^72)) = true := by
  decide +kernel

/-- From this input on, the results are below `2^-150`. -/
def edge : Nat := 0x949da7
theorem edge_ok : value (rate true 129 edge) (2^210) ≤ 2^60 - 2^50 := by decide +kernel

end AsIf.Gumbel
