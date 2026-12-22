import AsIf.MathCore.AlgTools

/-! `asif_rsqrt_df_pos` for the kernel, and a check that a point of an inverse curve is not close to
an odd number. -/

namespace AsIf.Alg
open EFT.Lane MathCore Packed
open Sweep (forceMoments forceMoments_eq)

section
variable {α : Type}

/-- One Newton step. -/
noncomputable def rsqrtStepF (y r : DF) (k : DF → α) : α :=
  dfMulF r r fun p => dfMulF y p fun q => dfNegF q fun n => dfAddWordF n 0x3f800000#32 fun d =>
  mulF 0x3f000000#32 d.hi fun u => mulF 0x3f000000#32 d.lo fun v => dfMulF r ⟨u, v⟩ fun t =>
  dfAddF r t k
noncomputable def dfRsqrtF (y : DF) (k : DF → α) : α :=
  sqrtF y.hi fun s => divF 0x3f800000#32 s fun r => rsqrtStepF y ⟨r, 0#32⟩ fun r => rsqrtStepF y r k

theorem dfRsqrtF_eq (y : DF) (k : DF → α) : dfRsqrtF y k = k (asif_rsqrt_df_pos y) := by
  simp only [dfRsqrtF, rsqrtStepF, dfMulF_eq, dfNegF_eq, dfAddWordF_eq, dfAddF_eq, mulF_eq, sqrtF_eq,
    divF_eq]
  rfl
end

/-- With `z^2*S = D`, the odd numbers `t` and `t+2` enclose `z`, and their squares differ from `z^2`
by at least `z^2/2^51`. -/
def gapOk (q : Curve) (h m t : Nat) : Bool :=
  let S := (q.S m).toNat
  let D := q.C*4^(h-40)
  Nat.ble 40 h && Nat.beq (t%2) 1 && Nat.ble (2^51*(t*t*S) + D) (2^51*D) &&
    Nat.ble (2^51*D + D) (2^51*((t+2)*(t+2)*S))

/-- One run of a list, which its binade, its block size and its first significand name. -/
noncomputable def partClear (q : Nat → Curve) (b k a : Nat) (l : List CurveRun) : Bool :=
  forceMoments (moments (33+6*k) k) fun s =>
  l.all fun u => !(Nat.beq u.b b && Nat.beq u.k k && Nat.beq u.a a) || u.clear (q b) s

theorem partClear_run {q : Nat → Curve} {l : List CurveRun} {parts : List (Nat × Nat × Nat)}
    (h : ∀ p ∈ parts, partClear q p.1 p.2.1 p.2.2 l = true)
    (hp : l.all (fun u => parts.any fun p =>
      Nat.beq u.b p.1 && Nat.beq u.k p.2.1 && Nat.beq u.a p.2.2) = true)
    {u : CurveRun} (hu : u ∈ l) : u.clear (q u.b) (moments (33+6*u.k) u.k) = true := by
  obtain ⟨p, mem, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp u hu)
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at e
  have c := h p mem
  rw [← e.1.1, ← e.1.2, ← e.2, partClear, forceMoments_eq] at c
  have := List.all_eq_true.mp c u hu
  rwa [show Nat.beq u.b u.b = true from Nat.beq_refl _, show Nat.beq u.k u.k = true from
    Nat.beq_refl _, show Nat.beq u.a u.a = true from Nat.beq_refl _] at this

end AsIf.Alg
