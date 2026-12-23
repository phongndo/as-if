import AsIf.MathCore.BesselJPack

/-!
The sweep from 8 on in smaller parts than `chunk`: a slab has 8 blocks, `2^18` inputs, and a binade has 32 slabs. The kernel keeps every packed
number of a theorem, about 30 MiB for each block, and some of it is still there in the next theorems. Shared by `y0f`, `y1f`, `j0f` and `j1f`.
-/

namespace AsIf.BesselJ
open AsIf.EFT.Lane AsIf.Sweep AsIf.Trig

/-- For each `p` of the list `ps`, the inputs `m*2^(e-20)` with `m` from `2^23+p*2^18` on, 8 blocks of `2^15`. The rest is as in `chunk`. -/
noncomputable def slab (first : Bool) (ds : List Int) (deep : Nat → Nat → Bool) (e : Nat) (ps : List Nat) : Bool :=
  squaresF e base fun z => listF 56 14 z fun low z => listF 80 10 z fun high _ =>
  match high with
  | [z14, z15, _, _, z18, z19, z20, z21, z22, z23] =>
    let turn := fun (b : Bool) (z x : Int × Int) (f : Int × Int → Bool) => cond b (mulF 80 z x f) (f z)
    forceInt (z14.1 >>> 24) fun c => forceInt (z14.2 >>> 24) fun s =>
    seedF z14 fun vs => buildF (low ++ [(c, s)]) 1 1 vs fun one vs => rowsF 0 ds fun D => testsF one fun ts =>
    ps.all fun p => mulF 80 z23 z14 fun z => turn (Nat.testBit p 0) z z18 fun z => turn (Nat.testBit p 1) z z19 fun z =>
    turn (Nat.testBit p 2) z z20 fun z => turn (Nat.testBit p 3) z z21 fun z => turn (Nat.testBit p 4) z z22 fun z =>
    forceNat (2^23 + 2^14 + 2^18*p) fun m => forceNat (Nat.add 1 (Nat.mod (Nat.add e 1) 2)) fun o =>
    forceNat (Nat.shiftRight (2^103) e) fun v0 =>
    rootF (Nat.shiftRight (Nat.mul (Nat.mul pi80 m) o) 23) 9 (2^80*3/10) fun s =>
    blocks first D (deep e) one o v0 z15 vs ts 8 m z s
  | _ => false

/-- One of `K` shares of the full checks: only the inputs `m` with the remainder `r`. Next to a zero of the function there are about a hundred of them in one
slab, 30 MiB each. -/
noncomputable def share (K r : Nat) (deep : Nat → Nat → Bool) (e m : Nat) : Bool := cond (Nat.beq (Nat.mod m K) r) (deep e m) true

/-- The slab `p` of the binade `e` passes, perhaps in several shares. -/
def Swept (first : Bool) (ds : List Int) (deep : Nat → Nat → Bool) (e p : Nat) : Prop :=
  ∃ K, 0 < K ∧ ∀ r < K, slab first ds (share K r deep) e [p] = true

theorem Swept.one {first : Bool} {ds : List Int} {deep : Nat → Nat → Bool} {e p : Nat} (h : slab first ds (share 1 0 deep) e [p] = true) :
    Swept first ds deep e p := ⟨1, Nat.one_pos, fun r hr => by cases Nat.lt_one_iff.mp hr; exact h⟩

theorem Swept.four {first : Bool} {ds : List Int} {deep : Nat → Nat → Bool} {e p : Nat} (h0 : slab first ds (share 4 0 deep) e [p] = true)
    (h1 : slab first ds (share 4 1 deep) e [p] = true) (h2 : slab first ds (share 4 2 deep) e [p] = true) (h3 : slab first ds (share 4 3 deep) e [p] = true) :
    Swept first ds deep e p := ⟨4, by decide, fun r hr => match r, hr with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3⟩

theorem share_one {K : Nat} {deep : Nat → Nat → Bool} {e m : Nat} (h : share K (m % K) deep e m = true) : deep e m = true := by
  have b : Nat.beq (Nat.mod m K) (m % K) = true := Nat.beq_refl _
  rw [share, b] at h
  exact h

end AsIf.BesselJ
