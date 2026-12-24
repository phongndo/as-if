import AsIf.Machine.Math64.Round
import AsIf.Machine.Math64.Trig

/-! What the proofs about `asif_m64_sine_hard` and `asif_m64_sine_round` on both machines share. -/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64

/-- The rounding of a sine is the rounding of a pair with 66 bits. -/
theorem sine_hard_code (p : Sdd) (k : W) :
    (asif_m64_sine_hard p k).c = (asif_m64_dd_code p k 66#32).c ∧
      (asif_m64_sine_hard p k).sure = (asif_m64_dd_code p k 66#32).sure := ⟨rfl, rfl⟩

/-- `asif_m64_sine_hard` after the conversion: the error is the value without its low 66 bits, so
its high word is zero. `x3` and `x4` are the words of the value, and `w` is the exponent. -/
theorem sine_hard_of {h l x3 x4 : W64} {k w : W} (k0 : -2^30 ≤ k.toInt) (k1 : k.toInt < 2^30)
    (e3 : x3 = Round.fixT (dadd h l) (dsub l (dsub (dadd h l) h)) + dadd h l <<< 61)
    (e4 : x4 = (Round.fixT (dadd h l) (dsub l (dsub (dadd h l) h))).sshiftRight 63 +
      (dadd h l >>> 3 &&& 0x1ffffffffffff#64) + bit64 (carryOut
        (Round.fixT (dadd h l) (dsub l (dsub (dadd h l) h))) (dadd h l <<< 61) false) +
      0x2000000000000#64)
    (ew : w = k + lo (dadd h l >>> 52) - 0x470#32) :
    (x4 - bit64 (BitVec.ult x3 (x4 >>> 2)) ≠ 0#64 ∧ w.toInt + 1149 < 2147483648) ∧
    (x4 + bit64 (carryOut (x4 >>> 2) x3 false) ≠ 0#64 ∧ w.toInt + 1149 < 2147483648) ∧
    asif_m64_nearest ((x4 - bit64 (BitVec.ult x3 (x4 >>> 2))) ++ (x3 - x4 >>> 2)) w =
      (asif_m64_sine_hard ⟨h, l⟩ k).c ∧
    bit (asif_m64_nearest ((x4 - bit64 (BitVec.ult x3 (x4 >>> 2))) ++ (x3 - x4 >>> 2)) w ==
      asif_m64_nearest ((x4 + bit64 (carryOut (x4 >>> 2) x3 false)) ++ (x4 >>> 2 + x3)) w) =
        (asif_m64_sine_hard ⟨h, l⟩ k).sure := by
  have r := Round.dd_code_of (b := 66#32) (x7 := 0#64) (x8 := x4 >>> 2) (by decide)
    (by decide) k0 k1
    e3 e4 (BitVec.ushiftRight_eq_zero (by decide)).symm (by rw [shrLo_eq]; rfl) ew
  rw [BitVec.sub_zero, BitVec.zero_add] at r
  exact r

def roundU (h l : W64) : W64 := dadd h (dadd l (dmul h 0x3bd0000000000000#64))
def roundD (h l : W64) : W64 := dadd h (dsub l (dmul h 0x3bd0000000000000#64))

theorem round_same {h l : W64} (e : deq (roundU h l) (roundD h l) = true) :
    asif_m64_sine_round ⟨h, l⟩ = ⟨roundU h l, 1#32⟩ := by
  show cond (deq (roundU h l) (roundD h l)) _ _ = _
  rw [e]; rfl

theorem round_other {h l : W64} (e : deq (roundU h l) (roundD h l) = false) :
    asif_m64_sine_round ⟨h, l⟩ = asif_m64_sine_hard ⟨h, l⟩ 0#32 := by
  show cond (deq (roundU h l) (roundD h l)) _ _ = _
  rw [e]; rfl

/-- The first result is no NaN, for a finite pair. -/
theorem round_num {h l : W64} (fh : Float64.finite h) (fl : Float64.finite l) :
    isNaN64 (roundU h l) = false ∧ isNaN64 (roundD h l) = false :=
  Places.sine_round (p := ⟨h, l⟩) ⟨fh, fl⟩

end AsIf.Machine.Math64.Trig
