import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.Pow
import AsIf.GPU.PTX64.Math64.PowCore
import AsIf.GPU.PTX64.Math64.PowNear
import AsIf.Machine.Math64.PowPublic

/-!
**The PTX text of `as_if_pow_cr` computes the Lean definition**, for all arguments for which the
search of the definition ends. The search `asif_m64_ln_side` and the test `asif_m64_pow_tie` are
hypotheses.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 (powMain PowArgs leaf way_true way_false)

/-- One comparison of the greater of two words. -/
theorem max_ult {w : Nat} (a b k : BitVec w) :
    BitVec.ult (bif BitVec.ult a b then b else a) k = (BitVec.ult a k && BitVec.ult b k) := by
  have e : BitVec.ult a b = decide (a.toNat < b.toNat) := BitVec.ult_eq_decide
  by_cases h : a.toNat < b.toNat
  · rw [e, decide_eq_true h, Bool.cond_true, Bool.eq_iff_iff,
      Bool.and_eq_true, BitVec.ult_eq_decide, BitVec.ult_eq_decide, decide_eq_true_iff,
      decide_eq_true_iff]
    omega
  · rw [e, decide_eq_false h, Bool.cond_false, Bool.eq_iff_iff,
      Bool.and_eq_true, BitVec.ult_eq_decide, BitVec.ult_eq_decide, decide_eq_true_iff,
      decide_eq_true_iff]
    omega

/-- The end of the function, after the test for a root of a negative number. -/
theorem pow_rest {x y x2 : W64} (args : PowArgs x y) (en : Machine.Ends (as_if_pow_cr · x y))
    (sign : x2 = Math64.powSign x y)
    (eq : ∀ n, as_if_pow_cr n x y =
      cond (BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x3bf0000000000000#64)
        (some 0x3ff0000000000000#64) (powMain n x y)) :
    if* BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x3bf0000000000000#64 then
      0x3ff0000000000000#64 = limit (as_if_pow_cr · x y) else
      (0 < (x &&& 0x7fffffffffffffff#64).toNat ∧
          (x &&& 0x7fffffffffffffff#64).toNat < 2^63) ∧
        let x3 := (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).m
        let x4 := (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).e
        (2^52 ≤ x3.toNat ∧ x3.toNat < 2^53) ∧
          let x5 := (asif_m64_pow_ln ⟨x3, x4⟩).hi
          let x6 := dfma (asif_m64_pow_ln ⟨x3, x4⟩).lo y (dfma x5 y (dneg (dmul y x5)))
          if* dlt 0x40862e6666666666#64 (dmul y x5) then
            x2 ||| 0x7ff0000000000000#64 = limit (as_if_pow_cr · x y) else
            if* dlt (dmul y x5) 0xc08749999999999a#64 then x2 = limit (as_if_pow_cr · x y) else
              (In (dmul y x5) (Places.within 4649773101213548544) ∧
                  In x6 (Places.within 5039527983027585024)) ∧
                let x7 := (asif_m64_pow_exp ⟨dmul y x5, x6⟩).c
                if* (asif_m64_pow_exp ⟨dmul y x5, x6⟩).sure == 0#32 then
                  (x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧ y &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
                    (y &&& 0x7fffffffffffffff#64).toNat < 4895412794951729152 ∧
                    Machine.Ends fun n => asif_m64_pow_near n x7 (x &&& 0x7fffffffffffffff#64) y) ∧
                  (limit fun n => asif_m64_pow_near n x7 (x &&& 0x7fffffffffffffff#64) y) |||
                    x2 = limit (as_if_pow_cr · x y) else
                  x7 ||| x2 = limit (as_if_pow_cr · x y) := by
  subst sign
  refine ⟨fun g => leaf (way_true eq g), fun g => ?_⟩
  replace eq := way_false eq g
  refine ⟨⟨args.x0, Nat.lt_trans args.x1 (by decide)⟩, ?_⟩
  intro x3 x4
  refine ⟨args.significand, ?_⟩
  intro x5 x6
  obtain ⟨n, m0, m1⟩ := args.main en eq (Math64.powSum_arm x y)
  refine ⟨m0, fun a => ⟨(m1 a).1, fun b => ?_⟩⟩
  obtain ⟨r, m2, m3⟩ := (m1 a).2 b
  refine ⟨r, fun c => ?_, fun c => (BitVec.or_comm ..).trans (m2 c)⟩
  obtain ⟨p, q⟩ := m3 c
  exact ⟨p, (BitVec.or_comm ..).trans q⟩

ptx_lift as_if_pow_cr

theorem pow {W : World} (h : HasMath64 W)
    (t : Fulfils W Lib.asif_m64_pow_tie Specs.asif_m64_pow_tie)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_pow_cr Specs.as_if_pow_cr := by
  ptx_start as_if_pow_cr [normalize, parity64, pow_ln h, pow_exp h, pow_near h t s] [x, y]
  have eq := fun n => Math64.pow_eq n x y
  dsimp only at eq
  rw [Bool.or_comm, max_ult]
  refine ⟨fun h1 => leaf (way_true eq h1), fun h1 => ⟨fun h2 => ⟨trivial, ?_⟩, fun h2 => ?_⟩⟩
  rotate_left
  · exact leaf (way_true (way_false eq h1) (by rw [← Bool.not_and, h2]; rfl))
  replace h2 : (!BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x7ff0000000000001#64 ||
      !BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x7ff0000000000001#64) = false := by
    rw [← Bool.not_and, h2]; rfl
  replace eq := way_false (way_false eq h1) h2
  intro w1 x2
  have one : (!x &&& 0x7fffffffffffffff#64 == 0x3ff0000000000000#64 || w1 == 0#32) =
      !(x &&& 0x7fffffffffffffff#64 == 0x3ff0000000000000#64 && w1 != 0#32) := by
    rw [bne, Bool.not_and, Bool.not_not]
  rw [one]
  refine ⟨fun h4 => ?_, fun h4 => leaf (way_true eq (Math64.of_not_false h4))⟩
  replace eq := way_false eq (Math64.of_not_true h4)
  have special (c : ((x &&& 0x7fffffffffffffff#64 == 0#64 ||
      x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) ||
      !BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x43f0000000000000#64) = true) :
      x2 ||| (cond (BitVec.slt y 0#64 ==
        !BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3ff0000000000001#64) 0#64
        0x7ff0000000000000#64) = limit (as_if_pow_cr · x y) := leaf (way_true eq c)
  refine ⟨fun h5 => ?_, fun h5 => special (by rw [h5]; exact Bool.or_true _)⟩
  have rest (a : (x &&& 0x7fffffffffffffff#64 == 0#64) = false)
      (b : (x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) = false)
      (c : (BitVec.slt x 0#64 && w1 == 0#32) = false) :=
    pow_rest (Math64.pow_args a b
      (Math64.of_not_false (Bool.or_eq_false_iff.mp h2).1) (Bool.or_eq_false_iff.mp h1).1 h5)
      hp (x2 := x2) rfl (way_false (way_false eq (by rw [a, b, h5]; rfl)) c)
  have root (a : (x &&& 0x7fffffffffffffff#64 == 0#64) = false)
      (b : (x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) = false)
      (c : (BitVec.slt x 0#64 && w1 == 0#32) = true) :
      ddiv (dsub x x) (dsub x x) = limit (as_if_pow_cr · x y) :=
    leaf (way_true (way_false eq (by rw [a, b, h5]; rfl)) c)
  have sq : (!BitVec.slt x 0#64 || !w1 == 0#32) = !(BitVec.slt x 0#64 && w1 == 0#32) :=
    (Bool.not_and ..).symm
  rw [sq]
  refine ⟨fun s => ?_, fun s => ?_⟩
  · have z := Math64.abs_neg s (c := 0x8000000000000000#64) (d := 0#64) (by decide)
    have i := Math64.abs_neg s (c := 0xfff0000000000000#64) (d := 0x7ff0000000000000#64)
      (by decide)
    refine ⟨fun a => special (by rw [← z]; rw [show (x == _) = true from a]; rfl), fun a =>
      ⟨fun b => special (by rw [← i]; rw [show (x == _) = true from b, Bool.or_true]; rfl),
        fun b => ⟨fun c => ?_, fun c => ?_⟩⟩⟩
    · exact rest (z.symm.trans a) (i.symm.trans b) (Math64.of_not_true c)
    · exact root (z.symm.trans a) (i.symm.trans b) (Math64.of_not_false c)
  · have p := Math64.abs_pos s
    refine ⟨fun a => special (by rw [p, a, Bool.or_true]; rfl), fun a =>
      ⟨fun b => special (by rw [p, b]; rfl), fun b => ⟨fun c => ?_, fun c => ?_⟩⟩⟩
    · exact rest (by rw [p, b]) (by rw [p, a]) (Math64.of_not_true c)
    · exact root (by rw [p, b]) (by rw [p, a]) (Math64.of_not_false c)

end AsIf.GPU.PTX64.Machine64
