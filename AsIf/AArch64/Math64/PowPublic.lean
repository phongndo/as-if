import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.PowPublic
import AsIf.AArch64.Math64.Cbrt
import AsIf.AArch64.Math64.Pow
import AsIf.AArch64.Math64.PowCore
import AsIf.AArch64.Math64.PowNear
import AsIf.AArch64.Math64.PowTie

/-! `as_if_pow_cr` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 (powMain PowArgs leaf way_true way_false)

/-- The end of the function, after the test for a root of a negative number. -/
theorem pow_rest {x y : W64} (args : PowArgs x y) (en : Ends (as_if_pow_cr · x y))
    (eq : ∀ n, as_if_pow_cr n x y =
      cond (BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x3bf0000000000000#64)
        (some 0x3ff0000000000000#64) (powMain n x y)) :
    let w1 := asif_m64_parity64 (y &&& 0x7fffffffffffffff#64)
    let x2 := bif w1 == 1#32 then x &&& 0x8000000000000000#64 else 0#64
    let x3 := y >>> 52 &&& 0x7ff#64
    if* BitVec.ult x3 959#64 then 0x3ff0000000000000#64 = limit (as_if_pow_cr · x y) else
      (0 < (x &&& 0x7fffffffffffffff#64).toNat ∧
          (x &&& 0x7fffffffffffffff#64).toNat < 9223372036854775808) ∧
        let x4 := (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).m
        let x5 := (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).e
        (4503599627370496 ≤ x4.toNat ∧ x4.toNat < 9007199254740992) ∧
          let x6 := (asif_m64_pow_ln ⟨x4, x5⟩).hi
          if* !deq (dmul y x6) 0x40862e6666666666#64 && dlt (dmul y x6) 0x40862e6666666666#64 ==
              (isNaN64 (dmul y x6) || isNaN64 0x40862e6666666666#64) then
            x2 ||| 0x7ff0000000000000#64 = limit (as_if_pow_cr · x y) else
            if* dlt (dmul y x6) 0xc08749999999999a#64 then x2 = limit (as_if_pow_cr · x y) else
              let x7 := dfma (asif_m64_pow_ln ⟨x4, x5⟩).lo y (dfma x6 y (dneg (dmul y x6)))
              (In (dmul y x6) (Places.within 4649773101213548544) ∧
                  In x7 (Places.within 5039527983027585024)) ∧
                let x8 := (asif_m64_pow_exp ⟨dmul y x6, x7⟩).c
                if* (asif_m64_pow_exp ⟨dmul y x6, x7⟩).sure == 0#32 then
                  (x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧ y &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
                    (y &&& 0x7fffffffffffffff#64).toNat < 4895412794951729152 ∧
                    Ends fun n => asif_m64_pow_near n x8 (x &&& 0x7fffffffffffffff#64) y) ∧
                  (limit fun n => asif_m64_pow_near n x8 (x &&& 0x7fffffffffffffff#64) y) |||
                    x2 = limit (as_if_pow_cr · x y) else
                  x8 ||| x2 = limit (as_if_pow_cr · x y) := by
  intro w1 x2 x3
  refine ⟨fun g => ?_, fun g => ?_⟩ <;>
    replace g := (Math64.exponent_ult y (d := 0x3bf0000000000000#64) (by decide)
      (by decide)).symm.trans g
  · exact leaf (way_true eq g)
  replace eq := way_false eq g
  refine ⟨⟨args.x0, Nat.lt_trans args.x1 (by decide)⟩, ?_⟩
  intro x4 x5
  refine ⟨args.significand, ?_⟩
  intro x6
  obtain ⟨n, m0, m1⟩ := args.main en eq (Math64.powSum_arm x y)
  refine ⟨fun a => ?_, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;>
    replace a := (Math64.above_arm64 n (by decide +kernel)).symm.trans a
  · exact m0 a
  · exact (m1 a).1 b
  · obtain ⟨r, m2, m3⟩ := (m1 a).2 b
    refine ⟨r, fun c => ?_, fun c => ?_⟩
    · obtain ⟨p, q⟩ := m3 c
      exact ⟨p, (BitVec.or_comm ..).trans q⟩
    · exact (BitVec.or_comm ..).trans (m2 c)

noncomputable abbrev powCallees : Callees :=
  [Math64.normalize Calls64.asif_m64_normalize, Math64.parity64 Calls64.asif_m64_parity64,
    Math64.pow_ln Calls64.asif_m64_pow_ln, Math64.pow_exp Calls64.asif_m64_pow_exp,
    Math64.pow_near Calls64.asif_m64_pow_near]
lift_program PowCr (A64.cfg [Math64.regs Calls64.asif_m64_normalize,
  Math64.regs Calls64.asif_m64_parity64, Math64.regs Calls64.asif_m64_pow_ln,
  Math64.regs Calls64.asif_m64_pow_exp, Math64.regs Calls64.asif_m64_pow_near])
  Calls64.as_if_pow_cr 400

theorem pow_from {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.binary as_if_pow_cr Calls64.as_if_pow_cr) := by
  refine A64.fn_of PowCr.prog_eq PowCr.checks (l := powCallees) h ?_
  clear h
  machine_goal [x, y]
  have eq := fun n => Math64.pow_eq n x y
  dsimp only at eq
  refine ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · exact leaf (way_true eq h1)
  · exact leaf (way_true (way_false eq h1) ((Math64.nan_arm64 _ _).symm.trans h2))
  replace h2 := (Math64.nan_arm64 _ _).symm.trans h2
  replace eq := way_false (way_false eq h1) h2
  intro w1 x2
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩ <;>
    rw [Bool.and_comm] at h4
  · exact leaf (way_true eq h4)
  replace eq := way_false eq h4
  have special (c : ((x &&& 0x7fffffffffffffff#64 == 0#64 ||
      x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) ||
      !BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x43f0000000000000#64) = true) :
      x2 ||| (cond (BitVec.slt y 0#64 ==
        !BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3ff0000000000001#64) 0#64
        0x7ff0000000000000#64) = limit (as_if_pow_cr · x y) := leaf (way_true eq c)
  intro x3
  refine ⟨fun h5 => ?_, fun h5 => ?_⟩ <;>
    replace h5 := (Math64.exponent_ult y (d := 0x43f0000000000000#64) (by decide)
      (by decide)).symm.trans h5
  · have rest (a : (x &&& 0x7fffffffffffffff#64 == 0#64) = false)
        (b : (x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) = false)
        (c : (BitVec.slt x 0#64 && w1 == 0#32) = false) := by
      replace eq := way_false (way_false eq (by rw [a, b, h5]; rfl)) c
      exact pow_rest (Math64.pow_args a b
        (Math64.of_not_false (Bool.or_eq_false_iff.mp h2).1) (Bool.or_eq_false_iff.mp h1).1 h5)
        hp eq
    have root (a : (x &&& 0x7fffffffffffffff#64 == 0#64) = false)
        (b : (x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) = false)
        (c : (BitVec.slt x 0#64 && w1 == 0#32) = true) :
        ddiv (dsub x x) (dsub x x) = limit (as_if_pow_cr · x y) := by
      exact leaf (way_true (way_false eq (by rw [a, b, h5]; rfl)) c)
    refine ⟨fun s => ⟨fun a => ?_, fun a => ⟨fun b => ?_, fun b => ⟨fun _ => ⟨fun p => ?_,
      fun p => ?_⟩, fun t => ?_⟩⟩⟩, fun s => ⟨fun a => ?_, fun a => ⟨fun b => ?_, fun b =>
      ⟨fun t => ?_, fun _ => ?_⟩⟩⟩⟩
    · rw [Math64.abs_neg s (d := 0#64) (by decide)] at a
      exact special (by rw [a]; rfl)
    · rw [Math64.abs_neg s (d := 0x7ff0000000000000#64) (by decide)] at b
      exact special (by rw [b, Bool.or_true]; rfl)
    · rw [Math64.abs_neg s (d := 0#64) (by decide)] at a
      rw [Math64.abs_neg s (d := 0x7ff0000000000000#64) (by decide)] at b
      exact root a b (by rw [s, p]; rfl)
    · rw [Math64.abs_neg s (d := 0#64) (by decide)] at a
      rw [Math64.abs_neg s (d := 0x7ff0000000000000#64) (by decide)] at b
      exact rest a b (by rw [s, p]; rfl)
    · rw [s] at t
      cases t
    · exact special (by rw [Math64.abs_pos s, a, Bool.or_true]; rfl)
    · exact special (by rw [Math64.abs_pos s, b]; rfl)
    · rw [s] at t
      cases t
    · exact rest (by rw [Math64.abs_pos s, b]) (by rw [Math64.abs_pos s, a]) (by rw [s]; rfl)
  · exact special (by rw [h5]; exact Bool.or_true _)

/-- **The bytes of `as_if_pow_cr` in this image compute the Lean definition**, if those of
`ln_side` do what its contract says. -/
theorem pow {E : Env} {Ab : State → Prop}
    (side : A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    A64.Fn E Ab (Math64.binary as_if_pow_cr Calls64.as_if_pow_cr) :=
  pow_from (Math64.all_five normalize.fn parity64 pow_ln pow_exp
    (pow_near (Math64.all_two pow_tie side)))

end AsIf.AArch64.Machine64
