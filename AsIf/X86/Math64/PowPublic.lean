import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.PowPublic
import AsIf.X86.Math64.Cbrt
import AsIf.X86.Math64.Pow
import AsIf.X86.Math64.PowCore
import AsIf.X86.Math64.PowNear
import AsIf.X86.Math64.PowTie

/-! `as_if_pow_cr` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 (powMain PowArgs leaf way_true way_false)

/-- The end of the function, after the tests for a zero and an infinity. -/
theorem pow_rest {x y : W64} (args : PowArgs x y) (en : Ends (as_if_pow_cr · x y)) (u : W64)
    (eq : ∀ n, as_if_pow_cr n x y =
      cond (BitVec.slt x 0#64 && asif_m64_parity64 (y &&& 0x7fffffffffffffff#64) == 0#32)
        (some (ddiv (dsub x x) (dsub x x)))
        (cond (BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x3bf0000000000000#64)
          (some 0x3ff0000000000000#64) (powMain n x y))) :
    let w2 := asif_m64_parity64 (y &&& 0x7fffffffffffffff#64)
    let x3 := bif w2 == 1#32 then x &&& 0x8000000000000000#64 else 0#64
    let x7 := y >>> 52 &&& 0x7ff#64
    let x9 := u &&& 0xffffffffffffff00#64 ||| bit64 (w2 == 0#32)
    if* x9 &&& 255#64 &&& bit64 (BitVec.slt x 0#64) &&& 255#64 == 1#64 then
      ddiv (dsub x x) (dsub x x) = limit (as_if_pow_cr · x y) else
      if* BitVec.ult x7 959#64 then 0x3ff0000000000000#64 = limit (as_if_pow_cr · x y) else
        (0 < (x &&& 0x7fffffffffffffff#64).toNat ∧
            (x &&& 0x7fffffffffffffff#64).toNat < 9223372036854775808) ∧
          let x10 := (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).m
          let x11 := (asif_m64_normalize (x &&& 0x7fffffffffffffff#64)).e
          (4503599627370496 ≤ x10.toNat ∧ x10.toNat < 9007199254740992) ∧
            let x12 := (asif_m64_pow_ln ⟨x10, x11⟩).hi
            if* !dle 0x40862e6666666666#64 (dmul y x12) ||
                !(dlt (dmul y x12) 0x40862e6666666666#64 ||
                  dlt 0x40862e6666666666#64 (dmul y x12)) then
              if* !dle (dmul y x12) 0xc08749999999999a#64 ||
                  !(dlt 0xc08749999999999a#64 (dmul y x12) ||
                    dlt (dmul y x12) 0xc08749999999999a#64) then
                let x14 := dfma y (asif_m64_pow_ln ⟨x10, x11⟩).lo
                  (dfma y x12 (dneg (dmul y x12)))
                (In (dmul y x12) (Places.within 4649773101213548544) ∧
                    In x14 (Places.within 5039527983027585024)) ∧
                  let x16 := (asif_m64_pow_exp ⟨dmul y x12, x14⟩).c
                  let w17 := (asif_m64_pow_exp ⟨dmul y x12, x14⟩).sure
                  if* w17 == 0#32 then
                    (x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧ y &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
                      (y &&& 0x7fffffffffffffff#64).toNat < 4895412794951729152 ∧
                      Ends fun n => asif_m64_pow_near n x16 (x &&& 0x7fffffffffffffff#64) y) ∧
                    (limit fun n => asif_m64_pow_near n x16 (x &&& 0x7fffffffffffffff#64) y) |||
                      x3 = limit (as_if_pow_cr · x y) else
                    x16 ||| x3 = limit (as_if_pow_cr · x y) else
                x3 = limit (as_if_pow_cr · x y) else
              x3 ||| 0x7ff0000000000000#64 = limit (as_if_pow_cr · x y) := by
  intro w2 x3 x7 x9
  refine ⟨fun h => ?_, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩ <;>
    replace h := (Math64.one_byte u (by decide) _ _).symm.trans h <;>
    rw [Bool.and_comm] at h
  · exact leaf (way_true eq h)
  · exact leaf (way_true (way_false eq h) ((Math64.exponent_ult y (by decide)
      (by decide)).symm.trans g))
  · replace eq := way_false (way_false eq h) ((Math64.exponent_ult y (by decide)
      (by decide)).symm.trans g)
    refine ⟨⟨args.x0, Nat.lt_trans args.x1 (by decide)⟩, ?_⟩
    intro x10 x11
    refine ⟨args.significand, ?_⟩
    intro x12
    obtain ⟨-, m0, m1⟩ := args.main en eq (Math64.powSum_x86 x y)
    refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩ <;>
      rw [Math64.PowerRound.not_above] at a
    · rw [Math64.PowerRound.not_above] at b
      obtain ⟨r, m2, m3⟩ := (m1 (Math64.of_not_true a)).2 (Math64.of_not_true b)
      refine ⟨r, fun c => ?_, fun c => ?_⟩
      · obtain ⟨p, q⟩ := m3 c
        exact ⟨p, (BitVec.or_comm ..).trans q⟩
      · exact (BitVec.or_comm ..).trans (m2 c)
    · rw [Math64.PowerRound.not_above] at b
      exact (m1 (Math64.of_not_true a)).1 (Math64.of_not_false b)
    · exact m0 (Math64.of_not_false a)

noncomputable abbrev powCallees : Callees :=
  [Math64.normalize Calls64.asif_m64_normalize, Math64.parity64 Calls64.asif_m64_parity64,
    Math64.pow_ln Calls64.asif_m64_pow_ln, Math64.pow_exp Calls64.asif_m64_pow_exp,
    Math64.pow_near Calls64.asif_m64_pow_near]
lift_program PowCr (X64.cfg [Math64.regs Calls64.asif_m64_normalize,
  Math64.regs Calls64.asif_m64_parity64, Math64.regs Calls64.asif_m64_pow_ln,
  Math64.regs Calls64.asif_m64_pow_exp, Math64.regs Calls64.asif_m64_pow_near])
  Calls64.as_if_pow_cr 400

theorem pow_from {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.binary as_if_pow_cr Calls64.as_if_pow_cr) := by
  refine X64.fn_of PowCr.prog_eq PowCr.checks (l := powCallees) h ?_
  clear h
  machine_goal [x, y]
  have eq := fun n => Math64.pow_eq n x y
  dsimp only at eq
  refine ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · exact leaf (way_true eq (by rw [h1]; exact Bool.or_true _))
  · exact leaf (way_true eq (by rw [h2]; rfl))
  replace eq := way_false eq (by rw [h1, h2]; rfl)
  intro x1
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;>
    replace h3 := (Math64.either_byte _ _).symm.trans h3
  · exact leaf (way_true eq h3)
  replace eq := way_false eq h3
  intro w2 x3 x4 v x6
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩ <;>
    replace h4 := (Math64.both_bytes v x (by decide) (by decide) _ _).symm.trans h4 <;>
    rw [Bool.and_comm] at h4
  · exact leaf (way_true eq h4)
  replace eq := way_false eq h4
  have special (c : ((x &&& 0x7fffffffffffffff#64 == 0#64 ||
      x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) ||
      !BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x43f0000000000000#64) = true) :
      x3 ||| (cond (BitVec.slt y 0#64 ==
        !BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3ff0000000000001#64) 0#64
        0x7ff0000000000000#64) = limit (as_if_pow_cr · x y) := leaf (way_true eq c)
  intro x7
  refine ⟨fun h5 => ?_, fun h5 _ _ => ?_⟩ <;>
    replace h5 := (Math64.exponent_ult y (d := 0x43f0000000000000#64) (by decide)
      (by decide)).symm.trans h5
  · have rest (a : (x &&& 0x7fffffffffffffff#64 == 0#64) = false)
        (b : (x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) = false) (u : W64) := by
      replace eq := way_false eq (by rw [a, b, h5]; rfl)
      exact pow_rest (Math64.pow_args a b
        (Math64.of_not_false (Bool.or_eq_false_iff.mp h3).1) h2 h5) hp u eq
    refine ⟨fun s => ⟨fun a _ _ => ?_, fun a => ⟨fun b _ _ => ?_, fun b u _ => ?_⟩⟩,
      fun s => ⟨fun a _ _ => ?_, fun a => ⟨fun b _ _ => ?_, fun b u _ => ?_⟩⟩⟩
    · rw [Math64.negative_zero s, Math64.abs_neg s (d := 0#64) (by decide)] at a
      exact special (by rw [a]; rfl)
    · rw [Math64.abs_neg s (d := 0x7ff0000000000000#64) (by decide)] at b
      exact special (by rw [b, Bool.or_true]; rfl)
    · rw [Math64.negative_zero s, Math64.abs_neg s (d := 0#64) (by decide)] at a
      rw [Math64.abs_neg s (d := 0x7ff0000000000000#64) (by decide)] at b
      exact rest a b u
    · exact special (by rw [Math64.abs_pos s, a, Bool.or_true]; rfl)
    · exact special (by rw [Math64.abs_pos s, b]; rfl)
    · exact rest (by rw [Math64.abs_pos s, b]) (by rw [Math64.abs_pos s, a]) u
  · exact special (by rw [h5]; exact Bool.or_true _)

/-- **The bytes of `as_if_pow_cr` in this image compute the Lean definition**, if those of
`ln_side` do what its contract says. -/
theorem pow {E : Env} {Ab : State → Prop}
    (side : X64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    X64.Fn E Ab (Math64.binary as_if_pow_cr Calls64.as_if_pow_cr) :=
  pow_from (Math64.all_five normalize.fn parity64 pow_ln pow_exp
    (pow_near (Math64.all_two pow_tie side)))

end AsIf.X86.Machine64
