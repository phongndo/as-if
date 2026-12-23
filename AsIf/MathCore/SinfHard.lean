import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigRound

/-!
The tables of `as_if_sinf_cr` and `as_if_cosf_cr`: each entry `(a, y)` is checked with a rounding
certificate of `sin a` or `cos a`, and the functions return `y` on `a` and the signed result on `-a`.
-/

namespace AsIf.Sinf
open MathCore AsIf.Trig

set_option maxRecDepth 100000
set_option Elab.async false

/-- The whole turns of `2π` nearest to the angle `A/2^330`. -/
def turnsOf (A : Nat) : Nat := (A + pi330) / (2*pi330)

/-- The entry `e = [a, y]`: `a` is a positive normal word and `trig a` rounds to `y`. -/
def hardOk (cos : Bool) (e : List W) : Bool :=
  Nat.ble (2^23) (at1 e 0#32).toNat && Nat.blt (at1 e 0#32).toNat 0x7f800000 &&
    roundSigned (angleOf (at1 e 0#32)) (turnsOf (angleOf (at1 e 0#32))) cos (at1 e 1#32).toNat

theorem sin_table : ASIF_HARD_SIN.all (fun e => hardOk false e && as_if_sinf_cr (at1 e 0#32) == at1 e 1#32 &&
    as_if_sinf_cr (at1 e 0#32 ||| 0x80000000#32) == (at1 e 1#32 ^^^ 0x80000000#32)) = true := by
  decide +kernel

theorem cos_table : ASIF_HARD_COS.all (fun e => hardOk true e && as_if_cosf_cr (at1 e 0#32) == at1 e 1#32 &&
    as_if_cosf_cr (at1 e 0#32 ||| 0x80000000#32) == at1 e 1#32) = true := by
  decide +kernel

end AsIf.Sinf
