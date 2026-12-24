import AsIf.AArch64.Math64.TanAbove
import AsIf.AArch64.Math64.TanPublic
import AsIf.AArch64.Math64.TrigAbove
import AsIf.AArch64.Math64.TrigPiPublic
import AsIf.AArch64.Math64.TrigPublic

/-! The six circular functions in the image for Apple silicon, with the searches of the slow path.
`Places` says that the quotients of the tangents are finite. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

theorem sin_cr {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.unary as_if_sin_cr Calls64.as_if_sin_cr) :=
  Trig.sin_over trig_above

theorem cos_cr {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.unary as_if_cos_cr Calls64.as_if_cos_cr) :=
  Trig.cos_over trig_above

theorem sinpi_cr {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.unary as_if_sinpi_cr Calls64.as_if_sinpi_cr) :=
  Trig.sinpi_over sinpi_above

theorem cospi_cr {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.unary as_if_cospi_cr Calls64.as_if_cospi_cr) :=
  Trig.cospi_over sinpi_above

theorem tan_cr (pl : Places) {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.unary as_if_tan_cr Calls64.as_if_tan_cr) :=
  Trig.tan_over pl tan_above

theorem tanpi_cr (pl : Places) {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.unary as_if_tanpi_cr Calls64.as_if_tanpi_cr) :=
  Trig.tanpi_over pl tanpi_above

end AsIf.AArch64.Machine64
