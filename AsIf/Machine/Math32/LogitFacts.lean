import AsIf.Machine.Math32.Cases

/-!
`(1 - x) / x` for `x` between 1/2 and 3/4, as `logitf` computes it from `1 - x`. The bounds of `x`
and of `1 - x` alone do not show that the quotient is above 0.
-/

namespace AsIf.Machine.LogitFacts

open AsIf.MathCore

/-- `x` is at most 3/4 if `1 - x` is at least 1/4. -/
theorem upper {x : W} (h : Span.Is x [(0x3f000000, 0x3f7fffff)])
    (g : Span.Is (fsub 0x3f800000#32 x) [(0x3e800000, 0x3f000000)]) :
    Span.Is x [(0x3f000000, 0x3f400000)] := by
  rcases h.cases [(0x3f000000, 0x3f400000)] with h | h
  · exact h
  · replace h : Span.Is x [(0x3f400001, 0x3f7fffff)] := h
    have b : Span.Is (fsub 0x3f800000#32 x) [(0, 0x3e7fffff)] := by clear g; by_span
    have b := (Word32.within_iff.mp b).2
    have g := (Word32.within_iff.mp g).1
    exact absurd b (by omega)

@[machine_range] theorem odds {x : W} (h : Span.Is x [(0x3f000000, 0x3f7fffff)])
    (g : Span.Is (fsub 0x3f800000#32 x) [(0x3e800000, 0x3f000000)]) :
    Span.Is (asif_df_div ⟨fsub 0x3f800000#32 x, 0#32⟩ ⟨fsub 0x3f800000#32 (fsub 0x3f800000#32 x),
      fsub (fsub 0x3f800000#32 (fsub (fsub 0x3f800000#32 (fsub 0x3f800000#32 x))
        (fadd (fadd (fadd x 0xbf800000#32) 0x3f800000#32) 0xbf800000#32)))
        (fsub (fadd (fadd (fadd x 0xbf800000#32) 0x3f800000#32) 0xbf800000#32)
          (fadd x 0xbf800000#32))⟩).hi [(1, 0x40000000)] := by
  have c := upper h g
  clear h
  show Span.Is _ _
  by_span

end AsIf.Machine.LogitFacts
