import AsIf.Machine.Math32.ExpFacts

/-!
Bounds of `asif_exp_df_scaled` for arguments from -87 to 4. There the word `(k + 127) <<< 23` of the
callers is always a power of two.
-/

namespace AsIf.Machine.ExpFacts

open AsIf.MathCore

variable {a l : W}

abbrev safe : Span := [(0, 0x40800000), (0x80000000, 0xc2ae0000)]

theorem turn_safe (h : Span.Is a safe) (g : Span.Is l tail) :
    Span.Is (turn ⟨a, l⟩) [(0, 370), (0xffffe040, 0xffffffff)] := by
  unfold turn
  dsimp only
  by_span

section
variable {rh rl ki : W} (h : Span.Is rh small) (g : Span.Is rl tiny)
include h g

theorem rest_large (_ : Span.Is ki [(0, 370), (0xffffe040, 0xffffffff)]) :
    Span.Is (fmul (rest ⟨rh, rl⟩ ki).1.hi (((rest ⟨rh, rl⟩ ki).2 + 127#32) <<< 23))
      [(0, 0x42820000), (0x80000000, 0x80000000)] := by
  unfold rest
  dsimp only
  by_span
theorem rest_large_lo (_ : Span.Is ki [(0, 370), (0xffffe040, 0xffffffff)]) :
    Span.Is (fmul (rest ⟨rh, rl⟩ ki).1.lo (((rest ⟨rh, rl⟩ ki).2 + 127#32) <<< 23))
      [(0, 0x37000000), (0x80000000, 0xb7000000)] := by
  unfold rest
  dsimp only
  by_span
end

@[machine_range] theorem exp_safe (h : Span.Is a safe) (g : Span.Is l tail) :
    Span.Is (fmul (asif_exp_df_scaled ⟨a, l⟩).1.hi
      (((asif_exp_df_scaled ⟨a, l⟩).2 + 127#32) <<< 23))
      [(0, 0x42820000), (0x80000000, 0x80000000)] :=
  have w : Span.Is a arg := h.sub (by decide +kernel)
  rest_large (left_hi w g) (left_lo w g) (turn_safe h g)

@[machine_range] theorem exp_safe_lo (h : Span.Is a safe) (g : Span.Is l tail) :
    Span.Is (fmul (asif_exp_df_scaled ⟨a, l⟩).1.lo
      (((asif_exp_df_scaled ⟨a, l⟩).2 + 127#32) <<< 23))
      [(0, 0x37000000), (0x80000000, 0xb7000000)] :=
  have w : Span.Is a arg := h.sub (by decide +kernel)
  rest_large_lo (left_hi w g) (left_lo w g) (turn_safe h g)

end AsIf.Machine.ExpFacts
