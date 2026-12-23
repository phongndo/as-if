import AsIf.MathCore.ErfInvCells1
import AsIf.MathCore.ErfInvCells2
import AsIf.MathCore.ErfInvCells3
import AsIf.MathCore.ErfInvCells4
import AsIf.MathCore.ErfInvCells5
import AsIf.MathCore.ErfInvCells6
import AsIf.MathCore.ErfInvCells7
import AsIf.MathCore.ErfInvCells8
import AsIf.MathCore.ErfInvCells10
import AsIf.MathCore.ErfInvCells11
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem mid_ok {i : Nat} (hi : i < 36) : midOk i = true := by
  rcases Nat.lt_or_ge i 6 with c | c
  · exact List.all_eq_true.mp mid_ok1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 12 with c | c
  · exact List.all_eq_true.mp mid_ok2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 18 with c | c
  · exact List.all_eq_true.mp mid_ok3 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 24 with c | c
  · exact List.all_eq_true.mp mid_ok4 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 30 with c | c
  · exact List.all_eq_true.mp mid_ok5 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp mid_ok6 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem near_ok {i : Nat} (lo : 37 ≤ i) (hi : i < 97) : nearOk i (relOf i) = true := by
  rcases Nat.lt_or_ge i 67 with c | c
  · exact List.all_eq_true.mp near_ok1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp near_ok2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem far_ok {i : Nat} (lo : 96 ≤ i) (hi : i < 327) : farOk i 16 = true := by
  rcases Nat.lt_or_ge i 109 with c | c
  · exact List.all_eq_true.mp far_ok1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 122 with c | c
  · exact List.all_eq_true.mp far_ok2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 135 with c | c
  · exact List.all_eq_true.mp far_ok3 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 148 with c | c
  · exact List.all_eq_true.mp far_ok4 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 161 with c | c
  · exact List.all_eq_true.mp far_ok5 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 174 with c | c
  · exact List.all_eq_true.mp far_ok6 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 187 with c | c
  · exact List.all_eq_true.mp far_ok7 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 200 with c | c
  · exact List.all_eq_true.mp far_ok8 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 213 with c | c
  · exact List.all_eq_true.mp far_ok9 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 226 with c | c
  · exact List.all_eq_true.mp far_ok10 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 239 with c | c
  · exact List.all_eq_true.mp far_ok11 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 252 with c | c
  · exact List.all_eq_true.mp far_ok12 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 265 with c | c
  · exact List.all_eq_true.mp far_ok13 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 278 with c | c
  · exact List.all_eq_true.mp far_ok14 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 291 with c | c
  · exact List.all_eq_true.mp far_ok15 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 304 with c | c
  · exact List.all_eq_true.mp far_ok16 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge i 317 with c | c
  · exact List.all_eq_true.mp far_ok17 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp far_ok18 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end AsIf.ErfInv
