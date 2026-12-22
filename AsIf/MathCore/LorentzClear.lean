import AsIf.MathCore.LorentzSweep1
import AsIf.MathCore.LorentzSweep2
import AsIf.MathCore.LorentzSweep3
import AsIf.MathCore.LorentzSweep4

/-! The sweeps of `1/sqrt(1-x^2)`. This collects the runs. -/

namespace AsIf.Lorentz
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

def partParts : List (Nat × Nat × Nat) := [
  (114, 15, 8388608), (114, 15, 12582912), (115, 15, 8388608), (115, 15, 12582912),
  (116, 15, 8388608), (116, 15, 12582912), (117, 15, 8388608), (117, 15, 12582912),
  (118, 15, 8388608), (118, 15, 12582912), (119, 15, 8388608), (119, 15, 12582912),
  (120, 15, 8388608), (120, 15, 12582912), (121, 15, 8388608), (121, 15, 12582912),
  (122, 15, 8388608), (122, 15, 12582912), (123, 15, 8388608), (123, 15, 12582912),
  (124, 15, 8388608), (124, 15, 12582912), (125, 13, 8388608), (125, 13, 12582912),
  (126, 0, 8388608), (126, 11, 8388609), (126, 10, 12582913), (126, 10, 14529496),
  (126, 9, 14680065), (126, 8, 15728641), (126, 8, 16244470), (126, 7, 16252929),
  (126, 6, 16515073), (126, 6, 16645628), (126, 5, 16646145), (126, 4, 16711681),
  (126, 4, 16744416), (126, 3, 16744449), (126, 2, 16760833), (126, 1, 16769022),
  (126, 1, 16769025), (126, 1, 16773121), (126, 0, 16775168), (126, 0, 16775169),
  (126, 0, 16776193), (126, 0, 16776704), (126, 0, 16776705), (126, 0, 16776961),
  (126, 0, 16777088), (126, 0, 16777089), (126, 0, 16777153), (126, 0, 16777184),
  (126, 0, 16777185), (126, 0, 16777201), (126, 0, 16777208), (126, 0, 16777209),
  (126, 0, 16777213), (126, 0, 16777214), (126, 0, 16777215)]

theorem part_parts : ∀ p ∈ partParts, partClear curve p.1 p.2.1 p.2.2 runs = true := by
  unfold partParts
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨part114_15_0, part114_15_4194304, part115_15_0, part115_15_4194304, part116_15_0,
    part116_15_4194304, part117_15_0, part117_15_4194304, part118_15_0, part118_15_4194304,
    part119_15_0, part119_15_4194304, part120_15_0, part120_15_4194304, part121_15_0,
    part121_15_4194304, part122_15_0, part122_15_4194304, part123_15_0, part123_15_4194304,
    part124_15_0, part124_15_4194304, part125_13_0, part125_13_4194304, part126_0_0, part126_11_1,
    part126_10_4194305, part126_10_6140888, part126_9_6291457, part126_8_7340033,
    part126_8_7855862, part126_7_7864321, part126_6_8126465, part126_6_8257020, part126_5_8257537,
    part126_4_8323073, part126_4_8355808, part126_3_8355841, part126_2_8372225, part126_1_8380414,
    part126_1_8380417, part126_1_8384513, part126_0_8386560, part126_0_8386561, part126_0_8387585,
    part126_0_8388096, part126_0_8388097, part126_0_8388353, part126_0_8388480, part126_0_8388481,
    part126_0_8388545, part126_0_8388576, part126_0_8388577, part126_0_8388593, part126_0_8388600,
    part126_0_8388601, part126_0_8388605, part126_0_8388606, part126_0_8388607⟩

theorem part_all : runs.all (fun u => partParts.any fun p =>
    Nat.beq u.b p.1 && Nat.beq u.k p.2.1 && Nat.beq u.a p.2.2) = true := by decide +kernel

/-- Every run passes its sweep. -/
theorem part_run {u : CurveRun} (hu : u ∈ runs) :
    u.clear (curve u.b) (Packed.moments (33+6*u.k) u.k) = true :=
  partClear_run part_parts part_all hu

end AsIf.Lorentz
