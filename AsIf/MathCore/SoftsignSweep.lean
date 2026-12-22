import AsIf.MathCore.Softsign

/-! The sweeps of softsign, one binade in each theorem to bound the memory of the kernel. -/

namespace AsIf.Softsign

set_option Elab.async false

theorem clear102 : binadeClear 102 15 runs = true := by decide +kernel
theorem clear103 : binadeClear 103 15 runs = true := by decide +kernel
theorem clear104 : binadeClear 104 15 runs = true := by decide +kernel
theorem clear105 : binadeClear 105 15 runs = true := by decide +kernel
theorem clear106 : binadeClear 106 15 runs = true := by decide +kernel
theorem clear107 : binadeClear 107 15 runs = true := by decide +kernel
theorem clear108 : binadeClear 108 15 runs = true := by decide +kernel
theorem clear109 : binadeClear 109 15 runs = true := by decide +kernel
theorem clear110 : binadeClear 110 15 runs = true := by decide +kernel
theorem clear111 : binadeClear 111 15 runs = true := by decide +kernel
theorem clear112 : binadeClear 112 15 runs = true := by decide +kernel
theorem clear113 : binadeClear 113 15 runs = true := by decide +kernel
theorem clear114 : binadeClear 114 15 runs = true := by decide +kernel
theorem clear115 : binadeClear 115 15 runs = true := by decide +kernel
theorem clear116 : binadeClear 116 15 runs = true := by decide +kernel
theorem clear117 : binadeClear 117 15 runs = true := by decide +kernel
theorem clear118 : binadeClear 118 15 runs = true := by decide +kernel
theorem clear119 : binadeClear 119 15 runs = true := by decide +kernel
theorem clear120 : binadeClear 120 15 runs = true := by decide +kernel
theorem clear121 : binadeClear 121 15 runs = true := by decide +kernel
theorem clear122 : binadeClear 122 14 runs = true := by decide +kernel
theorem clear123 : binadeClear 123 14 runs = true := by decide +kernel
theorem clear124 : binadeClear 124 13 runs = true := by decide +kernel
theorem clear125 : binadeClear 125 12 runs = true := by decide +kernel
theorem clear126 : binadeClear 126 12 runs = true := by decide +kernel
theorem clear127 : binadeClear 127 12 runs = true := by decide +kernel
theorem clear128 : binadeClear 128 12 runs = true := by decide +kernel
theorem clear129 : binadeClear 129 12 runs = true := by decide +kernel
theorem clear130 : binadeClear 130 12 runs = true := by decide +kernel
theorem clear131 : binadeClear 131 12 runs = true := by decide +kernel
theorem clear132 : binadeClear 132 12 runs = true := by decide +kernel
theorem clear133 : binadeClear 133 12 runs = true := by decide +kernel
theorem clear134 : binadeClear 134 12 runs = true := by decide +kernel
theorem clear135 : binadeClear 135 13 runs = true := by decide +kernel
theorem clear136 : binadeClear 136 13 runs = true := by decide +kernel
theorem clear137 : binadeClear 137 13 runs = true := by decide +kernel
theorem clear138 : binadeClear 138 13 runs = true := by decide +kernel
theorem clear139 : binadeClear 139 14 runs = true := by decide +kernel
theorem clear140 : binadeClear 140 14 runs = true := by decide +kernel
theorem clear141 : binadeClear 141 14 runs = true := by decide +kernel
theorem clear142 : binadeClear 142 14 runs = true := by decide +kernel
theorem clear143 : binadeClear 143 15 runs = true := by decide +kernel
theorem clear144 : binadeClear 144 15 runs = true := by decide +kernel
theorem clear145 : binadeClear 145 15 runs = true := by decide +kernel
theorem clear146 : binadeClear 146 15 runs = true := by decide +kernel
theorem clear147 : binadeClear 147 15 runs = true := by decide +kernel
theorem clear148 : binadeClear 148 15 runs = true := by decide +kernel
theorem clear149 : binadeClear 149 15 runs = true := by decide +kernel
theorem clear150 : binadeClear 150 15 runs = true := by decide +kernel
theorem clear151 : binadeClear 151 15 runs = true := by decide +kernel

/-- The exponent fields with their block sizes. -/
def binades : List (Nat × Nat) := [
  (102, 15), (103, 15), (104, 15), (105, 15), (106, 15), (107, 15), (108, 15), (109, 15),
  (110, 15), (111, 15), (112, 15), (113, 15), (114, 15), (115, 15), (116, 15), (117, 15),
  (118, 15), (119, 15), (120, 15), (121, 15), (122, 14), (123, 14), (124, 13), (125, 12),
  (126, 12), (127, 12), (128, 12), (129, 12), (130, 12), (131, 12), (132, 12), (133, 12),
  (134, 12), (135, 13), (136, 13), (137, 13), (138, 13), (139, 14), (140, 14), (141, 14),
  (142, 14), (143, 15), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15),
  (150, 15), (151, 15)]

theorem binades_clear : ∀ p ∈ binades, binadeClear p.1 p.2 runs = true := by
  unfold binades
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨clear102, clear103, clear104, clear105, clear106, clear107, clear108, clear109,
    clear110, clear111, clear112, clear113, clear114, clear115, clear116, clear117, clear118,
    clear119, clear120, clear121, clear122, clear123, clear124, clear125, clear126, clear127,
    clear128, clear129, clear130, clear131, clear132, clear133, clear134, clear135, clear136,
    clear137, clear138, clear139, clear140, clear141, clear142, clear143, clear144, clear145,
    clear146, clear147, clear148, clear149, clear150, clear151⟩

theorem runs_covered : runs.all (fun u => binades.any fun p => Nat.beq p.1 u.b) = true := by
  decide +kernel

/-- Every run passes its sweep. -/
theorem run_clear {u : Run} (hu : u ∈ runs) :
    u.clear (Packed.moments (28+6*u.k) u.k) = true := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp runs_covered u hu)
  have := binades_clear p hp
  rw [Nat.beq_eq.mp e] at this
  exact Run.clear_of hu this

end AsIf.Softsign
