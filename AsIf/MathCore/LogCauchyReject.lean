import AsIf.MathCore.LogCauchyAll

/-!
The checks behind `log_cauchy_pdff` reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.LogCauchy
open Alg Packed Sweep MathCore Cross

set_option maxRecDepth 100000
set_option Elab.async false

/-- The sweep of one run. -/
noncomputable def clears (u : Run) : Bool := u.clear (moments (28+6*u.k) u.k)

/-- Six blocks of inputs above 4, with the listed input 8410963. -/
def first : Run := ⟨129, 23, 12, 8388608, 6, 8388608, 8413184, 11035732509421, 1071358042844, [8410963]⟩

theorem first_accepted : clears first = true ∧ first.ok = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clears { first with skip := [] } = false := by decide +kernel
/-- A thousand times the distance is not true. -/
theorem needs_distance : clears { first with D := 1000*first.D } = false := by decide +kernel
/-- The spacing belongs to the binade of the results. -/
theorem sizes_need_spacing : ({ first with h := 22 } : Run).ok = false ∧ ({ first with h := 24 } : Run).ok = false := by
  decide +kernel
theorem sizes_need_rest : ({ first with E := first.E/2 } : Run).ok = false := by decide +kernel
theorem sizes_need_margin : ({ first with D := first.E } : Run).ok = false := by decide +kernel
theorem sizes_need_blocks : ({ first with n := 5 } : Run).ok = false := by decide +kernel

/-- An exponent field without its first run is not covered. -/
theorem cover_needs_runs : ((List.range' 114 36).all fun b =>
    !chain (last b) ((runs.filter fun u => Nat.beq u.b b).drop 1) (2^23)) = true := by decide +kernel

/-! A walk needs each of its exceptions, the right one, and the right start. -/

/-- The first blocks of `walk5`. -/
def short (hits : List (Nat × Nat × Int)) : Walk :=
  { walk5 with blocks := 3, hits := hits.takeWhile fun x => Nat.blt x.1 (3*2^15) }

theorem walk_has_exceptions : (short walk5.hits).hits.length = 2 := by decide +kernel
theorem walk_accepts : (short walk5.hits).clear grain = true := by decide +kernel
theorem walk_needs_exception : (short (walk5.hits.drop 1)).clear grain = false := by decide +kernel
theorem walk_needs_right_input : (short (walk5.hits.map fun x => (x.1, x.2.1+1, x.2.2))).clear grain = false := by
  decide +kernel

/-- The start of a walk is that of `logf`, divided by the square root of `π`. -/
def startOk (u v : Walk) : Bool := Nat.ble (314159265358979323846*u.c^2*2^61) (10^20*(v.c^2*4)*(2^61+1)) &&
  Nat.ble (10^20*(v.c^2*4)*(2^61-1)) (314159265358979323846*u.c^2*2^61)

theorem start_is_checked : startOk walk5 Logf.up4 = true ∧ startOk { walk5 with c := walk5.c+8 } Logf.up4 = false ∧
    startOk { walk5 with c := walk5.c-8 } Logf.up4 = false ∧ startOk walk5 Logf.up5 = false := by decide +kernel

/-! The direct evaluation. -/

/-- Without the table the results of all its inputs are wrong. -/
theorem table_needed : (ASIF_HARD_LOG_CAUCHY_PDF.all fun l => !runOk ((at1 l 0#32).toNat%2^31)) = true := by decide +kernel

/-- For the listed input above the arithmetic is right. -/
theorem needs_run : runOk (codeOf 129 8410963) = true := by decide +kernel

/-- A neighbour of the result is rejected. -/
theorem inside_rejects : (exactF 0x40d0a043 fun P => inside 0x409d5cf9 P) = true ∧
    (exactF 0x40d0a043 fun P => inside 0x409d5cf8 P) = false ∧ (exactF 0x40d0a043 fun P => inside 0x409d5cfa P) = false := by
  decide +kernel

end AsIf.LogCauchy
