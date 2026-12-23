import AsIf.MathCore.TanfHard

/-!
Wrong versions of the checks of `tanf`, next to the right ones. Binade 75, that is `x` around `2^40`, in the arcs whose distance to a pole or
to a zero lies between `P/2^6` and `P/2^5`. At a finite input that is not a zero only one word satisfies `tanf_correct` (`AsIfReal.tanf_unique`).
-/

namespace AsIf.Tanf.Reject
open AsIf.Sweep AsIf.Trig AsIf.MathCore AsIf.EFT.Lane

set_option maxRecDepth 100000
set_option Elab.async false

/-- The exceptions of the two arcs. The angle of 11658406, 8670321 and 12666637 is `K*π - x`, for the others it is `x - K*π`. -/
def left : List Nat := [8670321, 11658406, 12639128, 12666637, 12935904, 13257403]

noncomputable def pole (skip : List Nat) : Bool := arcOk 75 skip 4 true ⟨259532, 36917, 5, 6, 7, 7, 9, 69⟩
noncomputable def zero (skip : List Nat) : Bool := arcOk 75 skip 4 false ⟨36917, 38030, 7, 5, 5, 3, 7, 69⟩

theorem accepted : pole left = true ∧ zero left = true := ⟨by decide +kernel, by decide +kernel⟩

/-! ### The sign of the steps

My own error in the first version of the sweep: for `x` below the next multiple of `π` it used the steps `-d1`, `-d2` with the angles of `d1`, `d2`. -/

noncomputable def signsBad (body : Lat → Int → Int → Bool) (r : Arc) (d1 d2 : Int) (E1 E2 a b : Nat) : Bool :=
  and (boxes (body ⟨d1, d2, E1, E2, 2^23, 2^24-1⟩) r.A r.B ⟨d1, d2, E1, E2, 2^23, 2^24-1⟩ a b)
    (boxes (body ⟨-d1, -d2, E1, E2, -(2^24-1), -2^23⟩) r.A r.B ⟨-d1, -d2, E1, E2, -(2^24-1), -2^23⟩ a b)

/-- `arcF` with a choice of `signs`. -/
noncomputable def arcWith (sg : (Lat → Int → Int → Bool) → Arc → Int → Int → Nat → Nat → Nat → Nat → Bool)
    (t s : Nat) (flip : Bool) (c ext top d1 d2 a b N K eta β : Nat) (skip : List Nat) : Bool :=
  forceNat (Nat.pow 2 (Nat.add 296 t)) fun U => forceNat (Nat.shiftRight P (Nat.add s 2)) fun A => forceNat (Nat.shiftRight P (Nat.add s 1)) fun B =>
  forceNat (cond flip (Nat.sub P B) A) fun A' => forceNat (cond flip (Nat.sub P A) B) fun B' =>
  stepF U d1 fun d1 E1 => stepF U d2 fun d2 E2 => vecsF E1 E2 a b N K eta c β fun v =>
  sg (fun g => tile (leaf skip ⟨flip, A', B', c, ext, top⟩ g) ⟨flip, A', B', c, ext, top⟩ g v) ⟨flip, A', B', c, ext, top⟩ d1 d2 E1 E2 a b

noncomputable def poleWith (sg : (Lat → Int → Int → Bool) → Arc → Int → Int → Nat → Nat → Nat → Nat → Bool) (skip : List Nat) : Bool :=
  arcWith sg 75 4 true (errOf 75 4) (extOf 75) (topOf 4 true) 259532 36917 5 6 7 7 9 69 skip

theorem same (skip : List Nat) : poleWith signs skip = pole skip := rfl

/-- Without the exception below a multiple of `π` the right sweep fails. The wrong one does not see that it is missing. -/
theorem sign_matters : pole (left.erase 11658406) = false ∧ poleWith signsBad (left.erase 11658406) = true ∧
    pole (left.erase 12935904) = false ∧ poleWith signsBad (left.erase 12935904) = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The proof rejects the wrong steps: `stepF_spec` gives the hypothesis of `pair_of`, and no number of half turns satisfies it with `-d`. -/
theorem sign_unprovable : stepF (2^371) 259532 (fun d E => forceInt (Int.emod (E - d*2^371) (2*P)) fun a => forceInt (Int.emod (E - -d*2^371) (2*P)) fun b =>
    and (decide (a = 0)) (!decide (b = 0))) = true ∧ stepF (2^371) 36917 (fun d E => forceInt (Int.emod (E - d*2^371) (2*P)) fun a =>
    forceInt (Int.emod (E - -d*2^371) (2*P)) fun b => and (decide (a = 0)) (!decide (b = 0))) = true := by decide +kernel

/-! ### Exceptions, steps, constants -/

/-- Every exception is needed, and the right one. -/
theorem exceptions_needed : pole (left.erase 13257403) = false ∧ zero (left.erase 12639128) = false ∧ zero (left.erase 8670321) = false ∧
    zero (left.erase 12666637) = false ∧ zero (12666638 :: left.erase 12666637) = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Steps that do not give all inputs, too few powers, and a budget that is too small. -/
theorem parameters_needed : arcOk 75 left 4 true ⟨259533, 36917, 5, 6, 7, 7, 9, 69⟩ = false ∧ arcOk 75 left 4 true ⟨259532, 36917, 5, 6, 4, 4, 9, 69⟩ = false ∧
    arcOk 75 left 4 true ⟨259532, 36917, 5, 6, 7, 7, 9, 65⟩ = false := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Another arc has other exceptions. -/
theorem arc_matters : arcOk 75 left 5 false ⟨36917, 74947, 7, 5, 5, 3, 7, 69⟩ = false ∧ arcOk 75 [10874760] 5 false ⟨36917, 74947, 7, 5, 5, 3, 7, 69⟩ = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ### The runs and the table -/

/-- At all 30 inputs of the table the arithmetic of the code gives the wrong word. -/
theorem table_needed : (keys.all fun n => !runOk (Nat.sub (Nat.div n (2^23)) 115) (Nat.add (Nat.mod n (2^23)) (2^23))) = true := by decide +kernel

/-- The neighbours of the words in the table are rejected, and the words with the other sign. -/
theorem neighbours_rejected : ((List.range 30).all fun i => and (and (!hardOk (keyOf i).toNat ((outOf i).toNat+1)) (!hardOk (keyOf i).toNat ((outOf i).toNat-1)))
    (!hardOk (keyOf i).toNat ((outOf i).toNat ^^^ 2^31))) = true := by decide +kernel

/-- A run accepts only the value that the code has. -/
theorem run_rejects : exactR 75 11658406 (fun neg T => runR (BitVec.ofNat 32 (codeOf 75 11658406)) fun p => and (cellR neg T p)
    (and (!cellR neg T (p + 2^(topE p.natAbs 200 - 23))) (and (!cellR neg T (p - 2^(topE p.natAbs 200 - 23))) (!cellR (!neg) T p)))) = true := by decide +kernel

end AsIf.Tanf.Reject
