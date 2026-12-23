import AsIf.MathCore.Log2p1Link

/-!
One input of the main branch of `log2p1f`, from the fields of `y.hi`, and one entry of a walk: the
grid point that it names, if it is an input of the main branch.
-/

namespace AsIf.Log2p1
open Poly Program MathCore EFT EFT.Lane LogTools Grid

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-- Run the main branch on `x`. -/
noncomputable def inputOk (x : W) : Bool :=
  forceWord (hiOf x) fun yh => forceNat yh.toNat fun c => forceInt (onePlus x - val yh) fun L =>
  forceNat (c/2^23) fun k => forceInt ((k : Int) - 127) fun E =>
  forceInt (L*2^(276 - k)/2^149) fun v => pointOk (c % 2^23) v E

/-- The result of the main branch lies strictly between the midpoints next to the exact polynomial. -/
theorem input_sound {x : W} (h : inputOk x = true) (hx : inMain x) :
    Side (target (((hiOf x).toNat % 2^23 + 2^16)/2^17) ((hiOf x).toNat % 2^23)
      (val (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : Nat) : Int) - 127))))
      ((((hiOf x).toNat/2^23 : Nat) : Int) - 127)) (mainC x) := by
  have sp := main_split hx
  simp only [inputOk, forceWord_eq, forceNat_eq, forceInt_eq] at h
  rw [← sp.exact, Int.mul_ediv_cancel _ (by decide)] at h
  rw [sp.round]
  have := sp.lo
  have := sp.hi
  exact point_sound h (by omega) sp.fl (by omega) (by omega)

/-- `inMain` as a test. -/
def inMainB (x : W) : Bool :=
  (Nat.blt 0x3e000000 x.toNat && Nat.blt x.toNat 0x7f800000) ||
    (Nat.blt 0xbe000000 x.toNat && Nat.blt x.toNat 0xbf800000)

theorem inMainB_iff {x : W} : inMainB x = true ↔ inMain x := by
  unfold inMainB inMain
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq]

/-- The grid point of a walk entry `(t, N, e)`, in units of `2^-149`: `1 + x = N*2^(e-26)` up to
exponent 24, `x = N*2^(e-23)` above. -/
def gridValue (N : Nat) (e : Int) : Int :=
  cond (decide (e ≤ 24)) ((N : Int)*2^(e+123).toNat - 2^149) ((N : Int)*2^(e+126).toNat)

/-- A walk entry: if its grid point is an input of the main branch outside the table, run it. -/
noncomputable def hitOk (h : Nat × Nat × Int) : Bool :=
  forceInt (gridValue h.2.1 h.2.2) fun V => forceWord (Logf.sumCode V) fun w =>
  !(decide (val w = V) && inMainB w && !hardWords.contains w) || inputOk w

theorem sum_self {x : W} (fx : finite x) (ne : val x ≠ 0) : Logf.sumCode (val x) = x := by
  have f0 : finite 0#32 := by unfold finite; decide
  have v0 : val 0#32 = 0 := by decide
  have s := Logf.sum_word fx f0 (by rw [v0, Int.add_zero]; exact ne)
  rw [v0, Int.add_zero] at s
  rw [← s]
  have bx : Fits F (val x + val 0#32) := by
    rw [v0, Int.add_zero]
    exact ⟨x.toNat % 2^31, by have := fx; unfold finite at this; rwa [F_sign] at this, (val_code x).1.symm⟩
  obtain ⟨fa, va⟩ : finite (fadd x 0#32) ∧ val (fadd x 0#32) = _ := (add_result fx f0).exact bx
  rw [v0, Int.add_zero] at va
  exact word_eq fa fx va (by rw [va]; exact ne)

theorem hit_sound {t N : Nat} {e : Int} {x : W} (h : hitOk (t, N, e) = true) (hx : inMain x)
    (soft : x ∉ hardWords) (v : val x = gridValue N e) : inputOk x = true := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; unfold inMain at hx; omega
  have ne : val x ≠ 0 := by
    have c := (val_code x).1
    intro z; rw [z] at c
    have : value F.n 0x3e000000 < value F.n (x.toNat % 2^31) :=
      value_strict (by unfold inMain at hx; omega)
    omega
  simp only [hitOk, forceInt_eq, forceWord_eq] at h
  rw [← v, sum_self fx ne] at h
  have m := inMainB_iff.mpr hx
  have c : hardWords.contains x = false := by
    cases e : hardWords.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp e) soft
  simpa only [decide_true, m, c, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or] using h

end AsIf.Log2p1
