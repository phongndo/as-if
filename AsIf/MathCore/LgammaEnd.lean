import AsIf.MathCore.LgammaFar
import AsIf.MathCore.LgammaPoint

/-! The largest inputs of `lgammaf` with a finite result, and the first one with the result `+∞`. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (withLog Marks word)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The last 64 inputs below `0x7c44af8e` with their results. -/
def ends : List (List W) := [
    [0x7c44af4e#32, 0x7f7fffab#32], [0x7c44af4f#32, 0x7f7fffad#32], [0x7c44af50#32, 0x7f7fffae#32], [0x7c44af51#32, 0x7f7fffaf#32],
    [0x7c44af52#32, 0x7f7fffb1#32], [0x7c44af53#32, 0x7f7fffb2#32], [0x7c44af54#32, 0x7f7fffb3#32], [0x7c44af55#32, 0x7f7fffb5#32],
    [0x7c44af56#32, 0x7f7fffb6#32], [0x7c44af57#32, 0x7f7fffb7#32], [0x7c44af58#32, 0x7f7fffb9#32], [0x7c44af59#32, 0x7f7fffba#32],
    [0x7c44af5a#32, 0x7f7fffbb#32], [0x7c44af5b#32, 0x7f7fffbd#32], [0x7c44af5c#32, 0x7f7fffbe#32], [0x7c44af5d#32, 0x7f7fffbf#32],
    [0x7c44af5e#32, 0x7f7fffc1#32], [0x7c44af5f#32, 0x7f7fffc2#32], [0x7c44af60#32, 0x7f7fffc3#32], [0x7c44af61#32, 0x7f7fffc4#32],
    [0x7c44af62#32, 0x7f7fffc6#32], [0x7c44af63#32, 0x7f7fffc7#32], [0x7c44af64#32, 0x7f7fffc8#32], [0x7c44af65#32, 0x7f7fffca#32],
    [0x7c44af66#32, 0x7f7fffcb#32], [0x7c44af67#32, 0x7f7fffcc#32], [0x7c44af68#32, 0x7f7fffce#32], [0x7c44af69#32, 0x7f7fffcf#32],
    [0x7c44af6a#32, 0x7f7fffd0#32], [0x7c44af6b#32, 0x7f7fffd2#32], [0x7c44af6c#32, 0x7f7fffd3#32], [0x7c44af6d#32, 0x7f7fffd4#32],
    [0x7c44af6e#32, 0x7f7fffd6#32], [0x7c44af6f#32, 0x7f7fffd7#32], [0x7c44af70#32, 0x7f7fffd8#32], [0x7c44af71#32, 0x7f7fffda#32],
    [0x7c44af72#32, 0x7f7fffdb#32], [0x7c44af73#32, 0x7f7fffdc#32], [0x7c44af74#32, 0x7f7fffde#32], [0x7c44af75#32, 0x7f7fffdf#32],
    [0x7c44af76#32, 0x7f7fffe0#32], [0x7c44af77#32, 0x7f7fffe1#32], [0x7c44af78#32, 0x7f7fffe3#32], [0x7c44af79#32, 0x7f7fffe4#32],
    [0x7c44af7a#32, 0x7f7fffe5#32], [0x7c44af7b#32, 0x7f7fffe7#32], [0x7c44af7c#32, 0x7f7fffe8#32], [0x7c44af7d#32, 0x7f7fffe9#32],
    [0x7c44af7e#32, 0x7f7fffeb#32], [0x7c44af7f#32, 0x7f7fffec#32], [0x7c44af80#32, 0x7f7fffed#32], [0x7c44af81#32, 0x7f7fffef#32],
    [0x7c44af82#32, 0x7f7ffff0#32], [0x7c44af83#32, 0x7f7ffff1#32], [0x7c44af84#32, 0x7f7ffff3#32], [0x7c44af85#32, 0x7f7ffff4#32],
    [0x7c44af86#32, 0x7f7ffff5#32], [0x7c44af87#32, 0x7f7ffff7#32], [0x7c44af88#32, 0x7f7ffff8#32], [0x7c44af89#32, 0x7f7ffff9#32],
    [0x7c44af8a#32, 0x7f7ffffa#32], [0x7c44af8b#32, 0x7f7ffffc#32], [0x7c44af8c#32, 0x7f7ffffd#32], [0x7c44af8d#32, 0x7f7ffffe#32]]

theorem ends_all : ∀ i < 64, at1 (ends.getD i []) 0#32 = BitVec.ofNat 32 (0x7c44af4e+i) := by decide +kernel

/-- The runs from `8*i` to `8*i+7`. -/
noncomputable def endRuns (i : Nat) : Bool := ((ends.drop (8*i)).take 8).all fun l => forceWord (at1 l 0#32) fun x => as_if_lgammaf_cr x == at1 l 1#32

theorem end_run0 : endRuns 0 = true := by decide +kernel
theorem end_run1 : endRuns 1 = true := by decide +kernel
theorem end_run2 : endRuns 2 = true := by decide +kernel
theorem end_run3 : endRuns 3 = true := by decide +kernel
theorem end_run4 : endRuns 4 = true := by decide +kernel
theorem end_run5 : endRuns 5 = true := by decide +kernel
theorem end_run6 : endRuns 6 = true := by decide +kernel
theorem end_run7 : endRuns 7 = true := by decide +kernel

theorem end_runs : ∀ i < 8, endRuns i = true
  | 0, _ => end_run0
  | 1, _ => end_run1
  | 2, _ => end_run2
  | 3, _ => end_run3
  | 4, _ => end_run4
  | 5, _ => end_run5
  | 6, _ => end_run6
  | 7, _ => end_run7
  | _+8, h => absurd h (by omega)

theorem ends_value : (withLog 120 fun L => ends.all fun l => forceWord (at1 l 0#32) fun x => forceInt (val (at1 l 1#32)) fun p =>
    posTest 120 L 0 x p) = true := by decide +kernel

/-- `log (Gamma x)` at the first input with the result `+∞` is above the midpoint between the largest number and `2^128`. -/
theorem over_test : (withLog 120 fun L => farG 120 1 L (2^149) 0 (val 0x7c44af8e#32).natAbs fun a =>
    decide ((((2^25-1)*2^103*2^120 : Nat) : Int) < a.lo)) = true := by decide +kernel

/-- Runs of the whole code. The fast runs stop at results of `2^125`. -/
noncomputable def plain (c : Nat) (cuts : Marks) : Bool := cuts.all fun ex => ex.2.all fun h =>
  forceWord (word false c h.1) fun x => as_if_lgammaf_cr x == BitVec.ofNat 32 h.2.1

end AsIf.Lgamma
