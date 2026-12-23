import AsIf.MathCore.Log2p1SmallNear

/-!
The branch `2^-51 ≤ |x| ≤ 1/8` of `as_if_log10p1f_cr`: the double-float `ln(1+x) = x + x^2*p(x)` of `log2p1f`, times the pair of
`log10 e`. Only the product is new here.
-/

namespace AsIf.Log10p1
open Poly Program MathCore EFT EFT.Lane Real32 LogTools Model Model.Model
open Log2p1 (p1C p2C pairU rangeB)

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
set_option Elab.async false

/-- `log10 e` as the C function stores it. -/
def log10eDF : DF := ⟨0x3ede5bd9#32, 0xb22d91af#32⟩

/-- `(x + x^2*p)*log10 e`. -/
def resC (x : W) (p : DF) : DF :=
  asif_df_mul (asif_df_add ⟨x, 0x00000000#32⟩ (asif_df_mul (asif_df_2prod x x) p)) log10eDF

/-- The pair before the last addition. -/
def smallC (x : W) : DF := resC x (p2C x (p1C x))

/-- `Log2p1.stageB` with `log10 e`. Registers 0, 1 and 2 hold `x` and the pair `p`; 34 and 36 the result. -/
def stageB : List Op := [
  .mul 0 0, .neg 3, .fused 0 0 4, .const 0x00000000#32, .mul 3 1, .neg 7, .fused 3 1 8, .fused 5 1 9,
  .fused 3 2 10, .add 7 11, .sub 12 7, .sub 11 13, .twoSum 0 12, .twoSum 6 14, .add 16 17, .add 15 19,
  .sub 20 15, .sub 19 21, .add 22 18, .add 20 23, .sub 24 20, .sub 23 25, .const 0x3ede5bd9#32,
  .const 0xb22d91af#32, .mul 24 27, .neg 29, .fused 24 27 30, .fused 26 27 31, .fused 24 28 32, .add 29 33,
  .sub 34 29, .sub 33 35]

theorem b_eq (x : W) (p : DF) :
    resC x p = ⟨get (run stageB [x, p.hi, p.lo]) 34, get (run stageB [x, p.hi, p.lo]) 36⟩ := by
  obtain ⟨a, b⟩ := p
  unfold resC log10eDF
  dsimp only
  have h := steps_run (p := stageB) (l := [x, a, b]) (by rw [show [x, a, b].length = 3 from rfl]; decide)
  have old (i : Nat) (lt : i < 3) : get [x, a, b] i = get (run stageB [x, a, b]) i :=
    (get_run stageB (l := [x, a, b]) lt).symm
  have h0 : x = _ := old 0 (by decide)
  have h1 : a = _ := old 1 (by decide)
  have h2 : b = _ := old 2 (by decide)
  clear old
  have c := consts_run (p := stageB) (l := [x, a, b])
  rw [show [x, a, b].length = 3 from rfl] at h c
  generalize run stageB [x, a, b] = R at *
  subst h0 h1 h2
  simp only [stageB, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [stageB, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_fast2sum, asif_df_2prod, h]

/-- `(x + x*x*v)*L` for the pair `v` in registers 1 and 2 and the pair `L` of `log10 e`. -/
noncomputable def bModel (T : Nat) (ms : List Model) : Model :=
  ((at' ms 0).add ((((at' ms 0).mul T (at' ms 0)).trimmed T).mul T ((at' ms 1).add (at' ms 2)))).mul T
    (Model.const (pairU 0x3ede5bd9#32 0xb22d91af#32))

noncomputable def bOk (k T gap : Nat) : Bool :=
  analyze T stageB (rangeB k) fun ms => gapOk T gap ms 34 36 (bModel T ms)

/-- Binade `k = i+4`, `|x| ≤ 2^(1-k)`: gap `9*2^(113-k)` in units of `2^-160` with trimming at `2^(100-k)`. -/
theorem b_analysis : ((List.range 48).all fun i => bOk (i+4) (2^(96-i)) (9*2^(109-i))) = true := by
  decide +kernel

/-- **The result** `(x + x^2*p)*log10 e` for the pair `p = (a, b)` and `|x| ≤ 2^(1-k)`. -/
theorem b_near {k : Nat} (k1 : 4 ≤ k) (k2 : k ≤ 51) {x a b : W} (h : Inside [x, a, b] (rangeB k)) :
    finite (resC x ⟨a, b⟩).hi ∧ finite (resC x ⟨a, b⟩).lo ∧
      Within ((rv (resC x ⟨a, b⟩).hi + rv (resC x ⟨a, b⟩).lo -
        (rv x + rv x*rv x*(rv a + rv b))*((pairU 0x3ede5bd9#32 0xb22d91af#32 : Rat)/unit))*unit)
        ((9*2^(113-k) : Nat) : Rat) := by
  have all := List.all_eq_true.mp b_analysis (k-4) (List.mem_range.mpr (by omega))
  rw [show k-4+4 = k by omega, show 96-(k-4) = 100-k by omega, show 109-(k-4) = 113-k by omega] at all
  obtain ⟨ρ, ms, bd, f, g⟩ := analyze_sound all (by rw [show (rangeB k).length = 3 from rfl]; decide) h
  have old (i : Nat) (lt : i < 3) : get (run stageB [x, a, b]) i = get [x, a, b] i := get_run stageB lt
  have h0 : get (run stageB [x, a, b]) 0 = x := old 0 (by decide)
  have h1 : get (run stageB [x, a, b]) 1 = a := old 1 (by decide)
  have h2 : get (run stageB [x, a, b]) 2 = b := old 2 (by decide)
  have X := (f.2 0).2
  have A := (f.2 1).2
  have B := (f.2 2).2
  rw [h0] at X
  rw [h1] at A
  rw [h2] at B
  have M := mul_sound bd (2^(100-k)) (Model.add_sound X (mul_sound bd (2^(100-k))
    (trimmed_sound bd (2^(100-k)) (mul_sound bd (2^(100-k)) X X)) (Model.add_sound A B)))
    (const_sound (ρ := ρ) (pairU 0x3ede5bd9#32 0xb22d91af#32))
  have s3 := gap_sound bd f M g
  have e1 : (resC x ⟨a, b⟩).hi = get (run stageB [x, a, b]) 34 := by rw [b_eq]
  have e2 : (resC x ⟨a, b⟩).lo = get (run stageB [x, a, b]) 36 := by rw [b_eq]
  rw [e1, e2]
  exact ⟨(f.2 34).1, (f.2 36).1, s3⟩

end AsIf.Log10p1
