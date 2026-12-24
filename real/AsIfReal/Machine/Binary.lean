import AsIfReal.Machine.General
import AsIfReal.Machine.Spec2

/-!
The final statement for a function of two words whose slow path can reach the C library, like
`Spec.X86` and `Spec.Arm64` for one word. `R x y w` says that `w` is right for the arguments `x` and
`y`, in the order of the C function.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIfReal.Math64

/-- The function `c` of the x86-64 image returns in `xmm0` a double that is right for the two in
`xmm0` and `xmm1`. -/
def X86Pair (R : W64 → W64 → W64 → Prop) (c : Call) : Prop :=
  ∀ (E : Env) (Ab : State → Prop) (m f a : W64),
    Library X64.abi (X64.program m f a) E Ab X64.lib m f a →
    Answers X64.abi (X64.program m f a) E Ab c 16 .d fun l w => ∃ x y, l = [x, y] ∧ R x y w

/-- The same in `d0` and `d1` of the AArch64 image. -/
def Arm64Pair (R : W64 → W64 → W64 → Prop) (c : Call) : Prop :=
  ∀ (E : Env) (Ab : State → Prop) (m f a : W64),
    Library A64.abi (A64.program m f a) E Ab A64.lib m f a →
    Answers A64.abi (A64.program m f a) E Ab c 32 .d fun l w => ∃ x y, l = [x, y] ∧ R x y w

/-- `X86Pair` for binary32: the words are the low halves of the registers. -/
def X86Pair32 (R : W → W → W → Prop) (c : Call) : Prop :=
  ∀ (E : Env) (Ab : State → Prop) (m f a : W64),
    Library X64.abi (X64.program m f a) E Ab X64.lib m f a →
    Answers X64.abi (X64.program m f a) E Ab c 16 .s fun l w =>
      ∃ x y, l = [x, y] ∧ R (lo x) (lo y) (lo w)

/-- `Arm64Pair` for binary32: the words are the low halves of the registers. -/
def Arm64Pair32 (R : W → W → W → Prop) (c : Call) : Prop :=
  ∀ (E : Env) (Ab : State → Prop) (m f a : W64),
    Library A64.abi (A64.program m f a) E Ab A64.lib m f a →
    Answers A64.abi (A64.program m f a) E Ab c 32 .s fun l w =>
      ∃ x y, l = [x, y] ∧ R (lo x) (lo y) (lo w)

/-- A function of two binary32 words with a number of steps. -/
theorem answers32s {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {q b : ℕ}
    {k : Tag} {f : ℕ → W → W → Option W} {R : W → W → W → Prop} (m : ∀ x y, Mono (f · x y))
    (h : ∀ x y, ∃ r, TotalPairs.Ends (f · x y) r ∧ R x y r) {F : Callee} (hc : F.call = c)
    (hp : ∀ x y, AsIf.Machine.Ends (fun n => f n (lo x) (lo y)) → F.pre [x, y])
    (hf : ∀ x y, F.f 0 [x, y] = up (limit fun n => f n (lo x) (lo y)))
    (fn : Implements A P E Ab c.id c F.pre F.f) (two' : c.args.length = 2)
    (res : c.res = [(q, k, b)]) :
    Answers A P E Ab c q k fun l w => ∃ x y, l = [x, y] ∧ R (lo x) (lo y) (lo w) := by
  subst hc
  refine answers fn res fun l hl => ?_
  obtain ⟨x, y, rfl⟩ := two (hl.trans two')
  obtain ⟨r, ⟨n, e⟩, hr⟩ := h (lo x) (lo y)
  refine ⟨hp x y ⟨r, n, e n le_rfl⟩, x, y, rfl, ?_⟩
  rw [hf, lo_up, show (limit fun n => f n (lo x) (lo y)) = r from
    limit_eq (m (lo x) (lo y)) (e n le_rfl)]
  exact hr

theorem x86_pair {R : W64 → W64 → W64 → Prop} {f : ℕ → W64 → W64 → Option W64} {c : Call}
    (h : ∀ x y, ∃ r, TotalPairs.Ends (f · x y) r ∧ R x y r) (m : ∀ x y, Mono (f · x y))
    (args : c.args.length = 2) (res : c.res = [(16, .d, 64)])
    (fn : ∀ {E Ab}, X64.Fn E Ab (Math64.binary f c)) : X86Pair R c :=
  fun _ _ _ _ _ l => answers2 m h (fn _ _ _ l) args res

theorem arm64_pair {R : W64 → W64 → W64 → Prop} {f : ℕ → W64 → W64 → Option W64} {c : Call}
    (h : ∀ x y, ∃ r, TotalPairs.Ends (f · x y) r ∧ R x y r) (m : ∀ x y, Mono (f · x y))
    (args : c.args.length = 2) (res : c.res = [(32, .d, 64)])
    (fn : ∀ {E Ab}, A64.Fn E Ab (Math64.binary f c)) : Arm64Pair R c :=
  fun _ _ _ _ _ l => answers2 m h (fn _ _ _ l) args res

end AsIfReal.Machine
