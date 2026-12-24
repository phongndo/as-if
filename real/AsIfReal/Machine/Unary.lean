import AsIfReal.Machine.Basic
import AsIfReal.Machine.Spec

/-!
The final statement for a function of one binary64 word whose slow path can reach the C library, and
the step from its contract.

`S.X86 c` and `S.Arm64 c` are about the linked images: from every state in which the image is loaded
and the function `c` is called, the machine comes back with a word that `S` allows for the argument,
or `calloc` found no memory and the program has called `abort` (a state with `Ab`). The assumption
about `calloc`, `free` and `abort` is `Library`; `AsIf/Machine/Link.lean` says what is in it.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIfReal.Math64

/-- The function `c` of the x86-64 image returns in `xmm0` what `S` asks for the word in `xmm0`. -/
def Spec.X86 (S : Spec) (c : Call) : Prop :=
  ∀ (E : Env) (Ab : State → Prop) (m f a : W64),
    Library X64.abi (X64.program m f a) E Ab X64.lib m f a →
    Rounded X64.abi (X64.program m f a) E Ab c 16 16 S.A S.B S.R

/-- The function `c` of the AArch64 image returns in `d0` what `S` asks for the word in `d0`. -/
def Spec.Arm64 (S : Spec) (c : Call) : Prop :=
  ∀ (E : Env) (Ab : State → Prop) (m f a : W64),
    Library A64.abi (A64.program m f a) E Ab A64.lib m f a →
    Rounded A64.abi (A64.program m f a) E Ab c 32 32 S.A S.B S.R

theorem Spec.x86 {S : Spec} {f : ℕ → W64 → Option W64} {c : Call} (h : S.Holds f)
    (m : ∀ x, Mono (f · x)) (args : c.args = [(16, .word)]) (res : c.res = [(16, .d, 64)])
    (fn : ∀ {E Ab}, X64.Fn E Ab (Math64.unary f c)) : S.X86 c :=
  fun _ _ _ _ _ l => rounded m h (fn _ _ _ l) args res

theorem Spec.arm64 {S : Spec} {f : ℕ → W64 → Option W64} {c : Call} (h : S.Holds f)
    (m : ∀ x, Mono (f · x)) (args : c.args = [(32, .word)]) (res : c.res = [(32, .d, 64)])
    (fn : ∀ {E Ab}, A64.Fn E Ab (Math64.unary f c)) : S.Arm64 c :=
  fun _ _ _ _ _ l => rounded m h (fn _ _ _ l) args res

end AsIfReal.Machine
