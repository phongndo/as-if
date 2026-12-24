import AsIf.GPU.PTX64.Math64.Public
import AsIfReal.Machine.Cbrt
import AsIfReal.Machine.General
import AsIfReal.Machine.Places
import AsIfReal.Machine.Rsqrt
import AsIfReal.Machine.Spec
import AsIfReal.Machine.Spec2

/-!
From the PTX text of the binary64 functions to real numbers.

`AsIf/GPU/PTX64/Math64/Public.lean` proves that the text of a public function computes its Lean
definition, and `Spec.lean` and `Spec2.lean` in `Machine` prove for all words what the definition
gives. Here both are one statement. It is about the text, with the meaning that `Insn.lean` and
`Machine.lean` in `AsIf/GPU/PTX64` give to it. `ptxas`, the native code and the GPU are not part of
it.

`PTX₀ f P` is about every module `W` that contains the tracked text (`HasMath64 W`), and about every
state in which the function `f` can start, so for all words in its arguments. Each execution comes
to a `ret` of `f` with `P`, or the thread stops at a call, as it does if its memory in `.local` is
used up. `Machine.lean` allows this stop at every call, so nothing here says that there is enough.
`PTX f P` is for the functions that can allocate memory. It assumes `System W`, that `malloc` and
`free` do what `Machine.lean` says, and there the thread can also end with `trap`, which is the
`abort` of the C code.

The specifications are those of the compiled functions for the two CPUs. The sign and payload of a
NaN result are left open.
-/

namespace AsIfReal.PTX64

open AsIf AsIf.GPU AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIfReal AsIfReal.Machine
open AsIfReal.Math64

/-- Each execution of `f` in the module `W` comes to a `ret` with `P s t`, for the states `s` at the
start and `t` at the end. It can also stop at a call, for want of memory in `.local`, and, if
`quits`, by `trap`. -/
def Comes (W : PTX64.World) (f : PTX64.Func) (quits : Bool) (P : State → State → Prop) : Prop :=
  ∀ s u, PTX64.Starts W f s → PTX64.Reach W (fun t => t.stop = some .full ∨
    quits = true ∧ t.stop = some .exit ∨ PTX64.Ends f s u t ∧ P s t.s) ⟨f, 0, s, u, none⟩

/-- `Comes` in every module with the library, for a function that never calls the system. -/
def PTX₀ (f : PTX64.Func) (P : State → State → Prop) : Prop :=
  ∀ W, PTX64.HasMath64 W → Comes W f false P

/-- `Comes` in every module with the library, if `malloc` and `free` keep their contracts. -/
def PTX (f : PTX64.Func) (P : State → State → Prop) : Prop :=
  ∀ W, PTX64.HasMath64 W → PTX64.System W → Comes W f true P

/-- The argument `i` of a function at its start, and its result at a `ret`. -/
def arg (s : State) (i : ℕ) : W64 := s.reg (8*i)
def result (t : State) : W64 := t.reg (PTX64.retSlot 0)

/-! ## What the result is for the arguments -/

/-- One word, with a specification of `Machine/Spec.lean`. -/
def One (S : Spec) (s t : State) : Prop := Correct S.A S.B S.R (arg s 0) (result t)

/-- Two and three words, with a specification of `Machine/Spec2.lean`. -/
def Two (R : W64 → W64 → W64 → Prop) (s t : State) : Prop :=
  ∃ w, Tag.Same .d (result t) w ∧ R (arg s 0) (arg s 1) w
def Three (R : W64 → W64 → W64 → W64 → Prop) (s t : State) : Prop :=
  ∃ w, Tag.Same .d (result t) w ∧ R (arg s 0) (arg s 1) (arg s 2) w

/-- The same for binary32: the words are the low halves of the registers. -/
def Two32 (R : W → W → W → Prop) (s t : State) : Prop :=
  ∃ w, Tag.Same .s (result t) w ∧ R (lo (arg s 0)) (lo (arg s 1)) (lo w)
def Three32 (R : W → W → W → W → Prop) (s t : State) : Prop :=
  ∃ w, Tag.Same .s (result t) w ∧ R (lo (arg s 0)) (lo (arg s 1)) (lo (arg s 2)) (lo w)

/-! ## From a contract -/

theorem reach_mono {W : PTX64.World} {P Q : PTX64.Thread → Prop} (h : ∀ t, P t → Q t)
    {t : PTX64.Thread} (r : PTX64.Reach W P t) : PTX64.Reach W Q t := by
  induction r with
  | done p => exact .done (h _ p)
  | step e _ ih => exact .step e ih

theorem Comes.mono {W : PTX64.World} {f : PTX64.Func} {q : Bool} {P Q : State → State → Prop}
    (r : Comes W f q P) (h : ∀ s t, P s t → Q s t) : Comes W f q Q := fun s u st =>
  reach_mono (fun _ => Or.imp_right (Or.imp_right (And.imp_right (h _ _)))) (r s u st)

/-- A contract whose precondition holds for all words, and whose result meets a specification. -/
theorem comes {W : PTX64.World} {f : PTX64.Func} {c : PTX64.Spec} {k : Tag} {b : ℕ}
    {S : List W64 → W64 → Prop} (fn : PTX64.Fulfils W f c)
    (res : c.res = [(PTX64.retSlot 0, k, b)])
    (h : ∀ args, args.length = c.args.length → c.pre args ∧ S args (c.f 0 args)) :
    Comes W f c.quits fun s t =>
      ∃ w, k.Same (result t) w ∧ S (c.args.map fun a => s.reg a.1) w := by
  intro s u st
  obtain ⟨p, r⟩ := h (c.args.map fun a => s.reg a.1) (List.length_map _)
  have a := args_self s c.args
  refine reach_mono (fun t => ?_) (fn s u st ⟨_, a, p⟩)
  refine Or.imp_right (Or.imp_right (And.imp_right fun g => ?_))
  have g := g _ a p
  rw [res] at g
  exact ⟨_, g.1, r⟩

section
variable {f : PTX64.Func}

/-- A function of one word without a number of steps. -/
theorem one₀ {S : Spec} {g : W64 → W64} (h : S.Holds fun _ x => some (g x))
    (fn : ∀ {W}, PTX64.Fn₀ W f (.of [(0, .word)] [(PTX64.retSlot 0, .d, 64)] (Math64.unary' g))) :
    PTX₀ f (One S) := by
  intro W a s u st
  obtain ⟨y, ⟨n, e⟩, hy⟩ := h (s.reg 0)
  have e : g (s.reg 0) = y := Option.some.inj (e n le_rfl)
  refine reach_mono (fun t => Or.imp_right (Or.imp_right (And.imp_right fun r => ?_)))
    (fn a s u st ⟨[s.reg 0], ⟨rfl, trivial⟩, trivial⟩)
  exact ⟨y, e ▸ (r [s.reg 0] ⟨rfl, trivial⟩ trivial).1, hy⟩

/-- A function of one word with a number of steps. -/
theorem one {S : Spec} {g : ℕ → W64 → Option W64} (h : S.Holds g) (m : ∀ x, Mono (g · x))
    (fn : ∀ {W}, PTX64.Fn W f
      (.of [(0, .word)] [(PTX64.retSlot 0, .d, 64)] (Math64.unary g) true)) :
    PTX f (One S) := by
  intro W a b s u st
  obtain ⟨y, e, hy⟩ := h (s.reg 0)
  refine reach_mono (fun t => Or.imp_right (Or.imp_right (And.imp_right fun r => ?_)))
    (fn a b s u st ⟨[s.reg 0], ⟨rfl, trivial⟩, ends e⟩)
  exact ⟨y, (show limit (g · (s.reg 0)) = y from limit_of (m _) e) ▸
    (r [s.reg 0] ⟨rfl, trivial⟩ (ends e)).1, hy⟩

/-- A function of two words without a number of steps. -/
theorem two₀ {g : W64 → W64 → W64} {R : W64 → W64 → W64 → Prop} (h : ∀ x y, R x y (g x y))
    (fn : ∀ {W}, PTX64.Fn₀ W f
      (.of [(0, .word), (8, .word)] [(PTX64.retSlot 0, .d, 64)] (Math64.binary' g))) :
    PTX₀ f (Two R) := fun _ a =>
  comes (S := fun l w => R (l.getD 0 0) (l.getD 1 0) w) (fn a) rfl fun l hl => by
    obtain ⟨x, y, rfl⟩ := Machine.two hl
    exact ⟨trivial, h x y⟩

/-- A function of three words without a number of steps. -/
theorem three₀ {g : W64 → W64 → W64 → W64} {R : W64 → W64 → W64 → W64 → Prop}
    (h : ∀ x y z, R x y z (g x y z)) (fn : ∀ {W}, PTX64.Fn₀ W f
      (.of [(0, .word), (8, .word), (16, .word)] [(PTX64.retSlot 0, .d, 64)] (Math64.ternary' g))) :
    PTX₀ f (Three R) := fun _ a =>
  comes (S := fun l w => R (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) w) (fn a) rfl fun l hl => by
    obtain ⟨x, y, z, rfl⟩ := Machine.three hl
    exact ⟨trivial, h x y z⟩

/-- A function of two words with a number of steps. -/
theorem two {g : ℕ → W64 → W64 → Option W64} {R : W64 → W64 → W64 → Prop}
    (h : ∀ x y, ∃ r, TotalPairs.Ends (g · x y) r ∧ R x y r) (m : ∀ x y, Mono (g · x y))
    (fn : ∀ {W}, PTX64.Fn W f
      (.of [(0, .word), (8, .word)] [(PTX64.retSlot 0, .d, 64)] (Math64.binary g) true)) :
    PTX f (Two R) := fun _ a b =>
  comes (S := fun l w => R (l.getD 0 0) (l.getD 1 0) w) (fn a b) rfl fun l hl => by
    obtain ⟨x, y, rfl⟩ := Machine.two hl
    obtain ⟨r, ⟨n, e⟩, hr⟩ := h x y
    refine ⟨⟨r, n, e n le_rfl⟩, ?_⟩
    show R x y (limit (g · x y))
    rw [show limit (g · x y) = r from limit_eq (m x y) (e n le_rfl)]
    exact hr

variable {k : Tag} {pre : List W64 → Prop} {F : ℕ → List W64 → W64}

/-- A function of two binary32 words without a number of steps. -/
theorem two32₀ {g : W → W → W} {R : W → W → W → Prop} (h : ∀ x y, R x y (g x y))
    (hp : ∀ x y, pre [x, y]) (hf : ∀ x y, F 0 [x, y] = up (g (lo x) (lo y)))
    (fn : ∀ {W}, PTX64.Fn₀ W f ⟨[(0, k), (8, k)], [(PTX64.retSlot 0, .s, 32)], pre, F, false⟩) :
    PTX₀ f (Two32 R) := fun _ a =>
  comes (S := fun l w => R (lo (l.getD 0 0)) (lo (l.getD 1 0)) (lo w)) (fn a) rfl fun l hl => by
    obtain ⟨x, y, rfl⟩ := Machine.two hl
    refine ⟨hp x y, ?_⟩
    show R (lo x) (lo y) (lo (F 0 [x, y]))
    rw [hf, Machine.lo_up]
    exact h _ _

/-- A function of three binary32 words without a number of steps. -/
theorem three32₀ {g : W → W → W → W} {R : W → W → W → W → Prop} (h : ∀ x y z, R x y z (g x y z))
    (hp : ∀ x y z, pre [x, y, z]) (hf : ∀ x y z, F 0 [x, y, z] = up (g (lo x) (lo y) (lo z)))
    (fn : ∀ {W}, PTX64.Fn₀ W f
      ⟨[(0, k), (8, k), (16, k)], [(PTX64.retSlot 0, .s, 32)], pre, F, false⟩) :
    PTX₀ f (Three32 R) := fun _ a =>
  comes (S := fun l w => R (lo (l.getD 0 0)) (lo (l.getD 1 0)) (lo (l.getD 2 0)) (lo w)) (fn a) rfl
    fun l hl => by
      obtain ⟨x, y, z, rfl⟩ := Machine.three hl
      refine ⟨hp x y z, ?_⟩
      show R (lo x) (lo y) (lo z) (lo (F 0 [x, y, z]))
      rw [hf, Machine.lo_up]
      exact h _ _ _

/-- A function of two binary32 words with a number of steps. -/
theorem two32 {g : ℕ → W → W → Option W} {R : W → W → W → Prop} (m : ∀ x y, Mono (g · x y))
    (h : ∀ x y, ∃ r, TotalPairs.Ends (g · x y) r ∧ R x y r)
    (hp : ∀ x y, AsIf.Machine.Ends (fun n => g n (lo x) (lo y)) → pre [x, y])
    (hf : ∀ x y, F 0 [x, y] = up (limit fun n => g n (lo x) (lo y)))
    (fn : ∀ {W}, PTX64.Fn W f ⟨[(0, k), (8, k)], [(PTX64.retSlot 0, .s, 32)], pre, F, true⟩) :
    PTX f (Two32 R) := fun _ a b =>
  comes (S := fun l w => R (lo (l.getD 0 0)) (lo (l.getD 1 0)) (lo w)) (fn a b) rfl fun l hl => by
    obtain ⟨x, y, rfl⟩ := Machine.two hl
    obtain ⟨r, ⟨n, e⟩, hr⟩ := h (lo x) (lo y)
    refine ⟨hp x y ⟨r, n, e n le_rfl⟩, ?_⟩
    show R (lo x) (lo y) (lo (F 0 [x, y]))
    rw [hf, Machine.lo_up, show (limit fun n => g n (lo x) (lo y)) = r from
      limit_eq (m (lo x) (lo y)) (e n le_rfl)]
    exact hr

end

/-! ## The functions

`places` proves what `Public.lean` still assumes for some of them about the Lean definitions. -/

open AsIf.Machine.Math64

/-- **From the PTX text to the real cube root.** -/
theorem cbrt : PTX₀ PTX64.Lib.as_if_cbrt_cr (One ⟨Total.inf, Total.minf, CubeRoot⟩) :=
  one₀ Total.cbrt_total PTX64.Public.as_if_cbrt_cr
theorem acos : PTX PTX64.Lib.as_if_acos_cr (One Spec.acos) :=
  one Spec.acos_holds acos_mono (PTX64.Public.as_if_acos_cr places)
theorem acosh : PTX PTX64.Lib.as_if_acosh_cr (One Spec.acosh) :=
  one Spec.acosh_holds acosh_mono PTX64.Public.as_if_acosh_cr
theorem acospi : PTX PTX64.Lib.as_if_acospi_cr (One Spec.acospi) :=
  one Spec.acospi_holds acospi_mono (PTX64.Public.as_if_acospi_cr places)
theorem asin : PTX PTX64.Lib.as_if_asin_cr (One Spec.asin) :=
  one Spec.asin_holds asin_mono (PTX64.Public.as_if_asin_cr places)
theorem asinh : PTX PTX64.Lib.as_if_asinh_cr (One Spec.asinh) :=
  one Spec.asinh_holds asinh_mono PTX64.Public.as_if_asinh_cr
theorem asinpi : PTX PTX64.Lib.as_if_asinpi_cr (One Spec.asinpi) :=
  one Spec.asinpi_holds asinpi_mono (PTX64.Public.as_if_asinpi_cr places)
theorem atan : PTX PTX64.Lib.as_if_atan_cr (One Spec.atan) :=
  one Spec.atan_holds atan_mono (PTX64.Public.as_if_atan_cr places)
theorem atan2 : PTX PTX64.Lib.as_if_atan2_cr (Two Spec.Atan2) :=
  two Spec.atan2_holds atan2_mono (PTX64.Public.as_if_atan2_cr places)
theorem atan2f : PTX PTX64.Lib.as_if_atan2f_cr (Two32 Spec.Atan2f) :=
  two32 atan2f_mono Spec.atan2f_holds (fun _ _ e => e) (fun _ _ => rfl)
    (PTX64.Public.as_if_atan2f_cr places)
theorem atanh : PTX PTX64.Lib.as_if_atanh_cr (One Spec.atanh) :=
  one Spec.atanh_holds atanh_mono PTX64.Public.as_if_atanh_cr
theorem atanpi : PTX PTX64.Lib.as_if_atanpi_cr (One Spec.atanpi) :=
  one Spec.atanpi_holds atanpi_mono (PTX64.Public.as_if_atanpi_cr places)
theorem cos : PTX PTX64.Lib.as_if_cos_cr (One Spec.cos) :=
  one Spec.cos_holds cos_mono PTX64.Public.as_if_cos_cr
theorem cosh : PTX PTX64.Lib.as_if_cosh_cr (One Spec.cosh) :=
  one Spec.cosh_holds cosh_mono (PTX64.Public.as_if_cosh_cr places)
theorem cospi : PTX PTX64.Lib.as_if_cospi_cr (One Spec.cospi) :=
  one Spec.cospi_holds cospi_mono PTX64.Public.as_if_cospi_cr
theorem exp : PTX PTX64.Lib.as_if_exp_cr (One Spec.exp) :=
  one Spec.exp_holds exp_mono PTX64.Public.as_if_exp_cr
theorem exp10 : PTX PTX64.Lib.as_if_exp10_cr (One Spec.exp10) :=
  one Spec.exp10_holds exp10_mono PTX64.Public.as_if_exp10_cr
theorem exp2 : PTX PTX64.Lib.as_if_exp2_cr (One Spec.exp2) :=
  one Spec.exp2_holds exp2_mono PTX64.Public.as_if_exp2_cr
theorem expm1 : PTX PTX64.Lib.as_if_expm1_cr (One Spec.expm1) :=
  one Spec.expm1_holds expm1_mono PTX64.Public.as_if_expm1_cr
theorem fma : PTX₀ PTX64.Lib.as_if_fma_cr (Three Spec.Fma) :=
  three₀ Spec.fma_holds PTX64.Public.as_if_fma_cr
theorem fmaf : PTX₀ PTX64.Lib.as_if_fmaf_cr (Three32 Spec.Fmaf) :=
  three32₀ Spec.fmaf_holds (fun _ _ _ => trivial) (fun _ _ _ => rfl) PTX64.Public.as_if_fmaf_cr
theorem fmod : PTX₀ PTX64.Lib.as_if_fmod_cr (Two Spec.Fmod) :=
  two₀ Spec.fmod_holds PTX64.Public.as_if_fmod_cr
theorem fmodf : PTX₀ PTX64.Lib.as_if_fmodf_cr (Two32 Spec.Fmodf) :=
  two32₀ Spec.fmodf_holds (fun _ _ => trivial) (fun _ _ => rfl) PTX64.Public.as_if_fmodf_cr
theorem hypot : PTX₀ PTX64.Lib.as_if_hypot_cr (Two Spec.Hypot) :=
  two₀ Spec.hypot_holds PTX64.Public.as_if_hypot_cr
theorem hypotf : PTX₀ PTX64.Lib.as_if_hypotf_cr (Two32 Spec.Hypotf) :=
  two32₀ Spec.hypotf_holds (fun _ _ => trivial) (fun _ _ => rfl) PTX64.Public.as_if_hypotf_cr
theorem log : PTX PTX64.Lib.as_if_log_cr (One Spec.log) :=
  one Spec.log_holds log_mono PTX64.Public.as_if_log_cr
theorem log10 : PTX PTX64.Lib.as_if_log10_cr (One Spec.log10) :=
  one Spec.log10_holds log10_mono PTX64.Public.as_if_log10_cr
theorem log1p : PTX PTX64.Lib.as_if_log1p_cr (One Spec.log1p) :=
  one Spec.log1p_holds log1p_mono PTX64.Public.as_if_log1p_cr
theorem log2 : PTX PTX64.Lib.as_if_log2_cr (One Spec.log2) :=
  one Spec.log2_holds log2_mono PTX64.Public.as_if_log2_cr
theorem pow : PTX PTX64.Lib.as_if_pow_cr (Two Spec.Pow) :=
  two Spec.pow_holds pow_mono PTX64.Public.as_if_pow_cr
theorem powf : PTX PTX64.Lib.as_if_powf_cr (Two32 Spec.Powf) :=
  two32 powf_mono Spec.powf_holds (fun _ _ e => e) (fun _ _ => rfl) PTX64.Public.as_if_powf_cr
theorem rsqrt : PTX₀ PTX64.Lib.as_if_rsqrt_cr (One ⟨0#64, Total.nan, ReciprocalRoot⟩) :=
  one₀ Total.rsqrt_total PTX64.Public.as_if_rsqrt_cr
theorem sin : PTX PTX64.Lib.as_if_sin_cr (One Spec.sin) :=
  one Spec.sin_holds sin_mono PTX64.Public.as_if_sin_cr
theorem sinh : PTX PTX64.Lib.as_if_sinh_cr (One Spec.sinh) :=
  one Spec.sinh_holds sinh_mono (PTX64.Public.as_if_sinh_cr places)
theorem sinpi : PTX PTX64.Lib.as_if_sinpi_cr (One Spec.sinpi) :=
  one Spec.sinpi_holds sinpi_mono PTX64.Public.as_if_sinpi_cr
theorem tan : PTX PTX64.Lib.as_if_tan_cr (One Spec.tan) :=
  one Spec.tan_holds tan_mono (PTX64.Public.as_if_tan_cr places)
theorem tanh : PTX PTX64.Lib.as_if_tanh_cr (One Spec.tanh) :=
  one Spec.tanh_holds tanh_mono (PTX64.Public.as_if_tanh_cr places)
theorem tanpi : PTX PTX64.Lib.as_if_tanpi_cr (One Spec.tanpi) :=
  one Spec.tanpi_holds tanpi_mono (PTX64.Public.as_if_tanpi_cr places)

end AsIfReal.PTX64
