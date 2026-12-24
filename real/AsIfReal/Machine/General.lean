import AsIfReal.Machine.Basic
import AsIfReal.Math64.TotalPairs

/-!
The same as `Rounded` for functions of any number of words, of 64 or 32 bits: `Answers` says that
the code comes back with a result that a specification allows for the words in the argument
registers.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIfReal.Math64

/-- The code at `c.id`, called with any words in its argument registers, comes back with a result in
the register `q` that is a word `w` with `S arguments w`, up to the relation `k`, or ends in a state
with `Ab`. -/
def Answers (A : Abi) (P : List Chunk) (E : Env) (Ab : State → Prop) (c : Call) (q : ℕ) (k : Tag)
    (S : List W64 → W64 → Prop) : Prop :=
  ∀ s, s.pc = E.base + BitVec.ofNat 64 c.id → Ready A P E c.frame s →
    Reach A.dec E (fun t => Ab t ∨ Returned A c s t ∧
      ∃ w, k.Same (t.reg q) w ∧ S (c.args.map fun a => s.reg a.1) w) s

theorem same_refl (k : Tag) (x : W64) : k.Same x x := by
  cases k
  · exact rfl
  · exact .inl rfl
  · exact rfl
  · exact .inl rfl

theorem args_self (s : State) : ∀ l : List (ℕ × Tag), Args s l (l.map fun a => s.reg a.1)
  | [] => trivial
  | (_, k)::l => ⟨same_refl k _, args_self s l⟩

/-- A contract whose precondition holds for all words, and whose result meets a specification. -/
theorem answers {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Callee} {q b : ℕ}
    {k : Tag} {S : List W64 → W64 → Prop}
    (fn : Implements A P E Ab c.call.id c.call c.pre c.f) (res : c.call.res = [(q, k, b)])
    (h : ∀ args, args.length = c.call.args.length → c.pre args ∧ S args (c.f 0 args)) :
    Answers A P E Ab c.call q k S := by
  intro s pc ready
  obtain ⟨p, r⟩ := h (c.call.args.map fun a => s.reg a.1) (List.length_map _)
  refine (fn s _ pc ready (args_self s _) p).mono fun t => Or.imp_right (And.imp_right fun g => ?_)
  rw [res] at g
  exact ⟨_, g.1, r⟩

/-- A list of two or three words. -/
theorem two {l : List W64} (h : l.length = 2) : ∃ x y, l = [x, y] := List.length_eq_two.mp h
theorem three {l : List W64} (h : l.length = 3) : ∃ x y z, l = [x, y, z] :=
  List.length_eq_three.mp h

/-- A function of two doubles with a number of steps. -/
theorem answers2 {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {q b : ℕ}
    {k : Tag} {f : ℕ → W64 → W64 → Option W64} {R : W64 → W64 → W64 → Prop}
    (m : ∀ x y, Mono (f · x y)) (h : ∀ x y, ∃ r, TotalPairs.Ends (f · x y) r ∧ R x y r)
    (fn : Implements A P E Ab c.id c (Math64.binary f c).pre (Math64.binary f c).f)
    (two' : c.args.length = 2) (res : c.res = [(q, k, b)]) :
    Answers A P E Ab c q k fun l w => ∃ x y, l = [x, y] ∧ R x y w := by
  refine answers (c := Math64.binary f c) fn res fun l hl => ?_
  obtain ⟨x, y, rfl⟩ := two (hl.trans two')
  obtain ⟨r, ⟨n, e⟩, hr⟩ := h x y
  refine ⟨⟨r, n, e n le_rfl⟩, x, y, rfl, ?_⟩
  exact (show (Math64.binary f c).f 0 [x, y] = r from limit_eq (m x y) (e n le_rfl)) ▸ hr

/-- A function of two doubles without one. -/
theorem answers2' {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {q b : ℕ}
    {k : Tag} {f : W64 → W64 → W64} {R : W64 → W64 → W64 → Prop} (h : ∀ x y, R x y (f x y))
    (fn : Implements A P E Ab c.id c (Math64.binary' f c).pre (Math64.binary' f c).f)
    (two' : c.args.length = 2) (res : c.res = [(q, k, b)]) :
    Answers A P E Ab c q k fun l w => ∃ x y, l = [x, y] ∧ R x y w := by
  refine answers (c := Math64.binary' f c) fn res fun l hl => ?_
  obtain ⟨x, y, rfl⟩ := two (hl.trans two')
  exact ⟨trivial, x, y, rfl, h x y⟩

/-- A function of three doubles without a number of steps. -/
theorem answers3' {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {q b : ℕ}
    {k : Tag} {f : W64 → W64 → W64 → W64} {R : W64 → W64 → W64 → W64 → Prop}
    (h : ∀ x y z, R x y z (f x y z)) {F : Callee} (hc : F.call = c)
    (hp : ∀ x y z, F.pre [x, y, z]) (hf : ∀ x y z, F.f 0 [x, y, z] = f x y z)
    (fn : Implements A P E Ab c.id c F.pre F.f) (three' : c.args.length = 3)
    (res : c.res = [(q, k, b)]) :
    Answers A P E Ab c q k fun l w => ∃ x y z, l = [x, y, z] ∧ R x y z w := by
  subst hc
  refine answers fn res fun l hl => ?_
  obtain ⟨x, y, z, rfl⟩ := three (hl.trans three')
  exact ⟨hp x y z, x, y, z, rfl, hf x y z ▸ h x y z⟩

theorem lo_up (r : W) : lo (up r) = r := by unfold lo up; bv_omega

/-- A function of three binary32 words. -/
theorem answers33 {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {q b : ℕ}
    {k : Tag} {f : W → W → W → W} {R : W → W → W → W → Prop} (h : ∀ x y z, R x y z (f x y z))
    {F : Callee} (hc : F.call = c) (hp : ∀ x y z, F.pre [x, y, z])
    (hf : ∀ x y z, F.f 0 [x, y, z] = up (f (lo x) (lo y) (lo z)))
    (fn : Implements A P E Ab c.id c F.pre F.f) (three' : c.args.length = 3)
    (res : c.res = [(q, k, b)]) :
    Answers A P E Ab c q k fun l w => ∃ x y z, l = [x, y, z] ∧ R (lo x) (lo y) (lo z) (lo w) := by
  subst hc
  refine answers fn res fun l hl => ?_
  obtain ⟨x, y, z, rfl⟩ := three (hl.trans three')
  refine ⟨hp x y z, x, y, z, rfl, ?_⟩
  rw [hf, lo_up]
  exact h _ _ _

/-- A function of two binary32 words in the low halves of its registers. -/
theorem answers32 {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {q b : ℕ}
    {k : Tag} {f : W → W → W} {R : W → W → W → Prop} (h : ∀ x y, R x y (f x y)) {F : Callee}
    (hc : F.call = c) (hp : ∀ x y, F.pre [x, y]) (hf : ∀ x y, F.f 0 [x, y] = up (f (lo x) (lo y)))
    (fn : Implements A P E Ab c.id c F.pre F.f) (two' : c.args.length = 2)
    (res : c.res = [(q, k, b)]) :
    Answers A P E Ab c q k fun l w => ∃ x y, l = [x, y] ∧ R (lo x) (lo y) (lo w) := by
  subst hc
  refine answers fn res fun l hl => ?_
  obtain ⟨x, y, rfl⟩ := two (hl.trans two')
  refine ⟨hp x y, x, y, rfl, ?_⟩
  rw [hf, lo_up]
  exact h _ _

end AsIfReal.Machine
