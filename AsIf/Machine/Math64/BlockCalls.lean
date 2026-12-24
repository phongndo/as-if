import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Step

/-!
The calls of a program with a heap, from the lemmas `NAME.on` (`LimbBlocks.lean`, `SeriesBlocks.lean`).

`wp_call0 e (NAME.on v ..) => v` steps over a call without a result: `e : X.specs = ..` is what the
callees do, and the new `v` is what the lemma says about the heap after it. `wp_call1 e (NAME.on v ..)
=> u p` does it for a call with the result `u`, and `p` is an `rcases` pattern. The first goal is the
equation for the arguments, if `rfl` does not close it. `wp_args` reduces it to equations between
words.
-/

namespace AsIf.Machine

open HeapCalls Math64

variable {X : Sym.HCtx} {l : Callees} {hs : HCallees} {d : HCallee} {Q : Sym.Post} {K : Heap}
  {ρ : Sym.Defs} {g i : Nat} {a : List Sym.Val} {k : Sym.Prog} {args : List W64}
  {pre : List W64 → Heap → Prop} {post : List W64 → Heap → List W64 → Heap → Prop}

/-- A call without a result, with a lemma `NAME.on`. -/
theorem Sym.Prog.on0 (e : X.specs = specs l hs) (hd : hs.look g = some d) {P : Heap → Prop}
    (s : pre args K ∧ ∀ K', post args K [] K' → P K')
    (ha : a.map (·.eval X.base ρ) = args) (h : ∀ K', P K' → k.wpH X Q K' ρ)
    (e1 : d.pre = pre := by rfl) (e2 : d.post = post := by rfl) :
    (Prog.heap g a i 0 k).wpH X Q K ρ :=
  Prog.heap0 e hd args ha (e1 ▸ s.1) fun K' p => h K' (s.2 K' (e2 ▸ p))

/-- A call with one result. -/
theorem Sym.Prog.on1 (e : X.specs = specs l hs) (hd : hs.look g = some d) {P : W64 → Heap → Prop}
    (s : pre args K ∧ ∀ v K', post args K [v] K' → P v K')
    (ha : a.map (·.eval X.base ρ) = args) (h : ∀ v K', P v K' → k.wpH X Q K' (ρ.set i v))
    (e1 : d.pre = pre := by rfl) (e2 : d.post = post := by rfl) :
    (Prog.heap g a i 1 k).wpH X Q K ρ :=
  Prog.heap1 e hd args ha (e1 ▸ s.1) fun v K' p => h v K' (s.2 v K' (e2 ▸ p))

/-- The arguments of a call: only equations between words are left. -/
macro "wp_args" : tactic => `(tactic| first
  | rfl
  | (simp only [List.map]
     wp_vals
     first
     | done
     | rfl
     | simp only [List.cons.injEq, true_and, and_true]))

@[inherit_doc Sym.Prog.on0]
macro "wp_call0 " e:term:max ppSpace s:term " => " v:ident : tactic => `(tactic| (
  refine Sym.Prog.on0 $e rfl $s ?_ fun _ $v => ?_
  rotate_left
  repeat wp_step
  rotate_right
  try focus (wp_args; done)))

@[inherit_doc Sym.Prog.on1]
macro "wp_call1 " e:term:max ppSpace s:term " => " u:ident p:rcasesPat : tactic => `(tactic| (
  refine Sym.Prog.on1 $e rfl $s ?_ fun $u _ h => ?_
  rotate_left
  rcases h with $p
  repeat wp_step
  rotate_right
  try focus (wp_args; done)))

end AsIf.Machine
