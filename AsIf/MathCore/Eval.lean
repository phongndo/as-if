import AsIf.Float.Fast32
import AsIf.MathCore.Trace

/-!
Run a program in the kernel on concrete words. The newest register comes first, because an
operation mostly reads recent ones, and each register is evaluated once.
-/

namespace AsIf.MathCore
open Program EFT.Lane

def look (r : List W) (n a : Nat) : W := r.getD (n-1-a) 0

theorem look_eq {r : List W} {n a : Nat} (hn : r.length = n) (h : a < n) :
    look r n a = get r.reverse a := by
  subst hn
  unfold look Program.get
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse h]

/-- Pass registers `i` and `j` of the finished run to `f`. -/
noncomputable def runFast {α : Type} (i j : Nat) : List Op → List W → Nat → (W → W → α) → α
  | [], r, n, f => f (look r n i) (look r n j)
  | .const w :: p, r, n, f => runFast i j p (w::r) (n+1) f
  | .neg a :: p, r, n, f => forceWord (neg (look r n a)) fun w => runFast i j p (w::r) (n+1) f
  | .add a b :: p, r, n, f =>
    forceWord (addFast (look r n a) (look r n b)) fun w => runFast i j p (w::r) (n+1) f
  | .sub a b :: p, r, n, f =>
    forceWord (addFast (look r n a) (neg (look r n b))) fun w => runFast i j p (w::r) (n+1) f
  | .mul a b :: p, r, n, f =>
    forceWord (mulFast (look r n a) (look r n b)) fun w => runFast i j p (w::r) (n+1) f
  | .fused a b c :: p, r, n, f =>
    forceWord (fusedFast (look r n a) (look r n b) (look r n c)) fun w =>
      runFast i j p (w::r) (n+1) f
  | .div a b :: p, r, n, f =>
    forceWord (Real32.div (look r n a) (look r n b)) fun w => runFast i j p (w::r) (n+1) f
  | .twoProd a b :: p, r, n, f =>
    forceWord (look r n a) fun a => forceWord (look r n b) fun b =>
    forceWord (mulFast a b) fun s => forceWord (fusedFast a b (neg s)) fun e =>
    runFast i j p (e::s::r) (n+2) f
  | .twoSum a b :: p, r, n, f =>
    forceWord (look r n a) fun a => forceWord (look r n b) fun b =>
    forceWord (addFast a b) fun s => forceWord (addFast s (neg a)) fun v =>
    forceWord (addFast s (neg v)) fun q => forceWord (addFast a (neg q)) fun x =>
    forceWord (addFast b (neg v)) fun y => forceWord (addFast x y) fun e =>
    runFast i j p (e::s::r) (n+2) f

theorem runFast_eq {α : Type} {i j : Nat} (p : List Op) {r : List W} {n : Nat} (f : W → W → α)
    (hn : r.length = n) (ok : ordered p n = true) (hi : i < (run p r.reverse).length)
    (hj : j < (run p r.reverse).length) :
    runFast i j p r n f = f (get (run p r.reverse) i) (get (run p r.reverse) j) := by
  induction p generalizing r n with
  | nil =>
    simp only [run, List.length_reverse, hn] at hi hj
    simp only [runFast, run, look_eq hn hi, look_eq hn hj]
  | cons o p ih =>
    simp only [ordered, Bool.and_eq_true] at ok
    obtain ⟨now, ok⟩ := ok
    simp only [run] at hi hj ⊢
    have go {l : List W} (e : l.reverse = exec r.reverse o) (hl : l.length = width o) :
        runFast i j p (l ++ r) (n + width o) f =
          f (get (run p (r.reverse ++ exec r.reverse o)) i)
            (get (run p (r.reverse ++ exec r.reverse o)) j) := by
      rw [← e, ← List.reverse_append] at hi hj ⊢
      exact ih (by rw [List.length_append, hl, hn, Nat.add_comm]) ok hi hj
    cases o with
    | const w => exact go (l := [w]) rfl rfl
    | neg a =>
      have a' := look_eq hn (Nat.blt_eq.mp now)
      simp only [runFast, forceWord_eq, a']
      exact go (l := [_]) rfl rfl
    | add a b | sub a b | mul a b | div a b | twoProd a b | twoSum a b =>
      simp only [ready, Bool.and_eq_true, Nat.blt_eq] at now
      have a' := look_eq hn now.1
      have b' := look_eq hn now.2
      simp only [runFast, forceWord_eq, a', b', addFast_eq, mulFast_eq, fusedFast_eq]
      first
      | exact go (l := [_]) rfl rfl
      | exact go (l := [_, _]) rfl rfl
    | fused a b c =>
      simp only [ready, Bool.and_eq_true, Nat.blt_eq] at now
      have a' := look_eq hn now.1.1
      have b' := look_eq hn now.1.2
      have c' := look_eq hn now.2
      simp only [runFast, forceWord_eq, a', b', c', fusedFast_eq]
      exact go (l := [_]) rfl rfl

theorem run_length (p : List Op) (l : List W) :
    (run p l).length = l.length + (p.map width).sum := by
  induction p generalizing l with
  | nil => simp [run]
  | cons o p ih => rw [run, ih, List.length_append, exec_length]; simp; omega

end AsIf.MathCore
