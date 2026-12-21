import AsIf.Optimizations.SquareMean
import AsIf.Optimizations.Striped

/-!
The reduction order in llvm/OrderedMean.cpp. Fold complete stripes
into independent lanes. Combine corresponding halves, first across
registers and then within the remaining register. Fold any tail
from the merged sum. All operations in this model are word operations.
-/

namespace AsIf.Optimizations.OrderedStripes
open Format IEEE754
open OrderDistance (Sum)

variable {f : Format} {xs : List Nat}

private def spec (f : Format) : Striped.Reduction Nat where
  zero := 0
  add := fadd f .rn 0
  valid x := x ≤ f.inf
  result := Sum f
  empty := .empty
  leaf := .leaf
  join := .join

def tree (f : Format) (k : Nat) (xs : List Nat) := Striped.tree (spec f) k xs

theorem tree_correct (k : Nat) (terms : ∀ x ∈ xs, x ≤ f.inf) :
    ∃ l, xs.Perm l ∧ Sum f l (tree f k xs) :=
  Striped.tree_correct (f := spec f) k terms

open OrderedMean X86.ISA.FloatOps

def observe (divide : Bool) (n t : Nat) : Nat :=
  if divide then mean (count n) t else f64ToF32Mode .rn t

private theorem observe_order {n a b : Nat} (divide : Bool)
    (hn : 0 < n) (cap : n ≤ 2^53)
    (le : a ≤ b) (hb : b ≤ binary64.inf) :
    observe divide n a ≤ observe divide n b ∧ observe divide n b ≤ binary32.inf := by
  cases divide with
  | false => exact narrow_order le hb
  | true =>
    obtain ⟨pos, fin, _⟩ := count_exact hn cap
    exact ⟨mean_mono pos fin le hb, mean_bound pos fin hb⟩

/-- The two ordered nonnegative operands cannot differ only in a zero
sign. This is a comparison in the instruction model, predicate EQ_OQ. -/
theorem equal {a b : Nat} (ha : a ≤ f.inf) (hb : b ≤ f.inf) :
    fcmp f 0 a b = true ↔ a = b := by
  have wa : Ordered.word f a = f.inf + 1 + a := Ordered.word_pack f false ha
  have wb : Ordered.word f b = f.inf + 1 + b := Ordered.word_pack f false hb
  simp [fcmp,wa,wb]

def serial (xs : List Nat) := (xs.map SquareMean.term).foldl (fadd binary64 .rn 0) 0

/-- The live-out is the full speculative sum, before the original
conversion. The guard only authorizes this substitution when that
conversion (possibly preceded by division) is its only observer. -/
def version (divide : Bool) (xs : List Nat) : Nat :=
  let n := xs.length
  let d := n - 1
  let t := tree binary64 5 (xs.map SquareMean.term)
  let a := observe divide n (t-d)
  let b := observe divide n ((t+d) % 2^64)
  if (n-32 : BitVec 64).toNat ≤ 0xffffffff-32 ∧ t < binary64.inf - d ∧
      fcmp binary32 0 a b then t
  else serial xs

theorem count_gate {n : Nat} (len : n < 2^64) :
    (n-32 : BitVec 64).toNat ≤ 0xffffffff-32 ↔ 32 ≤ n ∧ n ≤ 0xffffffff := by
  rw [BitVec.toNat_sub]
  change (2^64 - 32 + n%2^64)%2^64 ≤ _ ↔ _
  rw [Nat.mod_eq_of_lt len]
  omega

/-- Value refinement of the concrete reduction order for each of the
two allowed observers. The input words may include infinities and
signed zeros. Excludes NaNs, trapping, sticky flags and observing any
intermediate. No claim about IR matching, memory or code generation. -/
theorem correct (divide : Bool) (len : xs.length < 2^64)
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf) :
    observe divide xs.length (version divide xs) = observe divide xs.length (serial xs) := by
  unfold version
  dsimp only
  split
  · rename_i guard
    obtain ⟨test,fin,eq⟩ := guard
    obtain ⟨low,high⟩ := (count_gate len).mp test
    let n := xs.length
    let t := tree binary64 5 (xs.map SquareMean.term)
    let s := serial xs
    have enough : 0 < n := by omega
    have cap : n ≤ 2^53 := by omega
    have bound : ∀ x ∈ xs.map SquareMean.term, x ≤ binary64.inf := by
      intro w h
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
      exact SquareMean.term_bound (input x mem)
    obtain ⟨l,perm,sum⟩ := tree_correct 5 bound
    obtain ⟨a,b⟩ := OrderDistance.distance (OrderDistance.serial bound) sum perm
    rw [List.length_map] at a b
    change s ≤ t + (n-1) at a
    change t ≤ s + (n-1) at b
    change t < binary64.inf - (n-1) at fin
    have upper : t + (n-1) ≤ binary64.inf := by omega
    have fit : t + (n-1) < 2^64 :=
      Nat.lt_of_le_of_lt upper (by decide +kernel)
    change fcmp binary32 0 (observe divide n (t-(n-1)))
      (observe divide n ((t+(n-1))%2^64)) = true at eq
    rw [Nat.mod_eq_of_lt fit] at eq
    have mono {p q : Nat} (le : p ≤ q) (hb : q ≤ binary64.inf) := observe_order divide enough cap le hb
    have endpoint := (equal (mono (Nat.le_refl _) (Nat.le_trans (Nat.sub_le t _)
      (Nat.le_trans (Nat.le_add_right ..) upper))).2 (mono (Nat.le_refl _) upper).2).mp eq
    have agree (v : Nat) (lo : t - (n-1) ≤ v) (hi : v ≤ t+(n-1)) :
        observe divide n v = observe divide n (t-(n-1)) :=
      Nat.le_antisymm (Nat.le_trans (mono hi upper).1 (Nat.le_of_eq endpoint.symm))
        (mono lo (Nat.le_trans hi upper)).1
    exact (agree t (Nat.sub_le ..) (Nat.le_add_right ..)).trans
      (agree s (Nat.sub_le_iff_le_add.mpr b) a).symm
  · rfl

end AsIf.Optimizations.OrderedStripes
