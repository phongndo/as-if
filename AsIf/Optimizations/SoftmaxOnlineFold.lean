import AsIf.Optimizations.SoftmaxOnline

/-!
An executable witness for every partition into nonempty tiles of full
chunks. The maximum scan here prefers the earlier word on a numerical
tie. The Run theorems also cover reductions choosing other tied words.
-/

namespace AsIf.SoftmaxArgmax.Online

open MathCore EFT.Lane

/-- A tile of one or more chunks. Only indices 0 through 15 are read
from each chunk. Different tiles may contain different chunk counts. -/
structure Chunks where
  head : Nat → W
  rest : List (Nat → W)

def Chunks.scores (c : Chunks) := lanes c.head ++ c.rest.flatMap lanes

def Chunks.sum (c : Chunks) (w : W → W) :=
  c.rest.foldl (fun d v => fadd d (tree16 (w ∘ v))) (tree16 (w ∘ c.head))

theorem Chunks.tile (c : Chunks) (w : W → W) : Tile w c.scores (c.sum w) := by
  have more (rest : List (Nat → W)) {xs d} (h : Tile w xs d) :
      Tile w (xs ++ rest.flatMap lanes)
        (rest.foldl (fun s v => fadd s (tree16 (w ∘ v))) d) := by
    induction rest generalizing xs d with
    | nil => simpa
    | cons v vs ih =>
      simpa only [List.foldl_cons, List.flatMap_cons, List.append_assoc] using ih (h.more v)
  exact more c.rest (.first c.head)

private def larger (p x : W) := if flt p x then x else p

private theorem maximum {p : W} {xs : List W} (seed : finite p)
    (valid : ∀ x ∈ xs, finite x) : Peak (p :: xs) (xs.foldl larger p) := by
  induction xs generalizing p with
  | nil => simp [Peak, seed]
  | cons x xs ih =>
    have fx := valid x (by simp)
    have pair : Peak [p,x] (larger p x) := by
      by_cases lt : val p < val x
      · simp [Peak, larger, (flt_iff seed fx).mpr lt, seed, fx, Int.le_of_lt lt]
      · simp [Peak, larger, mt (flt_iff seed fx).mp lt, seed, fx, show val x ≤ val p by omega]
    exact append_peak pair (ih pair.finite_peak (fun y hy => valid y (List.mem_cons_of_mem _ hy)))

private def initial (e : W → W) (c : Chunks) :=
  let p := c.scores.foldl larger (c.head 0)
  (p, c.sum (gain e p))

private def update (e : W → W) (s : W × W) (c : Chunks) :=
  let q := c.scores.foldl larger s.1
  (q, fadd (fmul s.2 (gain e q s.1)) (c.sum (gain e q)))

def row (c : Chunks) (cs : List Chunks) := c.scores ++ cs.flatMap Chunks.scores

/-- Final pivot and denominator, in that order. -/
def fold (e : W → W) (c : Chunks) (cs : List Chunks) :=
  cs.foldl (update e) (initial e c)

private theorem steps {e : W → W} {s : W × W} {xs : List W} (prior : Run e xs s.1 s.2)
    (cs : List Chunks) (finiteRow : ∀ x ∈ cs.flatMap Chunks.scores, finite x) :
    Run e (xs ++ cs.flatMap Chunks.scores)
      (cs.foldl (update e) s).1 (cs.foldl (update e) s).2 := by
  induction cs generalizing xs s with
  | nil => simpa
  | cons c cs ih =>
    rw [List.flatMap_cons] at finiteRow
    have peak := maximum prior.peak.finite_peak
      (xs := c.scores) (fun x hx => finiteRow x (List.mem_append_left _ hx))
    have next : Run e (xs ++ c.scores) (update e s c).1 (update e s c).2 := by
      simp only [update]
      exact prior.next peak (c.tile _)
    simpa only [List.foldl_cons, List.flatMap_cons, List.append_assoc] using
      ih next (fun x hx => finiteRow x (List.mem_append_right _ hx))

/-- A finite score row suffices to construct a run. The exponential
assumptions enter only when proving bounds and the returned index. -/
theorem fold_run (e : W → W) (c : Chunks) (cs : List Chunks)
    (valid : ∀ x ∈ row c cs, finite x) :
    Run e (row c cs) (fold e c cs).1 (fold e c cs).2 := by
  have mem : c.head 0 ∈ c.scores :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by decide)))
  have head (x) (hx : x ∈ c.scores) := valid x (List.mem_append_left _ hx)
  have h := maximum (head _ mem) head
  have peak : Peak c.scores (c.scores.foldl larger (c.head 0)) := by
    refine ⟨?_,fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
    exact (List.mem_cons.mp h.1).elim (fun eq => eq.symm ▸ mem) id
  have start : Run e c.scores (initial e c).1 (initial e c).2 := by
    simp only [initial]
    exact .start peak (c.tile _)
  exact steps start cs (fun x hx => valid x (List.mem_append_right _ hx))

set_option maxRecDepth 4096 in
/-- Lanes 1 and 9 carry exp(−17). Each disappears if added separately
to one, but the stride-eight pairing combines them before that addition.
All scores of −128 contribute zero. -/
theorem stride_witness :
    let x := fun i : Nat =>
      if i = 0 then (0 : W) else if i = 1 ∨ i = 9 then 0xc1880000 else 0xc3000000
    tree16 (weight 0 ∘ x) = 0x3f800001 ∧ serial (lanes x) 0 = one := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Eight scores of −1, eight of 1/2, then sixteen of 1.
Splitting this row into two tiles changes the denominator and the
output word at the first maximizing position by one step each. -/
theorem partition_changes_word :
    let a := fun i : Nat => if i < 8 then (0xbf800000 : W) else 0x3f000000
    let b := fun _ : Nat => one
    let xs := row ⟨a,[b]⟩ []
    let single := fold as_if_expf_cr ⟨a,[b]⟩ []
    let split := fold as_if_expf_cr ⟨a,[]⟩ [⟨b,[]⟩]
    let output := fun s : W × W => fmul (weight s.1 one) (fdiv one s.2)
    xs = row ⟨a,[]⟩ [⟨b,[]⟩] ∧ xs[16]? = some one ∧ search xs one 0 = 16 ∧
    single = (one,0x41af7abb) ∧ split = (one,0x41af7abc) ∧
    output single = 0x3d3abbf1 ∧ output split = 0x3d3abbf0 := by
  intro a b xs single split output
  refine ⟨rfl,rfl,by decide +kernel,?_⟩
  have first : (Chunks.mk a []).scores.foldl larger (a 0) = 0x3f000000 := by decide +kernel
  have both : (Chunks.mk a [b]).scores.foldl larger (a 0) = one := by decide +kernel
  have last : (Chunks.mk b []).scores.foldl larger 0x3f000000 = one := by decide +kernel
  simp only [single, split, fold, initial, update, List.foldl_nil, List.foldl_cons,
    first, both, last, Chunks.sum]
  -- Each half is constant. Collapse repeated subtrees before kernel reduction.
  let halves := fun x y =>
    let s := fadd x y
    let u := fadd s s
    let v := fadd u u
    fadd v v
  have parts (w : W → W) : tree16 (w ∘ a) = halves (w 0xbf800000) (w 0x3f000000) := rfl
  have full (w : W → W) : tree16 (w ∘ b) = halves (w one) (w one) := rfl
  simp only [parts,full]
  rw [show gain as_if_expf_cr 0x3f000000 0xbf800000 = 0x3e647c3c by decide +kernel,
    show gain as_if_expf_cr 0x3f000000 0x3f000000 = one by decide +kernel,
    show gain as_if_expf_cr one 0xbf800000 = 0x3e0a9555 by decide +kernel,
    show gain as_if_expf_cr one 0x3f000000 = 0x3f1b4598 by decide +kernel,
    show gain as_if_expf_cr one one = one by decide +kernel]
  decide +kernel

end AsIf.SoftmaxArgmax.Online
