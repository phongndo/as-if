import AsIf.X86.PanelProduct

/-!
Output stores in any order. `ideal` uses the initial input words for
every cell. The simulation relates it to a sequence of decoded library
calls using the memory left by all preceding calls. Two valid cell
stores commute, including equal cells, so the reference order need
not depend on the choice of tiling.
-/

namespace AsIf.X86.Dot.Panel

def grid (d : Shape) := (List.range d.n).flatMap fun j => (List.range d.m).map fun i => (i,j)

def Fits (d : Shape) (x : Index) : Prop := x.1 < d.m ∧ x.2 < d.n

theorem in_grid (d : Shape) (x : Index) : x ∈ grid d ↔ Fits d x := by
  simp only [grid, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, hj, _, hi, rfl⟩
    exact ⟨hi,hj⟩
  · exact fun h => ⟨x.2, h.2, x.1, h.1, rfl⟩

def writeCell (f : Arithmetic) (s : State) (d : Shape) (m : Memory) (x : Index) :=
  storeLE m (address d x.1 x.2) (cell f s d x.1 x.2).toNat 4

def ideal (f : Arithmetic) (s : State) (d : Shape) (m : Memory) (xs : List Index) :=
  xs.foldl (writeCell f s d) m

variable {s : State} {d : Shape} {m n : Memory} {f : Arithmetic}
  {xs ys : List Index} {i j r c : Nat}

private theorem commute (f : Arithmetic) (s : State) (m : Memory)
    {x y : Index} (hx : Fits d x) (hy : Fits d y) :
    writeCell f s d (writeCell f s d m x) y = writeCell f s d (writeCell f s d m y) x := by
  by_cases same : address d x.1 x.2 = address d y.1 y.2
  · have e := injective hx.1 hy.1 same
    rw [Prod.ext e.1 e.2]
  funext a
  have separate : (a < address d x.1 x.2 ∨ address d x.1 x.2 + 4 ≤ a) ∨
      (a < address d y.1 y.2 ∨ address d y.1 y.2 + 4 ≤ a) := by
    unfold address at *
    omega
  unfold writeCell
  rcases separate with p|p
  · rw [storeLE_frame _ (address d x.1 x.2) _ _ _ p]
    exact store_same _ _ _ _ (storeLE_frame _ _ _ _ _ p)
  · rw [storeLE_frame _ (address d y.1 y.2) _ _ _ p]
    exact (store_same _ _ _ _ (storeLE_frame _ _ _ _ _ p)).symm

theorem reorder (f : Arithmetic) (s : State) (m : Memory)
    (v : ∀ x ∈ xs, Fits d x) (perm : xs.Perm ys) :
    ideal f s d m xs = ideal f s d m ys := by
  induction perm generalizing m with
  | nil => rfl
  | cons x _ ih => exact ih _ (fun y hy => v y (by simp [hy]))
  | swap x y xs =>
    simp only [ideal, List.foldl_cons]
    rw [commute f s m (v y (by simp)) (v x (by simp))]
  | trans a _ left right =>
    exact (left m v).trans (right m (fun x hx => v x (a.mem_iff.mpr hx)))

theorem ideal_frame (v : ∀ x ∈ xs, Fits d x) (fr : Frame s d m) :
    Frame s d (ideal f s d m xs) := by
  induction xs generalizing m with
  | nil => exact fr
  | cons x xs ih =>
    apply ih (fun y hy => v y (by simp [hy]))
    intro a ha
    have ⟨hi, hj⟩ := v x (by simp)
    have := bounded hi hj
    rw [writeCell, storeLE_frame _ _ _ _ _ (by unfold Outside at ha; omega)]
    exact fr a ha

private theorem ideal_read (v : ∀ x ∈ xs, Fits d x) (hi : i < d.m)
    (source : readD m (address d i j) = cell f s d i j ∨ (i,j) ∈ xs) :
    readD (ideal f s d m xs) (address d i j) = cell f s d i j := by
  induction xs generalizing m with
  | nil => simpa [ideal] using source
  | cons x xs ih =>
    apply ih (fun y hy => v y (by simp [hy]))
    by_cases e : address d x.1 x.2 = address d i j
    · have ⟨a,b⟩ := injective (v x (by simp)).1 hi e
      left
      rw [writeCell, a, b, readD, readLE_storeLE _ _ _ _ (cell f s d i j).isLt,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rcases source with old|mem
    · left
      rw [writeCell, readD, readLE_agree (t := m) (by
        intro a lo up
        apply storeLE_frame
        unfold address at *
        omega)]
      exact old
    rcases List.mem_cons.mp mem with rfl | rest
    · exact False.elim (e rfl)
    · exact .inr rest

theorem ideal_post (f : Arithmetic) (s : State) (d : Shape) :
    Post f s d (ideal f s d s.mem (grid d)) := by
  have v := fun x => (in_grid d x).mp
  exact ⟨fun i hi j hj => ideal_read v hi (.inr ((in_grid _ _).mpr ⟨hi,hj⟩)),
    ideal_frame v (fun _ _ => rfl)⟩

theorem simulate {ggml : Code} (lib : Library.Image ggml) (h : Shared d s r c)
    (v : ∀ x ∈ xs, Fits d x) (keep : Kept s d n) (eq : Agree s m n) (f : Arithmetic) :
    ∃ out, Rows f s d ggml xs n out ∧ Agree s (ideal f s d m xs) out ∧ Kept s d out := by
  induction xs generalizing m n with
  | nil => exact ⟨n, .done, eq, keep⟩
  | cons x xs ih =>
    have ⟨hi,hj⟩ := v x (by simp)
    obtain ⟨u, run, post⟩ := Library.correct lib f _ (direct_args h hi hj n)
    obtain ⟨next, frame⟩ := direct_store h keep hi hj post eq
    obtain ⟨out, rest, same, kept⟩ := ih (fun y hy => v y (by simp [hy])) frame next
    exact ⟨out, .call run rest, same, kept⟩

theorem any_order {ggml : Code} (lib : Library.Image ggml) (h : Shared d s r c)
    (perm : xs.Perm (grid d)) (f : Arithmetic) :
    ∃ out, Rows f s d ggml xs s.mem out ∧ Agree s (ideal f s d s.mem (grid d)) out := by
  have v : ∀ x ∈ xs, Fits d x := fun x hx => (in_grid _ _).mp (perm.mem_iff.mp hx)
  obtain ⟨out, run, eq, _⟩ := simulate lib h v (n := s.mem) (m := s.mem)
    (fun _ _ _ => rfl) (fun _ _ => rfl) f
  rw [reorder _ _ _ v perm] at eq
  exact ⟨out, run, eq⟩

end AsIf.X86.Dot.Panel
