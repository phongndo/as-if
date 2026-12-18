import AsIf.X86.PanelRow

/-!
Compare the whole tiled calculation with the direct-row control.
The reference calls the decoded ggml row function once per output.
All loads, previous stores and the saved frame pointer inhabit one memory.
-/

namespace AsIf.X86.Dot.Panel

abbrev Index := Nat × Nat

def index (d : Shape) (t : Tile) (l : Nat) : Index :=
  (t.i+l%4, start d t+l/4)

def block (d : Shape) (t : Tile) := (lanes d t).map (index d t)
def calls (d : Shape) := (schedule d).flatMap (block d)

inductive Rows (f : Arithmetic) (s : State) (d : Shape) (ggml : Code) :
    List Index → Memory → Memory → Prop
  | done {m} : Rows f s d ggml [] m m
  | call {p ps m u out} :
    Library.Run f (Library.permissions (direct s d p.1 p.2 m)) ggml 0 (direct s d p.1 p.2 m) u →
    Rows f s d ggml ps u.mem out →
    Rows f s d ggml (p :: ps) m out

variable {s : State} {d : Shape} {m n out : Memory} {t : Tile} {i j l : Nat}
  {f : Arithmetic} {ggml code : Code} {suffix : List Op}

theorem Rows.unique {xs : List Index} {other : Memory}
    (a : Rows f s d ggml xs m out) (b : Rows f s d ggml xs m other) : out = other := by
  induction a with
  | done => cases b; rfl
  | call run _ ih =>
    cases b with
    | call run' rest =>
      cases run.unique run'
      exact ih rest

theorem Rows.append {xs ys : List Index}
    (a : Rows f s d ggml xs m n) (b : Rows f s d ggml ys n out) :
    Rows f s d ggml (xs ++ ys) m out := by
  induction a with
  | done => exact b
  | call run _ ih => exact .call run (ih b)

private theorem index_fit (cols : 2 ≤ d.n) (v : Valid d t) (hl : l ∈ lanes d t) :
    (index d t l).1 < d.m ∧ (index d t l).2 < d.n := by
  have := v.2.1
  have := cols_fit cols t
  have := List.mem_range.mp (List.mem_filter.mp hl).1
  simp only [index]
  omega

theorem mem_block (cols : 2 ≤ d.n) (v : Valid d t) :
    (i,j) ∈ block d t ↔ i < d.m ∧ j < d.n ∧ t = owner i j := by
  constructor
  · intro mem
    obtain ⟨l, hl, e⟩ := List.mem_map.mp mem
    obtain ⟨hi,hj⟩ := index_fit cols v hl
    rw [e] at hi hj
    have hit : slot d t l = address d i j := by
      change address d (index d t l).1 (index d t l).2 = _
      rw [e]
    exact ⟨hi, hj, (writes_iff cols v hj).mp (lane_hit v hi hl hit).1⟩
  · rintro ⟨_,hj,eq⟩
    have w := (writes_iff cols v hj).mpr eq
    refine List.mem_map.mpr ⟨_, (lane_fit w).1, ?_⟩
    unfold Writes at w
    simp only [index, lane, Prod.mk.injEq]
    omega

theorem calls_grid (rows : d.m % 4 = 0) (cols : 2 ≤ d.n) :
    (calls d).Perm ((List.range d.n).flatMap fun j => (List.range d.m).map fun i => (i,j)) := by
  have first : (calls d).Nodup := by
    rw [calls, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro t _
      rw [block, List.pairwise_map]
      apply (lanes_unique d t).imp
      intro a b ne e
      simp only [index, Prod.mk.injEq] at e
      omega
    · apply (unique d).imp_of_mem
      intro a b ha hb ne x hx y hy e
      subst y
      cases x
      exact ne (((mem_block cols (scheduled.mp ha)).mp hx).2.2.trans
        ((mem_block cols (scheduled.mp hb)).mp hy).2.2.symm)
  have second : ((List.range d.n).flatMap fun j => (List.range d.m).map fun i => (i,j)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      exact List.nodup_range.imp (fun ne e => ne (congrArg Prod.fst e))
    · apply List.nodup_range.imp
      intro a b ne x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact fun e => ne (congrArg Prod.snd e)
  apply (List.perm_ext_iff_of_nodup first second).mpr
  rintro ⟨i,j⟩
  simp only [calls, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, mem⟩
    obtain ⟨hi,hj,_⟩ := (mem_block cols (scheduled.mp ht)).mp mem
    exact ⟨j, hj, i, hi, rfl, rfl⟩
  · rintro ⟨_, hj, _, hi, rfl, rfl⟩
    have ht := owner_mem rows hi hj
    exact ⟨_, ht, (mem_block cols (scheduled.mp ht)).mpr ⟨hi,hj,rfl⟩⟩

theorem calls_length (rows : d.m % 4 = 0) (cols : 2 ≤ d.n) :
    (calls d).length = d.m*d.n := by
  rw [(calls_grid rows cols).length_eq, Nat.mul_comm]
  simp [List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem replace_block (lib : Library.Image ggml) (h : Shared d s)
    (v : Valid d t) (ls : List Nat) (ok : ∀ l ∈ ls, l ∈ lanes d t) (z : Vec)
    (values : ∀ l ∈ ls, z l = cell f s d (index d t l).1 (index d t l).2)
    (keep : Kept s d n) (eq : Agree s m n) :
    ∃ n', Rows f s d ggml (ls.map (index d t)) n n' ∧
      Agree s (save d t z m ls) n' ∧ Kept s d n' := by
  induction ls generalizing m n with
  | nil => exact ⟨n, .done, eq, keep⟩
  | cons l ls ih =>
    have ⟨hi,hj⟩ := index_fit h.cols v (ok l (by simp))
    obtain ⟨u, run, post⟩ := Library.correct lib f _ (direct_args h hi hj n)
    obtain ⟨next, kept⟩ := direct_store h keep hi hj post eq
    rw [← values l (by simp)] at next
    obtain ⟨n', rest, same, frame⟩ :=
      ih (fun x hx => ok x (by simp [hx])) (fun x hx => values x (by simp [hx])) kept next
    exact ⟨n', .call run rest, same, frame⟩

private theorem replace_tiles (lib : Library.Image ggml) (cert : TileImage f code suffix)
    (h : Shared d s) {xs : List Tile} (valid : ∀ t ∈ xs, Valid d t)
    (run : Exec f s d code xs m out) (fr : Frame s d m) (keep : Kept s d n) (eq : Agree s m n) :
    ∃ n', Rows f s d ggml (xs.flatMap (block d)) n n' ∧ Agree s out n' ∧ Kept s d n' := by
  induction run generalizing n with
  | done => exact ⟨n, .done, eq, keep⟩
  | @call t ts m u out run _ ih =>
    have v := valid t (by simp)
    obtain ⟨_, other, _, mem, words, _⟩ := cert.correct (call_args h.toArgs v m)
    cases run.unique other
    change u.mem = m at mem
    have values (l : Nat) (hl : l ∈ lanes d t) :
        u.z 0 l = cell f s d (index d t l).1 (index d t l).2 := by
      obtain ⟨hi,hj⟩ := index_fit h.cols v hl
      obtain ⟨w,e⟩ := lane_hit v hi (j := (index d t l).2) hl rfl
      rw [words _ (List.mem_range.mp (List.mem_filter.mp hl).1)]
      exact (congrArg (output f (enter s d t m) d.steps) e).trans (value h.toArgs v fr hi hj w)
    obtain ⟨b, done, same, kept⟩ := replace_block lib h v (lanes d t) (fun _ w => w)
      (u.z 0) values keep eq
    rw [← mem] at same
    have next : Frame s d (save d t (u.z 0) u.mem (lanes d t)) := by
      intro a ha
      rw [frame v h.cols _ _ a ha, mem]
      exact fr a ha
    obtain ⟨n', rest, final, unchanged⟩ :=
      ih (fun x hx => valid x (by simp [hx])) next kept same
    exact ⟨n', done.append rest, final, unchanged⟩

theorem Agree.read {r c : Nat} (h : Shared d s r c) (eq : Agree s m n)
    (hi : i < d.m) (hj : j < d.n) :
    readD m (address d i j) = readD n (address d i j) := by
  unfold readD
  apply congrArg (BitVec.ofNat 32)
  apply readLE_agree
  intro a lo up
  have := h.outSpill
  have := bounded hi hj
  exact eq a (by unfold OffSpill; omega)

/-- Three complete executions: the same final memory for both tile
images, and agreement with the direct-row control everywhere except
the eight bytes of its saved RBP. -/
theorem matched (lib : Library.Image ggml) (h : Shared d s) :
    ∃ out ref, Exec x86 s d bytes (schedule d) s.mem out ∧
      Exec x86 s d Narrow.bytes (schedule d) s.mem out ∧
      Rows x86 s d ggml (calls d) s.mem ref ∧ Post x86 s d out ∧ Agree s out ref ∧
      ∀ i, i < d.m → ∀ j, j < d.n → readD out (address d i j) = readD ref (address d i j) := by
  obtain ⟨out, wide, narrow, post⟩ := same_memory h.toArgs
  obtain ⟨ref, rows, same, _⟩ := replace_tiles lib (image x86) h
    (fun _ ht => scheduled.mp ht) wide (fun _ _ => rfl)
    (n := s.mem) (fun _ _ _ => rfl) (fun _ _ => rfl)
  exact ⟨out, ref, wide, narrow, rows, post, same, fun _ hi _ hj => same.read h hi hj⟩

end AsIf.X86.Dot.Panel
