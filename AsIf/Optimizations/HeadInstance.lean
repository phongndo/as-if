import AsIf.Optimizations.HeadPeel

/-!
The cost of a policy for a particular box depends on where the upper
endpoints fall relative to both endpoints of the lower leader. Write p
for the number above its upper endpoint and q for the number strictly
between the two, using the same tie rule throughout.
-/

namespace AsIf.Head.Box.Index

variable {l u s : Scores} {n h k w p q : Nat} {seen : List Nat}

def delta (q : Nat) := if q = 0 then 0 else excess q

/-- A survey with an initial segment of compulsory queries. Each branch
conditions on exactly one observed value. In particular, a score search
on the early exit must use the updated intervals. -/
def adapt (back : Bool) (n h : Nat) (l u : Scores) : Nat → Tree
  | 0 => Survey.scan l u n h (order h h (rivals l u n h) back)
  | p+1 =>
    let k := best u n
    .probe k fun a =>
      let left := put l k a
      let right := put u k a
      if wins a k (l h) h then search n left right n
      else adapt back n h left right p

private theorem no_higher (hu : Top u n k) (hh : h < n)
    (empty : (above u n h).length = 0) : k = h := by
  have lead := hu.2 h hh
  apply Classical.byContradiction
  intro ne
  have inc : k ∈ above u n h :=
    mem_rivals.mpr ⟨hu.1, ne, by unfold Leads wins at *; omega⟩
  have := List.length_pos_of_mem inc
  omega

theorem adapt_correct (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (size : (above u n h).length = p) (back : Bool) :
    ((adapt back n h l u p).run s).1.1 = w := by
  have hn := Nat.zero_lt_of_lt hw.1
  induction p generalizing l u with
  | zero =>
    rw [adapt]
    apply Survey.scan_eq hs hw hh.1
    · intro i mem
      refine (mem_rivals.mp (show i ∈ rivals l u n h from ?_)).1
      cases back <;> simpa [order] using mem
    · cases back <;> simpa [order] using winner_mem hs hw hh.1
  | succ p ih =>
    let k := best u n
    have hk : Top u n k := best_top u hn
    have mem : k ∈ above u n h := top_above hk hh.1 (by omega)
    have ne := (mem_rivals.mp mem).2.1
    simp only [adapt, Tree.run]
    split
    · exact (search_sound _ _ hn _ (after_probe hs k)).1.unique hw
    · rename_i weak
      change ¬wins (s k) k (l h) h at weak
      have bound := hs h hh.1
      have drop := delete_rival (a := s k) mem (by unfold wins at *; omega)
      apply ih (after_probe hs k) (same_leader hh ne weak)
      unfold above at size ⊢
      omega

/-- The surveys together can overspend only if the certificate includes
the winner and already pays for at least p other rows. -/
def SurveyBound (s : Scores) (n h : Nat) (l u : Scores) (p q : Nat)
    (seen : List Nat) (w : Nat) : Prop :=
  let a := (adapt false n h l u p).cost s
  let b := (adapt true n h l u p).cost s
  (a ≤ seen.length ∧ b ≤ seen.length) ∨
    (w ∈ seen ∧ p+1 ≤ seen.length ∧ a ≤ seen.length + q ∧
      a+b ≤ 2 * seen.length + delta q)

private theorem base (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (size : (above u n h).length = 0) (len : (rivals l u n h).length = q)
    (cert : IndexCertificate l u s n seen w) : SurveyBound s n h l u 0 q seen w := by
  have key := no_higher (best_top u (Nat.zero_lt_of_lt hh.1)) hh.1 size
  unfold SurveyBound
  dsimp only [adapt]
  by_cases empty : q = 0
  · have nil := List.length_eq_zero_iff.mp (len.trans empty)
    left
    simp [order, nil, Survey.scan]
  by_cases hit : w ∈ seen
  · right
    have pos := List.length_pos_of_mem hit
    refine ⟨hit, pos, ?_, ?_⟩
    · have one := Survey.scan_cost (s := s) l u n h (rivals l u n h)
      simp [order, len] at one ⊢
      omega
    rw [delta, ite_eq_right empty]
    by_cases one : seen = [w]
    · subst seen
      have b := survey_pair hs hw cert hh (rivals l u n h)
      rw [key, len] at b
      dsimp only at b
      simp only [List.length_singleton]
      omega
    have two : 2 ≤ seen.length := by
      cases seen with
      | nil => contradiction
      | cons i tail =>
        cases tail with
        | nil => simp_all
        | cons => simp
    have bound (back : Bool) := Survey.scan_cost (s := s) l u n h
      (order h h (rivals l u n h) back)
    have a := bound false
    have b := bound true
    simp [order, len, excess] at a b ⊢
    omega
  · obtain ⟨_, sub, weak⟩ := omitted hs hw hh cert hit
    have le := (rivals_nodup ..).length_le_of_subset sub
    left
    simp only [order, ↓reduceIte, Bool.false_eq_true]
    rw [Survey.all_weak weak, Survey.all_weak (fun j mem => weak j (List.mem_reverse.mp mem)),
      List.length_reverse]
    omega

theorem adapt_cost (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (size : (above u n h).length = p) (len : (rivals l u n h).length = p+q)
    (cert : IndexCertificate l u s n seen w) : SurveyBound s n h l u p q seen w := by
  have hn := Nat.zero_lt_of_lt hw.1
  induction p generalizing l u seen with
  | zero => exact base hs hw hh size (by simpa using len) cert
  | succ p ih =>
    let k := best u n
    have hk : Top u n k := best_top u hn
    have mem : k ∈ above u n h := top_above hk hh.1 (by omega)
    have ne := (mem_rivals.mp mem).2.1
    have forced := compulsory hs hw hh hk ne cert
    have short := residual hs hw hk.1 cert
    have fewer := List.length_erase_of_mem forced
    have pos := List.length_pos_of_mem forced
    have box := after_probe hs k
    by_cases strong : wins (s k) k (l h) h
    · have best' := new_leader hh hk.1 strong
      have bound := fixed_leader box hw best' (by simp [put]) short
      left
      simp only [adapt, Tree.cost_probe, show best u n = k from rfl, ite_eq_left strong]
      omega
    · have bound := hs h hh.1
      have x := delete_rival (a := s k) mem (by unfold wins at *; omega)
      have y := delete_rival (above_subset (valid hs) hh.1 mem) strong
      unfold above at size
      have old := ih (l := put l k (s k)) (u := put u k (s k)) box (same_leader hh ne strong) (seen := seen.erase k)
        (by unfold above; omega) (by omega) short
      unfold SurveyBound at old ⊢
      simp only [adapt, Tree.cost_probe, show best u n = k from rfl, ite_eq_right strong]
      dsimp only at old
      rcases old with cheap | ⟨hit, past, first, cost⟩
      · left; omega
      · exact .inr ⟨List.erase_subset hit, by omega, by omega, by omega⟩

/-- The two parameters of a box. -/
def splitCounts (l u : Scores) (n : Nat) : Nat × Nat :=
  let p := (above u n (best l n)).length
  (p, count l u n - p)

def mix (l u : Scores) (n x y : Nat) : Mixture :=
  let p := (splitCounts l u n).1
  let h := best l n
  [(x, search n l u n), (y, adapt false n h l u p), (y, adapt true n h l u p)]

theorem shape (hs : Inside l u s n) (hh : Top l n h)
    (params : splitCounts l u n = (p,q)) :
    (above u n h).length = p ∧ (rivals l u n h).length = p+q := by
  have best_eq := (best_top l (Nat.zero_lt_of_lt hh.1)).unique hh
  have le := (rivals_nodup ..).length_le_of_subset (above_subset (valid hs) hh.1)
  simp only [splitCounts, count, best_eq, Prod.mk.injEq] at params
  unfold above at *
  omega

theorem mix_sound (l u : Scores) (hn : 0 < n) (x y : Nat) : Sound l u n (mix l u n x y) := by
  intro entry mem s hs
  have hw := best_top s hn
  have good (back : Bool) : Top s n
      ((adapt back n (best l n) l u (above u n (best l n)).length).run s).1.1 := by
    rw [adapt_correct hs hw (best_top l hn) rfl]
    exact hw
  simp only [mix, splitCounts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact (search_sound l u hn s hs).1
  · exact good false
  · exact good true

theorem mix_mass (l u : Scores) (n x y : Nat) : mass (mix l u n x y) = x+2*y := by
  simp [mix, mass, Nat.two_mul]

/-- On a given certificate there are only two ways to overspend.
The score search can ask for the omitted winner. Otherwise only the
surveys can overspend, with separate single and combined bounds. -/
theorem costs (hs : Inside l u s n) (hw : Top s n w)
    (params : splitCounts l u n = (p,q)) (cert : IndexCertificate l u s n seen w) :
    let a := (search n l u n).cost s
    let d := (adapt false n (best l n) l u p).cost s
    let e := (adapt true n (best l n) l u p).cost s
    let k := seen.length
    (a ≤ k ∧ d ≤ k ∧ e ≤ k) ∨
      (p+q ≤ k ∧ a ≤ k+1 ∧ d ≤ k ∧ e ≤ k) ∨
      (p+1 ≤ k ∧ a ≤ k ∧ d ≤ k+q ∧ d+e ≤ 2*k+delta q) := by
  have hn := Nat.zero_lt_of_lt hw.1
  have hh := best_top l hn
  obtain ⟨size, len⟩ := shape hs hh params
  have surveys := adapt_cost hs hw hh size len cert
  unfold SurveyBound at surveys
  dsimp only at surveys ⊢
  by_cases hit : w ∈ seen
  · have sub : w :: seen ⊆ seen := List.cons_subset.mpr ⟨hit, List.Subset.refl _⟩
    have cheap : (search n l u n).cost s ≤ seen.length :=
      (optimal hs hn (search_sound l u hn)).1.length_le_of_subset
        ((index_bound hs hw cert).1.trans sub)
    rcases surveys with small | ⟨_, past, extra⟩
    · exact .inl ⟨cheap, small⟩
    · exact .inr (.inr ⟨past, cheap, extra⟩)
  · have full := (omitted hs hw hh cert hit).2.1
    have lower := (rivals_nodup ..).length_le_of_subset full
    rw [len] at lower
    exact .inr (.inl ⟨lower, (index_bound hs hw cert).2,
      surveys.resolve_right (fun z => hit z.1)⟩)

/-- All excess work is confined to one of two cases. The two thresholds
are exactly the certificate lengths that appear in the lower bound. -/
theorem charges (hs : Inside l u s n) (hw : Top s n w)
    (params : splitCounts l u n = (p,q)) (cert : IndexCertificate l u s n seen w)
    (x y : Nat) :
    let base := (x+2*y) * seen.length
    let cost := work s (mix l u n x y)
    cost ≤ base ∨
      (p+q ≤ seen.length ∧ cost ≤ base + x) ∨
      (p+1 ≤ seen.length ∧ cost ≤ base + y * delta q) := by
  dsimp only
  rw [mix, params]
  simp only [work, Nat.add_zero]
  rw [← Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 2 y]
  rcases costs hs hw params cert with
    ⟨a, d, e⟩ | ⟨lower, a, d, e⟩ | ⟨past, a, _, extra⟩
  · left
    exact Nat.add_le_add (Nat.mul_le_mul_left x a) (Nat.mul_le_mul_left y (by omega))
  · right; left
    refine ⟨lower, ?_⟩
    have bound := Nat.add_le_add (Nat.mul_le_mul_left x a) (Nat.mul_le_mul_left y (Nat.add_le_add d e))
    rw [Nat.mul_add x, Nat.mul_one] at bound
    rw [Nat.two_mul]
    omega
  · right; right
    refine ⟨past, ?_⟩
    rw [Nat.add_assoc, ← Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left x a) (Nat.mul_le_mul_left y extra)

/-- A nondecreasing allowance in units of 1/b probes. This includes
relative and additive error as well as arbitrary nondecreasing tables. -/
def Increasing (f : Nat → Nat) := ∀ ⦃j k⦄, j ≤ k → f j ≤ f k

def WithinBudget (l u : Scores) (n b : Nat) (f : Nat → Nat) (ps : Mixture) :=
  ∀ s seen w, Inside l u s n → Top s n w → IndexCertificate l u s n seen w →
    b * work s ps ≤ mass ps * (b * seen.length + f seen.length)

def Feasible (l u : Scores) (n b : Nat) (f : Nat → Nat) :=
  ∃ ps, Sound l u n ps ∧ 0 < mass ps ∧ WithinBudget l u n b f ps

/-- Balance the two kinds of excess. Zero middle rows require only a
survey, even with an allowance of zero for every certificate size. -/
def balance (l u : Scores) (n : Nat) (f : Nat → Nat) :=
  let (p,q) := splitCounts l u n
  mix l u n (delta q * f (p+q)) (if q = 0 then 1 else f (p+1))

def capacity (p q : Nat) (f : Nat → Nat) := delta q * f (p+q) + 2 * f (p+1)

theorem balance_mass {f : Nat → Nat} (params : splitCounts l u n = (p,q)) (pos : 0 < q) :
    mass (balance l u n f) = capacity p q f := by
  rw [balance, params]
  simp [mix_mass, capacity, Nat.ne_of_gt pos]

theorem charge_bound {b m d x k a : Nat} {f : Nat → Nat} (inc : Increasing f)
    (room : b*d ≤ m) (cost : a ≤ m*k+d*f x) (past : x ≤ k) :
    b*a ≤ m * (b*k+f k) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ cost)
  rw [Nat.mul_add b, Nat.mul_add m, Nat.mul_left_comm b m, ← Nat.mul_assoc b d]
  exact Nat.add_le_add_left (Nat.mul_le_mul room (inc past)) _

theorem balance_upper {b : Nat} {f : Nat → Nat} (hn : 0 < n) (den : 0 < b)
    (params : splitCounts l u n = (p,q)) (inc : Increasing f) (room : b * delta q ≤ capacity p q f) :
    Sound l u n (balance l u n f) ∧ 0 < mass (balance l u n f) ∧
      WithinBudget l u n b f (balance l u n f) := by
  let x := delta q * f (p+q)
  let y := if q = 0 then 1 else f (p+1)
  have enough : b * delta q ≤ x+2*y ∧ 0 < x+2*y := by
    by_cases empty : q = 0
    · simp [x, y, delta, empty]
    · have pos : 0 < delta q := by rw [delta, ite_eq_right empty]; unfold excess; omega
      simp only [x, y, ite_eq_right empty]
      exact ⟨room, Nat.lt_of_lt_of_le (Nat.mul_pos den pos) room⟩
  rw [balance, params]
  change Sound l u n (mix l u n x y) ∧ 0 < mass (mix l u n x y) ∧ _
  rw [mix_mass]
  refine ⟨mix_sound l u hn x y, enough.2, ?_⟩
  intro s seen w hs hw cert
  change b * work s (mix l u n x y) ≤ mass (mix l u n x y) * _
  rw [mix_mass]
  rcases charges hs hw params cert x y with cheap | ⟨past, low⟩ | ⟨past, high⟩
  · apply Nat.le_trans (Nat.mul_le_mul_left _ cheap)
    rw [Nat.mul_left_comm, Nat.mul_add]
    exact Nat.le_add_right _ _
  · exact charge_bound inc enough.1 low past
  · have eq : y * delta q = delta q * f (p+1) := by
      by_cases empty : q = 0
      · simp [delta, empty]
      · simp [y, empty, Nat.mul_comm]
    rw [eq] at high
    exact charge_bound inc enough.1 high past

end AsIf.Head.Box.Index
