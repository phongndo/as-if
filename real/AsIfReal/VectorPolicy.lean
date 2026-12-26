import AsIf.RISCV.VectorLength
import AsIf.Semantics.Verification

/-!
# Identifying a deterministic vector-length policy

Each request n costs one query and reports the active length. One hidden
capacity in {4, 8, 16} and one function of n persist throughout the run.
The observation is this entire function, including unqueried requests.
The legal family applies the RVV constraints independently at each n.
The smaller configured family promises one of two uniform selection rules.

Both families allow a request at 17 to identify the capacity. More
generally we characterize the exact budget with any prescribed first
request. The budgets assume no other access to the capacity and make
no claim about which policies hardware implements.
-/

namespace AsIfReal.VectorPolicy

open AsIf.Observation AsIf.RISCV.VectorLength

abbrev VL := Nat → Nat
abbrev Family := Nat → VL → Prop

def Capacity (m : Nat) := m = 4 ∨ m = 8 ∨ m = 16

def maximal (m n : Nat) := min n m

def balanced (m n : Nat) :=
  if m < n ∧ n < 2*m then (n+1)/2 else maximal m n

def Configured (m : Nat) (f : VL) := f = maximal m ∨ f = balanced m

def Legal (m : Nat) (f : VL) := ∀ n, Allowed n m (f n)

structure Policy (P : Family) where
  m : Nat
  vl : VL
  cap : Capacity m
  valid : P m vl

variable {m n : Nat} {f : VL} {P : Family}

theorem configured_legal (hm : Capacity m) (hf : Configured m f) : Legal m f := by
  have pos : 0 < m := by unfold Capacity at hm; omega
  rcases hf with rfl | rfl
  · exact fun q => max_allowed q pos
  · intro q
    unfold balanced
    split
    · unfold Allowed
      omega
    · exact max_allowed q pos

/-- The last request below 2m is already forced to return m. -/
def band (m : Nat) := List.range' (m+1) (m-2)

theorem mem_band : n ∈ band m ↔ m < n ∧ n+2 ≤ 2*m := by
  rw [band, List.mem_range'_1]
  omega

private theorem start (hm : Capacity m) : m+1 ∈ band m := by
  rw [mem_band]
  unfold Capacity at hm
  omega

private theorem different (h : n ∈ band m) : maximal m n ≠ balanced m n := by
  rw [mem_band] at h
  unfold balanced maximal
  rw [ite_eq_left (by omega)]
  omega

private theorem forced {k l : Nat} (off : n ∉ band m)
    (a : Allowed n m k) (b : Allowed n m l) : k = l := by
  rw [mem_band] at off
  unfold Allowed at a b
  omega

/-- Exactly the requests at which the two configured rules disagree
admit more than one legal active length. -/
theorem ambiguous_iff (hm : Capacity m) :
    (∃ k l, Allowed n m k ∧ Allowed n m l ∧ k ≠ l) ↔ n ∈ band m := by
  constructor
  · rintro ⟨_,_,a,b,ne⟩
    exact Classical.byContradiction fun off => ne (forced off a b)
  · exact fun hit => ⟨_,_,configured_legal hm (.inl rfl) n,
      configured_legal hm (.inr rfl) n,different hit⟩

/-- At a request in the true capacity's band, a larger capacity returns
the whole request and a smaller one cannot reach its lower bound. -/
private theorem recognize {p k : Nat} (hm : Capacity m) (hp : Capacity p)
    (hit : n ∈ band m) (a : Allowed n m k) (b : Allowed n p k) : p = m := by
  have gap : p = m ∨ 2*p ≤ m ∨ 2*m ≤ p := by unfold Capacity at hm hp; omega
  rw [mem_band] at hit
  unfold Allowed at a b
  omega

/-- A list of requests certifies this one target against its whole family. -/
def Certifies (x : Policy P) (qs : List Nat) :=
  Forces (fun y : Policy P => ∀ n ∈ qs, y.vl n = x.vl n) Policy.vl x.vl

/-- For the configured family any single hit distinguishes both the
capacity and the rule. Without a hit the opposite rule still fits. -/
theorem configured_certificate (x : Policy Configured) (qs : List Nat) :
    Certifies x qs ↔ ∃ n ∈ qs, n ∈ band x.m := by
  have hx := configured_legal x.cap x.valid
  constructor
  · intro ok
    apply Classical.byContradiction
    intro none
    have lock (g : VL) (hg : Configured x.m g) : g = x.vl :=
      ok ⟨x.m, g, x.cap, hg⟩ fun q hq => forced (fun hit => none ⟨q,hq,hit⟩)
        (configured_legal x.cap hg q) (hx q)
    exact different (start x.cap) (congrFun
      ((lock _ (.inl rfl)).trans (lock _ (.inr rfl)).symm) _)
  · rintro ⟨q,hq,hit⟩ y same
    have eq := same q hq
    have hy := configured_legal y.cap y.valid q
    rw [eq] at hy
    have rules := y.valid
    rw [recognize x.cap y.cap hit (hx q) hy] at rules
    rcases rules with a | a <;> rcases x.valid with b | b <;> rw [a,b] at eq ⊢
    · exact False.elim (different hit eq)
    · exact False.elim (different hit eq.symm)

/-- For arbitrary legal choices, every ambiguous request is necessary.
Replacing only its reply by either endpoint preserves legality. -/
theorem legal_certificate (x : Policy Legal) (qs : List Nat) :
    Certifies x qs ↔ band x.m ⊆ qs := by
  constructor
  · intro ok q hit
    apply Classical.byContradiction
    intro missing
    have lock (g : VL) (hg : Configured x.m g) : g q = x.vl q := by
      let edit := fun i => if i = q then g i else x.vl i
      have valid : Legal x.m edit := by
        intro i
        unfold edit
        split
        · exact configured_legal x.cap hg i
        · exact x.valid i
      have eq : edit = x.vl := ok ⟨x.m, edit, x.cap, valid⟩
        fun i hi => ite_eq_right (show i ≠ q from fun e => missing (e ▸ hi))
      simpa [edit] using congrFun eq q
    exact different hit ((lock _ (.inl rfl)).trans (lock _ (.inr rfl)).symm)
  · intro sub y same
    have hy := y.valid (x.m+1)
    rw [same _ (sub (start x.cap))] at hy
    have legal := y.valid
    rw [recognize x.cap y.cap (start x.cap) (x.valid _) hy] at legal
    funext q
    by_cases hit : q ∈ band x.m
    · exact same q (sub hit)
    · exact forced hit (legal q) (x.valid q)

/-! ## Checking a named configuration

Identifying a hidden rule and checking agreement with one known rule
are different tasks. For the latter, use the same comparison theorem
as the reduction tables and the buffering schedules. A "yes" path
must exclude every allowed competitor differing anywhere.
-/

def Verifies (x : Policy P) (d : Nat) :=
  ∃ t, Verification.Checks Policy.vl (fun _ => True) Policy.vl x t ∧
    ∀ y : Policy P, (Verification.path Policy.vl t y).length ≤ d

private theorem verify_iff (x : Policy P) (d : Nat) :
    Verifies x d ↔ ∃ qs, qs.length ≤ d ∧ Certifies x qs := by
  simpa only [Verifies, Certifies, Verification.agrees, Forces, true_and, forall_const]
    using Verification.checks_iff (Policy.vl (P := P)) (fun _ => True)
      Policy.vl (x := x) trivial (fun _ _ h => h) d

theorem configured_verify (x : Policy Configured) (d : Nat) :
    Verifies x d ↔ 1 ≤ d := by
  rw [verify_iff]
  constructor
  · rintro ⟨qs,cost,ok⟩
    obtain ⟨n,mem,_⟩ := (configured_certificate x qs).mp ok
    exact Nat.le_trans (List.length_pos_of_mem mem) cost
  · exact fun cost => ⟨[x.m+1],cost,(configured_certificate x _).mpr
      ⟨_,List.mem_cons_self ..,start x.cap⟩⟩

theorem legal_verify (x : Policy Legal) (d : Nat) :
    Verifies x d ↔ x.m - 2 ≤ d := by
  rw [verify_iff]
  have size : (band x.m).length = x.m - 2 := List.length_range'
  rw [← size]
  constructor
  · rintro ⟨qs,cost,ok⟩
    exact Nat.le_trans ((List.nodup_range' _).length_le_of_subset
      ((legal_certificate x qs).mp ok)) cost
  · exact fun cost => ⟨_,cost,(legal_certificate x _).mpr (List.Subset.refl _)⟩

/-- Without a promise on the implementation, exact equality on the
first n requests costs all n replies. A responder can differ at just
one omitted position. No tester of a fixed finite depth covers every
natural request. -/
theorem unrestricted_verify (x : VL) (n d : Nat) :
    (∃ t, Verification.Checks (fun f : VL => f) (fun _ => True)
        (fun f => (List.range n).map f) x t ∧
      ∀ y, (Verification.path (fun f : VL => f) t y).length ≤ d) ↔ n ≤ d := by
  constructor
  · rintro ⟨t,ok,cost⟩
    have must : List.range n ⊆ Verification.path (fun f : VL => f) t x := by
      intro i hi
      apply Classical.byContradiction
      intro missing
      let bad := fun j => if j = i then x j + 1 else x j
      have same := Verification.certificate _ ok trivial bad
        ⟨trivial,fun j mem => ite_eq_right (show j ≠ i from fun eq => missing (eq ▸ mem))⟩
      have impossible := List.map_inj_left.mp same i hi
      simp [bad] at impossible
    simpa using Nat.le_trans (List.nodup_range.length_le_of_subset must) (cost x)
  · intro enough
    refine ⟨Verification.compare (fun f : VL => f) x (List.range n),?_,?_⟩
    · intro y _
      rw [Verification.compare_iff, List.map_inj_left]
      rfl
    · intro y
      exact Nat.le_trans (Verification.compare_cost _ _ _ _) (by simpa using enough)

def Fixed (P : Family) (qs : List Nat) :=
  Sufficient (fun x : Policy P => qs.map x.vl) Policy.vl

private theorem fixed_iff {qs : List Nat} :
    Fixed P qs ↔ ∀ x : Policy P, Certifies x qs := by
  simp only [Fixed, Certifies, Sufficient, Forces, List.map_inj_left]

theorem configured_fixed_iff (qs : List Nat) :
    Fixed Configured qs ↔ ∀ m, Capacity m → ∃ n ∈ qs, n ∈ band m := by
  rw [fixed_iff]
  simp only [configured_certificate]
  exact ⟨fun h m hm => h ⟨m, maximal m, hm, .inl rfl⟩, fun h x => h x.m x.cap⟩

theorem configured_requests : Fixed Configured [5,9,17] := by
  apply (configured_fixed_iff _).mpr
  intro m cap
  exact ⟨m+1, by rcases cap with rfl | rfl | rfl <;> decide, start cap⟩

theorem configured_fixed (d : Nat) :
    (∃ qs, Fixed Configured qs ∧ qs.length ≤ d) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨qs,ok,bound⟩
    rw [configured_fixed_iff] at ok
    obtain ⟨a,ha,ma⟩ := ok 4 (.inl rfl)
    obtain ⟨b,hb,mb⟩ := ok 8 (.inr (.inl rfl))
    obtain ⟨c,hc,mc⟩ := ok 16 (.inr (.inr rfl))
    rw [mem_band] at ma mb mc
    have nd : [a,b,c].Nodup := by simp; omega
    exact Nat.le_trans (nd.length_le_of_subset (by simp [List.cons_subset,ha,hb,hc])) bound
  · exact fun bound => ⟨_,configured_requests,bound⟩

private def top (m : Nat) (hm : Capacity m) : Policy Legal :=
  ⟨m, maximal m, hm, configured_legal hm (.inl rfl)⟩

def allRequests := band 4 ++ band 8 ++ band 16

theorem legal_fixed_iff (qs : List Nat) : Fixed Legal qs ↔ allRequests ⊆ qs := by
  rw [fixed_iff]
  simp only [legal_certificate, allRequests, List.append_subset]
  constructor
  · intro h
    exact ⟨⟨h (top 4 (.inl rfl)), h (top 8 (.inr (.inl rfl)))⟩, h (top 16 (.inr (.inr rfl)))⟩
  · rintro ⟨⟨a,b⟩,c⟩ x
    rcases x.cap with hm | hm | hm <;> rw [hm] <;> assumption

theorem legal_fixed (d : Nat) :
    (∃ qs, Fixed Legal qs ∧ qs.length ≤ d) ↔ 22 ≤ d := by
  have nd : allRequests.Nodup := by decide +kernel
  exact ⟨fun ⟨_,ok,bound⟩ => Nat.le_trans
    (nd.length_le_of_subset ((legal_fixed_iff _).mp ok)) bound,
    fun h => ⟨allRequests, (legal_fixed_iff _).mpr (List.Subset.refl _), h⟩⟩

/-! ## Adaptive identification

The protocol can branch on every reply and may use arbitrary leaf labels.
Only the requests on the actual path are charged, including repeated ones.
-/

abbrev Tree (Y : Type) := Protocol Unit Nat Nat Y

variable {Y : Type} {t : Tree Y}

def answer (t : Tree Y) (f : VL) :=
  Protocol.run (fun _ q g => g q) (fun _ => f) t

def path (t : Tree Y) (f : VL) :=
  (Protocol.trace () (fun _ q g => g q) (fun _ => f) t).map Prod.fst

def Identifies (P : Family) (t : Tree Y) :=
  Sufficient (fun x : Policy P => answer t x.vl) Policy.vl

def Adaptive (P : Family) (d : Nat) :=
  ∃ (Y : Type) (t : Tree Y), Identifies P t ∧ ∀ x : Policy P, (path t x.vl).length ≤ d

private theorem follow (t : Tree Y) (f g : VL)
    (same : ∀ q ∈ path t f, g q = f q) : answer t g = answer t f := by
  induction t with
  | done => rfl
  | ask u q next ih =>
    cases u
    have eq := same q (List.mem_cons_self ..)
    change answer (next (g q)) g = answer (next (f q)) f
    rw [eq]
    exact ih _ fun i hi => same i (List.mem_cons_of_mem _ hi)

theorem path_certificate (ok : Identifies P t) (x : Policy P) :
    Certifies x (path t x.vl) :=
  fun y same => ok x y (follow t x.vl y.vl same)

/-! Any request above eight identifies the capacity. Replies at capacities
4, 8 and 16 lie in {4}, 5–8 and 9–16 respectively. The second stage asks
only the remaining questions of the selected list. -/

private def inferCapacity (r : Nat) := if r ≤ 4 then 4 else if r ≤ 8 then 8 else 16

private theorem infer_correct (large : 8 < n) (hm : Capacity m) (hf : Legal m f) :
    inferCapacity (f n) = m := by
  have h := hf n
  unfold Allowed at h
  unfold Capacity at hm
  unfold inferCapacity
  split
  · omega
  · split <;> omega

private def collect : List Nat → (List Nat → List Nat) → Tree (List Nat)
  | [], done => .done (done [])
  | q :: qs, done => .ask () q fun r => collect qs (fun rs => done (r :: rs))

private theorem collect_spec (qs : List Nat) (done : List Nat → List Nat) (f : VL) :
    answer (collect qs done) f = done (qs.map f) ∧ path (collect qs done) f = qs := by
  induction qs generalizing done with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨a,b⟩ := ih (fun rs => done (f q :: rs))
    exact ⟨a, congrArg (List.cons q) b⟩

private def survey (n : Nat) (menu : Nat → List Nat) : Tree (List Nat) :=
  .ask () n fun r => collect ((menu (inferCapacity r)).erase n) (r :: ·)

private theorem survey_spec (large : 8 < n) (menu : Nat → List Nat)
    (hm : Capacity m) (hf : Legal m f) :
    let qs := n :: (menu m).erase n
    answer (survey n menu) f = qs.map f ∧ path (survey n menu) f = qs := by
  rw [← infer_correct large hm hf]
  have spec := collect_spec ((menu (inferCapacity (f n))).erase n) (f n :: ·) f
  exact ⟨spec.1, congrArg (List.cons n) spec.2⟩

private theorem survey_correct (large : 8 < n) (menu : Nat → List Nat)
    (valid : ∀ x : Policy P, Legal x.m x.vl)
    (ok : ∀ x : Policy P, Certifies x (menu x.m)) :
    Identifies P (survey n menu) := by
  intro x y same
  change answer (survey n menu) y.vl = answer (survey n menu) x.vl at same
  rw [(survey_spec large menu x.cap (valid x)).1, (survey_spec large menu y.cap (valid y)).1]
    at same
  have eq : y.vl n = x.vl n := (List.cons.inj same).1
  have cap := infer_correct large y.cap (valid y)
  rw [eq, infer_correct large x.cap (valid x)] at cap
  rw [← cap] at same
  apply ok x y
  intro q hit
  apply List.map_inj_left.mp same
  by_cases h : q = n
  · exact List.mem_cons.mpr (.inl h)
  · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h).mpr hit)

private theorem configured_survey (large : 8 < n) :
    Identifies Configured (survey n (fun m => [m+1])) :=
  survey_correct large _ (fun x => configured_legal x.cap x.valid) fun x =>
    (configured_certificate x _).mpr ⟨_, List.mem_cons_self .., start x.cap⟩

private theorem legal_survey (large : 8 < n) : Identifies Legal (survey n band) :=
  survey_correct large _ (fun x => x.valid) fun x =>
    (legal_certificate x _).mpr (List.Subset.refl _)

def configuredPlan := survey 17 (fun m => [m+1])
def legalPlan := survey 17 band

theorem configured_plan : Identifies Configured configuredPlan := configured_survey (by decide)

theorem legal_plan : Identifies Legal legalPlan := legal_survey (by decide)

theorem configured_path (x : Policy Configured) :
    path configuredPlan x.vl = 17 :: [x.m+1].erase 17 :=
  (survey_spec (n := 17) (by decide) _ x.cap (configured_legal x.cap x.valid)).2

theorem legal_path (x : Policy Legal) :
    path legalPlan x.vl = 17 :: (band x.m).erase 17 :=
  (survey_spec (n := 17) (by decide) _ x.cap x.valid).2

/-- At capacity 16 the first request replaces one member of the band.
At capacities 4 and 8 it costs one extra query beyond the band. -/
theorem legal_cost (x : Policy Legal) :
    (path legalPlan x.vl).length = min (x.m - 1) 14 := by
  rw [legal_path]
  rcases x.cap with hm | hm | hm <;> rw [hm] <;> decide

/-! ## Lower bounds on actual paths -/

/-- Zero is a sentinel for a protocol asking no questions. -/
def first : Tree Y → Nat
  | .done _ => 0
  | .ask _ q _ => q

private theorem extra {qs : List Nat} (hit : n ∈ qs) (unique : qs.Nodup)
    (sub : qs ⊆ path t f) (miss : first t ∉ qs) : qs.length + 1 ≤ (path t f).length := by
  have seen : first t ∈ path t f := by
    have live := sub hit
    cases t with
    | done => exact False.elim (List.not_mem_nil live)
    | ask u _ _ => cases u; exact List.mem_cons_self ..
  exact (List.nodup_cons.mpr ⟨miss,unique⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨seen,sub⟩)

private theorem only_hit {s : List Nat} (short : (path t f).length ≤ 1)
    (hit : ∃ q ∈ path t f, q ∈ s) : first t ∈ s := by
  obtain ⟨q,seen,member⟩ := hit
  apply Classical.byContradiction
  intro miss
  have sub : [q] ⊆ path t f := List.cons_subset.mpr ⟨seen,List.nil_subset _⟩
  have off : first t ∉ [q] := fun h => miss ((List.mem_singleton.mp h).symm ▸ member)
  have two : 2 ≤ (path t f).length := extra (List.mem_cons_self ..) (by simp) sub off
  omega

private theorem separate {q : Nat} (a : q ∈ band 8) (b : q ∈ band 16) : False := by
  rw [mem_band] at a b
  omega

theorem configured_adaptive (d : Nat) : Adaptive Configured d ↔ 2 ≤ d := by
  constructor
  · rintro ⟨Y,t,ok,bound⟩
    apply Nat.le_of_not_gt
    intro small
    have hit (m : Nat) (hm : Capacity m) : first t ∈ band m := by
      let x : Policy Configured := ⟨m, maximal m, hm, .inl rfl⟩
      exact only_hit (Nat.le_trans (bound x) (by omega))
        ((configured_certificate x _).mp (path_certificate ok x))
    exact separate (hit 8 (.inr (.inl rfl))) (hit 16 (.inr (.inr rfl)))
  · intro h
    refine ⟨_, configuredPlan, configured_plan, fun x => Nat.le_trans ?_ h⟩
    rw [configured_path]
    rcases x.cap with hm | hm | hm <;> rw [hm] <;> decide

theorem legal_mandatory (ok : Identifies Legal t) (x : Policy Legal) :
    band x.m ⊆ path t x.vl :=
  (legal_certificate x _).mp (path_certificate ok x)

theorem legal_adaptive (d : Nat) : Adaptive Legal d ↔ 14 ≤ d := by
  constructor
  · rintro ⟨Y,t,ok,bound⟩
    let x := top 16 (.inr (.inr rfl))
    have nd : (band x.m).Nodup := List.nodup_range' _
    exact Nat.le_trans (nd.length_le_of_subset (legal_mandatory ok x)) (bound x)
  · intro h
    refine ⟨_, legalPlan, legal_plan, fun x => Nat.le_trans ?_ h⟩
    rw [legal_cost]
    exact Nat.min_le_right _ _

/-- A worst-case optimal protocol cannot spend its first request outside
17 through 30. Capacity 16 already needs every one of those requests. -/
theorem legal_first (ok : Identifies Legal t)
    (bound : ∀ x : Policy Legal, (path t x.vl).length ≤ 14) : first t ∈ band 16 := by
  apply Classical.byContradiction
  intro miss
  let x := top 16 (.inr (.inr rfl))
  have paid := extra (start x.cap) (List.nodup_range' _) (legal_mandatory ok x) miss
  exact absurd (show 15 ≤ 14 from Nat.le_trans paid (bound x)) (by decide)

/-- Among all protocols meeting the sharp worst-case bound, the plan
is pointwise optimal. It spends 3, 7 and 14 requests respectively. -/
theorem legal_optimal (ok : Identifies Legal t)
    (bound : ∀ x : Policy Legal, (path t x.vl).length ≤ 14) (x : Policy Legal) :
    (path legalPlan x.vl).length ≤ (path t x.vl).length := by
  rw [legal_path]
  have must := legal_mandatory ok x
  have nd : (band x.m).Nodup := List.nodup_range' _
  by_cases big : x.m = 16
  · have paid := nd.length_le_of_subset must
    rw [big] at paid ⊢
    exact paid
  · have miss : first t ∉ band x.m := by
      have hit := legal_first ok bound
      have cap := x.cap
      unfold Capacity at cap
      rw [mem_band] at hit ⊢
      omega
    exact Nat.le_trans (Nat.succ_le_succ (List.length_erase_le ..))
      (extra (start x.cap) nd must miss)

/-! ## Prescribing the first request

Every request costs at most one extra query over the optimal budget,
since the protocol can always ignore the first reply and start over.
It remains to characterize which requests incur that penalty.
-/

def Starting (P : Family) (n d : Nat) :=
  ∃ (Y : Type) (k : Nat → Tree Y), Identifies P (.ask () n k) ∧
    ∀ x : Policy P, (path (.ask () n k) x.vl).length ≤ d

private theorem first_budget {best d : Nat}
    (sharp : ∀ b, Adaptive P b ↔ best ≤ b) :
    Starting P n d ↔ (d = best ∧ Starting P n best) ∨ best < d := by
  constructor
  · rintro ⟨Y,k,ok,bound⟩
    have le := (sharp d).mp ⟨Y,.ask () n k,ok,bound⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact .inl ⟨rfl, Y,k,ok,bound⟩
    · exact .inr lt
  · rintro (⟨rfl,ok⟩ | lt)
    · exact ok
    · obtain ⟨Y,t,ok,bound⟩ := (sharp best).mpr (Nat.le_refl _)
      exact ⟨Y, fun _ => t, ok, fun x => Nat.le_trans (Nat.succ_le_succ (bound x)) lt⟩

/-- Up to eight, capacities 8 and 16 give the same first reply.
One remaining request cannot hit both of their bands. -/
theorem configured_first (n : Nat) : Starting Configured n 2 ↔ 8 < n := by
  constructor
  · rintro ⟨Y,k,ok,bound⟩
    apply Nat.lt_of_not_ge
    intro small
    have hit (m : Nat) (hm : Capacity m) (big : 8 ≤ m) : first (k n) ∈ band m := by
      let x : Policy Configured := ⟨m, maximal m, hm, .inl rfl⟩
      have eq : path (.ask () n k) x.vl = n :: path (k n) x.vl := by
        change n :: path (k (min n m)) x.vl = _
        rw [Nat.min_eq_left (Nat.le_trans small big)]
      have cost := bound x
      obtain ⟨q,seen,amb⟩ := (configured_certificate x _).mp (path_certificate ok x)
      rw [eq] at cost seen
      have ne : q ≠ n := by
        change q ∈ band m at amb
        rw [mem_band] at amb
        omega
      exact only_hit (Nat.le_of_succ_le_succ cost)
        ⟨q,(List.mem_cons.mp seen).resolve_left ne,amb⟩
    exact separate (hit 8 (.inr (.inl rfl)) (by decide))
      (hit 16 (.inr (.inr rfl)) (by decide))
  · intro large
    refine ⟨_,_,configured_survey large,?_⟩
    intro x
    have spec := (survey_spec large (fun m => [m+1]) x.cap
      (configured_legal x.cap x.valid)).2
    change (path (survey n (fun m => [m+1])) x.vl).length ≤ 2
    rw [spec]
    exact Nat.succ_le_succ (List.length_erase_le ..)

theorem legal_first_iff (n : Nat) : Starting Legal n 14 ↔ n ∈ band 16 := by
  constructor
  · exact fun ⟨_,_,ok,bound⟩ => legal_first ok bound
  · intro hit
    have large : 8 < n := by rw [mem_band] at hit; omega
    refine ⟨_,_,legal_survey large,?_⟩
    intro x
    change (path (survey n band) x.vl).length ≤ 14
    rw [(survey_spec large band x.cap x.valid).2, List.length_cons]
    by_cases big : x.m = 16
    · rw [big, List.length_erase_of_mem hit]
      decide
    · apply Nat.succ_le_succ
      refine Nat.le_trans (List.length_erase_le ..) ?_
      have cap := x.cap
      unfold Capacity at cap
      rw [band, List.length_range']
      omega

theorem configured_with_first (n d : Nat) :
    Starting Configured n d ↔ (if 8 < n then 2 else 3) ≤ d := by
  rw [first_budget configured_adaptive, configured_first]
  split <;> omega

theorem legal_with_first (n d : Nat) :
    Starting Legal n d ↔ (if n ∈ band 16 then 14 else 15) ≤ d := by
  rw [first_budget legal_adaptive, legal_first_iff]
  by_cases hit : n ∈ band 16 <;> simp [hit] <;> omega

end AsIfReal.VectorPolicy
