/-!
Expected unit costs on a reduced star. The policy chooses once between
reading the center first and reading every rival first by comparing
the two totals.

All weights and costs are natural numbers. Clearing a common denominator
covers finite rational laws. The cell assumptions below describe the
costs in the reduced model. Connecting them to intervals, probability
measures or a particular search implementation is a separate obligation.
-/

namespace AsIf.Head.Distribution

/-- Denominator of the factor q²/(q²−q+1) for q rivals. -/
def denom (q : Nat) := q * (q - 1) + 1

/-- The two sufficient alternatives on unnormalized event masses.
W is total mass, T is H ∩ F, D is ¬F and V is H ∩ ¬F. Each outcome in
H ∩ ¬F needs at least r additional probes beyond its first probe. -/
def Condition (q r W T D V : Nat) := D ≤ q * (r * V) ∨ q * T ≤ (q - 1) * W

variable {q r W T D V A R K : Nat}

/-- The aggregate argument uses only two upper bounds on expected
costs and a lower bound on the expected certificate size. Equalities
for individual outcomes are unnecessary at this stage. -/
theorem aggregate (hq : 1 ≤ q) (first : A ≤ K + T) (last : R ≤ q * W + D)
    (certificate : W + (q - 1) * T + r * V ≤ K) (events : Condition q r W T D V) :
    denom q * min A R ≤ q * q * K := by
  have score := Nat.le_trans (Nat.min_le_left A R) first
  rcases events with frequent | rare
  · -- Combine q(q−1) copies of the center-first bound and one rival-first bound.
    have a := Nat.mul_le_mul_left (q * (q - 1)) score
    have b := Nat.le_trans (Nat.min_le_right A R) last
    have k := Nat.mul_le_mul_left q certificate
    cases q with
    | zero => omega
    | succ p =>
      simp only [denom,Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ,Nat.add_mul,
        Nat.mul_add,Nat.mul_assoc] at a b k frequent ⊢
      omega
  · -- With small T, the center-first order alone suffices.
    have a := Nat.mul_le_mul_left (denom q) score
    have k := Nat.mul_le_mul_left (q - 1) certificate
    cases q with
    | zero => omega
    | succ p =>
      simp only [denom,Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ,Nat.add_mul,
        Nat.mul_add,Nat.mul_assoc] at a k rare ⊢
      omega

/-- Even nonnegative covariance of H and ¬F suffices. If H has mass
at least W/q, the first alternative holds. Otherwise T ≤ mass(H)
yields the second for q ≥ 2. -/
theorem of_association (hq : 2 ≤ q) (hr : 1 ≤ r) (pos : 0 < W)
    (joint : (T + V) * D ≤ W * V) : Condition q r W T D V := by
  by_cases high : W ≤ q * (T + V)
  · left
    have le := Nat.mul_le_mul_right V hr
    rw [Nat.one_mul] at le
    apply Nat.le_trans _ (Nat.mul_le_mul_left q le)
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm W q]
    apply Nat.le_trans (Nat.mul_le_mul_right D high)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left q joint
  · right
    have le := Nat.mul_le_mul_right W (show 1 ≤ q - 1 by omega)
    rw [Nat.one_mul] at le
    rw [Nat.mul_add] at high
    omega

/-- For Y = rV and N + Y = qD these are the total weights of the
two orders in the low conditional probability regime. -/
def scale (q N D Y : Nat) := q * N + (D + Y)

variable {N Y : Nat}

/-- When qY ≤ D, interpolate with weights qN and D+Y on the two orders.
The explicit slack is the mass outside the two disjoint events T and D,
multiplied by the gap D−qY. This calculation also works when D = 0. -/
theorem envelope_weighted (hq : 1 ≤ q) (first : A ≤ K + T) (last : R ≤ q * W + D)
    (certificate : W + (q - 1) * T + Y ≤ K) (disjoint : T + D ≤ W)
    (rare : q * Y ≤ D) (balance : N + Y = q * D) :
    q * N * A + (D + Y) * R + (D - q * Y) * (W - (T + D)) ≤
      (scale q N D Y + N) * K := by
  have a := Nat.mul_le_mul_left (q * N) first
  have b := Nat.mul_le_mul_left (D + Y) last
  -- Subtracting the first order's weight leaves N + D + Y = (q+1)D.
  have k := Nat.mul_le_mul_left ((q + 1) * D) certificate
  have costs := congrArg (fun z => z * K) balance
  have probes := congrArg (fun z => q * z * T) balance
  have factor : (q + 1) * (q - 1) + 1 = q * q := by
    have s := congrArg (q * ·) (Nat.sub_add_cancel hq)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at s ⊢
    omega
  have cross := congrArg (fun z => z * D * T) factor
  -- Clear both natural subtractions using exactly the order hypotheses.
  have gap := congrArg (fun z => z * (W - (T + D))) (Nat.sub_add_cancel rare)
  have whole := congrArg (fun z => D * z) (Nat.sub_add_cancel disjoint)
  have part := congrArg (fun z => q * Y * z) (Nat.sub_add_cancel disjoint)
  simp only [scale,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] at a b k costs probes cross gap whole part ⊢
  omega

/-- For positive D the factor is 1 + N/scale. Both N and scale are
homogeneous in D and Y, so only the ratio Y/D matters. -/
theorem envelope (hq : 1 ≤ q) (first : A ≤ K + T) (last : R ≤ q * W + D)
    (certificate : W + (q - 1) * T + Y ≤ K) (disjoint : T + D ≤ W)
    (rare : q * Y ≤ D) (balance : N + Y = q * D) :
    scale q N D Y * min A R ≤ (scale q N D Y + N) * K := by
  apply Nat.le_trans _ (envelope_weighted hq first last certificate disjoint rare balance)
  apply Nat.le_trans _ (Nat.le_add_right ..)
  rw [scale,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.min_le_left ..))
    (Nat.mul_le_mul_left _ (Nat.min_le_right ..))

/-- Cross-multiplying the two factors gives the signed gap D−qY.
In particular they agree at the cutoff. -/
theorem crossover (hq : 1 ≤ q) (balance : N + Y = q * D) :
    denom q * (scale q N D Y + N) + q * Y = q * q * scale q N D Y + D := by
  cases q with
  | zero => omega
  | succ p =>
    simp only [denom,scale,Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ,Nat.add_mul,
      Nat.mul_add,Nat.mul_assoc] at balance ⊢
    omega

/-- H says the center value exceeds every rival's lower endpoint.
F says all rivals are weak. A strong rival witnesses ¬F.
The score field is the center-first probe count on this cell. -/
structure Cell where
  weight : Nat
  high : Bool
  strong : Bool
  score : Nat

private def bit (b : Bool) : Nat := if b then 1 else 0

def Cell.highWeak (c : Cell) := c.high && !c.strong
def Cell.highStrong (c : Cell) := c.high && c.strong

/-- The rival-first strategy probes the center exactly off F.
The certificate can omit it on F by using all q rivals instead. -/
def Cell.rivals (q : Nat) (c : Cell) := q + bit c.strong

def Cell.certificate (q : Nat) (c : Cell) :=
  if c.strong then c.score else min q c.score

/-- On H ∩ F the center-first order reads all q+1 values. On H ∩ ¬F
at least 1+r probes are necessary. In the intended interval model r
counts the rivals at the least rival lower endpoint. Every other cell
needs at least one probe, and outside H the count on F is at most q. -/
def Cell.Valid (q r : Nat) (c : Cell) : Prop :=
  if c.strong then (if c.high then 1 + r else 1) ≤ c.score
  else if c.high then c.score = q + 1 else 1 ≤ c.score ∧ c.score ≤ q

def total (xs : List Cell) (cost : Cell → Nat) :=
  (xs.map fun c => c.weight * cost c).sum

def mass (xs : List Cell) := total xs (fun _ => 1)
def event (xs : List Cell) (p : Cell → Bool) := total xs (fun c => bit (p c))

variable {xs : List Cell}

private theorem cell (hq : 1 ≤ q) {c : Cell} (ok : c.Valid q r) :
    c.score = c.certificate q + bit c.highWeak ∧
    1 + (q - 1) * bit c.highWeak + r * bit c.highStrong ≤ c.certificate q ∧
    bit c.high = bit c.highWeak + bit c.highStrong ∧
    bit c.highWeak + bit c.strong ≤ 1 := by
  cases h : c.high <;> cases s : c.strong <;>
    simp [Cell.Valid,Cell.certificate,Cell.highWeak,Cell.highStrong,bit,h,s] at ok ⊢ <;>
    omega

/-- Derive the two cost identities, certificate bound and partition of H
by summing the four cell cases with arbitrary nonnegative weights. -/
theorem totals (hq : 1 ≤ q) (ok : ∀ c ∈ xs, c.Valid q r) :
    total xs Cell.score = total xs (Cell.certificate q) + event xs Cell.highWeak ∧
    total xs (Cell.rivals q) = q * mass xs + event xs Cell.strong ∧
    mass xs + (q - 1) * event xs Cell.highWeak + r * event xs Cell.highStrong ≤
      total xs (Cell.certificate q) ∧
    event xs Cell.high = event xs Cell.highWeak + event xs Cell.highStrong ∧
    event xs Cell.highWeak + event xs Cell.strong ≤ mass xs := by
  induction xs with
  | nil => simp [total,mass,event]
  | cons c tail ih =>
    obtain ⟨score,cert,partition,disjoint⟩ := cell hq (ok c (List.mem_cons_self ..))
    have rest := ih (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))
    have a := congrArg (c.weight * ·) score
    have k := Nat.mul_le_mul_left c.weight cert
    have h := congrArg (c.weight * ·) partition
    have d := Nat.mul_le_mul_left c.weight disjoint
    simp only [event,mass,total,List.map_cons,List.sum_cons,Cell.rivals,Nat.mul_add,
      Nat.mul_one,Nat.mul_comm,Nat.mul_left_comm] at rest a k h d ⊢
    omega

/-- Sufficient condition on event masses without an independence premise. -/
theorem bound (hq : 1 ≤ q) (ok : ∀ c ∈ xs, c.Valid q r)
    (events : Condition q r (mass xs) (event xs Cell.highWeak) (event xs Cell.strong)
      (event xs Cell.highStrong)) :
    denom q * min (total xs Cell.score) (total xs (Cell.rivals q)) ≤
      q * q * total xs (Cell.certificate q) := by
  obtain ⟨first,last,certificate,_⟩ := totals hq ok
  exact aggregate hq (Nat.le_of_eq first) (Nat.le_of_eq last) certificate events

/-- Independence of the two indicated events implies the cost factor.
No independence among individual rivals is assumed. -/
theorem independent (hq : 2 ≤ q) (hr : 1 ≤ r) (pos : 0 < mass xs)
    (ok : ∀ c ∈ xs, c.Valid q r)
    (joint : event xs Cell.high * event xs Cell.strong = mass xs * event xs Cell.highStrong) :
    denom q * min (total xs Cell.score) (total xs (Cell.rivals q)) ≤
      q * q * total xs (Cell.certificate q) := by
  have one : 1 ≤ q := by omega
  rw [(totals one ok).2.2.2.1] at joint
  exact bound one ok (of_association hq hr pos (Nat.le_of_eq joint))

/-- When q·r·Pr(H | ¬F) ≤ 1, the event totals give the second bound
directly. No division by a possibly zero event mass is needed. -/
theorem conditional (hq : 1 ≤ q) (ok : ∀ c ∈ xs, c.Valid q r)
    (rare : q * (r * event xs Cell.highStrong) ≤ event xs Cell.strong)
    (balance : N + r * event xs Cell.highStrong = q * event xs Cell.strong) :
    let S := scale q N (event xs Cell.strong) (r * event xs Cell.highStrong)
    S * min (total xs Cell.score) (total xs (Cell.rivals q)) ≤
      (S + N) * total xs (Cell.certificate q) := by
  obtain ⟨first,last,certificate,_,disjoint⟩ := totals hq ok
  exact envelope hq (Nat.le_of_eq first) (Nat.le_of_eq last) certificate disjoint rare balance

/-- Realize the minimum allowed certificate cost in all four cells.
The weights of H ∩ F and ¬H ∩ F can vary independently. -/
private theorem witness (hq : 1 ≤ q) (r T L : Nat) (sub : V ≤ D) :
    ∃ xs, (∀ c ∈ xs, c.Valid q r) ∧ mass xs = T + D + L ∧
      event xs Cell.strong = D ∧ event xs Cell.highStrong = V ∧
      total xs Cell.score = q * T + D + r * V + L + T ∧
      total xs (Cell.rivals q) = q * (T + D + L) + D ∧
      total xs (Cell.certificate q) = q * T + D + r * V + L := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le sub
  refine ⟨[⟨T,true,false,q+1⟩, ⟨V,true,true,1+r⟩, ⟨u,false,true,1⟩,
    ⟨L,false,false,1⟩], ?_⟩
  simp [mass,total,Cell.Valid,event,Cell.rivals,Cell.certificate,Cell.highStrong,bit,
    Nat.min_eq_left (Nat.le_succ q), Nat.min_eq_right hq, Nat.mul_add,Nat.mul_comm]
  omega

/-- The low conditional bound is attained in the finite cell model
for every admissible rational V/D with D positive. Give H ∩ F weight
N and split the remaining D outcomes according to H. -/
theorem conditional_tight (hq : 1 ≤ q) (hr : 1 ≤ r) (pos : 0 < D)
    (rare : q * (r * V) ≤ D) (balance : N + r * V = q * D) :
    let S := scale q N D (r * V)
    ∃ xs, 0 < mass xs ∧ (∀ c ∈ xs, c.Valid q r) ∧
      event xs Cell.strong = D ∧ event xs Cell.highStrong = V ∧
      total xs Cell.score = S + N ∧ total xs (Cell.rivals q) = S + N ∧
      total xs (Cell.certificate q) = S := by
  have sub : V ≤ D := by
    have a := Nat.mul_le_mul_right V hr
    have b := Nat.mul_le_mul_right (r * V) hq
    rw [Nat.one_mul] at a b
    omega
  obtain ⟨xs,ok,m,d,v,a,b,k⟩ := witness hq r N 0 sub
  rw [Nat.add_zero,Nat.mul_add,← balance] at b
  refine ⟨xs,by omega,ok,d,v,?_⟩
  simp only [scale]
  omega

/-- The factor is attained in the finite model. Every rival is weak.
Give H weight q−1 and its complement weight one. Both orders have
total cost q², while the total certificate size is q²−q+1.
This witness does not require a full-support distribution. -/
theorem tight (hq : 2 ≤ q) (r : Nat) :
    ∃ xs, 0 < mass xs ∧ (∀ c ∈ xs, c.Valid q r) ∧
      event xs Cell.high * event xs Cell.strong = mass xs * event xs Cell.highStrong ∧
      total xs Cell.score = q * q ∧ total xs (Cell.rivals q) = q * q ∧
      total xs (Cell.certificate q) = denom q := by
  have one : 1 ≤ q := by omega
  obtain ⟨xs,ok,m,d,v,a,b,k⟩ := witness one r (q - 1) 1 (Nat.le_refl 0)
  have factor : q * (q - 1) + q = q * q := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (q * ·) (Nat.sub_add_cancel one)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_add_cancel one] at m a b k
  refine ⟨xs,by omega,ok,by simp [d,v],by omega,b,k⟩

/-- For each fixed V/D, every candidate factor a/b below q²/(q²−q+1)
fails on a finite law. This proves sharpness of the upper branch even
though the independent equality example has D = 0. -/
theorem exceed {a b : Nat} (hq : 1 ≤ q) (r : Nat) (sub : V ≤ D)
    (gap : a * denom q < b * (q * q)) :
    ∃ xs, 0 < mass xs ∧ (∀ c ∈ xs, c.Valid q r) ∧
      event xs Cell.strong = D ∧ event xs Cell.highStrong = V ∧
      a * total xs (Cell.certificate q) <
        b * min (total xs Cell.score) (total xs (Cell.rivals q)) := by
  -- Add L copies of the weak equality example without changing V or D.
  let L := a * (D + r * V) + 1
  let T := (q - 1) * L
  obtain ⟨xs,ok,m,d,v,first,last,k⟩ := witness hq r T L sub
  refine ⟨xs,by omega,ok,d,v,?_⟩
  have size : T + L = q * L := by
    simpa only [Nat.add_mul,Nat.one_mul,T] using
      congrArg (· * L) (Nat.sub_add_cancel hq)
  have best : q * q * L ≤ min (total xs Cell.score) (total xs (Cell.rivals q)) := by
    rw [show T + D + L = q * L + D by omega,Nat.mul_add,← Nat.mul_assoc] at last
    have eq := congrArg (q * ·) size
    simp only [Nat.mul_add,← Nat.mul_assoc] at eq
    omega
  have cert : total xs (Cell.certificate q) = denom q * L + (D + r * V) := by
    rw [denom,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    unfold T at k
    omega
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left b best)
  have large := Nat.mul_le_mul_right L (show a * denom q + 1 ≤ b * (q * q) from gap)
  rw [cert,Nat.mul_add]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at large
  omega

end AsIf.Head.Distribution
