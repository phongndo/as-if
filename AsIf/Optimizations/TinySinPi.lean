import AsIf.Optimizations.Gaussian
import AsIf.Float.Round

/-!
Small-angle sine by a single fixed-point multiply. Work with the
Euler prefixes for π = 4 atan(1) and the alternating Taylor prefixes
for sin(y)/y. The separation from every adjacent binary32 midpoint
is uniform in the series length. See docs/jax-audit.md.
-/

namespace AsIf.TinySinPi
open ExpCut ExpExpr Grid Format

def K : Nat := 0xc90fdaa22168c234
def A : Nat := 0x1921fb54442d
def dyadic : Ratio := ⟨A,2^43⟩
def P : Box := ⟨⟨K,2^62⟩,⟨K+1,2^62⟩⟩


theorem pi_enclosure : ∃ k, ∀ j ≥ k, Contains P (eval j Gaussian.pi) := by
  have lo : separated (.rat K (2^62)) Gaussian.pi :=
    checked (B := 2^96) (k := 96) (by decide) (by decide +kernel)
  have hi : separated Gaussian.pi (.rat (K+1) (2^62)) :=
    checked (B := 2^96) (k := 96) (by decide) (by decide +kernel)
  obtain ⟨a,b,k,ha,hb,ab,low⟩ := lo
  obtain ⟨c,d,l,hc,hd,cd,high⟩ := hi
  refine ⟨max k l,fun j h => ?_⟩
  obtain ⟨_,hp,xa,by'⟩ := low j (by omega)
  obtain ⟨_,_,yc,dz⟩ := high j (by omega)
  exact ⟨by decide,by decide,hp,
    chain ha xa (Nat.le_of_lt (lt_chain hp ab by')),
    chain hc yc (Nat.le_of_lt (lt_chain (by decide : 0 < P.hi.d) cd dz))⟩

def one : Ratio := ⟨1,1⟩
def unit : Box := ⟨⟨0,1⟩,one⟩
def point (x : Ratio) : Box := ⟨x,x⟩
def factor (i : Nat) : Ratio := ⟨1,(2*i+2)*(2*i+3)⟩
def y2 (p x : Ratio) := mul (mul p x) (mul p x)

/-- 1 - y²/((2i+2)(2i+3)) · (1 - …). -/
def tail (z : Ratio) (i : Nat) : Nat → Ratio
  | 0 => one
  | k+1 => sub one (mul (mul z (factor i)) (tail z (i+1) k))

def coefficient (p x : Ratio) (k : Nat) := mul p (tail (y2 p x) 0 k)

def bound (u : Ratio) : Box :=
  let y := times P ⟨⟨0,1⟩,u⟩
  minus (point one) (times (times (times y y) ⟨⟨0,1⟩,factor 0⟩) unit)

def safe (u : Ratio) := 0 < u.d ∧ le (bound u).lo one ∧
    le (mul (y2 P.hi u) (factor 0)) one

private theorem factor_bound (i : Nat) :
    Contains ⟨⟨0,1⟩,factor 0⟩ (factor i) := by
  have h := Nat.mul_le_mul (show 2 ≤ 2*i+2 by omega) (show 3 ≤ 2*i+3 by omega)
  refine ⟨by decide,by decide,?_,?_,?_⟩ <;> simp [factor,le] <;> omega

private theorem tail_bound {p x u : Ratio} (hp : Contains P p)
    (hx : Contains ⟨⟨0,1⟩,u⟩ x) (hu : safe u) (k i : Nat) :
    Contains (bound u) (tail (y2 p x) i k) := by
  have hy := hp.times hx
  have hz := hy.times hy
  have h1 : Contains (point one) one :=
    ⟨by decide,by decide,by decide,Nat.le_refl _,Nat.le_refl _⟩
  have h0 : Contains unit one :=
    ⟨by decide,by decide,by decide,by unfold le; decide,Nat.le_refl _⟩
  induction k generalizing i with
  | zero =>
    have h := h1.minus ((hz.times (factor_bound i)).times h0)
    refine ⟨h.l,h.u,h1.p,hu.2.1,?_⟩
    simp [tail, bound, le, minus, point, sub, times, unit, mul, one, factor, P]
  | succ k ih =>
    have ih' := ih (i+1)
    have t : Contains unit (tail (y2 p x) (i+1) k) := by
      refine ⟨by decide,by decide,ih'.p,?_,?_⟩
      · simp [le,unit]
      · have r := ih'.right
        simp [bound, le, minus, point, sub, times, unit, mul, one, factor, P] at r
        simp [le,unit,one]; omega
    exact h1.minus ((hz.times (factor_bound i)).times t)

/-- No subtraction in these prefixes needs truncation. -/
theorem ordinary {p x u : Ratio} (hp : Contains P p)
    (hx : Contains ⟨⟨0,1⟩,u⟩ x) (hu : safe u) (k i : Nat) :
    le (mul (mul (y2 p x) (factor i)) (tail (y2 p x) (i+1) k)) one := by
  have hy := hp.times hx
  have hz := (hy.times hy).times (factor_bound i)
  have ht := tail_bound hp hx hu k (i+1)
  have r := ht.right
  have t : le (tail (y2 p x) (i+1) k) one := by
    simp [bound, le, minus, point, sub, times, unit, mul, one, factor, P] at r
    simp [le,one]; omega
  have f : le (mul (y2 p x) (factor i)) one := chain hz.u hz.right hu.2.2
  simp [le,one,mul] at f t ⊢
  exact Nat.mul_le_mul f t

def limit : Nat := 0x33fc1538

/-- Three intervals keep the upper bound on x tight enough to use
a constant lower bound on the sine coefficient in each. -/
def radius (c : Nat) : Ratio :=
  if c < 0x33800000 then ⟨1,2^24⟩
  else if c < 0x33a7d8c0 then ⟨11000000,2^47⟩ else ⟨1,2^23⟩

def lowerCut (c : Nat) : Ratio :=
  if c < 0x33800000 then ⟨42208400,13435351⟩
  else if c < 0x33a7d8c0 then ⟨31369698,9985285⟩ else ⟨50754286,16155591⟩

def upperCut : Ratio := ⟨5419351,1725033⟩
def argument (c : Nat) : Ratio := ⟨value binary32.n c,2^149⟩

theorem safe_radius (c : Nat) : safe (radius c) := by
  unfold radius
  split
  · unfold safe le; decide +kernel
  · split <;> unfold safe le <;> decide +kernel

private theorem argument_bound {c : Nat} (hc : c < 0x34000000) :
    Contains ⟨⟨0,1⟩,radius c⟩ (argument c) := by
  refine ⟨Nat.zero_lt_one,(safe_radius c).1,Nat.pow_pos (by decide),?_,?_⟩
  · simp [le]
  · have r (k : Nat) (h : c < k) : le (argument c) (argument k) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt (increasing binary32.nt h))
    unfold radius
    split
    · rename_i h
      exact chain (by decide : 0 < (argument 0x33800000).d) (r _ h) (by unfold le; decide)
    · split
      · rename_i h
        exact chain (by decide : 0 < (argument 0x33a7d8c0).d) (r _ h) (by unfold le; decide)
      · exact chain (by decide : 0 < (argument 0x34000000).d) (r _ hc) (by unfold le; decide)

def envelope (c : Nat) := times P (bound (radius c))

theorem envelope_separation (c : Nat) :
    lt (lowerCut c) (envelope c).lo ∧ lt (envelope c).hi upperCut ∧
    lt (lowerCut c) dyadic ∧ lt dyadic upperCut ∧ lt one (lowerCut c) := by
  unfold lowerCut envelope radius
  split
  · unfold lt; decide +kernel
  · split <;> unfold lt <;> decide +kernel

theorem enclosed {c : Nat} (hc : c < 0x34000000) {p : Ratio}
    (hp : Contains P p) (k : Nat) :
    Contains (envelope c) (coefficient p (argument c) k) :=
  hp.times (tail_bound hp (argument_bound hc) (safe_radius c) k 0)


/-- For adjacent fractions a/b and c/d, determinants of a strictly
interior n/m against the endpoints are positive integers. Their
linear combination recovers n and m. -/
theorem neighbors {a b c d n m : Nat} (hd : b*c = a*d+1)
    (lo : a*m < b*n) (hi : d*n < c*m) :
    ∃ u v : Nat, 0 < u ∧ 0 < v ∧ n = a*u+c*v ∧ m = b*u+d*v := by
  let u := c*m-d*n
  let v := b*n-a*m
  have U : u+d*n = c*m := Nat.sub_add_cancel (Nat.le_of_lt hi)
  have V : v+a*m = b*n := Nat.sub_add_cancel (Nat.le_of_lt lo)
  refine ⟨u,v,Nat.sub_pos_of_lt hi,Nat.sub_pos_of_lt lo,?_,?_⟩
  · have h := congrArg (a*·) U
    have g := congrArg (c*·) V
    rw [Nat.mul_add,← Nat.mul_assoc a d] at h
    rw [Nat.mul_add,Nat.mul_left_comm c a,← Nat.mul_assoc c b,
      Nat.mul_comm c b,hd,Nat.add_mul,Nat.one_mul] at g
    omega
  · have h := congrArg (b*·) U
    have g := congrArg (d*·) V
    rw [Nat.mul_add,← Nat.mul_assoc b c,hd,Nat.add_mul,Nat.one_mul] at h
    rw [Nat.mul_add,Nat.mul_left_comm d b,← Nat.mul_assoc d a,Nat.mul_comm d a] at g
    omega

private theorem middle {t m : Nat} (h : t < 33554432 ∨ m < 11710318) :
    t*9985285 ≤ 31369698*m ∨ 5419351*m ≤ t*1725033 := by
  by_cases lo : t*9985285 ≤ 31369698*m
  · exact Or.inl lo
  right
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨a,b,ha,hb,eq,eq'⟩ := neighbors
    (show 9985285*5419351 = 31369698*1725033+1 by decide)
    (m := m) (n := t) (by omega) (by omega)
  omega

private theorem small {t m : Nat} (h : m < 16777216) :
    2*t*13435351 ≤ 42208400*m ∨ 5419351*m ≤ 2*t*1725033 := by
  by_cases lo : 2*t*13435351 ≤ 42208400*m
  · exact Or.inl lo
  right
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨a,b,ha,hb,eq,eq'⟩ := neighbors
    (show 13435351*5419351 = 21104200*3450066+1 by decide)
    (m := m) (n := t) (by omega) (by omega)
  omega

/-- The last binade needs the parity and size of the cut numerator.
In the basis below its two positive coordinates must sum to five.
The first admissible cut above the lower bound has m = 16520504. -/
private theorem late {t m : Nat} (hm : m < 16520504) (ht : 16777216 ≤ t)
    (odd : t%2 = 1) :
    2*t*16155591 ≤ 50754286*m ∨ 5419351*m ≤ 2*t*1725033 := by
  by_cases lo : 2*t*16155591 ≤ 50754286*m
  · exact Or.inl lo
  right
  apply Nat.le_of_not_gt
  intro hi
  have low : 4846147*m < 3085153*t := by
    have scaled := Nat.mul_le_mul_left 3085153 (Nat.lt_of_not_ge lo)
    omega
  obtain ⟨a,b,ha,hb,eq,eq'⟩ := neighbors
    (show 3085153*5419351 = 4846147*3450066+1 by decide)
    (m := m) (n := t) low (by omega)
  have l : 4 ≤ a+b := by
    clear lo hi odd low eq' hm
    omega
  have r : a+b ≤ 5 := by
    clear lo hi odd low eq ht
    omega
  have sum : a+b = 5 := by
    clear hm ht eq' lo hi low
    have : (a+b)%2 = 1 := by
      rw [eq,Nat.add_mod,Nat.mul_mod 4846147 a 2,Nat.mul_mod 5419351 b 2] at odd
      rw [Nat.add_mod]
      simpa using odd
    clear eq odd
    omega
  have h : b ≤ 2 := by
    clear lo hi odd low eq ht
    omega
  rw [eq,eq'] at lo
  clear hi hm ht eq eq' odd low
  omega

abbrev N : Nat := 8388608

def sig (c : Nat) := (if c / N = 0 then 0 else N) + c % N

private theorem sig_bound (c : Nat) : sig c < 16777216 := by
  unfold sig N
  split <;> omega

private theorem last_binade {c : Nat} (ha : 0x33800000 ≤ c) (hc : c < limit) :
    sig c = c - 0x33000000 := by
  unfold sig N
  unfold limit at hc
  split <;> omega

def outside (c n m : Nat) :=
  n * (lowerCut c).d ≤ (lowerCut c).n * m ∨ upperCut.n * m ≤ n * upperCut.d

private theorem near {c t m : Nat} (hc : c < limit)
    (ht : t < 33554432) (hm : sig c ≤ m) : outside c t m := by
  have h := middle (Or.inl ht : t < 33554432 ∨ m < 11710318)
  unfold outside lowerCut upperCut
  split
  · dsimp only
    exact h.imp (fun g => show le (⟨t,m⟩ : Ratio) ⟨42208400,13435351⟩ from
      chain (by decide : 0 < (⟨31369698,9985285⟩ : Ratio).d) g (by unfold le; decide)) id
  · rename_i h1
    split
    · exact h
    · rename_i h2
      have v := last_binade (Nat.le_of_not_gt h1) hc
      dsimp only
      left
      omega

private theorem far {c t : Nat} (hc : c < limit)
    (ht : 16777216 ≤ t) (odd : t%2 = 1) : outside c (2*t) (sig c) := by
  unfold outside lowerCut upperCut
  split
  · exact small (sig_bound c)
  · rename_i h1
    have v := last_binade (Nat.le_of_not_gt h1) hc
    unfold limit at hc
    split
    · exact middle (Or.inr (by omega))
    · exact late (by omega) ht odd

private theorem gaps {c i : Nat} (hc : c < limit) (hi : c ≤ i) :
    let u := value N i + value N (i+1)
    outside c u (2*value N c) := by
  dsimp only
  let m := sig c
  let t := 2*sig i+1
  let s := spacing N c
  let r := i/N-1-(c/N-1)
  have se : spacing N i = 2^r * s := by
    have h : c/N-1 ≤ i/N-1 := Nat.sub_le_sub_right (Nat.div_le_div_right hi) 1
    unfold r s spacing
    rw [← Nat.pow_add,Nat.sub_add_cancel h]
  have cut : value N i + value N (i+1) = t * 2^r * s := by
    rw [step (by decide : 0 < N)]
    change sig i * spacing N i + (sig i * spacing N i + spacing N i) = _
    rw [se,Nat.mul_assoc t]
    unfold t
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.two_mul,Nat.add_assoc]
  have tt : t < 33554432 := by unfold t; have := sig_bound i; omega
  have odd : t%2 = 1 := by unfold t; omega
  have up (hr : 0 < r) : 16777216 ≤ t := by
    unfold t sig N
    unfold r N at hr
    split <;> omega
  have o : outside c (t*2^r) (2*m) := by
    by_cases h0 : r = 0
    · rw [h0,Nat.pow_zero,Nat.mul_one]
      exact near hc tt (show sig c ≤ 2*m by unfold m; omega)
    by_cases h1 : r = 1
    · have h := near hc tt (Nat.le_refl (sig c))
      rw [h1,Nat.pow_one]
      unfold outside at *
      unfold m
      rw [Nat.mul_right_comm, Nat.mul_left_comm (lowerCut c).n,
        Nat.mul_left_comm upperCut.n, Nat.mul_right_comm t 2 upperCut.d]
      omega
    by_cases h2 : r = 2
    · have h := far hc (up (by omega)) odd
      rw [h2,show (2:Nat)^2=4 by decide]
      unfold outside at *
      unfold m
      rw [Nat.mul_right_comm, Nat.mul_left_comm (lowerCut c).n,
        Nat.mul_left_comm upperCut.n, Nat.mul_right_comm t 4 upperCut.d]
      rw [Nat.mul_assoc, Nat.mul_assoc (2:Nat) t upperCut.d] at h
      omega
    · have rp : 8 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r by omega)
      have h := Nat.mul_le_mul (up (by omega)) rp
      have hm := sig_bound c
      right
      unfold upperCut m
      dsimp only
      omega
  rw [cut]
  change outside c _ (2*(m*s))
  rw [← Nat.mul_assoc]
  unfold outside at *
  rw [Nat.mul_right_comm _ s,← Nat.mul_assoc (lowerCut c).n,
    ← Nat.mul_assoc upperCut.n,Nat.mul_right_comm _ s upperCut.d]
  exact o.imp (fun h => Nat.mul_le_mul_right s h) (fun h => Nat.mul_le_mul_right s h)

def cut (c i : Nat) : Ratio :=
  ⟨value N i + value N (i+1),2*value N c⟩

def result (c : Nat) (a : Ratio) := round binary32 a.d (a.n * value N c)

private theorem cut_pos {c : Nat} (h : 0 < c) (i : Nat) : 0 < (cut c i).d :=
  Nat.mul_pos (by decide) (increasing (by decide : 0 < N) h)

private theorem dichotomy {c : Nat} (hc : c < limit) (i : Nat) :
    le (cut c i) (lowerCut c) ∨ le upperCut (cut c i) := by
  by_cases ge : c ≤ i
  · exact gaps hc ge
  left
  have l := increasing (by decide : 0 < N) (Nat.lt_of_not_ge ge)
  have u : value N (i+1) ≤ value N c := by
    by_cases h : i+1=c
    · simp [h]
    exact Nat.le_of_lt (increasing (by decide) (by omega))
  have smallcut : le (cut c i) one := by simp [le,cut,one]; omega
  exact chain (by decide : 0 < one.d) smallcut
    (Nat.le_of_lt (envelope_separation c).2.2.2.2)

theorem off_midpoint {c : Nat} (hc : c < limit) (i : Nat) :
    dyadic.d * (value N i + value N (i+1)) ≠ 2 * (dyadic.n * value N c) := by
  rw [Nat.mul_comm dyadic.d,Nat.mul_left_comm]
  by_cases z : c = 0
  · subst c
    have v : 0 < value N (i+1) :=
      increasing (by decide : 0 < N) (Nat.succ_pos i)
    have g : 0 < (value N i+value N (i+1))*dyadic.d :=
      Nat.mul_pos (Nat.add_pos_right _ v) (by decide)
    exact Nat.ne_of_gt g
  have pos := cut_pos (Nat.pos_of_ne_zero z) i
  obtain ⟨_,_,lo,hi,_⟩ := envelope_separation c
  rcases dichotomy hc i with l|r
  · exact Nat.ne_of_lt (chain_lt pos l lo)
  · exact Nat.ne_of_gt (lt_chain pos hi r)

private theorem goes_up {a : Ratio} (ha : 0 < a.d) {c i : Nat}
    (hi : i < binary32.inf) (h : lt (cut c i) a) : i < result c a := by
  refine ((round_correct binary32 ha _).2 i hi).mpr (Or.inl ?_)
  change a.d*value N i + a.d*value N (i+1) < 2*(a.n*value N c)
  rw [← Nat.mul_add,Nat.mul_comm a.d,Nat.mul_left_comm]
  exact h

private theorem goes_down {a : Ratio} (ha : 0 < a.d) {c i : Nat}
    (hi : i < binary32.inf) (h : lt a (cut c i)) : result c a ≤ i := by
  apply Nat.le_of_not_gt
  intro above
  have up := ((round_correct binary32 ha _).2 i hi).mp above
  have less : 2*(a.n*value N c) < a.d*value N i + a.d*value N (i+1) := by
    rw [← Nat.mul_add,Nat.mul_comm a.d,Nat.mul_left_comm]
    exact h
  unfold Above at up
  change a.d * value N i + a.d * value N (i+1) < 2 * (a.n*value N c) ∨ _ at up
  exact up.elim (Nat.lt_asymm less) (fun t => (Nat.ne_of_lt less) t.1.symm)

private theorem compare {c : Nat} (hc : c < limit) (pos : 0 < c) {a : Ratio}
    (ha : 0 < a.d) (lo : lt (lowerCut c) a) (hi : lt a upperCut)
    (i : Nat) (h : i < binary32.inf) :
    i < result c a ↔ le (cut c i) (lowerCut c) := by
  constructor
  · intro up
    rcases dichotomy hc i with l|r
    · exact l
    exact False.elim (Nat.not_lt_of_le
      (goes_down ha h (lt_chain (cut_pos pos i) hi r)) up)
  · intro l
    exact goes_up ha h (chain_lt (cut_pos pos i) l lo)

/-- Any coefficient in the closed enclosure gives the same rounded
magnitude as the dyadic constant, including gradual underflow. -/
theorem same {c : Nat} (hc : c < limit) {a : Ratio} (h : Contains (envelope c) a) :
    result c a = result c dyadic := by
  by_cases z : c = 0
  · subst c
    have zero (x : Ratio) (p : 0 < x.d) : result 0 x = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply goes_down p (by decide)
      change x.n * 0 < 1*x.d
      simpa using p
    rw [zero a h.p,zero dyadic (by decide)]
  have pos := Nat.pos_of_ne_zero z
  obtain ⟨lo,hi,d1,d2,_⟩ := envelope_separation c
  have cutEq (i : Nat) (b : i < binary32.inf) :
      i < result c a ↔ i < result c dyadic :=
    (compare hc pos h.p (lt_chain h.p lo h.left) (chain_lt h.p h.right hi) i b).trans
      (compare hc pos (by decide : 0 < dyadic.d) d1 d2 i b).symm
  have u : result c a ≤ binary32.inf := (round_correct binary32 h.p _).1
  have v : result c dyadic ≤ binary32.inf :=
    (round_correct binary32 (by decide : 0 < dyadic.d) _).1
  rcases Nat.lt_trichotomy (result c a) (result c dyadic) with lt|eq|gt
  · exact False.elim (Nat.lt_irrefl _ ((cutEq _ (by omega)).mpr lt))
  · exact eq
  · exact False.elim (Nat.lt_irrefl _ ((cutEq _ (by omega)).mp gt))

theorem all_smaller :
    ∃ k, ∀ j ≥ k, ∀ c < limit, ∀ n,
      result c (coefficient (eval j Gaussian.pi) (argument c) n) = result c dyadic := by
  obtain ⟨k,hp⟩ := pi_enclosure
  exact ⟨k,fun j hj c hc n => same hc (enclosed
    (Nat.lt_trans hc (by decide)) (hp j hj) n)⟩

/-- At the boundary include the negative cubic term, bounding the
remaining alternating tail just as before. -/
def first_box : Box :=
  let y := times P (point (argument limit))
  let factor2 := times (times y y) (point (factor 0))
  times P (minus (point one) (times factor2 (bound (radius limit))))

private theorem exact_point (x : Ratio) (p : 0 < x.d) : Contains (point x) x :=
  ⟨p,p,p,Nat.le_refl _,Nat.le_refl _⟩

private theorem first_bound {p : Ratio} (hp : Contains P p) (n : Nat) :
    Contains first_box (coefficient p (argument limit) (n+1)) := by
  have hy := hp.times (exact_point (argument limit) (by decide))
  have factor2 := (hy.times hy).times (exact_point (factor 0) (by decide))
  have rem := tail_bound hp (argument_bound (by decide : limit < 0x34000000))
    (safe_radius limit) n 1
  exact hp.times ((exact_point one (by decide)).minus (factor2.times rem))

theorem sharp :
    result limit dyadic = 0x34c5fc46 ∧
    ∃ k, ∀ j ≥ k, ∀ n,
      result limit (coefficient (eval j Gaussian.pi) (argument limit) (n+1)) =
        0x34c5fc45 := by
  constructor
  · have a := goes_up (by decide : 0 < dyadic.d)
      (by decide : 0x34c5fc45 < binary32.inf) (c := limit) (by unfold lt; decide +kernel)
    have b := goes_down (by decide : 0 < dyadic.d)
      (by decide : 0x34c5fc46 < binary32.inf) (c := limit) (by unfold lt; decide +kernel)
    omega
  obtain ⟨k,hp⟩ := pi_enclosure
  refine ⟨k,fun j hj n => ?_⟩
  have h := first_bound (hp j hj) n
  have a := goes_up h.p (by decide : 0x34c5fc44 < binary32.inf) (c := limit)
    (lt_chain h.p (by unfold lt; decide +kernel) h.left)
  have b := goes_down h.p (by decide : 0x34c5fc45 < binary32.inf) (c := limit)
    (chain_lt h.p h.right (by unfold lt; decide +kernel))
  omega

/-- Two inputs force incompatible choices at the very same cut.
Both lower neighbors are odd, so tying does not rescue a multiplier. -/
theorem no_extension (a : Ratio) (ha : 0 < a.d) :
    result 0x003f054e a ≠ result 0x003f054e dyadic ∨
      result limit a ≠ 0x34c5fc45 := by
  have l := goes_up (by decide : 0 < dyadic.d) (by decide : 0x00c5fc45 < binary32.inf)
    (c := 0x003f054e) (by unfold lt; decide +kernel)
  have lo := (round_correct binary32 ha (a.n*value N 0x003f054e)).2
    0x00c5fc45 (by decide)
  have hi := (round_correct binary32 ha (a.n*value N limit)).2
    0x34c5fc45 (by decide)
  by_cases h : result 0x003f054e a = result 0x003f054e dyadic
  · right
    rw [← h] at l
    have small := lo.mp l
    have big : 0x34c5fc45 < result limit a := by
      apply hi.mpr
      unfold Above at *
      change a.d*12975173 + a.d*12975174 < 2*(a.n*4130126) ∨
        (a.d*12975173 + a.d*12975174 = 2*(a.n*4130126) ∧ (1:Nat)=1) at small
      have ca : value binary32.n 0x34c5fc45 = 12975173 * 2^104 := by decide +kernel
      have cb : value binary32.n (0x34c5fc45+1) = 12975174 * 2^104 := by decide +kernel
      have cm : value N limit = 4130126 * 2^104 := by decide +kernel
      rw [ca,cb,cm,← Nat.mul_assoc a.d,← Nat.mul_assoc a.d,← Nat.add_mul,
        ← Nat.mul_assoc a.n,← Nat.mul_assoc]
      rcases small with lt|eq
      · exact Or.inl (Nat.mul_lt_mul_of_pos_right lt (by decide))
      · exact Or.inr ⟨congrArg (· * 2^104) eq.1,by decide⟩
    exact Nat.ne_of_gt big
  · exact Or.inl h

/-- A denominator of 2^42, and hence every shorter binary fraction,
already fails at one of two inputs well inside the valid range. -/
theorem no_shorter (a : Ratio) (ha : 0 < a.d) (bits : a.d ∣ 2^42) :
    result 0x003f054e a ≠ result 0x003f054e dyadic ∨
    result 0x00839c0d a ≠ result 0x00839c0d dyadic := by
  obtain ⟨d,hd⟩ := bits
  have h : le a ⟨0xc90fdaa2216,2^42⟩ ∨ le ⟨0xc90fdaa2217,2^42⟩ a := by
    unfold le
    dsimp only
    rw [hd, ← Nat.mul_assoc a.n,Nat.mul_right_comm a.n a.d d]
    by_cases l : a.n*d ≤ 0xc90fdaa2216
    · exact Or.inl (Nat.mul_le_mul_right _ l)
    · exact Or.inr (Nat.mul_le_mul_right _ (Nat.lt_of_not_ge l))
  have pd : 0 < dyadic.d := by decide
  rcases h with l|r
  · left
    have b : 0x00c5fc45 < binary32.inf := by decide
    have x := goes_up pd b (c := 0x003f054e) (by unfold lt; decide +kernel)
    have y := goes_down ha b (c := 0x003f054e) (chain_lt ha l (by unfold lt; decide +kernel))
    omega
  · right
    have b : 0x014ebb59 < binary32.inf := by decide
    have x := goes_down pd b (c := 0x00839c0d) (by unfold lt; decide +kernel)
    have y := goes_up ha b (c := 0x00839c0d) (lt_chain ha (by unfold lt; decide +kernel) r)
    omega

end AsIf.TinySinPi
