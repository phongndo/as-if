import AsIf.Optimizations.NVEven

/-!
An exact binary32 test for NVFP4 before the two global scales. Fix every
weight nibble and both unsigned finite E4M3FN scale codes per block. The
activation nibbles can vary independently across all 16 E2M1 codes. As in
`NVBlock`, a signed grid count z represents z · 2⁻²⁰ and zero signs agree.

After dividing the coefficients by their common power of two, write L for
their absolute sum and m for the smallest odd magnitude. The largest odd
sum is 12L − 9m. To reach it, match every sign at magnitude 12 except
for one coefficient of magnitude m, which gets magnitude 3. An odd
product always costs at least this much. The bound m ≤ 675 then leaves
every even sum below 2²⁵ in magnitude when the odd sums fit in 24 bits.
-/

namespace AsIf.NVGrid

open NVBlock FP8MXFP4 Format Grid

/-- Everything fixed before choosing the 16 activation nibbles. -/
structure Fixed where
  weight : Scale
  activation : Scale
  codes : List Nibble
  width : codes.length = 16

def fixed (b : Block) : Fixed :=
  ⟨b.weight, b.activation, b.lanes.map Prod.fst, by simp [b.width]⟩

structure Lane where
  code : Nibble
  weight : Scale
  activation : Scale

def lanes (row : List Fixed) : List Lane :=
  row.flatMap (fun b => b.codes.map (fun n => ⟨n, b.weight, b.activation⟩))

/-- Multiplying by the decoded activation in half units gives one grid count. -/
def Lane.coeff (l : Lane) : Int :=
  mxfp4Int2 l.code.val * e4m3Int512 l.weight.val * e4m3Int512 l.activation.val

private def nibbleBits (n : Nibble) :=
  if n.val % 8 = 6 then 3 else if n.val % 8 = 4 || n.val % 8 = 7 then 2
  else if n.val % 8 = 2 || n.val % 8 = 5 then 1 else 0

/-- The sentinel 38 exceeds 3 + 17 + 17, the most low zero bits of
a nonzero coefficient. -/
def Lane.bits (l : Lane) :=
  if l.coeff = 0 then 38
  else nibbleBits l.code + NVEven.bits l.weight + NVEven.bits l.activation

private theorem nibble_spec : ∀ n : Nibble,
    let v := (mxfp4Int2 n.val).natAbs
    let c := v / 2^nibbleBits n
    nibbleBits n ≤ 3 ∧ c ≤ 3 ∧ v = c * 2^nibbleBits n ∧ (v ≠ 0 → c % 2 = 1) := by
  decide +kernel

private theorem scale_spec : ∀ s : Scale,
    let v := NVEven.units s
    let c := v / 2^NVEven.bits s
    c ≤ 15 ∧ v = c * 2^NVEven.bits s ∧ (v ≠ 0 → NVEven.bits s ≤ 17 ∧ c % 2 = 1) := by
  decide +kernel

private theorem Lane.factor (l : Lane) :
    l.bits ≤ 38 ∧ (l.bits = 38 ↔ l.coeff = 0) ∧
    ∃ c ≤ 675, l.coeff.natAbs = c * 2^l.bits ∧ (l.coeff ≠ 0 → c % 2 = 1) := by
  by_cases z : l.coeff = 0
  · exact ⟨by simp [bits, z], by simp [bits, z], 0, by decide, by simp [z], by simp [z]⟩
  have eq : l.coeff.natAbs =
      (mxfp4Int2 l.code.val).natAbs * NVEven.units l.weight * NVEven.units l.activation := by
    simp only [coeff, NVEven.scale_units, Int.natAbs_mul, Int.natAbs_natCast]
  have nz := Int.natAbs_ne_zero.mpr z
  rw [eq] at nz
  simp only [ne_eq, Nat.mul_eq_zero, not_or] at nz
  obtain ⟨nb, nc, ne, no⟩ := nibble_spec l.code
  obtain ⟨wc, we, wo⟩ := scale_spec l.weight
  obtain ⟨xc, xe, xo⟩ := scale_spec l.activation
  obtain ⟨wb, wm⟩ := wo nz.1.2
  obtain ⟨xb, xm⟩ := xo nz.2
  have nm := no nz.1.1
  unfold bits
  rw [ite_eq_right z]
  refine ⟨by omega, by omega, _, Nat.mul_le_mul (Nat.mul_le_mul nc wc) xc, ?_, ?_⟩
  · conv => lhs; rw [eq, ne, we, xe]
    rw [Nat.pow_add, Nat.pow_add]
    ac_rfl
  · intro _
    have mul {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : a * b % 2 = 1 := by
      rw [Nat.mul_mod, ha, hb]
    exact mul (mul nm wm) xm

def common (ls : List Lane) : Nat := (ls.map Lane.bits).min?.getD 38

def Lane.norm (d : Nat) (l : Lane) : Int := l.coeff / 2^d

def normalized (ls : List Lane) : List Int := ls.map (Lane.norm (common ls))

private theorem common_spec (ls : List Lane) :
    common ls ≤ 38 ∧ (∀ l ∈ ls, common ls ≤ l.bits) ∧
    (common ls < 38 → ∃ l ∈ ls, l.bits = common ls) := by
  unfold common
  cases eq : (ls.map Lane.bits).min? with
  | none =>
    have := List.min?_eq_none_iff.mp eq
    simp_all
  | some d =>
    obtain ⟨mem, le⟩ := List.min?_eq_some_iff.mp eq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
    exact ⟨l.factor.1, fun _ h => le _ (List.mem_map_of_mem h), fun _ => ⟨l, hl, rfl⟩⟩

theorem Lane.restore {l : Lane} {d : Nat} (le : d ≤ l.bits) :
    l.norm d * 2^d = l.coeff := by
  apply Int.ediv_mul_cancel
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl]
  obtain ⟨c, _, eq, _⟩ := l.factor.2.2
  rw [eq]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ le) _

theorem Lane.odd_iff {l : Lane} {d : Nat} (le : d ≤ l.bits) :
    (l.norm d).natAbs % 2 = 1 ↔ l.bits = d ∧ d < 38 := by
  obtain ⟨bound, zero, c, _, eq, odd⟩ := l.factor
  have h := congrArg Int.natAbs (restore le)
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl, eq,
    ← Nat.pow_sub_mul_pow 2 le, ← Nat.mul_assoc] at h
  have n := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) h
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · by_cases z : l.coeff = 0
    · simp [norm, z, zero.mpr z]
    · have := mt zero.mp z
      simp [n, odd z, show l.bits < 38 by omega]
  · have pos : 1 ≤ l.bits - d := by omega
    rw [n, ← Nat.sub_add_cancel pos, Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- Only an odd E2M1 factor and two odd significands remain. -/
theorem Lane.odd_bound {l : Lane} {d : Nat} (le : d ≤ l.bits)
    (odd : (l.norm d).natAbs % 2 = 1) : (l.norm d).natAbs ≤ 675 := by
  obtain ⟨rfl, _⟩ := (odd_iff le).mp odd
  obtain ⟨c, cap, eq, _⟩ := l.factor.2.2
  have h := congrArg Int.natAbs (restore le)
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl, eq] at h
  exact Nat.le_trans (Nat.le_of_eq (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h)) cap

/-- Zero when there are no odd entries. -/
def least (cs : List Int) : Nat :=
  ((cs.map Int.natAbs).filter (fun v => v % 2 == 1)).min?.getD 0

private theorem least_le {cs : List Int} {c : Int} (mem : c ∈ cs)
    (odd : c.natAbs % 2 = 1) : least cs ≤ c.natAbs := by
  unfold least
  cases eq : ((cs.map Int.natAbs).filter (fun v => v % 2 == 1)).min? with
  | none => exact Nat.zero_le _
  | some m =>
    exact (List.min?_eq_some_iff.mp eq).2 _
      (List.mem_filter.mpr ⟨List.mem_map_of_mem mem, beq_iff_eq.mpr odd⟩)

private theorem common_lt {ls : List Lane} (nz : l1 (normalized ls) ≠ 0) :
    common ls < 38 := by
  apply Nat.lt_of_not_ge
  intro high
  apply nz
  have zeros : normalized ls = ls.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro l hl
    have := (common_spec ls).2.1 l hl
    have := l.factor.1
    simp [Lane.norm, l.factor.2.1.mp (by omega)]
  rw [zeros, List.map_const']
  simp [l1, List.sum_replicate_nat]

private theorem least_spec {ls : List Lane} (nz : l1 (normalized ls) ≠ 0) :
    ∃ c ∈ normalized ls, c.natAbs % 2 = 1 ∧ c.natAbs = least (normalized ls) ∧
      c.natAbs ≤ 675 := by
  obtain ⟨_, le, hit⟩ := common_spec ls
  have low := common_lt nz
  obtain ⟨l, hl, eq⟩ := hit low
  have odd := (Lane.odd_iff (le l hl)).mpr ⟨eq, low⟩
  let xs := ((normalized ls).map Int.natAbs).filter (fun v => v % 2 == 1)
  have witness : (l.norm (common ls)).natAbs ∈ xs :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_map_of_mem hl), beq_iff_eq.mpr odd⟩
  cases eqm : xs.min? with
  | none =>
    rw [List.min?_eq_none_iff.mp eqm] at witness
    contradiction
  | some m =>
    obtain ⟨mem, parity⟩ := List.mem_filter.mp (List.min?_mem eqm)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    have oddc := beq_iff_eq.mp parity
    refine ⟨c, hc, oddc, ?_, ?_⟩
    · change _ = xs.min?.getD 0
      rw [eqm]
      rfl
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact Lane.odd_bound (le a ha) oddc

/-- Exact signed sums attainable with one arbitrary E2M1 nibble per lane. -/
inductive Attain : List Int → Int → Prop where
  | nil : Attain [] 0
  | cons {c cs z} (x : Nibble) (tail : Attain cs z) :
      Attain (c :: cs) (c * mxfp4Int2 x.val + z)

private theorem odd_nibble : ∀ n : Nibble,
    mxfp4Int2 n.val % 2 = 1 → (mxfp4Int2 n.val).natAbs ≤ 3 := by
  decide +kernel

/-- Every odd product sacrifices at least nine units of activation magnitude. -/
theorem Attain.bound {cs : List Int} {z : Int} (h : Attain cs z) :
    z.natAbs ≤ 12 * l1 cs ∧ (z % 2 = 1 →
      ∃ c ∈ cs, c.natAbs % 2 = 1 ∧ z.natAbs + 9 * c.natAbs ≤ 12 * l1 cs) := by
  induction h with
  | nil => exact ⟨by decide, by decide⟩
  | @cons c cs z x _ ih =>
    have tri := Int.natAbs_add_le (c * mxfp4Int2 x.val) z
    rw [Int.natAbs_mul] at tri
    have := mxfp4_int2_bound x.val
    have big := Nat.mul_le_mul_left c.natAbs
      (show (mxfp4Int2 x.val).natAbs ≤ 12 by omega)
    rw [show l1 (c :: cs) = c.natAbs + l1 cs by rfl]
    refine ⟨by omega, ?_⟩
    intro odd
    by_cases tail : z % 2 = 1
    · obtain ⟨a, ha, parity, cap⟩ := ih.2 tail
      exact ⟨a, List.mem_cons_of_mem _ ha, parity, by omega⟩
    · have head : c * mxfp4Int2 x.val % 2 = 1 := by omega
      rw [Int.mul_emod] at head
      have cp : c % 2 ≠ 0 := fun e => by simp [e] at head
      have xp : mxfp4Int2 x.val % 2 ≠ 0 := fun e => by simp [e] at head
      have small := Nat.mul_le_mul_left c.natAbs (odd_nibble x (by omega))
      exact ⟨c, List.mem_cons_self, by omega, by omega⟩

private theorem match_sign (c : Int) :
    (∃ x : Nibble, c * mxfp4Int2 x.val = 12 * (c.natAbs : Int)) ∧
    (∃ x : Nibble, c * mxfp4Int2 x.val = 3 * (c.natAbs : Int)) := by
  rcases Int.natAbs_eq c with h | h
  · refine ⟨⟨7, ?_⟩, ⟨3, ?_⟩⟩
    · change c * 12 = _
      omega
    · change c * 3 = _
      omega
  · refine ⟨⟨15, ?_⟩, ⟨11, ?_⟩⟩
    · change c * (-12) = _
      omega
    · change c * (-3) = _
      omega

theorem Attain.top (cs : List Int) : Attain cs (12 * (l1 cs : Int)) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨x, eq⟩ := (match_sign c).1
    have h := Attain.cons (c := c) x ih
    rwa [eq, ← Int.mul_add, ← Int.natCast_add] at h

theorem Attain.probe {a : Int} {cs : List Int} (mem : a ∈ cs) :
    Attain cs (12 * (l1 cs : Int) - 9 * (a.natAbs : Int)) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [show l1 (c :: cs) = c.natAbs + l1 cs by rfl]
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨x, eq⟩ := (match_sign a).2
      have h := Attain.cons (c := a) x (top cs)
      rw [eq] at h
      rw [show 12 * ((a.natAbs + l1 cs : Nat) : Int) - 9 * (a.natAbs : Int) =
          3 * (a.natAbs : Int) + 12 * (l1 cs : Int) by omega]
      exact h
    · obtain ⟨x, eq⟩ := (match_sign c).1
      have h := Attain.cons (c := c) x (ih tail)
      rw [eq, ← Int.add_sub_assoc, ← Int.mul_add, ← Int.natCast_add] at h
      exact h

def maxOdd (cs : List Int) : Nat := 12 * l1 cs - 9 * least cs

theorem Attain.odd_bound {cs : List Int} {z : Int} (h : Attain cs z)
    (odd : z % 2 = 1) : z.natAbs ≤ maxOdd cs := by
  obtain ⟨c, mem, parity, cap⟩ := h.bound.2 odd
  have := least_le mem parity
  unfold maxOdd
  omega

/-- The upper bound is attained even when every lane must be present. -/
theorem maxOdd_exact {ls : List Lane} (nz : l1 (normalized ls) ≠ 0) :
    let cs := normalized ls
    maxOdd cs % 2 = 1 ∧ Attain cs (maxOdd cs : Int) ∧
    ∀ z, Attain cs z → z % 2 = 1 → z.natAbs ≤ maxOdd cs := by
  obtain ⟨c, mem, parity, eq, _⟩ := least_spec nz
  have h := Attain.probe mem
  have cap : c.natAbs ≤ l1 (normalized ls) := by
    obtain ⟨left, right, eq⟩ := List.append_of_mem mem
    simp only [eq, l1, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
    omega
  dsimp only
  refine ⟨?_, ?_, fun _ t => t.odd_bound⟩
  · unfold maxOdd
    omega
  · rw [show (maxOdd (normalized ls) : Int) =
        12 * (l1 (normalized ls) : Int) - 9 * (c.natAbs : Int) by unfold maxOdd; omega]
    exact h

/-! ## Relating the integer model to the typed input and all its parts -/

private theorem Attain.scale (cs : List Int) (k z : Int) :
    Attain (cs.map (fun c => c * k)) z ↔ ∃ y, Attain cs y ∧ z = y * k := by
  induction cs generalizing z with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨0, .nil, by simp⟩
    · rintro ⟨_, h, rfl⟩
      cases h
      rw [Int.zero_mul]
      exact .nil
  | cons c cs ih =>
    rw [List.map_cons]
    constructor
    · intro h
      cases h with
      | cons x tail =>
        obtain ⟨y, hy, rfl⟩ := (ih _).mp tail
        exact ⟨_, .cons x hy, by rw [Int.add_mul, Int.mul_right_comm c]⟩
    · rintro ⟨y, h, rfl⟩
      cases h with
      | cons x tail =>
        rw [Int.add_mul, Int.mul_right_comm c]
        exact .cons x ((ih _).mpr ⟨_, tail, rfl⟩)

theorem normalized_restore (ls : List Lane) :
    (normalized ls).map (fun c => c * 2^common ls) = ls.map Lane.coeff := by
  rw [normalized, List.map_map]
  exact List.map_congr_left (fun l hl => Lane.restore ((common_spec ls).2.1 l hl))

theorem attainable (ls : List Lane) (z : Int) :
    Attain (ls.map Lane.coeff) z ↔
      ∃ y, Attain (normalized ls) y ∧ z = y * 2^common ls := by
  rw [← Attain.scale, normalized_restore]

private def pair (w x : Scale) (p : Nibble × Nibble) : Pair :=
  (mxfp4Int2 p.1.val * e4m3Int512 w.val, mxfp4Int2 p.2.val * e4m3Int512 x.val)

private theorem pair_prod (w x : Scale) (p : Nibble × Nibble) :
    (pair w x p).1 * (pair w x p).2 =
      (Lane.mk p.1 w x).coeff * mxfp4Int2 p.2.val := by
  unfold pair Lane.coeff
  dsimp only
  ac_rfl

/-- A permuted subcollection either uses this occurrence or leaves it
in the complement. The alternatives allow repeated equal pairs. -/
private theorem part_cons {p : Pair} {ps qs : List Pair} (part : Part ps (p :: qs)) :
    Part ps qs ∨ ∃ rs, Part rs qs ∧ dot ps = p.1 * p.2 + dot rs := by
  obtain ⟨rest, order⟩ := part
  rcases List.mem_append.mp (order.symm.subset List.mem_cons_self) with left | right
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem left
    right
    refine ⟨a ++ b, ⟨rest, ?_⟩, ?_⟩
    · exact ((List.perm_middle.symm.append_right rest).trans order).cons_inv
    · rw [dot_append, dot_append]
      change dot a + (p.1 * p.2 + dot b) = _
      omega
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem right
    left
    refine ⟨a ++ b, ?_⟩
    rw [← List.append_assoc] at order ⊢
    exact (List.perm_middle.symm.trans order).cons_inv

private def cells (bs : List Block) : List (Lane × Nibble) :=
  bs.flatMap (fun b => b.lanes.map (fun p => (⟨p.1, b.weight, b.activation⟩, p.2)))

private def readCell (p : Lane × Nibble) : Pair :=
  pair p.1.weight p.1.activation (p.1.code, p.2)

private theorem part_cells {ps : List Pair} {as : List (Lane × Nibble)}
    (part : Part ps (as.map readCell)) :
    Attain (as.map (fun p => p.1.coeff)) (dot ps) := by
  induction as generalizing ps with
  | nil =>
    obtain ⟨rest, order⟩ := part
    have := order.length_eq
    simp at this
    rw [this.1]
    exact .nil
  | cons p as ih =>
    rw [List.map_cons] at part ⊢
    rcases part_cons part with skip | ⟨rs, used, eq⟩
    · have h := Attain.cons (c := p.1.coeff) 0 (ih skip)
      rwa [show mxfp4Int2 (0 : Nibble).val = 0 by decide, Int.mul_zero, Int.zero_add] at h
    · rw [eq, readCell, pair_prod]
      exact .cons p.2 (ih used)

/-- Missing lanes use zero. This covers every paired subcollection in
any order, even if the chosen lanes cross block boundaries. -/
theorem part_attain {ps : List Pair} {bs : List Block} (part : Part ps (decode bs)) :
    Attain ((lanes (bs.map fixed)).map Lane.coeff) (dot ps) := by
  have dec : (cells bs).map readCell = decode bs := by
    unfold cells decode
    rw [List.map_flatMap]
    apply congrArg (fun f => bs.flatMap f)
    funext b
    simp only [List.map_map, Block.decode, scale, Block.raw]
    rfl
  have cs : (cells bs).map (fun p => p.1.coeff) = (lanes (bs.map fixed)).map Lane.coeff := by
    simp only [cells, lanes, fixed, List.flatMap_map, List.map_flatMap, List.map_map,
      Function.comp_def]
  rw [← cs]
  exact part_cells (by rw [dec]; exact part)

private theorem Attain.cut {cs rs : List Int} {z : Int} (h : Attain (cs ++ rs) z) :
    ∃ a b, Attain cs a ∧ Attain rs b ∧ z = a + b := by
  induction cs generalizing z with
  | nil => exact ⟨0, z, .nil, h, by simp⟩
  | cons c cs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons x tail =>
      obtain ⟨a, b, left, right, rfl⟩ := ih tail
      exact ⟨_, b, .cons x left, right, (Int.add_assoc ..).symm⟩

private theorem fill (w x : Scale) {ns : List Nibble} {z : Int}
    (h : Attain (ns.map (fun n => (Lane.mk n w x).coeff)) z) :
    ∃ ps : List (Nibble × Nibble), ps.map Prod.fst = ns ∧ dot (ps.map (pair w x)) = z := by
  induction ns generalizing z with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl⟩
  | cons n ns ih =>
    rw [List.map_cons] at h
    cases h with
    | cons a tail =>
      obtain ⟨ps, eq, sum⟩ := ih tail
      refine ⟨(n, a) :: ps, by simp [eq], ?_⟩
      change (pair w x (n, a)).1 * (pair w x (n, a)).2 + dot (ps.map (pair w x)) = _
      rw [pair_prod, sum]

/-- Every attainable value is the complete dot of genuine width-16 blocks,
with exactly the original scale pairs and weight nibble sequence. -/
theorem realize {row : List Fixed} {z : Int} (h : Attain ((lanes row).map Lane.coeff) z) :
    ∃ bs : List Block, bs.map fixed = row ∧ dot (decode bs) = z := by
  induction row generalizing z with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl⟩
  | cons b row ih =>
    change Attain (((b.codes.map (fun n => Lane.mk n b.weight b.activation)) ++
      lanes row).map Lane.coeff) z at h
    rw [List.map_append, List.map_map] at h
    obtain ⟨a, c, left, right, rfl⟩ := h.cut
    obtain ⟨ps, eq, sum⟩ := fill b.weight b.activation left
    obtain ⟨bs, fixedEq, total⟩ := ih right
    have width : ps.length = 16 := by simpa [← eq] using b.width
    let head : Block := ⟨b.weight, b.activation, ps, width⟩
    have block : dot head.decode = a := by
      simp only [head, Block.decode, scale, Block.raw, List.map_map]
      exact sum
    refine ⟨head :: bs, ?_, ?_⟩
    · rw [List.map_cons, fixedEq]
      simp [fixed, head, eq]
    · change dot (head.decode ++ decode bs) = _
      rw [dot_append, block, total]

/-! ## Binary32 exactness -/

/-- The finite magnitude code for |z| · 2⁻²⁰ counts binary32 grid units
of 2⁻¹⁴⁹. The sign is negative exactly when z < 0. -/
def On32 (z : Int) : Prop :=
  ∃ k < binary32.inf, value binary32.n k = z.natAbs * 2^(binary32.q - 20)

private theorem shifted {z : Int} {d : Nat} (hd : d ≤ 38)
    (cap : z.natAbs < 2^25) (odd : z % 2 = 1 → z.natAbs < 2^24) :
    On32 (z * 2^d) := by
  unfold On32
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl, Nat.mul_assoc,
    ← Nat.pow_add]
  have room : z.natAbs * 2^(d + (binary32.q - 20)) ≤ value binary32.n (binary32.inf - 1) :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt cap)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hd (binary32.q - 20)))) (by decide)
  by_cases even : 2 ∣ z.natAbs
  · obtain ⟨m, eq⟩ := even
    rw [eq, Nat.mul_comm 2 m, Nat.mul_assoc, ← Nat.pow_succ'] at room ⊢
    apply EFT.exists_code_of_mant binary32 _ room
    change m < 2^24
    omega
  · exact EFT.exists_code_of_mant binary32 (odd (by omega)) room

/-- An odd normalized sum must fit in the significand, regardless of
the exponent or the row length. -/
theorem On32.odd {z : Int} {d : Nat} (h : On32 (z * 2^d)) (odd : z % 2 = 1) :
    z.natAbs < 2^24 := by
  obtain ⟨k, _, eq⟩ := h
  rw [Dyadic.fields, Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl,
    Nat.mul_assoc, ← Nat.pow_add] at eq
  have m : Dyadic.mant binary32.n k < 2^24 := by
    have := Nat.mod_lt k binary32.nt
    change _ < 2 * binary32.n
    unfold Dyadic.mant
    split <;> omega
  have le : Dyadic.shift binary32.n k ≤ d + (binary32.q - 20) := by
    apply Nat.le_of_not_gt
    intro high
    have even : 2 ∣ z.natAbs := by
      apply Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos (d + (binary32.q - 20)))
      rw [← eq, ← Nat.pow_succ']
      exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 high) _
    omega
  have lt := Nat.mul_lt_mul_of_pos_right m (Nat.two_pow_pos (Dyadic.shift binary32.n k))
  rw [eq] at lt
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)))

/-- Test the fixed row once. Empty and all-zero rows have maximum zero. -/
def check (row : List Fixed) : Bool :=
  decide (maxOdd (normalized (lanes row)) < 2^24)

/-- Equality at the cutoff is impossible because every maximum is a
multiple of three. An inclusive comparison is equivalent. -/
theorem check_le_iff (row : List Fixed) :
    check row = true ↔ maxOdd (normalized (lanes row)) ≤ 2^24 := by
  rw [check, decide_eq_true_iff]
  unfold maxOdd
  omega

/-- A passing row also has every even normalized sum below 2²⁵. -/
theorem even_room {row : List Fixed} (ok : check row = true) :
    12 * l1 (normalized (lanes row)) < 2^25 := by
  by_cases z : l1 (normalized (lanes row)) = 0
  · omega
  obtain ⟨_, _, _, eq, cap⟩ := least_spec z
  have odd : maxOdd (normalized (lanes row)) < 2^24 := of_decide_eq_true ok
  unfold maxOdd at odd
  omega

def Certified (bs : List Block) : Prop :=
  ∀ ⦃ps⦄, Part ps (decode bs) → On32 (dot ps)

theorem certified {bs : List Block} (ok : check (bs.map fixed) = true) : Certified bs := by
  intro ps part
  obtain ⟨z, h, eq⟩ := (attainable _ _).mp (part_attain part)
  rw [eq]
  apply shifted (common_spec _).1 (Nat.lt_of_le_of_lt h.bound.1 (even_room ok))
  intro odd
  exact Nat.lt_of_le_of_lt (h.odd_bound odd) (of_decide_eq_true ok)

/-- A rejection always has a positive counterexample using the full row.
Its exact magnitude is the maximum odd normalized sum back on the grid. -/
theorem reject {row : List Fixed} (bad : check row = false) :
    ∃ bs : List Block, bs.map fixed = row ∧
      dot (decode bs) = (maxOdd (normalized (lanes row)) : Int) * 2^common (lanes row) ∧
      ¬ On32 (dot (decode bs)) := by
  have big : 2^24 ≤ maxOdd (normalized (lanes row)) := by
    simpa [check] using bad
  have nz : l1 (normalized (lanes row)) ≠ 0 := by
    unfold maxOdd at big
    omega
  obtain ⟨odd, witness, _⟩ := maxOdd_exact nz
  obtain ⟨bs, eq, sum⟩ := realize ((attainable _ _).mpr ⟨_, witness, rfl⟩)
  refine ⟨bs, eq, sum, ?_⟩
  rw [sum]
  intro h
  have := h.odd (by omega)
  omega

/-- Necessary even for the final dot alone, with every choice of the
raw activation nibbles and no assumption on the number of blocks. -/
theorem check_iff (row : List Fixed) :
    check row = true ↔ ∀ bs : List Block, bs.map fixed = row → On32 (dot (decode bs)) := by
  constructor
  · intro ok bs eq
    exact certified (bs := bs) (by rwa [eq]) ⟨[], by simp⟩
  · intro all
    cases eq : check row with
    | true => rfl
    | false =>
      obtain ⟨bs, fixedEq, _, fail⟩ := reject eq
      exact False.elim (fail (all bs fixedEq))

/-- The same test covers arbitrary paired subcollections, multiplicities
and permutations. This includes all intermediate sums of disjoint tiles. -/
theorem check_parts_iff (row : List Fixed) :
    check row = true ↔ ∀ bs : List Block, bs.map fixed = row → Certified bs := by
  constructor
  · intro ok bs eq
    exact certified (by rwa [eq])
  · intro all
    exact (check_iff row).mpr (fun bs eq => all bs eq ⟨[], by simp⟩)

/-! ## Nearest-even binary32 reductions -/

open NVBound Fused IEEE754

theorem On32.code {z : Int} (h : On32 z) :
    rn32 z < binary32.inf ∧ value binary32.n (rn32 z) = z.natAbs * 2^(binary32.q - 20) := by
  obtain ⟨k, fin, eq⟩ := h
  have hit : rn32 z = k := by
    rw [rn32, ← eq, ← Nat.one_mul (value binary32.n k)]
    exact round_exact _ (by decide) (Nat.le_of_lt fin)
  exact hit.symm ▸ (show k < binary32.inf ∧
    value binary32.n k = z.natAbs * 2^(binary32.q - 20) from ⟨fin, eq⟩)

/-- Interpret z in binary32 least-subnormal units with canonical +0. -/
def exact32 (z : Int) : Exact :=
  .finite (z * ↑(2^(binary32.q - 20) : Nat)) (decide (z < 0))

theorem On32.read {z : Int} (h : On32 z) :
    Fused.read binary32 (direct z) = exact32 z := by
  obtain ⟨fin, eq⟩ := h.code
  rw [direct, read_pack _ (Nat.lt_trans fin binary32.room),
    ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt fin)), ite_eq_right (Nat.ne_of_lt fin),
    eq, Int.natCast_mul, exact32]
  simp only [decide_eq_true_eq, ← Int.neg_mul]
  split <;> congr 2 <;> omega

private theorem on32_of_read {w : Nat} {z : Int}
    (h : Fused.read binary32 w = exact32 z) : On32 z := by
  simp only [Fused.read, exact32] at h
  split at h
  · contradiction
  split at h
  · contradiction
  refine ⟨w % binary32.sign, by omega, ?_⟩
  have eq := congrArg Int.natAbs (Exact.finite.inj h).1
  split at eq <;> simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] using eq

private theorem neg_scale (v : Int) (s : Bool) (n : Nat) :
    negative (v * ↑(2^n : Nat)) s = negative v s := by
  have pos : (0 : Int) < ↑(2^n : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have sign := Int.mul_lt_mul_right (b := v) (c := 0) pos
  rw [Int.zero_mul] at sign
  simp only [negative, sign, Int.mul_eq_zero, Int.ne_of_gt pos, or_false]

theorem add32 {a b : Int} (ha : On32 a) (hb : On32 b) (hs : On32 (a + b)) (nan : Nat) :
    fadd binary32 .rn nan (direct a) (direct b) = direct (a + b) := by
  have sign : negative (a + b)
      (negative a (decide (a < 0)) && negative b (decide (b < 0))) = decide (a + b < 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [negative]
    omega
  rw [fadd, ha.read, hb.read]
  simp only [exact32, addExact, ite_eq_right (by decide : RMode.rn ≠ RMode.rd), Exact.scale,
    writeMode, ← Int.add_mul, neg_scale, sign, Int.natAbs_mul, Int.natAbs_natCast,
    roundMag_rn, direct]
  rw [← hs.code.2, Nat.mul_comm _ (2^binary32.q),
    round_exact binary32 (Nat.two_pow_pos _) (Nat.le_of_lt hs.code.1)]

/-- Leaves convert their exact signed dot once. Internal nodes use
the ISA-independent IEEE754 binary32 addition in nearest-even mode. -/
def run (nan : Nat) : Tree → Nat
  | .tile ps => direct (dot ps)
  | .add l r => fadd binary32 .rn nan (run nan l) (run nan r)

theorem Certified.run_eq {bs : List Block} {t : Tree} (ok : Certified bs)
    (part : Part t.lanes (decode bs)) (nan : Nat) :
    run nan t = direct (dot t.lanes) := by
  induction t with
  | tile => rfl
  | add l r il ir =>
    have full := ok part
    obtain ⟨rest, order⟩ := part
    rw [Tree.lanes] at order
    have left : Part l.lanes (decode bs) :=
      ⟨r.lanes ++ rest, by rw [← List.append_assoc]; exact order⟩
    have right : Part r.lanes (decode bs) :=
      ⟨l.lanes ++ rest, by
        rw [← List.append_assoc]
        exact (List.perm_append_comm.append_right rest).trans order⟩
    rw [Tree.lanes, dot_append] at full ⊢
    rw [run, il left, ir right, add32 (ok left) (ok right) full]

/-- A passing row yields the direct binary32 word for every grouping and
permutation. The result is exact, including cancellation to +0. -/
theorem Certified.correct {bs : List Block} {t : Tree} (ok : Certified bs)
    (order : t.lanes.Perm (decode bs)) (nan : Nat) :
    run nan t = direct (dot (decode bs)) ∧
    Fused.read binary32 (run nan t) = exact32 (dot (decode bs)) := by
  have eq : dot t.lanes = dot (decode bs) :=
    (order.map (fun p : Pair => p.1 * p.2)).foldr_eq' (f := Int.add)
      (fun _ _ _ _ _ => Int.add_left_comm ..) 0
  rw [ok.run_eq (t := t) ⟨[], by simpa⟩, eq]
  exact ⟨rfl, (ok ⟨[], by simp⟩).read⟩

/-- The test is equivalent to exact signed readback at every node of
every permitted reduction. The converse already holds for a single tile. -/
theorem check_trees_iff (row : List Fixed) :
    check row = true ↔ ∀ (bs : List Block) (t : Tree), bs.map fixed = row →
      Part t.lanes (decode bs) → ∀ nan, Fused.read binary32 (run nan t) = exact32 (dot t.lanes) := by
  constructor
  · intro ok bs t eq part nan
    have cert := (check_parts_iff row).mp ok bs eq
    rw [cert.run_eq part]
    exact (cert part).read
  · intro all
    apply (check_iff row).mpr
    intro bs eq
    exact on32_of_read (all bs (.tile (decode bs)) eq ⟨[], by simp [Tree.lanes]⟩ 0)

/-! ## One-pass test with signed 64-bit headroom -/

/-- Raw grid units avoid a second pass for normalization. At the minimum
valuation d, this limit is 2²⁴·2ᵈ + 9|a|. Larger valuations have limit at
least 2²⁵·2ᵈ, which a passing row cannot reach. A zero contributes 2⁶². -/
def Lane.limit (l : Lane) : Nat :=
  2^24 * 2^l.bits + 9 * l.coeff.natAbs

/-- The cap 2⁶² equals the zero-lane limit. All nonzero valuations are at
most 37, and 9|a| is below 2⁴³, so every other limit is strictly smaller.
Saturation therefore forces rejection even in the equality case. -/
def step (p : Nat × Nat) (l : Lane) : Nat × Nat :=
  (min (2^62) (p.1 + 12 * l.coeff.natAbs), min p.2 l.limit)

private def stepCode (scaleProduct scaleBits : Nat) (p : Nat × Nat) (n : Nibble) :=
  let a := (mxfp4Int2 n.val).natAbs * scaleProduct
  let k := if a = 0 then 38 else nibbleBits n + scaleBits
  (min (2^62) (p.1 + 12 * a), min p.2 (2^(24+k) + 9 * a))

/-- Compute the common scale product and low-bit count once per block.
The scan then needs only two running fields and the next nibble. -/
def stepBlock (p : Nat × Nat) (b : Fixed) :=
  let scaleProduct := NVEven.units b.weight * NVEven.units b.activation
  let scaleBits := NVEven.bits b.weight + NVEven.bits b.activation
  b.codes.foldl (stepCode scaleProduct scaleBits) p

def scan (row : List Fixed) : Bool :=
  let p := row.foldl stepBlock (0, 2^62)
  decide (p.1 < p.2)

private theorem step_eq (w x : Scale) (p : Nat × Nat) (n : Nibble) :
    step p ⟨n, w, x⟩ =
    stepCode (NVEven.units w * NVEven.units x) (NVEven.bits w + NVEven.bits x) p n := by
  have eq : (Lane.mk n w x).coeff.natAbs =
      (mxfp4Int2 n.val).natAbs * (NVEven.units w * NVEven.units x) := by
    simp only [Lane.coeff, NVEven.scale_units, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc]
  simp only [step, Lane.limit, Lane.bits, stepCode, ← eq, Int.natAbs_eq_zero,
    Nat.add_assoc (nibbleBits _), Nat.pow_add]

theorem fold_eq (row : List Fixed) :
    row.foldl stepBlock (0, 2^62) = (lanes row).foldl step (0, 2^62) := by
  simp only [lanes, List.foldl_flatMap, List.foldl_map, step_eq]
  rfl

theorem Lane.raw_bound (l : Lane) : 12 * l.coeff.natAbs < 2^43 := by
  have scale : (e4m3Int512 l.activation.val).natAbs ≤ 229376 := by
    have := e4m3_int512_bound l.activation.val
    omega
  rw [coeff, Int.natAbs_mul]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (elem_bound l.code l.weight) scale)) (by decide)

theorem Lane.limit_bound (l : Lane) : l.limit ≤ 2^62 ∧ (l.limit = 2^62 ↔ l.coeff = 0) := by
  by_cases zero : l.coeff = 0
  · rw [limit, l.factor.2.1.mpr zero, zero]
    decide
  · have h := l.factor.1
    have := mt l.factor.2.1.mp zero
    have shift := Nat.pow_le_pow_right (by decide : 0 < 2) (show l.bits ≤ 37 by omega)
    have := l.raw_bound
    unfold limit
    omega

/-- Each state's two fields and even the next sum *before* saturation
fit in a signed 64-bit word. Every shift count in the limit is at most 62. -/
theorem scan_bounds (ls : List Lane) (l : Lane) :
    let p := ls.foldl step (0, 2^62)
    p.1 ≤ 2^62 ∧ p.2 ≤ 2^62 ∧ p.1 + 12 * l.coeff.natAbs < 2^63 ∧
    l.limit ≤ 2^62 ∧ 24 + l.bits ≤ 62 := by
  have bounded (xs : List Lane) (p : Nat × Nat) (ha : p.1 ≤ 2^62) (hb : p.2 ≤ 2^62) :
      (xs.foldl step p).1 ≤ 2^62 ∧ (xs.foldl step p).2 ≤ 2^62 := by
    induction xs generalizing p with
    | nil => exact ⟨ha, hb⟩
    | cons c xs ih =>
      exact ih (step p c) (Nat.min_le_left ..) (Nat.le_trans (Nat.min_le_left ..) hb)
  obtain ⟨ha, hb⟩ := bounded ls (0, 2^62) (by decide) (by decide)
  have := l.raw_bound
  have := l.factor.1
  exact ⟨ha, hb, by omega, l.limit_bound.1, by omega⟩

private theorem scan_spec (ls : List Lane) (a c : Nat) (hc : c ≤ 2^62) :
    let p := ls.foldl step (a, c)
    p.1 < p.2 ↔ a + 12 * l1 (ls.map Lane.coeff) < c ∧
      ∀ l ∈ ls, a + 12 * l1 (ls.map Lane.coeff) < l.limit := by
  induction ls generalizing a c with
  | nil => simp [l1]
  | cons l ls ih =>
    dsimp only at ih
    simp only [List.foldl_cons, step, List.forall_mem_cons]
    rw [ih _ _ (by omega), show l1 ((l :: ls).map Lane.coeff) =
      l.coeff.natAbs + l1 (ls.map Lane.coeff) by rfl]
    by_cases full : 2^62 ≤ a + 12 * l.coeff.natAbs
    · rw [Nat.min_eq_left full]
      exact iff_of_false (fun h => by have := h.1; omega) (fun h => by have := h.1; omega)
    rw [Nat.min_eq_right (by omega), Nat.lt_min]
    simp only [Nat.mul_add, Nat.add_assoc, and_assoc]

private theorem raw_total (ls : List Lane) :
    12 * l1 (ls.map Lane.coeff) = 12 * l1 (normalized ls) * 2^common ls := by
  have aux (cs : List Int) (d : Nat) :
      l1 (cs.map (fun c => c * 2^d)) = l1 cs * 2^d := by
    induction cs with
    | nil => simp [l1]
    | cons c cs ih =>
      change (c * 2^d).natAbs + l1 (cs.map (fun c => c * 2^d)) = (c.natAbs + l1 cs) * 2^d
      rw [ih, Int.natAbs_mul, Int.natAbs_pow, Nat.add_mul]
      rfl
  rw [Nat.mul_assoc, ← aux, normalized_restore]

private theorem Lane.limit_eq {l : Lane} {d : Nat} (eq : l.bits = d) :
    l.limit = (2^24 + 9 * (l.norm d).natAbs) * 2^d := by
  have h := congrArg Int.natAbs (Lane.restore (Nat.le_of_eq eq.symm))
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl] at h
  rw [limit, eq, ← h, Nat.add_mul, Nat.mul_assoc 9]

/-- The saturating implementation accepts exactly the same rows as the
normalized maximum test. It avoids dividing coefficients by the common factor. -/
theorem scan_eq (row : List Fixed) : scan row = check row := by
  apply Bool.eq_iff_iff.mpr
  let ls := lanes row
  let cs := normalized ls
  let d := common ls
  have pos := Nat.two_pow_pos d
  have le := (common_spec ls).2.1
  have test : scan row = true ↔ 12 * l1 cs * 2^d < 2^62 ∧
      ∀ l ∈ ls, 12 * l1 cs * 2^d < l.limit := by
    unfold scan
    have spec := scan_spec ls 0 _ (Nat.le_refl _)
    dsimp only at spec ⊢
    rw [fold_eq, decide_eq_true_iff, spec, Nat.zero_add, raw_total]
  rw [test]
  constructor
  · intro h
    apply decide_eq_true
    change maxOdd cs < 2^24
    by_cases z : l1 cs = 0
    · simp [maxOdd, z]
    obtain ⟨c, mem, odd, eq, _⟩ := least_spec z
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
    have hit := ((Lane.odd_iff (le l hl)).mp odd).1
    have cap := h.2 l hl
    rw [Lane.limit_eq hit] at cap
    have small := Nat.lt_of_mul_lt_mul_right cap
    change (l.norm d).natAbs = least cs at eq
    change 12 * l1 cs < 2^24 + 9 * (l.norm d).natAbs at small
    unfold maxOdd
    omega
  · intro ok
    have odd : maxOdd cs < 2^24 := of_decide_eq_true ok
    have even : 12 * l1 cs < 2^25 := even_room ok
    have below := Nat.mul_lt_mul_of_pos_right even pos
    have cap : 12 * l1 cs * 2^d < 2^62 := by
      by_cases z : l1 cs = 0
      · simp [z]
      have low : d ≤ 37 := Nat.le_of_lt_succ (common_lt z)
      exact Nat.lt_of_lt_of_le below
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) low))
    refine ⟨cap, ?_⟩
    intro l hl
    by_cases zero : l.coeff = 0
    · rwa [l.limit_bound.2.mpr zero]
    rcases Nat.eq_or_lt_of_le (le l hl) with eq | lt
    · have nz := mt l.factor.2.1.mp zero
      have hi := l.factor.1
      have parity := (Lane.odd_iff (le l hl)).mpr ⟨eq.symm, by omega⟩
      have min : least cs ≤ (l.norm d).natAbs :=
        least_le (List.mem_map_of_mem hl) parity
      rw [Lane.limit_eq eq.symm]
      apply Nat.mul_lt_mul_of_pos_right _ pos
      unfold maxOdd at odd
      change 12 * l1 cs < 2^24 + 9 * (l.norm d).natAbs
      omega
    · have shift := Nat.pow_le_pow_right (by decide : 0 < 2) (show d + 1 ≤ l.bits from lt)
      rw [Nat.pow_succ] at shift
      unfold Lane.limit
      omega

/-! ## Tight examples -/

/-- Vary one negative weight between codes 9 and 11. The other nonzero
coefficient magnitudes are 3, 338, 279552 and 1118208. -/
def boundary (n : Nibble) : List Fixed :=
  [⟨1, 1, n :: 3 :: List.replicate 14 0, by simp⟩,
   ⟨13, 13, 2 :: List.replicate 15 0, by simp⟩,
   ⟨53, 46, 3 :: 7 :: List.replicate 14 0, by simp⟩]

/-- The even maximum crosses 2²⁴, yet the odd maximum just fits. -/
theorem boundary_pass :
    12 * l1 (normalized (lanes (boundary 9))) = 16777224 ∧
    maxOdd (normalized (lanes (boundary 9))) = 16777215 ∧
    check (boundary 9) = true := by
  decide +kernel

/-- Every positive odd maximum is a multiple of three, so 2²⁴ + 5
is the nearest possible rejection. -/
theorem boundary_fail :
    maxOdd (normalized (lanes (boundary 11))) = 16777221 ∧
    check (boundary 11) = false := by
  decide +kernel

theorem rejection_floor {row : List Fixed} (bad : check row = false) :
    16777221 ≤ maxOdd (normalized (lanes row)) := by
  have big : 2^24 ≤ maxOdd (normalized (lanes row)) := by simpa [check] using bad
  have nz : l1 (normalized (lanes row)) ≠ 0 := by
    unfold maxOdd at big
    omega
  have odd := (maxOdd_exact nz).1
  unfold maxOdd at odd big ⊢
  omega

theorem zeros :
    check [] = true ∧ check [⟨126, 126, List.replicate 16 8, by simp⟩] = true ∧
    check [⟨0, 126, List.replicate 16 7, by simp⟩] = true := by
  decide +kernel

/-- A concrete rejecting activation row. Code 11 on the first weight
and activation makes a positive odd product. The final exact dot is
halfway between two binary32 words and rounds down to the even one. -/
theorem boundary_word :
    ∃ bs : List Block, bs.map fixed = boundary 11 ∧
      dot (decode bs) = 16777221 ∧ ¬ On32 (dot (decode bs)) ∧
      direct (dot (decode bs)) = 0x41800002 := by
  let bs : List Block :=
    [⟨1, 1, (11, 11) :: (3, 7) :: List.replicate 14 (0, 0), by simp⟩,
     ⟨13, 13, (2, 7) :: List.replicate 15 (0, 0), by simp⟩,
     ⟨53, 46, (3, 7) :: (7, 7) :: List.replicate 14 (0, 0), by simp⟩]
  have eq : dot (decode bs) = 16777221 := by
    rw [← row_exact]
    decide +revert
  refine ⟨bs, by simp [bs, fixed, boundary], eq, ?_, ?_⟩
  · rw [eq]
    intro h
    have cap := On32.odd (d := 0) (z := 16777221) (by simpa using h) (by decide)
    exact (by decide : ¬ (16777221 : Int).natAbs < 2^24) cap
  · have r : rn32 16777221 = 0x41800002 := by
      unfold rn32
      apply round_eq_of_bracket <;> first | decide | (unfold Above; decide)
    rw [eq, direct, r]
    decide

/-- Both scale codes contribute 17 removable bits, and the nibble adds
three more. The next raw addition can saturate without wrapping. -/
theorem largest_shift :
    (Lane.mk 6 120 120).bits = 37 ∧
    (Lane.mk 6 120 120).coeff = 2^37 ∧
    (step (2^62 - 1, 2^62) ⟨6, 120, 120⟩).1 = 2^62 ∧
    scan [⟨120, 120, List.replicate 16 6, by simp⟩] = true := by
  decide +kernel

theorem scan_boundary :
    scan (boundary 9) = true ∧ scan (boundary 11) = false := by
  decide +kernel

end AsIf.NVGrid
