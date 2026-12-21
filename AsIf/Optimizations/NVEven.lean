import AsIf.Optimizations.NVBound
import AsIf.Float.Nearest

/-!
Binary64 accumulation before the two tensor-wide scales. As in `NVBlock`,
each block has 16 paired E2M1 lanes and unsigned E4M3FN codes 0 through
126. A signed grid count denotes a multiple of 2⁻²⁰, with canonical +0.
We allow arbitrary subcollections and permutations of the paired lanes.

`precheck` uses only the weight scale codes, once per row of any length.
`precheck_iff` proves the exact criterion for all payloads and activations.
`evenScales` uses both sets of scales and works through 149 blocks.
The latter length bound is sharp even for the final binary32 word.
-/

namespace AsIf.NVEven

open NVBlock NVBound FP8MXFP4 Format IEEE754
open Grid (value round round_eq_of_bracket Above)

set_option exponentiation.threshold 2048

/-- Only the eight odd codes below 16 fail. Zero always passes. -/
def evenScale (s : Scale) : Bool := decide (16 ≤ s.val) || s.val % 2 == 0

theorem evenScale_iff (s : Scale) :
    evenScale s = true ↔ (2 : Int) ∣ e4m3Int512 s.val := by
  by_cases high : 16 ≤ s.val
  · have h : Permits s 1 := Or.inr (by unfold shift; omega)
    rw [h.factor]
    exact iff_of_true (by simp [evenScale, high]) (Int.dvd_mul_left ..)
  · have zero : shift s = 0 := by unfold shift; omega
    have m : mant s = s.val := by unfold mant; split <;> omega
    simp [evenScale, high, scale_exact, zero, m]
    omega

/-- The side providing the factor of two may change between blocks. -/
def evenScales (bs : List Block) : Bool :=
  bs.all (fun b => evenScale b.weight || evenScale b.activation)

/-- This precheck can be cached before the activations are known. -/
theorem weights_even {bs : List Block} (h : (bs.map Block.weight).all evenScale = true) :
    evenScales bs = true := by
  simp only [List.all_map, Function.comp_def, List.all_eq_true] at h
  simp only [evenScales, List.all_eq_true, Bool.or_eq_true]
  exact fun b hb => Or.inl (h b hb)

private theorem partial_dvd {bs : List Block} {ps : List Pair} {d : Int}
    (part : Part ps (decode bs)) (h : ∀ p ∈ decode bs, d ∣ p.1 * p.2) :
    d ∣ dot ps := by
  obtain ⟨rest, order⟩ := part
  have sub : ∀ p ∈ ps, d ∣ p.1 * p.2 :=
    fun p hp => h p (order.subset (List.mem_append_left rest hp))
  clear order
  induction ps with
  | nil => exact Int.dvd_zero _
  | cons p ps ih =>
    exact Int.dvd_add (sub p List.mem_cons_self)
      (ih (fun q hq => sub q (List.mem_cons_of_mem _ hq)))

theorem even_partial {bs : List Block} {ps : List Pair} (part : Part ps (decode bs))
    (ok : evenScales bs = true) : 2 ∣ (dot ps).natAbs := by
  apply Int.ofNat_dvd_left.mp
  apply partial_dvd part
  intro p hp
  obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
  simp only [evenScales, List.all_eq_true, Bool.or_eq_true, evenScale_iff] at ok
  rcases ok b hb with w | x
  · exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right w)
  · exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right x)

/-- One scale in units of 2⁻⁹. -/
def units (s : Scale) := mant s * 2^shift s

theorem scale_units (s : Scale) : e4m3Int512 s.val = (units s : Int) := by
  simp [units, scale_exact, Int.shiftLeft_eq]

private theorem units_bound (s : Scale) : units s ≤ 229376 := by
  have h := e4m3_int512_bound s.val
  rw [scale_units] at h
  omega

def scaleSum (ws : List Scale) := (ws.map units).sum

private theorem scaleSum_bound (ws : List Scale) : scaleSum ws ≤ ws.length * 229376 := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have := units_bound w
    change units w + scaleSum ws ≤ (ws.length + 1) * 229376
    omega

private theorem block_bound (b : Block) :
    l1 (products b.decode) ≤ units b.weight * units b.activation * 2304 := by
  apply Nat.le_trans (products_bound _)
  have elem (n : Nibble) (s : Scale) :
      (mxfp4Int2 n.val * e4m3Int512 s.val).natAbs ≤ 12 * units s := by
    rw [Int.natAbs_mul, scale_units, Int.natAbs_natCast]
    have := mxfp4_int2_bound n.val
    exact Nat.mul_le_mul_right _ (by omega)
  have bounds : ∀ p ∈ b.decode,
      p.1.natAbs ≤ 12 * units b.weight ∧ p.2.natAbs ≤ 12 * units b.activation := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨elem r.1 b.weight, elem r.2 b.activation⟩
  apply Nat.le_trans (budget_bound bounds)
  simp only [Block.decode, scale, Block.raw, List.length_map, b.width]
  rw [show 2304 = 16 * 12 * 12 by decide]
  exact Nat.le_of_eq (by ac_rfl)

private theorem row_bound (bs : List Block) :
    l1 (products (decode bs)) ≤ scaleSum (bs.map Block.weight) * 528482304 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have head : l1 (products b.decode) ≤ units b.weight * 528482304 := by
      apply Nat.le_trans (block_bound b)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2304 (units_bound b.activation))
    change l1 (products (b.decode ++ decode bs)) ≤
      (units b.weight + scaleSum (bs.map Block.weight)) * _
    rw [Nat.add_mul]
    simpa only [l1, products, List.map_append, List.sum_append_nat] using
      Nat.add_le_add head ih

/-- One weight scale unit can contribute at most 16 · 12² · 229376 grid
units, allowing the maximum activation scale in each block. -/
theorem scale_bound {bs : List Block} {ps : List Pair} (part : Part ps (decode bs)) :
    (dot ps).natAbs ≤ scaleSum (bs.map Block.weight) * 528482304 :=
  Nat.le_trans part.l1_bound (row_bound bs)

/-- Removing the known low zero bits leaves at most 53 significant
bits. All magnitudes in this range are far from binary64 overflow. -/
private theorem aligned64 {z : Int} {k : Nat} (hk : k ≤ 19)
    (div : 2^k ∣ z.natAbs) (size : z.natAbs < 2^53 * 2^k) : On64 z := by
  have cap := Nat.mul_le_mul_left (2^53) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have room : z.natAbs * 2^(binary64.q - 20) ≤ value binary64.n (binary64.inf - 1) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt size) cap)) (by decide)
  obtain ⟨m, eq⟩ := div
  unfold On64
  rw [eq, Nat.mul_comm (2^k) m] at size room ⊢
  rw [Nat.mul_assoc, ← Nat.pow_add] at room ⊢
  exact EFT.exists_code_of_mant binary64 (Nat.lt_of_mul_lt_mul_right size) room

/-- Static certificate even when some products are odd. Neither the payload
nor the activation scales nor a length limit enter this test. -/
theorem partial_static {bs : List Block} {ps : List Pair} (part : Part ps (decode bs))
    (small : scaleSum (bs.map Block.weight) ≤ 17043521) : On64 (dot ps) := by
  apply aligned64 (k := 0) (by decide) (by simp)
  have := scale_bound part
  omega

private theorem low_scale {ws : List Scale} (len : ws.length ≤ 149)
    {w : Scale} (mem : w ∈ ws) (low : ¬ Permits w 2) : scaleSum ws ≤ 148 * 229376 + 30 := by
  have tiny : units w ≤ 30 :=
    Nat.mul_le_mul (mant_bound w)
      (Nat.pow_le_pow_right (by decide) (show shift w ≤ 1 by unfold Permits at low; omega))
  obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
  have head := scaleSum_bound left
  have tail := scaleSum_bound right
  simp only [List.length_append, List.length_cons] at len
  unfold scaleSum at *
  rw [List.map_append, List.sum_append_nat, List.map_cons, List.sum_cons]
  omega

/-- At 149 blocks, a sum reaching 2⁵⁴ forces every weight scale to have
at least two removable bits. Even one smaller exponent would put the sum
below 2⁵⁴ with all the other blocks maximal. -/
theorem partial149 {bs : List Block} {ps : List Pair} (len : bs.length ≤ 149)
    (part : Part ps (decode bs)) (even : 2 ∣ (dot ps).natAbs) : On64 (dot ps) := by
  by_cases small : (dot ps).natAbs < 2^54
  · exact aligned64 (k := 1) (by decide) even small
  have high : Scales bs 2 0 := by
    intro b hb
    refine ⟨?_, Or.inr (Nat.zero_le _)⟩
    apply Classical.byContradiction
    intro low
    have tiny := low_scale (ws := bs.map Block.weight) (by simpa) (List.mem_map_of_mem hb) low
    have := scale_bound part
    omega
  apply aligned64 (k := 2) (by decide)
  · apply Int.ofNat_dvd_left.mp
    apply partial_dvd part
    exact fun p hp => Int.dvd_mul_of_dvd_left (high.aligned p hp).1
  · have := Nat.le_trans part.bound (row_budget bs)
    omega

/-- Exactness is required of every subcollection, including each tile
and each intermediate sum of disjoint tiles. -/
def Certified (bs : List Block) : Prop :=
  ∀ ⦃ps⦄, Part ps (decode bs) → On64 (dot ps)

theorem certified149 {bs : List Block} (len : bs.length ≤ 149) (ok : evenScales bs = true) :
    Certified bs := fun _ part => partial149 len part (even_partial part ok)

/-! ## An exact weight-only check for any length -/

/-- Count low zero bits. The sentinel for zero exceeds every finite
nonzero count. The low three bits of the code are those of the mantissa. -/
def bits (s : Scale) : Nat :=
  if s.val = 0 then 18 else
    shift s + (if s.val % 8 = 0 then 3 else if s.val % 4 = 0 then 2
      else if s.val % 2 = 0 then 1 else 0)

private theorem bits_spec : ∀ s : Scale, bits s ≤ 18 ∧ 2^bits s ∣ units s ∧
    units s ≤ 15 * 2^bits s ∧ (bits s = 18 → units s = 0) ∧
    (bits s < 18 → ¬ 2^(bits s + 1) ∣ units s) := by
  decide +kernel

def commonBits (ws : List Scale) := ws.foldr (fun s d => min (bits s) d) 18

private theorem common_spec (ws : List Scale) :
    commonBits ws ≤ 18 ∧ (∀ s ∈ ws, commonBits ws ≤ bits s) ∧
    (ws = [] ∨ ∃ s ∈ ws, bits s = commonBits ws) := by
  induction ws with
  | nil => exact ⟨Nat.le_refl _, by simp, Or.inl rfl⟩
  | cons w ws ih =>
    have eq : commonBits (w :: ws) = min (bits w) (commonBits ws) := rfl
    rw [eq]
    refine ⟨by omega, ?_, Or.inr ?_⟩
    · intro s mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact Nat.min_le_left ..
      · exact Nat.le_trans (Nat.min_le_right ..) (ih.2.1 s h)
    · by_cases h : bits w ≤ commonBits ws
      · exact ⟨w, List.mem_cons_self, (Nat.min_eq_left h).symm⟩
      rcases ih.2.2 with rfl | ⟨s, mem, hs⟩
      · exact False.elim (h (bits_spec w).1)
      · exact ⟨s, List.mem_cons_of_mem _ mem, by omega⟩

/-- Precompute this per scale code. The smallest limit comes from a
smallest odd scale after dividing out the common power of two. -/
def limit (s : Scale) := 17043521 * 2^bits s + units s

/-- One pass with a saturating total and a minimum limit. Both are in
weight scale units. Saturation always forces rejection. -/
def step (p : Nat × Nat) (s : Scale) :=
  (min (2^43) (p.1 + units s), min p.2 (limit s))

def precheck (ws : List Scale) : Bool :=
  let p := ws.foldl step (0, 2^43 - 1)
  decide (p.1 ≤ p.2)

private theorem limit_bound (s : Scale) : limit s < 2^43 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (bits_spec s).1
  have := units_bound s
  unfold limit
  omega

/-- Even the addition before saturation fits in 44 unsigned bits, for
every prefix and every next code. -/
theorem scan_bounds (ws : List Scale) (s : Scale) :
    let p := ws.foldl step (0, 2^43 - 1)
    p.1 ≤ 2^43 ∧ p.2 < 2^43 ∧ p.1 + units s < 2^44 ∧ limit s < 2^43 := by
  have bounded (xs : List Scale) (a : Nat × Nat) (ha : a.1 ≤ 2^43) (hb : a.2 < 2^43) :
      (xs.foldl step a).1 ≤ 2^43 ∧ (xs.foldl step a).2 < 2^43 := by
    induction xs generalizing a with
    | nil => exact ⟨ha, hb⟩
    | cons w xs ih =>
      exact ih (step a w) (Nat.min_le_left ..) (Nat.lt_of_le_of_lt (Nat.min_le_left ..) hb)
  obtain ⟨ha, hb⟩ := bounded ws (0, 2^43 - 1) (by decide) (by decide)
  exact ⟨ha, hb, Nat.lt_of_le_of_lt (Nat.add_le_add ha (units_bound s)) (by decide), limit_bound s⟩

private theorem scan_iff (ws : List Scale) (a c : Nat) (hc : c < 2^43) :
    let p := ws.foldl step (a, c)
    p.1 ≤ p.2 ↔ a + scaleSum ws ≤ c ∧ ∀ s ∈ ws, a + scaleSum ws ≤ limit s := by
  induction ws generalizing a c with
  | nil => simp [scaleSum]
  | cons s ws ih =>
    dsimp only at ih
    simp only [List.foldl_cons, step, List.forall_mem_cons]
    rw [ih _ _ (by omega), show scaleSum (s :: ws) = units s + scaleSum ws by rfl]
    by_cases full : 2^43 ≤ a + units s
    · rw [Nat.min_eq_left full]
      exact iff_of_false (fun h => by have := h.1; omega) (fun h => by have := h.1; omega)
    · rw [Nat.min_eq_right (by omega)]
      simp only [Nat.le_min, Nat.add_assoc, and_assoc]

/-- For each odd normalized scale, subtract one copy before applying the
bound. Testing every such scale is equivalent to removing the smallest. -/
def Fits (ws : List Scale) : Prop :=
  ∀ w ∈ ws, bits w = commonBits ws →
    scaleSum ws ≤ 17043521 * 2^commonBits ws + units w

private theorem Fits.cap {ws : List Scale} (ok : Fits ws) :
    scaleSum ws ≤ 17043536 * 2^commonBits ws := by
  rcases (common_spec ws).2.2 with rfl | ⟨w, mem, eq⟩
  · exact Nat.zero_le _
  · have total := ok w mem eq
    have tiny := (bits_spec w).2.2.1
    rw [eq] at tiny
    omega

theorem precheck_spec (ws : List Scale) : precheck ws = true ↔ Fits ws := by
  simp only [precheck, decide_eq_true_eq, scan_iff ws 0 _ (by decide : 2^43 - 1 < 2^43),
    Nat.zero_add]
  constructor
  · intro h w mem eq
    simpa [limit, eq] using h.2 w mem
  · intro ok
    have cap := ok.cap
    obtain ⟨hd, low, _⟩ := common_spec ws
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    refine ⟨by omega, ?_⟩
    intro w mem
    unfold limit
    rcases Nat.eq_or_lt_of_le (low w mem) with eq | lt
    · rw [← eq]
      exact ok w mem eq.symm
    · have twice := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show commonBits ws + 1 ≤ bits w from lt)
      rw [Nat.pow_succ] at twice
      omega

private theorem scale_div {bs : List Block} {ps : List Pair} {d : Nat}
    (part : Part ps (decode bs))
    (h : ∀ b ∈ bs, 2^d ∣ units b.weight * units b.activation) :
    2^d ∣ (dot ps).natAbs := by
  apply Int.ofNat_dvd_left.mp
  apply partial_dvd part
  intro p hp
  obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
  have dvd := Int.ofNat_dvd.mpr (h b hb)
  rw [Int.natCast_mul] at dvd
  dsimp only
  rw [scale_units, scale_units, Int.mul_assoc, Int.mul_left_comm (units b.weight : Int)]
  exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right dvd)

/-- A block that can make the normalized sum odd has both normalized
weight scale and activation scale at most 15. Its 518400 normalized
units fit in the 8388608 units of slack at the static threshold. -/
private theorem odd_bound {bs : List Block} {ps : List Pair} {b : Block} {d : Nat}
    (part : Part ps (decode bs)) (mem : b ∈ bs) (eq : bits b.weight = d)
    (odd : ¬ evenScale b.activation = true)
    (bound : scaleSum (bs.map Block.weight) ≤ 17043521 * 2^d + units b.weight) :
    (dot ps).natAbs < 2^53 * 2^d := by
  have x : units b.activation ≤ 15 := by
    have h : shift b.activation = 0 := by
      simp [evenScale] at odd
      unfold shift
      omega
    simpa [units, h] using mant_bound b.activation
  have w := (bits_spec b.weight).2.2.1
  rw [eq] at w
  have tiny := Nat.le_trans (block_bound b) (Nat.mul_le_mul_right 2304 (Nat.mul_le_mul w x))
  obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
  have cap : (dot ps).natAbs ≤ l1 (products (decode left)) + l1 (products b.decode) +
      l1 (products (decode right)) := by
    simpa [decode, l1, products, Nat.add_assoc] using part.l1_bound
  have head := row_bound left
  have tail := row_bound right
  unfold scaleSum at head tail bound
  simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons] at bound
  have pos := Nat.two_pow_pos d
  omega

theorem certified_precheck {bs : List Block} (ok : precheck (bs.map Block.weight) = true) :
    Certified bs := by
  let ws := bs.map Block.weight
  let d := commonBits ws
  obtain ⟨hd, lowest, _⟩ := common_spec ws
  have fit := (precheck_spec ws).mp ok
  have cap : scaleSum ws ≤ 17043536 * 2^d := fit.cap
  have div (b : Block) (hb : b ∈ bs) : 2^d ∣ units b.weight :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (lowest b.weight (List.mem_map_of_mem hb)))
      (bits_spec b.weight).2.1
  intro ps part
  by_cases more : 2^(d+1) ∣ (dot ps).natAbs
  · apply aligned64 (by unfold d; omega) more
    have h := Nat.le_trans (scale_bound part) (Nat.mul_le_mul_right _ cap)
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos d
    omega
  apply aligned64 (k := d) (by unfold d; omega)
  · exact scale_div part fun b hb => Nat.dvd_mul_right_of_dvd (div b hb) _
  apply Classical.byContradiction
  intro large
  apply more
  apply scale_div part
  intro b hb
  have mem : b.weight ∈ ws := List.mem_map_of_mem hb
  rcases Nat.eq_or_lt_of_le (lowest b.weight mem) with eq | lt
  · by_cases x : evenScale b.activation = true
    · have h := (evenScale_iff _).mp x
      rw [scale_units] at h
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul (div b hb) (Int.ofNat_dvd.mp h)
    · exact False.elim (large (odd_bound part hb eq.symm x (fit _ mem eq.symm)))
  · exact Nat.dvd_mul_right_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) (bits_spec b.weight).2.1) _

/-- A finite binary64 number at or above this binade must have at least
one more low zero bit on the grid. -/
private theorem large64 {z : Int} {d : Nat} (h : On64 z) (large : 2^53 * 2^d ≤ z.natAbs) :
    2^(d+1) ∣ z.natAbs := by
  obtain ⟨k, _, eq⟩ := h
  rw [Dyadic.fields] at eq
  have m : Dyadic.mant binary64.n k < 2^53 := by
    have := Nat.mod_lt k binary64.nt
    change _ < 2 * binary64.n
    unfold Dyadic.mant
    split <;> omega
  have hi : d + (binary64.q - 20) < Dyadic.shift binary64.n k := by
    apply Nat.lt_of_not_ge
    intro low
    have gap := Nat.mul_lt_mul_of_pos_right m (Nat.two_pow_pos (Dyadic.shift binary64.n k))
    rw [eq] at gap
    have bound := Nat.mul_le_mul_left (2^53) (Nat.pow_le_pow_right (by decide : 0 < 2) low)
    rw [Nat.pow_add, ← Nat.mul_assoc] at bound
    exact Nat.not_lt_of_le (Nat.le_trans bound (Nat.mul_le_mul_right _ large)) gap
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos (binary64.q - 20))
  rw [← eq, ← Nat.pow_add]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _

private theorem common_sum {ws : List Scale} {d : Nat} (h : ∀ w ∈ ws, d ≤ bits w) :
    2^d ∣ scaleSum ws ∧ (d = 18 → scaleSum ws = 0) := by
  induction ws with
  | nil => exact ⟨Nat.dvd_zero _, fun _ => rfl⟩
  | cons w ws ih =>
    obtain ⟨div, zero⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    have le := h w List.mem_cons_self
    obtain ⟨cap, dw, _, zw, _⟩ := bits_spec w
    change 2^d ∣ units w + scaleSum ws ∧ (d = 18 → units w + scaleSum ws = 0)
    exact ⟨Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow _ le) dw) div,
      fun eq => by rw [zero eq, zw (by omega)]⟩

private def dense (w : Scale) : Block :=
  ⟨w, 126, List.replicate 16 (7, 7), List.length_replicate⟩

private def probe (w : Scale) : Block :=
  ⟨w, 1, (1, 1) :: List.replicate 15 (0, 0), by simp⟩

private theorem dense_sum (ws : List Scale) :
    ((ws.map dense).map Block.eval).sum = (scaleSum ws : Int) * 528482304 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have head : (dense w).eval = (units w : Int) * 528482304 := by
      rw [Block.exact, Block.decode, dot_scale]
      rw [show dot (dense w).raw = 2304 from (by decide : dot maxBlock.raw = 2304)]
      change 2304 * (e4m3Int512 w.val * e4m3Int512 126) = _
      rw [scale_units, show e4m3Int512 126 = 229376 by decide]
      omega
    rw [List.map_cons, List.map_cons, List.sum_cons, head, ih]
    change _ = ((units w + scaleSum ws : Nat) : Int) * 528482304
    omega

/-- On failure, activate just one unit at the chosen odd normalized
weight. Fill every other block with the maximum positive products. -/
private theorem reject {left right : List Scale} {w : Scale} {d : Nat}
    (eq : bits w = d) (lo : d < 18) (div : 2^d ∣ scaleSum left + scaleSum right)
    (big : 17043521 * 2^d < scaleSum left + scaleSum right) :
    ¬ On64 (dot (decode (left.map dense ++ probe w :: right.map dense))) := by
  have unit : (probe w).eval = (units w : Int) := by
    rw [Block.exact, Block.decode, dot_scale]
    rw [show dot (probe w).raw = 1 from (by decide : dot tiny.raw = 1)]
    change 1 * (e4m3Int512 w.val * e4m3Int512 1) = _
    rw [scale_units, show e4m3Int512 1 = 1 by decide]
    omega
  have total : (dot (decode (left.map dense ++ probe w :: right.map dense))).natAbs =
      (scaleSum left + scaleSum right) * 528482304 + units w := by
    rw [← row_exact, List.map_append, List.sum_append_int, List.map_cons, List.sum_cons,
      dense_sum, dense_sum, unit]
    omega
  have next : 17043522 * 2^d ≤ scaleSum left + scaleSum right := by
    obtain ⟨m, hm⟩ := div
    rw [hm, Nat.mul_comm] at big
    rw [hm, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left big)
  intro h
  have extra := large64 (d := d) h (by omega)
  rw [total] at extra
  have even : 2^(d+1) ∣ (scaleSum left + scaleSum right) * 528482304 := by
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul div (by decide)
  apply (bits_spec w).2.2.2.2 (by omega)
  rw [eq]
  simpa using Nat.dvd_sub extra even

/-- The executable check is necessary even if we only demand binary64
representability of the final sum for every choice of payloads and
activations. Its success guarantees all intermediate sums as well. -/
theorem precheck_iff (ws : List Scale) :
    precheck ws = true ↔ ∀ bs : List Block, bs.map Block.weight = ws →
      On64 (dot (decode bs)) := by
  constructor
  · intro ok bs eq
    exact certified_precheck (bs := bs) (by rw [eq]; exact ok) ⟨[], by simp⟩
  · intro all
    apply (precheck_spec ws).mpr
    intro w mem eq
    have ⟨cap, low, _⟩ := common_spec ws
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨dv, zero⟩ := common_sum low
    have lo : commonBits ws < 18 := by
      by_cases e : commonBits ws = 18
      · have := zero e
        omega
      · omega
    have dw := (bits_spec w).2.1
    rw [eq] at dw
    obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
    have total : scaleSum (left ++ w :: right) = scaleSum left + scaleSum right + units w := by
      simp [scaleSum, Nat.add_comm, Nat.add_assoc]
    rw [total] at dv big
    have rest := Nat.dvd_sub dv dw
    rw [Nat.add_sub_cancel] at rest
    apply reject eq lo rest (by omega)
    apply all
    simp [Function.comp_def, dense, probe]

/-! ## Binary64 reduction and binary32 narrowing -/

/-- A tile starts with one conversion of its exact signed dot. In particular
a single block can supply `Block.eval` by `Block.exact`. The additions use
the signed IEEE model in round-to-nearest, ties-to-even mode. -/
def run (nan : Nat) : Tree → Nat
  | .tile ps => word64 (dot ps)
  | .add l r => fadd binary64 .rn nan (run nan l) (run nan r)

/-- Each leaf and each internal result is exactly representable. At each
internal node the actual addition produces the corresponding word. -/
def Safe (nan : Nat) : Tree → Prop
  | .tile ps => On64 (dot ps)
  | .add l r => Safe nan l ∧ Safe nan r ∧ On64 (dot (l.lanes ++ r.lanes)) ∧
      run nan (.add l r) = word64 (dot (l.lanes ++ r.lanes))

theorem Safe.root {nan : Nat} {t : Tree} (h : Safe nan t) :
    On64 (dot t.lanes) ∧ run nan t = word64 (dot t.lanes) := by
  cases t with
  | tile ps => exact ⟨h, rfl⟩
  | add l r => exact h.2.2

theorem Certified.safe {bs : List Block} {t : Tree} (ok : Certified bs)
    (part : Part t.lanes (decode bs)) (nan : Nat) : Safe nan t := by
  induction t with
  | tile ps => exact ok part
  | add l r il ir =>
    have full := ok part
    obtain ⟨rest, order⟩ := part
    rw [Tree.lanes] at order
    have left := il ⟨r.lanes ++ rest, by rw [← List.append_assoc]; exact order⟩
    have right := ir ⟨l.lanes ++ rest, by
      rw [← List.append_assoc]
      exact (List.perm_append_comm.append_right rest).trans order⟩
    refine ⟨left, right, full, ?_⟩
    rw [run, left.root.2, right.root.2, add64 left.root.1 right.root.1, dot_append]

/-- Any permutation of the paired lanes and any binary grouping, including
empty tiles, yields the direct nearest-even binary32 word. -/
theorem Certified.correct {bs : List Block} {t : Tree} (ok : Certified bs)
    (order : t.lanes.Perm (decode bs)) (nan : Nat) :
    Safe nan t ∧ narrow (run nan t) = direct (dot (decode bs)) := by
  have safe := ok.safe (t := t) ⟨[], by simpa⟩ nan
  have perm := order.map (fun p => p.1 * p.2)
  have eq : dot t.lanes = dot (decode bs) :=
    perm.foldr_eq' (f := Int.add) (fun _ _ _ _ _ => Int.add_left_comm ..) 0
  exact ⟨safe, by rw [safe.root.2, safe.root.1.narrow_direct, eq]⟩

/-- The weight-only test is equivalent to safety of every reduction over
these scales, for every activation and payload. The converse uses safety
at the root, so it does not require every rounding error to survive
binary32 narrowing. -/
theorem precheck_correct (ws : List Scale) :
    precheck ws = true ↔ ∀ (bs : List Block) (t : Tree), bs.map Block.weight = ws →
      t.lanes.Perm (decode bs) → ∀ nan,
      Safe nan t ∧ narrow (run nan t) = direct (dot (decode bs)) := by
  constructor
  · intro ok bs t eq order nan
    exact (certified_precheck (bs := bs) (by rw [eq]; exact ok)).correct order nan
  · intro all
    apply (precheck_iff ws).mpr
    intro bs eq
    exact (all bs (.tile (decode bs)) eq (List.Perm.refl _) 0).1

/-- A whole-block right fold running exactly `NVBound.accumulate`. -/
def chain : List Block → Tree
  | [] => .tile []
  | b :: bs => .add (.tile b.decode) (chain bs)

theorem chain_lanes (bs : List Block) : (chain bs).lanes = decode bs := by
  induction bs <;> simp [chain, Tree.lanes, decode, *]

theorem chain_run (bs : List Block) (nan : Nat) : run nan (chain bs) = accumulate nan bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [chain, run, run, ih, accumulate, b.exact]

/-! ## The first failure with even weight scales -/

/-- At most the last addition may be inexact, so a right fold through
150 blocks performs a single binary64 rounding of the full dot. -/
theorem accumulate150 {bs : List Block} (len : bs.length ≤ 150) (ok : evenScales bs = true)
    (nan : Nat) : accumulate nan bs = word64 (dot (decode bs)) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have tail : Certified bs := by
      simp only [evenScales, List.all_cons, Bool.and_eq_true] at ok
      exact certified149 (by simpa using len) ok.2
    have h := (tail.safe (t := chain bs) ⟨[], by simp [chain_lanes]⟩ nan).root
    rw [chain_run, chain_lanes] at h
    have one : On64 b.eval := by
      rw [b.exact]
      simpa [decode] using (partial75 (bs := [b]) (ps := decode [b]) (by simp) ⟨[], by simp⟩)
    rw [accumulate, h.2, add64 one h.1, b.exact, ← dot_append]
    rfl

/-- Two grid units from one lane at weight scale code 2. -/
def twoUnits : Block := ⟨2, 1, (1, 1) :: List.replicate 15 (0, 0), by simp⟩

/-- Replacing one maximal product by 1 places the large suffix exactly
on a binary32 midpoint. Both scales still use code 126. -/
def midpointBlock : Block := ⟨126, 126, (1, 1) :: List.replicate 15 (7, 7), by simp⟩

def witness150 := twoUnits :: midpointBlock :: List.replicate 148 maxBlock

theorem witness_length : witness150.length = 150 := by simp [witness150]

theorem witness_even : (witness150.map Block.weight).all evenScale = true := by
  simp [witness150]
  decide

theorem witness_sum : dot (decode witness150) = 18054428678422530 := by
  rw [← row_exact, witness150, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
    List.map_replicate, List.sum_replicate_int]
  decide

theorem witness_word64 : word64 (dot (decode witness150)) = 0x4210091a10000000 := by
  rw [witness_sum, word64]
  have h : rn64 18054428678422530 = 0x4210091a10000000 := by
    unfold rn64
    apply round_eq_of_bracket <;> first | decide | (unfold Above; decide)
  rw [h]
  decide

/-- The final two grid units round away in binary64, leaving an even
binary32 tie below the directly rounded value. -/
theorem narrow150 (nan : Nat) :
    direct (dot (decode witness150)) = 0x508048d1 ∧
    narrow (accumulate nan witness150) = 0x508048d0 := by
  rw [accumulate150 (Nat.le_of_eq witness_length) (weights_even witness_even), witness_word64,
    witness_sum, direct, narrow]
  have direct32 : rn32 18054428678422530 = 0x508048d1 := by
    unfold rn32
    apply round_eq_of_bracket <;> first | decide | (unfold Above; decide)
  have via : round binary32 (2^(binary64.q - binary32.q))
      (value binary64.n (0x4210091a10000000 % binary64.sign)) = 0x508048d0 := by
    apply round_eq_of_bracket <;> first | decide | (unfold Above; decide)
  rw [direct32, via]
  decide

theorem witness_inexact : ¬ On64 (dot (decode witness150)) := by
  intro exactSum
  have h := narrow150 0
  rw [accumulate150 (Nat.le_of_eq witness_length) (weights_even witness_even),
    exactSum.narrow_direct, h.1] at h
  contradiction

/-- The universal threshold for the final binary32 word under the two-sided
guard is sharp even with every weight scale passing on its own. -/
theorem threshold (n : Nat) :
    (∀ (bs : List Block) (t : Tree), bs.length ≤ n → evenScales bs = true →
      t.lanes.Perm (decode bs) → ∀ nan, narrow (run nan t) = direct (dot (decode bs))) ↔
    n ≤ 149 := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro gt
    have h := all witness150 (chain witness150) (by rw [witness_length]; omega)
      (weights_even witness_even) (by rw [chain_lanes]) 0
    rw [chain_run, (narrow150 0).2, (narrow150 0).1] at h
    contradiction
  · intro cap _ _ len ok order nan
    exact ((certified149 (Nat.le_trans len cap) ok).correct order nan).2

end AsIf.NVEven
