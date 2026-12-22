import AsIf.MathCore.CospiMain
import AsIf.MathCore.TanpiRight

/-! `as_if_tanpif_cr` from `2^-25` to `2^23`, and its other branches. -/

namespace AsIf.Tanpi
open MathCore Stage Program EFT EFT.Lane Real32 Model Poly Grid Fused
open Sincos hiding Rounded hardOf chain chain_sound hardOk hard_rounded

/-! ### The tile of an input -/

/-- Tiles that follow each other from `b` to `e`. -/
def chain (flip : Bool) (g e : Nat) : Nat → List Nat → Bool
  | b, [] => decide (b = e)
  | b, i::l => decide (i < 127 ∧ (tile i).flip = flip ∧ (tile i).g = g ∧ (tile i).m0 = b) &&
      chain flip g e (tile i).m1 l

theorem chain_sound {flip : Bool} {g e : Nat} {l : List Nat} {b : Nat} (h : chain flip g e b l = true)
    {m : Nat} (lo : b ≤ m) (hi : m < e) : ∃ i < 127, (tile i).flip = flip ∧ (tile i).g = g ∧
      (tile i).m0 ≤ m ∧ m < (tile i).m1 := by
  induction l generalizing b with
  | nil => simp only [chain, decide_eq_true_eq] at h; omega
  | cons i l ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨i127, c, eg, m0⟩, rest⟩ := h
    by_cases inside : m < (tile i).m1
    · exact ⟨i, i127, c, eg, by omega, inside⟩
    · exact ih rest (by omega)

theorem tan_chains : ((List.range' 26 23).all fun g => chain false g (2^24+1) (2^23)
    (cond (Nat.beq g 26) [0, 1, 2, 3, 4, 5] [3*g-75, 3*g-74, 3*g-73])) = true := by decide +kernel

theorem cot_chain : chain true 25 (2^23+1) 1 [
    126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 112, 113, 108, 109, 110, 111,
    104, 105, 106, 107, 100, 101, 102, 103, 96, 97, 98, 99, 92, 93, 94, 95, 88, 89, 90, 91, 84, 85,
    86, 87, 80, 81, 82, 83, 76, 77, 78, 79, 72, 73, 74, 75] = true := by decide +kernel

theorem spacing_check : ((List.range 127).all fun i => Nat.ble 24 (tile i).h) = true := by
  decide +kernel

/-- `2^-p` times the tangent, or the cotangent, of the polynomials at `m/2^g`, in units of
`2^-(200+24*g)`. -/
def quotient (flip : Bool) (g p m : Nat) : Int :=
  eval (line flip g) m*2^(200+24*g-p)/eval (line (!flip) g) m

/-- `y` is the correctly rounded tangent or cotangent of `π*|t|`. -/
structure Rounded (flip : Bool) (t : W) (y : W) (g m p : Nat) : Prop where
  g48 : g ≤ 48
  p100 : p ≤ 100
  pos : 0 < m
  quarter : 4*m ≤ 2^g
  value : (val t).natAbs = m*2^(149-g)
  top : quotient flip g p m ≤ 2^(200+24*g+2)
  right : Right (quotient flip g p m) (3*g) p 0 y

theorem rounded {t : W} {flip : Bool} (ft : finite t) (lo : 2^124 ≤ (val t).natAbs)
    (hi : (val t).natAbs ≤ 2^147) (cot : flip = true → 2^124 ∣ (val t).natAbs)
    (tan : flip = false → 0 < val t ∨ 2^125 ∣ (val t).natAbs)
    (soft : (hardOf flip).contains (t.toNat % 2^31) = false) : ∃ g m p y,
      Rounded flip t y g m p ∧ y.toNat < 2^31 ∧ fadd (tanOf flip t).hi (tanOf flip t).lo =
        y ^^^ signWord (xor flip (decide (val t < 0))) := by
  obtain ⟨s, hs, e, neg, posi⟩ : ∃ s : Int, (s = 1 ∨ s = -1) ∧ val t = s*(val t).natAbs ∧
      decide (val t < 0) = decide (s = -1) ∧ (0 < val t → s = 1) := by
    by_cases h : val t < 0
    · exact ⟨-1, .inr rfl, by omega, by simp [h], fun p => by omega⟩
    · exact ⟨1, .inl rfl, by omega, by simp [h], fun _ => rfl⟩
  -- Any tile with this input gives the result.
  have key {i m : Nat} (i127 : i < 127) (c : (tile i).flip = flip) (m0 : (tile i).m0 ≤ m)
      (m1 : m < (tile i).m1) (v : (val t).natAbs = m*2^(149-(tile i).g))
      (q : 4*m ≤ 2^(tile i).g) (cov : s = 1 ∨ signed (tile i) m = true) :
      ∃ g m p y, Rounded flip t y g m p ∧ y.toNat < 2^31 ∧ fadd (tanOf flip t).hi (tanOf flip t).lo =
        y ^^^ signWord (xor flip (decide (val t < 0))) := by
    obtain ⟨y, r, w⟩ := tile_right i127 hs ft m0 m1 (by rw [← v]; exact e) cov
      (fun _ => by rw [c]; exact soft)
    have G := good i i127
    have b := (binade G m0 m1).2
    have h24 := Nat.le_of_ble_eq_true (List.all_eq_true.mp spacing_check i (List.mem_range.mpr i127))
    obtain ⟨-, g48, -, pos, -, p100, -⟩ := Tile.inside_spec G.ins
    generalize tile i = u at *
    subst c
    have y31 : y.toNat < 2^31 := by have := r.1; omega
    refine ⟨u.g, m, u.p, y, ⟨by omega, p100, by omega, q, v, ?_, r⟩, y31, ?_⟩
    · have : u.half*2^24 ≤ 2^(200+24*u.g) := by
        unfold Tile.half Tile.unit
        rw [← Int.pow_add]
        exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide)
          (show 200+24*u.g-u.h+24 ≤ 200+24*u.g by omega)
      have H := Tile.half_pos (t := u)
      change u.target m ≤ _
      rw [Int.pow_add]
      omega
    · apply BitVec.eq_of_toNat_eq
      rw [w, flip_toNat, decide_eq_false (show ¬2^31 ≤ y.toNat by omega), Bool.false_xor, neg,
        Nat.mod_eq_of_lt y31]
      unfold signOf
      cases u.flip <;> rcases hs with h | h <;> simp [h]
  cases flip with
  | true =>
    obtain ⟨j, hj⟩ := cot rfl
    obtain ⟨i, i127, c, eg, m0, m1⟩ := chain_sound cot_chain (m := j) (by omega) (by omega)
    refine key i127 c m0 m1 ?_ ?_ ?_
    · rw [hj, eg, Nat.mul_comm]
    · rw [eg]; omega
    · right; unfold signed; rw [c]; rfl
  | false =>
    obtain ⟨g, m, g26, g48, m23, m24, v⟩ := shape_of ft lo hi
    obtain ⟨i, i127, c, eg, m0, m1⟩ := chain_sound (List.all_eq_true.mp tan_chains g
      (List.mem_range'_1.mpr (by omega))) m23 (show m < 2^24+1 by omega)
    subst eg
    refine key i127 c m0 m1 v ?_ ?_
    · have : 2^26 ≤ 2^(tile i).g := Nat.pow_le_pow_right (by decide) g26
      omega
    · rcases tan rfl with p | d
      · exact .inl (posi p)
      · right
        unfold signed
        rw [c, Bool.false_or, Nat.beq_eq]
        rw [v] at d
        apply Nat.mod_eq_zero_of_dvd
        have e1 : 2^125 = 2^((tile i).g-24)*2^(149-(tile i).g) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [e1] at d
        exact Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)) d

/-! ### The main branch -/

/-- The body of the C function for `2^-25 ≤ |x| < 2^23` without the table. -/
def tanpiBody (x : W) : W :=
  let q := toInt (halves (mag x)) &&& 3#32
  let t := restOf (mag x)
  let sign := x &&& 0x80000000#32
  let turn := sign ^^^ cond ((q &&& 2#32) != 0) 0x80000000#32 0#32
  cond (feq t 0#32) (cond ((q &&& 1#32) == 0#32) turn (turn ^^^ 0x7f800000#32)) <|
    let p := asif_mc_sincos_reduced (argOf false t)
    let res : DF := cond ((q &&& 1#32) != 0) (asif_df_div ⟨fneg p.2.hi, fneg p.2.lo⟩ p.1)
      (asif_df_div p.1 p.2)
    fadd res.hi res.lo ^^^ sign

/-- The inputs of the table. -/
def hardTangent : List Nat := [0x34145060, 0x344a79fe, 0x37c8dd2a, 0x37fb3117, 0x3980c199,
  0x3bd91ee5, 0x3d68fef2, 0x3ebb6201]

theorem search_soft {x : W} {f : Nat → W} (soft : hardTangent.contains (x.toNat % 2^31) = false) :
    search (fun k => cond (x &&& 0x7fffffff#32 == at1 (at2 ASIF_HARD_TANPI (BitVec.ofNat 32 k)) 0#32)
      (some (f k)) none) 8 = none := by
  apply search_none
  intro i hi
  have ne : x &&& 0x7fffffff#32 ≠ at1 (at2 ASIF_HARD_TANPI (BitVec.ofNat 32 i)) 0#32 := by
    intro h
    have all : ((List.range 8).all fun i =>
        hardTangent.contains (at1 (at2 ASIF_HARD_TANPI (BitVec.ofNat 32 i)) 0#32).toNat) = true := by
      decide +kernel
    have := List.all_eq_true.mp all i (List.mem_range.mpr hi)
    rw [← h, mag_eq, soft] at this
    exact absurd this (by decide)
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

theorem tanpi_ordinary {x : W} (lo : 2^124 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) (soft : hardTangent.contains (x.toNat % 2^31) = false) :
    as_if_tanpif_cr x = tanpiBody x := by
  have m := mag_eq x
  have a := code_ge (x := x) (c := 0x33000000)
    (by rw [show value F.n 0x33000000 = 2^124 by decide +kernel]; exact lo)
  have b := code_lt (x := x) (c := 0x4b000000)
    (by rw [show value F.n 0x4b000000 = 2^172 by decide +kernel]; exact hi)
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c5 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  unfold as_if_tanpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f, search_soft soft]
  exact Bool.cond_self _ (tanpiBody x)

/-- A hard input `x`, its result, and `|x| - n/2 = t = m/2^g`, where `n` is 1 for the cotangent. -/
structure Hard where
  x : Nat
  r : Nat
  flip : Bool
  t : Nat
  g : Nat
  m : Nat
  p : Nat

def hards : List Hard := [
  ⟨0x34145060, 0x34e8f895, false, 0x34145060, 46, 9719904, 0⟩,
  ⟨0x344a79fe, 0x351f0652, false, 0x344a79fe, 46, 13269502, 0⟩,
  ⟨0x37c8dd2a, 0x389dc217, false, 0x37c8dd2a, 39, 13163818, 0⟩,
  ⟨0x37fb3117, 0x38c54919, false, 0x37fb3117, 39, 16462103, 0⟩,
  ⟨0x3980c199, 0x3a4a3ff7, false, 0x3980c199, 35, 8438169, 0⟩,
  ⟨0x3bd91ee5, 0x3caa8d03, false, 0x3bd91ee5, 31, 14229221, 0⟩,
  ⟨0x3d68fef2, 0x3e38f7c0, false, 0x3d68fef2, 28, 15269618, 0⟩,
  ⟨0x3ebb6201, 0x400eeb19, true, 0x3e093bfe, 25, 4496895, 1⟩]

def hardOk (f : W → W) (e : Hard) : Bool :=
  let P := quotient e.flip e.g e.p e.m
  let c := value F.n e.t
  Nat.beq c (e.m*2^(149-e.g)) && Nat.ble (4*e.m) (2^e.g) && Nat.ble e.g 48 && Nat.ble e.p 100 &&
  Nat.blt 0 e.m && Nat.blt 0 e.r && Nat.ble e.r 0x7f800000 && Nat.blt e.x 0x7f800000 &&
  Nat.beq (value F.n e.x) (if e.flip then 2^148 - c else c) && Nat.blt c (2^147) &&
  decide (P ≤ 2^(200+24*e.g+2)) &&
  decide (((mid (e.r-1)*2^(0+50+8*(3*e.g)) : Nat) : Int) + ((2^(120+8*(3*e.g)+e.p) : Nat) : Int) <
    P*((2^e.p : Nat) : Int)) &&
  decide (P*((2^e.p : Nat) : Int) + ((2^(120+8*(3*e.g)+e.p) : Nat) : Int) <
    ((mid e.r*2^(0+50+8*(3*e.g)) : Nat) : Int)) &&
  f (BitVec.ofNat 32 e.x) == BitVec.ofNat 32 e.r &&
  f (BitVec.ofNat 32 (e.x+2^31)) == BitVec.ofNat 32 (e.r+2^31)

theorem hard_tangent : hards.all (hardOk as_if_tanpif_cr) = true := by decide +kernel

theorem hard_mem : hardTangent = hards.map (·.x) := by decide

theorem soft_table (flip : Bool) : ((hardOf flip).all fun w =>
    Nat.blt 0 (value F.n w % 2^125)) = true := by cases flip <;> decide +kernel

theorem tangent_table : ((hardOf false).all fun w => hardTangent.contains w) = true := by decide

/-- The only hard cotangent belongs to `1/2 - t`. -/
theorem cotangent_table : ((hardOf true).all fun w =>
    Nat.beq (2^148 - value F.n w) (value F.n 0x3ebb6201) && Nat.ble (value F.n w) (2^147)) = true := by
  decide +kernel

theorem soft_of_grid {flip : Bool} {t : W} (d : 2^125 ∣ (val t).natAbs) :
    (hardOf flip).contains (t.toNat % 2^31) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := List.all_eq_true.mp (soft_table flip) _ (List.contains_iff_mem.mp h)
  rw [Nat.blt_eq, ← (val_code t).1, Nat.mod_eq_zero_of_dvd d] at this
  omega

/-- The value of the C function between `2^-25` and `2^23`, where `|x| = n/2 + t`. The tangent of
`π*|x|` is `tan (π*t)` or `-cot (π*t)`. -/
def TanpiOutcome (x : W) (n : Nat) : Prop :=
  let t := restOf (mag x)
  (val t = 0 ∧ as_if_tanpif_cr x = (if n%2 = 0 then 0#32 else 0x7f800000#32) ^^^
    signWord (xor (neg? x) (decide (2 ≤ n%4)))) ∨
  (val t ≠ 0 ∧ ∃ g m p y, Rounded (decide (n%2 = 1)) t y g m p ∧ y.toNat < 2^31 ∧
    as_if_tanpif_cr x = y ^^^ signWord (xor (neg? x) (xor (decide (n%2 = 1)) (decide (val t < 0)))))

/-- **The main branch of `tanpif`.** -/
theorem tanpi_main {x : W} (fx : finite x) (lo : 2^124 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) : ∃ n, Halved (mag x) n ∧ TanpiOutcome x n := by
  have ma := mag_val x
  obtain ⟨n, H⟩ := halved (mag_fin fx) (by omega) (by omega)
  refine ⟨n, H, ?_⟩
  have rest := H.rest
  have small := H.small
  rw [ma] at rest
  by_cases soft : hardTangent.contains (x.toNat % 2^31) = false
  · have body := tanpi_ordinary lo hi soft
    unfold tanpiBody at body
    rw [H.int, quadrant] at body
    dsimp only at body
    have ft := H.fin
    have h1 : (BitVec.ofNat 32 (n%4) &&& 1#32 == 0#32) = decide (n%2 = 0) := by
      have := bit0 n
      rw [bne, Bool.not_eq_eq_eq_not] at this
      rw [show (0 : W) = 0#32 from rfl] at this
      rw [this]
      by_cases h : n%2 = 0
      · simp [h]
      · simp [show n%2 = 1 by omega]
    rw [bit0, bit1, h1, sign_word] at body
    have G1 := H.grid
    have G2 := H.grid2
    unfold TanpiOutcome
    dsimp only
    generalize restOf (mag x) = t at *
    have z : finite 0#32 := by unfold finite; decide
    have v0 : val 0#32 = 0 := by decide +kernel
    by_cases t0 : val t = 0
    · left
      refine ⟨t0, ?_⟩
      rw [(feq_iff ft z).mpr (by rw [t0, v0]), cond_t] at body
      rw [show (cond (decide (2 ≤ n%4)) 0x80000000#32 0#32 : W) = signWord (decide (2 ≤ n%4)) from rfl]
        at body
      rw [body, ← Sincos.flip_flip]
      by_cases e : n%2 = 0
      · rw [decide_eq_true e, cond_t, ite_eq_left e, BitVec.zero_xor]
      · rw [decide_eq_false e, cond_f, ite_eq_right e, BitVec.xor_comm _ 0x7f800000#32,
          BitVec.xor_assoc]
    · right
      refine ⟨t0, ?_⟩
      have ne : feq t 0#32 = false := by
        rw [Bool.eq_false_iff]
        intro h
        exact t0 (((feq_iff ft z).mp h).trans v0)
      rw [ne, cond_f] at body
      have lo' : 2^124 ≤ (val t).natAbs := by
        by_cases n0 : n = 0
        · subst n0; omega
        · exact Nat.le_of_dvd (by omega) (G1 n0)
      obtain ⟨g, m, p, y, R, y31, w⟩ := rounded (flip := decide (n%2 = 1)) ft lo' small
        (fun h => G1 (by have := of_decide_eq_true h; omega))
        (fun h => by
          have := of_decide_eq_false h
          by_cases n0 : n = 0
          · subst n0; left; omega
          · exact .inr (G2 (by omega))) (by
          by_cases n2 : 2 ≤ n
          · exact soft_of_grid (G2 n2)
          rw [Bool.eq_false_iff]
          intro h
          have mem := List.contains_iff_mem.mp h
          have code := (val_code t).1
          by_cases n0 : n = 0
          · subst n0
            have same : t.toNat % 2^31 = x.toNat % 2^31 := by
              apply value_inj
              rw [← code, ← (val_code x).1]; omega
            rw [show decide (0%2 = 1) = false from rfl] at mem
            have := List.all_eq_true.mp tangent_table _ mem
            rw [same, soft] at this
            exact absurd this (by decide)
          · have n1 : n = 1 := by omega
            subst n1
            rw [show decide (1%2 = 1) = true from rfl] at mem
            have := List.all_eq_true.mp cotangent_table _ mem
            rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, ← code] at this
            by_cases s : val t < 0
            · have same : x.toNat % 2^31 = 0x3ebb6201 := by
                apply value_inj
                rw [← (val_code x).1]; omega
              rw [same] at soft
              exact absurd soft (by decide)
            · -- Above 1/2 the grid is coarser.
              have d : 2^125 ∣ (val t).natAbs := by
                have big := grain (e := 125) fx (by omega)
                omega
              have := List.all_eq_true.mp (soft_table true) _ mem
              rw [Nat.blt_eq, ← code, Nat.mod_eq_zero_of_dvd d] at this
              omega)
      refine ⟨g, m, p, y, R, y31, ?_⟩
      have shape : tanOf (decide (n%2 = 1)) t = cond (decide (n%2 = 1))
          (asif_df_div ⟨fneg (asif_mc_sincos_reduced (argOf false t)).2.hi,
            fneg (asif_mc_sincos_reduced (argOf false t)).2.lo⟩ (asif_mc_sincos_reduced (argOf false t)).1)
          (asif_df_div (asif_mc_sincos_reduced (argOf false t)).1
            (asif_mc_sincos_reduced (argOf false t)).2) := by
        unfold tanOf
        cases decide (n%2 = 1) <;> rfl
      rw [← shape, w, Sincos.flip_flip] at body
      rw [body, Bool.xor_comm]
  · -- The table.
    rw [Bool.not_eq_false, hard_mem] at soft
    obtain ⟨e, he, ex⟩ := List.mem_map.mp (List.contains_iff_mem.mp soft)
    have ok := List.all_eq_true.mp hard_tangent e he
    unfold hardOk at ok
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq,
      beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v, q⟩, g48⟩, p100⟩, pos⟩, r0⟩, r1⟩, x1⟩, vx⟩, c147⟩, top⟩, low⟩, high⟩, call⟩,
      call'⟩ := ok
    have r' : (BitVec.ofNat 32 e.r).toNat = e.r := toNat_small (by omega)
    have cx := (val_code x).1
    rw [← ex, vx] at cx
    have right := right_of_check (P := quotient e.flip e.g e.p e.m) (g := 3*e.g) (p := e.p) (q := 0)
      (y := BitVec.ofNat 32 e.r) (by omega) (by omega) (by rw [r']; exact low) (by rw [r']; exact high)
    have hn : n = if e.flip then 1 else 0 := by
      split at cx <;> rename_i h <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> omega
    have ht : (val (restOf (mag x))).natAbs = value F.n e.t ∧
        decide (val (restOf (mag x)) < 0) = e.flip := by
      cases hf : e.flip <;> simp only [hf, ↓reduceIte, Bool.false_eq_true] at cx hn <;> subst hn
      · exact ⟨by omega, by rw [decide_eq_false_iff_not]; omega⟩
      · have : 0 < value F.n e.t := by rw [v]; exact Nat.mul_pos pos (Nat.pow_pos (by decide))
        exact ⟨by omega, by rw [decide_eq_true_eq]; omega⟩
    have odd : decide (n%2 = 1) = e.flip := by rw [hn]; cases e.flip <;> rfl
    have t0 : 0 < value F.n e.t := by rw [v]; exact Nat.mul_pos pos (Nat.pow_pos (by decide))
    refine .inr ⟨by omega, e.g, e.m, e.p, BitVec.ofNat 32 e.r, ?_, by omega, ?_⟩
    · rw [odd]
      exact ⟨g48, p100, pos, q, by rw [ht.1, v], top, right⟩
    · rw [odd, ht.2, Bool.xor_self, Bool.xor_false]
      have lt := x.isLt
      unfold neg?
      by_cases h : 2^31 ≤ x.toNat
      · have : x = BitVec.ofNat 32 (e.x+2^31) := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_small (by omega)]; omega
        rw [this, call', ← this, decide_eq_true h]
        apply BitVec.eq_of_toNat_eq
        rw [flip_toNat, toNat_small (by omega), toNat_small (by omega),
          decide_eq_false (show ¬2^31 ≤ e.r by omega)]
        simp; omega
      · have : x = BitVec.ofNat 32 e.x := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_small (by omega)]; omega
        rw [this, call, ← this, decide_eq_false h]
        exact (BitVec.xor_zero).symm

/-! ### The other branches -/

theorem tanpi_tiny {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x33000000)
    (y : (tinyOf (mag x)).toNat < 2^31) :
    as_if_tanpif_cr x = tinyOf (mag x) ^^^ signWord (neg? x) := by
  have m := mag_eq x
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c5 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  have soft : hardTangent.contains (x.toNat % 2^31) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have all : (hardTangent.all fun w => Nat.ble 0x33000000 w) = true := by decide
    have := Nat.le_of_ble_eq_true (List.all_eq_true.mp all _ (List.contains_iff_mem.mp h))
    omega
  rw [← or_sign y, ← sign_word]
  unfold as_if_tanpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_t, search_soft soft]
  exact Bool.cond_self _ (x &&& 0x80000000#32 ||| tinyOf (mag x))

theorem tanpi_nan {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_tanpif_cr x = fsub x x := by
  have m := mag_eq x
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  unfold as_if_tanpif_cr
  dsimp only
  rw [c1, cond_t]

theorem tanpi_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_tanpif_cr x = x := by
  have lt := x.isLt
  have : x = 0#32 ∨ x = 0x80000000#32 := by
    rcases Nat.lt_or_ge x.toNat (2^31) with l | l
    · left; apply BitVec.eq_of_toNat_eq; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  rcases this with h | h <;> rw [h] <;> decide +kernel

/-- From `2^23` on, `x` is an integer, and the sign of the zero depends on its parity. -/
theorem tanpi_large {x : W} (fx : finite x) (h : 2^172 ≤ (val x).natAbs) :
    ∃ n : Nat, (val x).natAbs = n*2^149 ∧
      as_if_tanpif_cr x = signWord (xor (neg? x) (decide (n%2 = 1))) := by
  have m := mag_eq x
  have f := fields fx
  have a := code_ge (x := x) (c := 0x4b000000)
    (by rw [show value F.n 0x4b000000 = 2^172 by decide +kernel]; exact h)
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  by_cases big : 0x4b800000 ≤ x.toNat % 2^31
  · -- An even integer.
    have c3 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = true := by
      rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
    have g := value_le.mpr big
    rw [← (val_code x).1, show value F.n 0x4b800000 = 2^173 by decide +kernel] at g
    obtain ⟨k, hk⟩ := grain (e := 150) fx g
    refine ⟨2*k, by omega, ?_⟩
    rw [show decide (2*k%2 = 1) = false by simp, Bool.xor_false]
    unfold as_if_tanpif_cr
    dsimp only
    rw [c1, cond_f, c2, cond_f, c3, cond_t, sign_word]
  · have c3 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
    have c4 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = true := by
      rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
    have v := (val_code x).1
    generalize hw : x.toNat % 2^31 = w at *
    rw [value_fields (by omega)] at v
    rw [show w/2^23 = 150 by omega] at v
    refine ⟨2^23+w%2^23, by omega, ?_⟩
    have odd : (x &&& 0x7fffffff#32 &&& 1#32) <<< 31 = signWord (decide ((2^23+w%2^23)%2 = 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, and_low _ (k := 1) rfl, m, Nat.shiftLeft_eq]
      rcases Nat.mod_two_eq_zero_or_one w with e | e
      · rw [show (2^23+w%2^23)%2 = 0 by omega, show w%2^1 = 0 by omega]; decide
      · rw [show (2^23+w%2^23)%2 = 1 by omega, show w%2^1 = 1 by omega]; decide
    unfold as_if_tanpif_cr
    dsimp only
    rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t, odd, sign_word]
    generalize decide ((2^23+w%2^23)%2 = 1) = b
    cases neg? x <;> cases b <;> decide

end AsIf.Tanpi
