import AsIf.MathCore.LambertWPairs
import AsIf.MathCore.ExpCoreWords

/-! Soundness of the fast exponential and of one step of `lambert_w0f`. -/

namespace AsIf.Lam
open MathCore EFT EFT.Lane Grid Alg

local instance (w : W) : Decidable (finite w) := inferInstanceAs (Decidable (_ < _))

/-! The exponential -/

theorem nearest_shift {t D H : Nat} {v : Int} (hD : 0 < D) (e : (t:Int) = v + (H:Int)*(D:Int))
    (even : H%2 = 0) : (((2*t + (D-1) + t/D%2)/(2*D) : Nat) : Int) = nearestInt v D + H := by
  have q : ((t/D : Nat) : Int) = v/D + H := by
    rw [Int.natCast_ediv, e, Int.add_mul_ediv_right _ _ (by omega)]
  have r : ((t%D : Nat) : Int) = v%D := by
    rw [Int.natCast_emod, e, Int.add_mul_emod_self_right]
  rw [half_up t hD]
  unfold nearestInt
  dsimp only
  generalize v%(D:Int) = R at *
  generalize v/(D:Int) = Q at *
  generalize t%D = r' at *
  generalize t/D = q' at *
  split <;> split <;> omega

theorem nearest_scale (v : Int) {D c : Nat} (hc : 0 < c) : nearestInt (v*c) (D*c) = nearestInt v D := by
  have q : v*c/((D*c : Nat) : Int) = v/D := by
    rw [Int.natCast_mul]; exact Int.mul_ediv_mul_of_pos_left _ _ (by omega)
  have r : v*c%((D*c : Nat) : Int) = v%D*c := by
    rw [Int.natCast_mul, Int.mul_comm v, Int.mul_comm (D:Int), Int.mul_emod_mul_of_pos _ _ (by omega : (0:Int) < c), Int.mul_comm]
  unfold nearestInt
  dsimp only
  rw [q, r]
  have cond : (((D*c : Nat) : Int) < 2*(v%D*c) ↔ (D:Int) < 2*(v%D)) ∧
      (2*(v%D*c) = ((D*c : Nat) : Int) ↔ 2*(v%D) = (D:Int)) := by
    rw [Int.natCast_mul, ← Int.mul_assoc]
    exact ⟨Int.mul_lt_mul_right (by omega), Int.mul_eq_mul_right_iff (by omega)⟩
  simp only [cond.1, cond.2]

/-- Multiplication by 64 is exact. -/
theorem times64 {w : W} (hw : finite w) (small : (val w).natAbs ≤ 2^170) :
    finite (fmul w 0x42800000#32) ∧ val (fmul w 0x42800000#32) = val w*64 := by
  refine mul_exact hw (by decide) (by
    rw [show val 0x42800000#32 = 64*2^149 by decide +kernel, Int.mul_assoc]) ?_
  obtain ⟨c, hc, e⟩ := fits hw
  by_cases low : c < 2^23
  · rw [value_low (by omega)] at e
    exact fits_of c 6 (by rw [Int.natAbs_mul, ← e]; rfl) (by omega) (by decide)
  · have top : c < 200*2^23 := Nat.lt_of_not_le fun le => by
      have := value_le.mpr le
      rw [e, show value F.n (200*2^23) = 2^222 by decide +kernel] at this
      exact absurd (Nat.le_trans this small) (by decide +kernel)
    rw [value_fields (by omega)] at e
    refine fits_of (2^23 + c%2^23) (c/2^23 - 1 + 6) ?_ (by omega) (by omega)
    rw [Int.natAbs_mul, ← e, Nat.mul_assoc, Nat.pow_add]; rfl

theorem pick_true {c a b : Bool} (h : pick c (pick b a false) false = true) : c = true ∧ b = true ∧ a = true := by
  cases c <;> cases b <;> simp_all [pick]

theorem wholeK_sound {w : W} (hw : Is x w) (h : whole x k = true) :
    ∃ (n : Nat) (i : Int), (n:Int) = i + (174224571863520493293247799005065324265472:Nat) ∧ i.natAbs ≤ 2^15 ∧ k n = true ∧
      toInt (rintf (fmul w 0x42800000#32)) = BitVec.ofInt 32 i ∧
      Is (Nat.sub B2 (Nat.mul n 11150372599265311570767859136324180752990208)) (fmul (fneg (rintf (fmul w 0x42800000#32))) 0x3c800000#32) := by
  unfold whole at h
  rw [frc_eq] at h
  obtain ⟨h1, h2, h⟩ := pick_true h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have split : (B:Int) = (174224571863520493293247799005065324265472:Nat)*(11150372599265311570767859136324180752990208:Nat) := by decide +kernel
  have e : ((Nat.div (Nat.add (Nat.add (Nat.mul 2 x) (Nat.pred 11150372599265311570767859136324180752990208)) (Nat.mod (Nat.div x 11150372599265311570767859136324180752990208) 2))
      (Nat.mul 2 11150372599265311570767859136324180752990208) : Nat) : Int) = nearestInt (val w) 11150372599265311570767859136324180752990208 + (174224571863520493293247799005065324265472:Nat) :=
    nearest_shift (t := x) (D := 11150372599265311570767859136324180752990208) (H := 174224571863520493293247799005065324265472) (v := val w) (by decide) (by rw [hw.eq, split]) (by decide)
  generalize Nat.div (Nat.add (Nat.add (Nat.mul 2 x) (Nat.pred 11150372599265311570767859136324180752990208)) (Nat.mod (Nat.div x 11150372599265311570767859136324180752990208) 2))
      (Nat.mul 2 11150372599265311570767859136324180752990208) = n at *
  have bounds := nearestInt_bounds (val w) (d := 11150372599265311570767859136324180752990208) (by decide)
  have scaled := nearest_scale (val w) (D := 11150372599265311570767859136324180752990208) (c := 64) (by decide)
  rw [show 11150372599265311570767859136324180752990208*64 = 2^149 by decide +kernel] at scaled
  generalize nearestInt (val w) 11150372599265311570767859136324180752990208 = i at *
  have i15 : i.natAbs ≤ 2^15 := by omega
  have small : (val w).natAbs ≤ 2^170 := by
    have : (2:Nat)^170 = 134217728*11150372599265311570767859136324180752990208 := by decide +kernel
    rw [this]
    generalize (11150372599265311570767859136324180752990208:Nat) = d at *
    have : (i*(d:Int)).natAbs ≤ 32768*d := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right d i15
    generalize i*(d:Int) = p at *
    omega
  have m := times64 hw.fin small
  have shape : rintf (fmul w 0x42800000#32) = store (i*2^149)
      (decide (F.sign ≤ (fmul w 0x42800000#32).toNat)) := by
    unfold rintf integral ofInteger
    rw [ite_eq_left (show (fmul w 0x42800000#32).toNat % F.sign < F.inf from m.1), m.2]
    change store (nearestInt (val w*64) (2^149)*2^149) _ = _
    rw [show nearestInt (val w*64) (2^149) = i from scaled]
  have fit : Fits F (i*2^149) := fits_of i.natAbs 149 (by rw [Int.natAbs_mul]; rfl) (by omega) (by decide)
  have v := (store_result (i*2^149) (decide (F.sign ≤ (fmul w 0x42800000#32).toNat))).exact fit
  rw [← shape] at v
  have g : finite (fmul (fneg (rintf (fmul w 0x42800000#32))) 0x3c800000#32) ∧
      val (fmul (fneg (rintf (fmul w 0x42800000#32))) 0x3c800000#32) = -i*(11150372599265311570767859136324180752990208:Nat) := by
    refine mul_exact (finite_neg v.1) (by decide) ?_ (fits_of i.natAbs 143 ?_ (by omega) (by decide))
    · rw [show val (fneg (rintf (fmul w 0x42800000#32))) = -(i*2^149) from (neg_val _).trans (by rw [v.2]),
        show val 0x3c800000#32 = (11150372599265311570767859136324180752990208:Nat) by decide +kernel, ← Int.neg_mul, Int.mul_right_comm]
    · rw [Int.natAbs_mul, Int.natAbs_neg]; exact congrArg (i.natAbs * ·) (by decide +kernel)
  have isz : (i*(11150372599265311570767859136324180752990208:Nat)).natAbs ≤ 2^158 := by
    rw [Int.natAbs_mul, show (2:Nat)^158 = 2^15*11150372599265311570767859136324180752990208 by decide +kernel]
    exact Nat.mul_le_mul_right _ i15
  refine ⟨n, i, e, i15, h, ?_, g.1, ?_, ?_⟩
  · unfold toInt; rw [v.2, Int.mul_tdiv_cancel _ (by decide)]
  · rw [g.2]
    change ((B2 - n*11150372599265311570767859136324180752990208 : Nat) : Int) = _
    have big : 2^158 ≤ B := by decide +kernel
    have np : ((n*11150372599265311570767859136324180752990208 : Nat) : Int) = i*(11150372599265311570767859136324180752990208:Nat) + B := by
      rw [Int.natCast_mul, e, Int.add_mul, split]
    rw [B2_eq, Int.neg_mul]
    generalize i*((11150372599265311570767859136324180752990208:Nat):Int) = p at *
    generalize n*11150372599265311570767859136324180752990208 = q at *
    generalize (2:Nat)^158 = c at *
    omega
  · rw [g.2, Int.neg_mul, Int.natAbs_neg]
    exact Nat.le_trans isz (by decide +kernel)

noncomputable def hiAt (j : Nat) : Nat :=
  Nat.add 1942668892225729070919461906823518906643120462898492501192341552723629032773399871488 (Nat.mul (Nat.mod (Nat.shiftRight tableHi (Nat.mul 32 j)) 4294967296) 85070591730234615865843651857942052864)
noncomputable def loAt (j : Nat) : Nat :=
  Nat.add 1942668892225729070919461906823518906642406839009604225386695101805982459276237471744 (Nat.mul (Nat.mod (Nat.shiftRight tableLo (Nat.mul 32 j)) 4294967296) 79228162514264337593543950336)

noncomputable def isWord (n : Nat) (w : W) : Bool :=
  decide (w.toNat % F.sign < F.inf) && (decide ((n:Int) = val w + (B:Int)) && decide ((val w).natAbs ≤ 2^275))

theorem tables_ok : ((List.range 64).all fun j => isWord (hiAt j) (ASIF_EXP2_HI.getD j 0) &&
    isWord (loAt j) (ASIF_EXP2_LO.getD j 0)) = true := by decide +kernel

theorem consts_ok : ([(1942668892225729070919461906823518906643436380622588941810647870379950427091205357568, 0x3fb8aa3b#32), (1942668892225729070919461906823518906642406839065883652730811720381647052672161808384, 0x32a57060#32), (1942668892225729070919461906823518906642406948975400550020453978162350298142789861376, 0x39218489#32), (1942668892225729070919461906823518906642407790566624947176254311958093828345802260480, 0x3aaec3ff#32), (1942668892225729070919461906823518906642413702778101373849303369953546708928673349632, 0x3c1d955b#32), (1942668892225729070919461906823518906642446448108399493890417600495549945584830906368, 0x3d635847#32), (1942668892225729070919461906823518906642406839051393332353232014955179316952923373568, 0xb08fb5f4#32), (1942668892225729070919461906823518906642578270416194171221728318427444246860110233600, 0x3e75fdf0#32), (1942668892225729070919461906823518906642406839051976965631944832084040980742967132160, 0xaf7a74e3#32), (1942668892225729070919461906823518906642901485410578639635148992286378363589268340736, 0x3f317218#32), (1942668892225729070919461906823518906642406839050780314586982696468884482610824216576, 0xb102e308#32), (1942668892225729070919461906823518906643120462898492501192341552723629032773399871488, 0x3f800000#32), (1942668892225729070919461906823518906643834086744845481132870695708353780341591244800, 0x40000000#32), (1942668892225729070919461906823518906642050027128963031281547838246541911421112811520, fneg 0x3f000000#32)] : List (Nat × W)).all (fun p => isWord p.1 p.2) = true := by decide +kernel

theorem const {n : Nat} {w : W} (h : (n, w) ∈ ([(1942668892225729070919461906823518906643436380622588941810647870379950427091205357568, 0x3fb8aa3b#32), (1942668892225729070919461906823518906642406839065883652730811720381647052672161808384, 0x32a57060#32), (1942668892225729070919461906823518906642406948975400550020453978162350298142789861376, 0x39218489#32), (1942668892225729070919461906823518906642407790566624947176254311958093828345802260480, 0x3aaec3ff#32), (1942668892225729070919461906823518906642413702778101373849303369953546708928673349632, 0x3c1d955b#32), (1942668892225729070919461906823518906642446448108399493890417600495549945584830906368, 0x3d635847#32), (1942668892225729070919461906823518906642406839051393332353232014955179316952923373568, 0xb08fb5f4#32), (1942668892225729070919461906823518906642578270416194171221728318427444246860110233600, 0x3e75fdf0#32), (1942668892225729070919461906823518906642406839051976965631944832084040980742967132160, 0xaf7a74e3#32), (1942668892225729070919461906823518906642901485410578639635148992286378363589268340736, 0x3f317218#32), (1942668892225729070919461906823518906642406839050780314586982696468884482610824216576, 0xb102e308#32), (1942668892225729070919461906823518906643120462898492501192341552723629032773399871488, 0x3f800000#32), (1942668892225729070919461906823518906643834086744845481132870695708353780341591244800, 0x40000000#32), (1942668892225729070919461906823518906642050027128963031281547838246541911421112811520, fneg 0x3f000000#32)] : List (Nat × W))) : Is n w :=
  is_word (List.all_eq_true.mp consts_ok _ h)

variable {f3 : Nat → Nat → Nat → Bool}

theorem expK_sound (ha : Two ah al u) (h : expK ah al f3 = true) : ∃ h l q : Nat, Two h l (asif_exp_df_scaled u).1 ∧
    (q:Int) = (asif_exp_df_scaled u).2.toInt + (2722258935367507707706996859454145691648:Nat) ∧ f3 h l q = true := by
  obtain ⟨_, _, t, h⟩ := dfMulK_sound (u := ⟨0x3fb8aa3b#32, 0x32a57060#32⟩) ⟨const (by simp), const (by simp)⟩ ha h
  obtain ⟨n, i, en, small, h, int, back⟩ := wholeK_sound t.hi h
  rw [frc_eq] at h
  obtain ⟨_, _, r, h⟩ := dfAddWK_sound t back h
  obtain ⟨_, p, h⟩ := fmaK_sound r.hi (const (w := 0x39218489#32) (by simp)) (const (w := 0x3aaec3ff#32) (by simp)) h
  obtain ⟨_, p, h⟩ := fmaK_sound r.hi p (const (w := 0x3c1d955b#32) (by simp)) h
  obtain ⟨_, p, h⟩ := mulK_sound r.hi p h
  obtain ⟨_, _, p, h⟩ := dfAddWK_sound (u := ⟨0x3d635847#32, 0xb08fb5f4#32⟩) ⟨const (by simp), const (by simp)⟩ p h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound p r h
  obtain ⟨_, _, p, h⟩ := dfAddK_sound (u := ⟨0x3e75fdf0#32, 0xaf7a74e3#32⟩) ⟨const (by simp), const (by simp)⟩ p h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound p r h
  obtain ⟨_, _, p, h⟩ := dfAddK_sound (u := ⟨0x3f317218#32, 0xb102e308#32⟩) ⟨const (by simp), const (by simp)⟩ p h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound p r h
  rw [frc_eq, frc_eq, frc_eq] at h
  have j : Nat.mod n 64 = (i%64).toNat := by change n%64 = _; omega
  have T := List.all_eq_true.mp tables_ok (n%64) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at T
  have T : Two (hiAt (n%64)) (loAt (n%64)) ⟨at1 ASIF_EXP2_HI (toInt (rintf (fmul
      (asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ u).hi 0x42800000#32)) &&& 63#32),
      at1 ASIF_EXP2_LO (toInt (rintf (fmul
      (asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ u).hi 0x42800000#32)) &&& 63#32)⟩ := by
    rw [int, Exp.get_table, Exp.get_table, ← j]
    exact ⟨is_word T.1, is_word T.2⟩
  obtain ⟨_, _, p, h⟩ := dfMulK_sound T p h
  obtain ⟨_, _, p, h⟩ := dfAddK_sound T p h
  rw [frc_eq] at h
  refine ⟨_, _, _, p, ?_, h⟩
  have k : (asif_exp_df_scaled u).2.toInt = i/64 := by
    change ((toInt (rintf (fmul (asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ u).hi 0x42800000#32)) -
      (toInt (rintf (fmul (asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ u).hi 0x42800000#32)) &&& 63#32)).sshiftRight 6).toInt = _
    rw [int]; exact high_part (by omega)
  rw [k]
  change ((n/64 : Nat) : Int) = _
  omega

/-! One step -/

/-- One pass of the loop of `lambert_w0f`. -/
def stepW (x : W) (w : DF) : DF :=
  let r := asif_exp_df_scaled w
  let eu : DF := r.1
  let inv2k : W := ((127#32 - r.2) <<< 23)
  let xs : DF := (DF.mk (fmul x inv2k) 0x00000000#32)
  let f : DF := (asif_df_add (asif_df_mul w eu) (DF.mk (fneg xs.hi) (fneg xs.lo)))
  let wp1 : DF := (asif_df_add_f w 0x3f800000#32)
  let wp2 : DF := (asif_df_add_f w 0x40000000#32)
  let denom : DF := (asif_df_add (asif_df_mul eu wp1) (asif_df_mul_f (asif_df_div (asif_df_mul wp2 f) wp1) (fneg 0x3f000000#32)))
  let dw : DF := (asif_df_div f denom)
  asif_df_add w (DF.mk (fneg dw.hi) (fneg dw.lo))

theorem powers_ok : ((List.range 251).all fun i => isWord (Nat.add B (Nat.pow 2 (24+i)))
    ((127#32 - BitVec.ofInt 32 (125-(i:Int))) <<< 23)) = true := by decide +kernel

theorem power_word {k : W} {q : Nat} (hq : (q:Int) = k.toInt + (2722258935367507707706996859454145691648:Nat)) (lo : 2722258935367507707706996859454145691523 ≤ q) (hi : q ≤ 2722258935367507707706996859454145691773) :
    Is (Nat.add B (Nat.pow 2 (Nat.sub 2722258935367507707706996859454145691797 q))) ((127#32 - k) <<< 23) := by
  have T := List.all_eq_true.mp powers_ok (125 - k.toInt).toNat (List.mem_range.mpr (by omega))
  rw [show 24 + (125 - k.toInt).toNat = Nat.sub 2722258935367507707706996859454145691797 q by change _ = 2722258935367507707706996859454145691797 - q; omega,
    show (125:Int) - ((125 - k.toInt).toNat : Int) = k.toInt by omega, BitVec.ofInt_toInt] at T
  exact is_word T

/-- The power of two that scales the input. -/
theorem power_val {k : W} (h : k.toInt.natAbs ≤ 125) : finite ((127#32 - k) <<< 23) ∧
    val ((127#32 - k) <<< 23) = ((2^(149 - k.toInt).toNat : Nat) : Int) := by
  have T := List.all_eq_true.mp powers_ok (125 - k.toInt).toNat (List.mem_range.mpr (by omega))
  rw [show 24 + (125 - k.toInt).toNat = (149 - k.toInt).toNat by omega,
    show (125:Int) - ((125 - k.toInt).toNat : Int) = k.toInt by omega, BitVec.ofInt_toInt] at T
  have T := is_word T
  refine ⟨T.fin, ?_⟩
  have e : ((B + 2^(149 - k.toInt).toNat : Nat) : Int) = _ := T.eq
  rw [Int.natCast_add] at e
  omega

theorem zero_word : Is B (fneg 0x00000000#32) := is_word (by decide +kernel)

/-- The number `n` stands for the finite word `w`, which may be large. -/
structure Num (n : Nat) (w : W) : Prop where
  fin : finite w
  eq : (n:Int) = val w + (B:Int)

theorem Is.num {n : Nat} {w : W} (h : Is n w) : Num n w := ⟨h.fin, h.eq⟩

theorem mulK_num {x y : Nat} {a b : W} {k : Nat → Bool} (ha : Num x a) (hb : Num y b) (h : mulK x y k = true) :
    ∃ z, Is z (fmul a b) ∧ k z = true := by
  obtain ⟨n, Y, h, e, o⟩ := rndS_sound S_pos h
  have r := mul_result ha.fin hb.fin
  have X : ((Nat.add (Nat.mul x y) BB : Nat) : Int) - (Nat.mul B (Nat.add x y) : Nat) = val a * val b := by
    change ((x*y + BB : Nat) : Int) - (B*(x+y) : Nat) = _
    rw [BB_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_add,
      ha.eq, hb.eq]
    exact expand _
  rw [X] at o
  have s := prod_out r o
  exact ⟨n, ⟨s.1, by rw [e, ← s.2]; rfl, by have := o.small; rw [← s.2] at this; exact this⟩, h⟩

theorem stepK_sound {X : Nat} {xw : W} (hx : Num X xw) (hu : Two ah al u) (h : stepK X ah al f = true) :
    ∃ h l, Two h l (stepW xw u) ∧ f h l = true := by
  obtain ⟨_, _, q, eu, hq, h⟩ := expK_sound hu h
  obtain ⟨lo, hi, h⟩ := pick_true h
  have inv := power_word hq (Nat.le_of_ble_eq_true lo) (Nat.le_of_ble_eq_true hi)
  obtain ⟨_, z, h⟩ := mulK_num hx inv.num h
  obtain ⟨_, z, h⟩ := negK_sound z h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound hu eu h
  obtain ⟨_, _, F, h⟩ := dfAddK_sound (v := ⟨_, fneg 0x00000000#32⟩) p ⟨z, zero_word⟩ h
  obtain ⟨_, _, u1, h⟩ := dfAddWK_sound hu (const (w := 0x3f800000#32) (by simp)) h
  obtain ⟨_, _, u2, h⟩ := dfAddWK_sound hu (const (w := 0x40000000#32) (by simp)) h
  obtain ⟨_, _, g, h⟩ := dfMulK_sound u2 F h
  obtain ⟨_, _, g, h⟩ := dfDivK_sound g u1 h
  obtain ⟨_, _, g, h⟩ := dfMulWK_sound g (const (w := fneg 0x3f000000#32) (by simp)) h
  obtain ⟨_, _, d, h⟩ := dfMulK_sound eu u1 h
  obtain ⟨_, _, d, h⟩ := dfAddK_sound d g h
  obtain ⟨_, _, d, h⟩ := dfDivK_sound F d h
  obtain ⟨_, _, d, h⟩ := dfNegK_sound d h
  exact dfAddK_sound hu d h

theorem loop_shift {σ : Type} (g : σ → σ) (n : Nat) (s : σ) :
    MathCore.loop (fun _ => g) (n+1) s = MathCore.loop (fun _ => g) n (g s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih

theorem stepsK_sound {X : Nat} {xw : W} (hx : Num X xw) (n : Nat) : ∀ {ah al : Nat} {u : DF}, Two ah al u →
    stepsK X f n ah al = true → ∃ h l, Two h l (MathCore.loop (fun _ => stepW xw) n u) ∧ f h l = true := by
  induction n with
  | zero => intro ah al u hu h; exact ⟨_, _, hu, h⟩
  | succ n ih =>
    intro ah al u hu h
    obtain ⟨_, _, v, h⟩ := stepK_sound hx hu h
    rw [loop_shift]
    exact ih v h

end AsIf.Lam
