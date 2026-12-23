import AsIf.MathCore.BesselJReduce

/-!
The argument reduction that `sinf`, `cosf`, `tanf` and `sincf` share, for a word `x` with `2^-12 ≤ x < ∞`:
the pairs of words before the last rounding, and the integer part of `asif_mc_payne_hanek`.
-/

namespace AsIf.Trig.Reduce
open AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.BesselJ.Run

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

/-! ### The results before the last rounding -/

/-- The quadrant. -/
def quadOf (x : W) : W := (asif_mc_trig_reduce x).1

/-- The sine and the cosine of the reduced argument. -/
def wavesOf (x : W) : DF × DF := asif_mc_sincos_reduced (asif_mc_trig_reduce x).2

def flipIf (b : Bool) (r : DF) : DF := cond b ⟨fneg r.hi, fneg r.lo⟩ r

/-- `sin x` as a pair of words. -/
def sinPair (x : W) : DF :=
  flipIf ((quadOf x &&& 2#32) != 0) (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).2 (wavesOf x).1)

/-- `cos x` as a pair of words. -/
def cosPair (x : W) : DF :=
  flipIf ((quadOf x == 1#32) || (quadOf x == 2#32)) (cond ((quadOf x &&& 1#32) != 0) (wavesOf x).1 (wavesOf x).2)

/-- What `as_if_sinf_cr` computes from the magnitude `x` when the table does not hold it, without the sign of the input. -/
def sinBody (x : W) : W :=
  let q := (asif_mc_trig_reduce x).1
  let t := asif_mc_sincos_reduced (asif_mc_trig_reduce x).2
  let res : DF := cond ((q &&& 1#32) != 0) t.2 t.1
  let v := fadd res.hi res.lo
  cond ((q &&& 2#32) != 0) (fneg v) v

/-- What `as_if_cosf_cr` computes from the magnitude `x` when the table does not hold it. -/
def cosBody (x : W) : W :=
  let q := (asif_mc_trig_reduce x).1
  let t := asif_mc_sincos_reduced (asif_mc_trig_reduce x).2
  let res : DF := cond ((q &&& 1#32) != 0) t.1 t.2
  let v := fadd res.hi res.lo
  cond ((q == 1#32) || (q == 2#32)) (fneg v) v

/-! ### The distance from the multiples of `π/2`

`bits E` holds 160 bits of `2/π`, so `m*bits E` modulo `2^158` is the fraction of a quadrant for `x = m*2^(E-150)`. For every exponent a
fraction `p/q` close to `bits E/2^158` with `q ≥ 2^24` keeps it away from 0. -/

/-- The bound, in units of `2^-158` quadrants. -/
def low : Nat := 3*2^126

def gapOk (A p q u : Nat) : Bool :=
  decide (2^24 ≤ q) && decide (q*low + 2^24*((q:Int)*A - p*2^158).natAbs < 2^158) && decide ((p*u) % q = 1)

theorem gap_sound {A p q u m : Nat} (ok : gapOk A p q u = true) (m0 : 0 < m) (m1 : m < 2^24) (n : Int) :
    low ≤ ((m:Int)*A - n*2^158).natAbs := by
  unfold gapOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨q24, small⟩, inv⟩ := ok
  obtain ⟨M, hM⟩ : ∃ M : Nat, M = 2^158 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Nat, L = low := ⟨_, rfl⟩
  have cast : ((2:Int)^158) = (M:Int) := by rw [hM]; decide +kernel
  rw [cast, ← hM, ← hL] at small
  rw [cast, ← hL]
  obtain ⟨t, ht⟩ : ∃ t : Int, t = (q:Int)*A - p*M := ⟨_, rfl⟩
  rw [← ht] at small
  apply Decidable.byContradiction
  intro no
  obtain ⟨d, hd⟩ : ∃ d : Int, d = (m:Int)*A - n*M := ⟨_, rfl⟩
  rw [← hd] at no
  obtain ⟨k, hk⟩ : ∃ k : Int, k = (m:Int)*p - n*q := ⟨_, rfl⟩
  have key : (M:Int)*k = q*d - m*t := by rw [hk, hd, ht]; grind
  have k0 : k = 0 := by
    apply Decidable.byContradiction
    intro ne
    have b1 : ((q:Int)*d).natAbs ≤ q*L := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (by omega)
    have b2 : ((m:Int)*t).natAbs ≤ 2^24*t.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right _ (by omega)
    have b3 : M*1 ≤ ((M:Int)*k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (by omega)
    rw [key] at b3
    have b4 := Int.natAbs_sub_le ((q:Int)*d) ((m:Int)*t)
    omega
  have mp : (m:Int)*p = n*q := by omega
  have res : ((m:Int)*(p*u)) % q = 0 := by
    rw [show (m:Int)*(p*u) = n*u*q by rw [← Int.mul_assoc, mp]; grind]
    exact Int.mul_emod_left _ _
  have i1 : ((p:Int)*u) % q = 1 := by
    have := congrArg (Nat.cast (R := Int)) inv
    push_cast at this; exact this
  rw [Int.mul_emod, i1, Int.mul_one, Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_eq_of_lt (by omega) (by omega)] at res
  omega

/-- `(p, q, u)` for the exponents from 126 on. -/
def gapTable : List (Nat × Nat × Nat) := [
  (1, 26353589, 1), (2, 26353589, 13176795), (3, 19765192, 13176795), (38, 125179549, 9882596), (79, 130120847, 4941298), (161,
  132591496, 2470649), (161, 66295748, 2470649), (161, 33147874, 2470649), (3518, 362155965, 16573937), (3357, 172791014,
  16573937), (3357, 86395507, 16573937), (2713, 34910785, 16573937), (4001, 25742361, 16573937), (8002, 25742361, 21158149),
  (17429, 28034467, 25742361), (33433, 26888414, 25742361), (236881, 95255502, 13444207), (236881, 47627751, 13444207), (170015,
  17091772, 13444207), (947524, 47627751, 39081865), (1725033, 43354808, 39081865), (1725033, 21677404, 17404461), (12755291,
  80143857, 10838702), (25510582, 80143857, 5419351), (27235615, 42781604, 5419351), (5844813, 21390802, 5419351), (73021007,
  133620862, 10695401), (6210576, 66810431, 10695401), (5216351, 28057515, 10695401), (7204801, 19376458, 10695401), (49684608,
  66810431, 9688229), (13918706, 28561101, 9688229), (18640079, 19124665, 9688229), (18155493, 19124665, 14406447), (19306327,
  21483774, 19124665), (618520583, 775774973, 10741887), (227439600, 382516543, 10741887), (37197378, 196629215, 10741887),
  (35165279, 92943664, 10741887), (35165279, 46471832, 10741887), (11929363, 23235916, 10741887), (5893213, 219865131,
  208247173), (12097831, 225674110, 219865131), (12097831, 112837055, 107028076), (11475021, 53514038, 47705059), (11475021,
  26757019, 20948040), (22950042, 26757019, 10474020), (15396294, 21520009, 5237010), (9272579, 21520009, 2618505), (18545158,
  21520009, 12069257), (12151370, 16794633, 12069257), (7508107, 16794633, 14431945), (16072463, 17975977, 16794633), (14168949,
  17975977, 17385305), (10191680, 17680641, 17385305), (2725292, 17828309, 17680641), (5450584, 17828309, 17754475), (10878595,
  17791392, 17754475), (25785916, 115680965, 8895696), (51571832, 115680965, 4447848), (105126563, 117904889, 2223924),
  (92348237, 117904889, 1111962), (67106541, 118460870, 555981), (7876106, 59230435, 555981), (7802175, 29337227, 555981),
  (23554387, 44283831, 14946604), (3301678, 51757133, 7473302), (6603356, 51757133, 3736651), (6126621, 24010241, 3736651),
  (19333333, 37883687, 13873446), (782979, 37883687, 6936723), (1565958, 37883687, 22410205), (3131916, 37883687, 30146946),
  (3771527, 22810214, 15073473), (23842245, 72099008, 60693901), (23842245, 36049504, 24644397), (5817493, 18024752, 6619645),
  (135346848, 209677379, 9012376), (62327622, 214183567, 4506188), (124655244, 214183567, 2253094), (35126921, 214183567,
  1126547), (34942163, 106528510, 1126547), (34942163, 53264255, 1126547), (8485794, 27195401, 1126547), (25105865, 40229828,
  27195401), (4990951, 20114914, 7080487), (121260127, 244355938, 10057457), (121260127, 122177969, 10057457), (55217969,
  56060256, 10057457), (27187841, 28030128, 10057457), (114835233, 122177969, 108162905), (113657742, 129185501, 122177969),
  (98129983, 129185501, 125681735), (67984061, 130937384, 129185501), (2515369, 65468692, 63716809), (2515369, 32734346,
  30982463), (148676007, 967415090, 16367173), (148676007, 483707545, 16367173), (143645269, 233670186, 16367173), (26810176,
  116835093, 16367173), (23054397, 50233960, 16367173), (23054397, 25116980, 16367173), (76654501, 91718113, 79159623),
  (61590889, 91718113, 85438868), (16808872, 48998679, 42719434), (14654793, 21359717, 15080472), (13093339, 35179198, 21359717),
  (13093339, 17589599, 3770118), (8597079, 17589599, 1885059), (17194158, 17589599, 9737329), (16798717, 17589599, 13663464),
  (25798289, 28347466, 17589599), (119047075, 145153196, 130979463), (46470477, 72576598, 58402865), (10182178, 36288299,
  22114566), (14159203, 25231016, 11057283), (4440413, 36288299, 23672791), (10424521, 42596053, 36288299), (22392737, 45749930,
  42596053), (22392737, 22874965, 19721088), (21910509, 22874965, 9860544), (20946053, 22874965, 4930272), (21066536, 25340101,
  2465136), (16792971, 25340101, 1232568), (8045298, 24723817, 616284), (16291139, 25031959, 308142), (7503847, 24877888,
  154071), (37612179, 62348791, 49909847), (14159942, 68568263, 62348791)]

theorem gap_table : ((List.range 129).all fun i => match gapTable.getD i (0, 0, 0) with
    | (p, q, u) => gapOk (bits (i+126) % 2^158) p q u) = true := by decide +kernel

theorem shift_gap (m A M : Nat) (n : Int) : (m:Int)*A - n*M = (m:Int)*((A%M : Nat) : Int) - (n - m*((A/M : Nat) : Int))*M := by
  have e : ((A : Nat) : Int) = M*((A/M : Nat) : Int) + ((A%M : Nat) : Int) := by exact_mod_cast (Nat.div_add_mod A M).symm
  generalize ((A/M : Nat) : Int) = a at *
  generalize ((A%M : Nat) : Int) = r at *
  rw [e]; grind

theorem gap {E m : Nat} (E0 : 126 ≤ E) (E1 : E < 255) (m0 : 0 < m) (m1 : m < 2^24) (n : Int) :
    low ≤ ((m:Int)*bits E - n*2^158).natAbs := by
  have t := List.all_eq_true.mp gap_table (E-126) (List.mem_range.mpr (by omega))
  dsimp only at t
  rw [show E-126+126 = E by omega] at t
  have g := gap_sound t m0 m1 (n - m*((bits E/2^158 : Nat) : Int))
  have s := shift_gap m (bits E) (2^158) n
  rw [show ((2^158 : Nat) : Int) = 2^158 by decide +kernel] at s
  rwa [← s] at g

/-! ### The steps of `asif_mc_payne_hanek` -/

/-- 128 bits of `2/π`. -/
def window (b_idx : W) : List W :=
  let wi : W := (b_idx.sshiftRight 5)
  let bs : W := (b_idx &&& 31#32)
  let w : List W := [0#32, 0#32, 0#32, 0#32, 0#32]
  let w := loop (fun k w =>
      let i : W := BitVec.ofNat 32 k
      let w := put w i (cond (BitVec.slt (wi + i) 10#32) (at1 ASIF_TWO_OVER_PI_WORDS (wi + i)) 0#32)
      w
    ) 5 w
  let p : List W := List.replicate 4 0
  let p := loop (fun k p =>
      let i : W := BitVec.ofNat 32 k
      let p := put p i (cond (bs == 0#32) (at1 w i) (((at1 w i) <<< bs.toNat) ||| ((at1 w (i + 1#32)) >>> (32#32 - bs).toNat)))
      p
    ) 4 p
  p

def product (p : List W) (m : W) : List W :=
  let carry : W64 := (BitVec.signExtend 64 0#32)
  let acc : List W := List.replicate 5 0
  let (acc, carry) := loop (fun k (acc, carry) =>
      let i : W := 3#32 - BitVec.ofNat 32 k
      let prod : W64 := (((BitVec.setWidth 64 (at1 p i)) * (BitVec.setWidth 64 m)) + carry)
      let acc := put acc (i + 1#32) (BitVec.setWidth 32 prod)
      let carry := (prod >>> 32)
      (acc, carry)
    ) 4 (acc, carry)
  let acc := put acc 0#32 (BitVec.setWidth 32 carry)
  acc

/-- The nearest quadrant: from the quadrant and the fraction below. -/
def fold (q : W) (frac64 : W64) : W × W64 × W :=
  cond ((frac64 >>> 63) != 0) ((q + 1#32) &&& 3#32, (~~~frac64) + 1#64, 1#32) (q, frac64, 0#32)

def withSign (sign q n : W) : W × W := cond (sign != 0) ((4#32 - q) &&& 3#32, n ^^^ 1#32) (q, n)

def fraction (d1 d2 d3 : W) : W64 :=
  ((BitVec.setWidth 64 (d1 &&& 0x3fffffff#32)) <<< 34) ||| ((BitVec.setWidth 64 d2) <<< 2) ||| (BitVec.setWidth 64 (d3 >>> 30))

theorem reduce_eq (x : W) : asif_mc_payne_hanek x =
    let acc := product (window ((((x >>> 23) &&& 255#32) - 127#32) - 23#32 + 30#32)) ((x &&& 0x7fffff#32) ||| 0x800000#32)
    match fold (((at1 acc 1#32) >>> 30) &&& 3#32) (fraction (at1 acc 1#32) (at1 acc 2#32) (at1 acc 3#32)) with
    | (q, t, n) => match withSign (x >>> 31) q n with
      | (q, n) => (q, turn (signed (parts t) n)) := rfl

def words4 (P : Nat) : List W := [BitVec.ofNat 32 (P/2^96), BitVec.ofNat 32 (P/2^64), BitVec.ofNat 32 (P/2^32), BitVec.ofNat 32 P]

theorem window_eq : ∀ i < 113, window (BitVec.ofNat 32 (i+22)) = words4 (bits (i+142)/2^32) := by decide +kernel

theorem product_eq (p0 p1 p2 p3 m : W) : product [p0, p1, p2, p3] m =
    let t3 : W64 := (BitVec.setWidth 64 p3) * (BitVec.setWidth 64 m) + BitVec.signExtend 64 0#32
    let t2 : W64 := (BitVec.setWidth 64 p2) * (BitVec.setWidth 64 m) + (t3 >>> 32)
    let t1 : W64 := (BitVec.setWidth 64 p1) * (BitVec.setWidth 64 m) + (t2 >>> 32)
    let t0 : W64 := (BitVec.setWidth 64 p0) * (BitVec.setWidth 64 m) + (t1 >>> 32)
    [BitVec.setWidth 32 (t0 >>> 32), BitVec.setWidth 32 t0, BitVec.setWidth 32 t1, BitVec.setWidth 32 t2, BitVec.setWidth 32 t3] := rfl

theorem fraction_spec (d1 d2 d3 : W) : (fraction d1 d2 d3).toNat = d1.toNat%2^30*2^34 + d2.toNat*2^2 + d3.toNat/2^30 := by
  have l2 := d2.isLt
  have l3 := d3.isLt
  have a : (d1 &&& 0x3fffffff#32).toNat = d1.toNat%2^30 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 30
  have b : d1.toNat%2^30 < 2^30 := Nat.mod_lt _ (by decide)
  unfold fraction
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, a, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  generalize d1.toNat%2^30 = D at *
  rw [Nat.mod_eq_of_lt (a := D) (by omega), Nat.mod_eq_of_lt (a := d2.toNat) (by omega), Nat.mod_eq_of_lt (a := d3.toNat/2^30) (by omega),
    Nat.mod_eq_of_lt (a := D*2^34) (by omega), Nat.mod_eq_of_lt (a := d2.toNat*2^2) (by omega),
    or_add (a := D*2^34) (b := d2.toNat*2^2) (k := 34) (by omega) (by omega),
    or_add (a := D*2^34 + d2.toNat*2^2) (b := d3.toNat/2^30) (k := 2) (by omega) (by omega)]

/-- The words of the product `Y = P*m`: the quadrant and the first 64 bits of the fraction. -/
theorem product_spec {P : Nat} (hP : P < 2^128) {m : W} (hm : m.toNat < 2^24) : ∃ d0 d1 d2 d3 d4 : W,
    product (words4 P) m = [d0, d1, d2, d3, d4] ∧ ((d1 >>> 30) &&& 3#32) = BitVec.ofNat 32 (P*m.toNat % 2^128 / 2^126) ∧
      (fraction d1 d2 d3).toNat = P*m.toNat % 2^126 / 2^62 := by
  unfold words4
  rw [product_eq]
  refine ⟨_, _, _, _, _, rfl, ?_⟩
  have h3 := mac (BitVec.ofNat 32 P) m (BitVec.signExtend 64 0#32) hm (by decide)
  have h2 := mac (BitVec.ofNat 32 (P/2^32)) m _ hm (by rw [h3.2.1]; exact h3.2.2)
  have h1 := mac (BitVec.ofNat 32 (P/2^64)) m _ hm (by rw [h2.2.1]; exact h2.2.2)
  have h0 := mac (BitVec.ofNat 32 (P/2^96)) m _ hm (by rw [h1.2.1]; exact h1.2.2)
  rw [h1.2.1] at h0
  rw [h2.2.1] at h1 h0
  rw [h3.2.1] at h2 h1 h0
  rw [show (BitVec.signExtend 64 0#32).toNat = 0 by decide] at h3 h2 h1 h0
  simp only [BitVec.toNat_ofNat] at h3 h2 h1 h0
  have split : P*m.toNat = P/2^96%2^32*m.toNat*2^96 + P/2^64%2^32*m.toNat*2^64 + P/2^32%2^32*m.toNat*2^32 + P%2^32*m.toNat := by
    have e : P = P/2^96%2^32*2^96 + P/2^64%2^32*2^64 + P/2^32%2^32*2^32 + P%2^32 := by omega
    have : P*m.toNat = (P/2^96%2^32*2^96 + P/2^64%2^32*2^64 + P/2^32%2^32*2^32 + P%2^32)*m.toNat := by rw [← e]
    rw [this, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    simp only [Nat.mul_right_comm _ _ m.toNat]
  generalize P/2^96%2^32*m.toNat = A0 at *
  generalize P/2^64%2^32*m.toNat = A1 at *
  generalize P/2^32%2^32*m.toNat = A2 at *
  generalize P%2^32*m.toNat = A3 at *
  generalize P*m.toNat = Y at *
  have q3 (d : W) : ((d >>> 30) &&& 3#32) = BitVec.ofNat 32 (d.toNat/2^30) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (3#32).toNat = 2^2-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    have := d.isLt
    omega
  constructor
  · rw [q3, BitVec.toNat_setWidth, h0.1]
    congr 1
    omega
  · rw [fraction_spec]
    simp only [BitVec.toNat_setWidth]
    rw [h0.1, h1.1, h2.1]
    omega

/-- `asif_mc_payne_hanek` for a positive word: the nearest quadrant and 64 bits `T` of the distance from it. -/
theorem reduce_words {x : W} (lo : 0x47000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ Y q F : Nat,
    Y = (2^23 + x.toNat%2^23)*(bits (x.toNat/2^23)/2^32) ∧ q = Y%2^128/2^126 ∧ F = Y%2^126/2^62 ∧
    ((F < 2^63 ∧ asif_mc_payne_hanek x = (BitVec.ofNat 32 q, turn (signed (parts (BitVec.ofNat 64 F)) (cond false 1#32 0#32)))) ∨
     (2^63 ≤ F ∧ asif_mc_payne_hanek x =
        (BitVec.ofNat 32 ((q+1)%4), turn (signed (parts (BitVec.ofNat 64 (2^64-F))) (cond true 1#32 0#32))))) := by
  have mw := mant_word (x := x)
  have ml : ((x &&& 0x7fffff#32) ||| 0x800000#32).toNat < 2^24 := by rw [mw]; omega
  have P : bits (x.toNat/2^23)/2^32 < 2^128 := by
    have : bits (x.toNat/2^23) < 2^160 := Nat.mod_lt _ (Nat.two_pow_pos _)
    omega
  obtain ⟨d0, d1, d2, d3, d4, pe, qe, fe⟩ := product_spec P ml
  rw [mw, Nat.mul_comm (bits _/_)] at qe fe
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  generalize (2^23 + x.toNat%2^23)*(bits (x.toNat/2^23)/2^32) = Y at *
  have sg : (x >>> 31 != 0) = false := by
    rw [show x >>> 31 = 0#32 by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl]
    rfl
  have wi := window_eq (x.toNat/2^23 - 142) (by omega)
  rw [show x.toNat/2^23 - 142 + 142 = x.toNat/2^23 by omega, show x.toNat/2^23 - 142 + 22 = x.toNat/2^23 - 130 + 10 by omega] at wi
  have shape : asif_mc_payne_hanek x = match fold (BitVec.ofNat 32 (Y%2^128/2^126)) (fraction d1 d2 d3) with
      | (q, t, n) => (q, turn (signed (parts t) n)) := by
    rw [reduce_eq, index_word (Nat.le_trans (by decide) lo) hi, wi, pe]
    change (match fold ((d1 >>> 30) &&& 3#32) (fraction d1 d2 d3) with
      | (q, t, n) => match withSign (x >>> 31) q n with
        | (q, n) => (q, turn (signed (parts t) n))) = _
    rw [qe]
    unfold withSign
    rw [sg]
    rfl
  have ft := (fraction d1 d2 d3).isLt
  have word : fraction d1 d2 d3 = BitVec.ofNat 64 (Y%2^126/2^62) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← fe, Nat.mod_eq_of_lt ft]
  rw [fe] at ft
  rw [shape, word]
  generalize Y%2^126/2^62 = F at *
  have q4 : Y%2^128/2^126 < 4 := by omega
  generalize Y%2^128/2^126 = q at *
  have top : (BitVec.ofNat 64 F >>> 63 != 0) = decide (2^63 ≤ F) := by
    by_cases h : 2^63 ≤ F
    · rw [decide_eq_true h, bne_iff_ne]
      intro z
      have := congrArg BitVec.toNat z
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ft] at this
      change F/2^63 = 0 at this
      omega
    · rw [decide_eq_false h, show BitVec.ofNat 64 F >>> 63 = 0#64 by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ft, Nat.div_eq_of_lt (by omega)]; rfl]
      rfl
  unfold fold
  rw [top]
  by_cases h : 2^63 ≤ F
  · right
    refine ⟨h, ?_⟩
    rw [decide_eq_true h, Bool.cond_true]
    have a : (BitVec.ofNat 32 q + 1#32) &&& 3#32 = BitVec.ofNat 32 ((q+1)%4) := by
      match q, q4 with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
    have b : ~~~BitVec.ofNat 64 F + 1#64 = BitVec.ofNat 64 (2^64-F) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ft]
      omega
    rw [a, b]
    rfl
  · left
    refine ⟨by omega, ?_⟩
    rw [decide_eq_false h, Bool.cond_false]
    rfl

end AsIf.Trig.Reduce
