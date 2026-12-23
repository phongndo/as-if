import AsIf.MathCore.TrigReduce
import AsIf.MathCore.TrigConst

/-!
The checks of the argument reduction reject planted errors. `within` compares a pair with `x - k*(π/2)` in integers, with the bounds of
`AsIfReal.Trig.Reduce.reduce_near`; `π/2` is `pi330/2^331`.
-/

namespace AsIf.Trig.Reduce
open AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.BesselJ.Run

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

/-! ### The distance from the multiples of `π/2` -/

/-- The bound cannot grow to `5*2^126`: the closest input of all. -/
theorem low_is_sharp : ∃ m : Nat, 2^23 ≤ m ∧ m < 2^24 ∧ ((m:Int)*bits 222 - 2515369*2^158).natAbs < 5*2^126 :=
  ⟨16367173, by decide +kernel⟩

/-- A changed fraction, a wrong inverse, a small denominator and one changed bit of `2/π` are rejected. -/
theorem gap_rejects : (match gapTable.getD (222-126) (0, 0, 0) with
    | (p, q, u) => gapOk (bits 222 % 2^158) p q u && !gapOk (bits 222 % 2^158) (p+1) q u && !gapOk (bits 222 % 2^158) p q (u+1) &&
      !gapOk (bits 222 % 2^158) p (q-1) u && !gapOk (bits 222 % 2^158 + 2^134) p q u && !gapOk (bits 222 % 2^158) 0 1 0) = true := by
  decide +kernel

/-! ### The pairs -/

/-- The nearest multiple of `π/2`. -/
def nearest (x : W) : Nat := (2*(val x).natAbs*2^182 + pi330)/(2*pi330)

/-- `|r - (x - k*π/2)| ≤ rel/10/2^48*|x - k*π/2| + room/2^331`. -/
def within (rel room : Nat) (x : W) (r : DF) : Bool :=
  decide ((((val r.hi + val r.lo - val x)*2^182 + nearest x*pi330).natAbs)*2^48*10 ≤
    rel*(val x*2^182 - nearest x*pi330).natAbs + 10*2^48*room)

def right (rel room : Nat) (x : W) (f : W → W × DF) : Bool :=
  (f x).1 == BitVec.ofNat 32 (nearest x % 4) && within rel room x (f x).2

/-- `argAbs`: `x/2^72` below `2^15`, and `2^-63` above. -/
def roomMid (x : W) : Nat := (val x).natAbs*2^110
def roomFar : Nat := 2^268

/-- The closest inputs below `2^15` and above. -/
def closeMid : List W := [0x437ce5f1#32, 0x43fce5f1#32, 0x4096cbe4#32, 0x447ce5f1#32]
def closeFar : List W := [0x6f79be45#32, 0x50a3e87f#32, 0x6ff9be45#32, 0x5123e87f#32]

theorem mid_accepted : closeMid.all (fun x => right 21 (roomMid x) x asif_mc_trig_reduce) = true := by decide +kernel
theorem far_accepted : closeFar.all (fun x => right 104 roomFar x asif_mc_trig_reduce) = true := by decide +kernel

/-- The branch below `2^15` with words `a`, `b`, `c` for `π/2`, and a choice what to do with the low parts. -/
def midWith (a b c : W) (low : DF → DF) (x : W) : W × DF :=
  let kf : W := rintf (fmul x 0x3f22f983#32)
  let r := asif_df_add_f (low (asif_df_2prod (fneg kf) a)) x
  let r := asif_df_add r (low (asif_df_2prod (fneg kf) b))
  (toInt kf &&& 3#32, asif_df_add_f r (fmul (fneg kf) c))

theorem mid_same : closeMid.all (fun x => midWith 0x3fc90fdb#32 0xb33bbd2e#32 0xa6f72ced#32 id x == asif_mc_trig_reduce x) = true := by decide +kernel

/-- Without the third word, with its last bits changed, with a changed second word, and without the low parts of the products. -/
theorem mid_rejects : closeMid.all (fun x => !right 21 (roomMid x) x (midWith 0x3fc90fdb#32 0xb33bbd2e#32 0#32 id) &&
    !right 21 (roomMid x) x (midWith 0x3fc90fdb#32 0xb33bbd2e#32 0xa6f72cad#32 id) && !right 21 (roomMid x) x (midWith 0x3fc90fdb#32 0xb33bbd2f#32 0xa6f72ced#32 id) &&
    !right 21 (roomMid x) x (midWith 0x3fc90fdb#32 0xb33bbd2e#32 0xa6f72ced#32 fun r => ⟨r.hi, 0#32⟩)) = true := by decide +kernel

/-- `asif_mc_payne_hanek` for a positive word, with a change of the bit index, of the fraction and of the last step. -/
def farWith (shift : W) (cut : W64 → W64) (last : DF → DF) (x : W) : W × DF :=
  let acc := product (window ((((x >>> 23) &&& 255#32) - 127#32) - 23#32 + 30#32 + shift)) ((x &&& 0x7fffff#32) ||| 0x800000#32)
  match fold (((at1 acc 1#32) >>> 30) &&& 3#32) (cut (fraction (at1 acc 1#32) (at1 acc 2#32) (at1 acc 3#32))) with
  | (q, t, n) => (q, last (signed (parts t) n))

theorem far_same : closeFar.all (fun x => farWith 0#32 id turn x == asif_mc_payne_hanek x) = true := by decide +kernel

/-- A window one bit off, a fraction cut after 61 bits, and `π/2` without its third word or in one word. -/
theorem far_rejects : closeFar.all (fun x => !right 104 roomFar x (farWith 1#32 id turn) && !right 104 roomFar x (farWith 0#32 (· &&& (~~~7#64)) turn) &&
    !right 104 roomFar x (farWith 0#32 id fun f => asif_df_mul f ⟨0x3fc90fdb#32, 0#32⟩)) = true := by decide +kernel

/-- The other quadrants. -/
theorem quadrant_rejects : (closeMid ++ closeFar).all (fun x => (List.range 3).all fun i =>
    !right 104 roomFar x fun x => ((asif_mc_trig_reduce x).1 + BitVec.ofNat 32 (i+1) &&& 3#32, (asif_mc_trig_reduce x).2)) = true := by decide +kernel

end AsIf.Trig.Reduce
