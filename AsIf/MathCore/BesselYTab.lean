import AsIf.MathCore.BesselYCells
import AsIf.MathCore.BesselYLog
import AsIf.MathCore.BesselITiny

/-!
The tables of `y0f` and `y1f` below 8 against the exact functions, and the budgets of the errors of the code. The error analysis is in
`real/AsIfReal/BesselYLow.lean`.
-/

namespace AsIf.BesselY
open MathCore EFT.Lane Alg Erf Poly BesselI BesselJ
open Sweep (forceNat forceNat_eq)
open AsIf.Cell (forceInts forceInts_eq)
open Arc (evalI)
set_option exponentiation.threshold 20000

/-- `T(d)`, or `d*T(d)` for `dist`, where `d = x - Z/2^149`, is within `δ*2^-130` of the polynomial of the cell for all
`x = (p+w*t)/2^e` with `|t| ≤ 1`. -/
noncomputable def plainTab (T : List DF) (dist : Bool) (Z : Nat) (D : Local) (e p w δ : Nat) : Bool :=
  and (Nat.beq D.E 0 && Nat.beq D.b 0 && Nat.ble D.s e && Nat.ble e 149 && Nat.beq D.U 130)
  (forceInts D.L fun L => spanF (e-D.s) ((p:Int) - ((D.c*2^(e-D.s) : Nat) : Int)) w L fun A =>
    forceInts (cond dist (0 :: ints T) (ints T)) fun l => spanF 149 (((p*2^(149-e) : Nat) : Int) - (Z:Int)) (w*2^(149-e)) l fun B =>
    floorI (2^19) B fun B => forceInts (sub A B) fun d => below 12 [(δ:Int)] d)

/-- `k` coefficients from the power `j` on, where `q = 4^j*j!*(j+n)!`. -/
def restAux (n : Nat) : Nat → Nat → Int → Nat → List Int
  | 0, _, _, _ => []
  | k+1, j, σ, q => (σ*((RATIO:Int)*(((EULER:Int)-(LN2:Int))*2^10 - (((hN j + hN (j+n))/2 : Nat) : Int))))/((2^(111+n)*q : Nat) : Int) ::
      restAux n k (j+1) (-σ) (q*(4*((j+1)*(j+1+n))))

/-- `R_n` in units of `2^-179`, where `Y_0 x = 2/π*log x*J_0 x + R_0 (x^2)` and `Y_1 x = 2/π*(log x*J_1 x - 1/x) + x*R_1 (x^2)`. -/
def restList (n : Nat) : List Int := restAux n 24 0 1 1

/-- `T(z)` is within `δ*2^-149` of `R_n z` for `z = (c+w*t)/2^q`. -/
noncomputable def restTab (T : List DF) (n q c w δ : Nat) : Bool :=
  forceInts (ints T) fun a => spanF q c w a fun A => forceInts (restList n) fun p => spanF q c w p fun B => floorI (2^30) B fun B =>
  forceInts (sub A B) fun d => below 12 [(δ:Int)] d

/-! ### The budgets of the range with the logarithm -/

/-- Inputs with `x^2 ≤ 2*c/2^q` and `x^2*(1+2^-10) ≤ Q`. The tables of `J_n` and `R_n` have the sizes `A`, `B`, and the errors `E*2^-48`
and `F*2^-48` with the errors `δ*2^-149` and `ε*2^-149` of the coefficients. -/
structure Low where
  Q : Rat
  A : Rat
  E : Rat
  B : Rat
  F : Rat
  δ : Nat
  ε : Nat
  q : Nat
  c : Nat

/-- The largest `x^2`. -/
def Low.top (z : Low) : Rat := 2*z.c/2^z.q

/-- The errors of the values of the two polynomials, in units of `2^-48`. -/
def Low.e (z : Low) : Rat := z.E + ((z.δ+2^30 : Nat) : Rat)/2^101
def Low.f (z : Low) : Rat := z.F + ((z.ε+2^30 : Nat) : Rat)/2^101

/-- The checks of the tables. -/
noncomputable def Low.ok (z : Low) (n : Nat) (T R : List DF) : Bool :=
  reachAt z.Q T z.A z.E && reachAt z.Q R z.B z.F && decide ((slopeAt z.Q T).2 ≤ 2^10) && decide ((slopeAt z.Q R).2 ≤ 2^10) &&
  decide (1/2^10 ≤ z.A ∧ z.A ≤ 2^10 ∧ 1/2^10 ≤ z.B ∧ z.B ≤ 2^10 ∧ 0 ≤ z.E ∧ 0 ≤ z.F ∧ z.top*(1+1/2^10) ≤ z.Q ∧ z.top ≤ 4 ∧
    203/100*z.A + z.e ≤ 2^20 ∧ 1 ≤ z.c) &&
  evenTab T (19-n) z.δ (alt 1 (besList n)) && restTab R n z.q z.c z.c z.ε

/-- The error of `y0f` up to 3/4 for `|log x| ≤ M`, in units of `2^-48`. -/
def Low.err0 (z : Low) (M : Rat) : Rat :=
  let m := M*(1+1/2^20) + 1/8
  6367/10000*((73/10*M+73/10)*(1001/1000*z.A) + 1001/1000*m*z.e + 607/100*(m*z.A) + 721/100*(m*z.A)) + z.f + 303/100*(6368/10000*(m*z.A) + z.B)

/-- The error of `y0f` below `2^-26`. -/
def tinyErr (M : Rat) : Rat :=
  let m := M*(1+1/2^20) + 1/8
  6367/10000*((73/10*M+73/10)*(1001/1000) + 1001/1000*m*(1/2^5) + 607/100*m + 721/100*m) + 1/2 + 303/100*(6368/10000*m + 1/8)

/-- `x` times the error of `y1f` up to 3/2, in units of `2^-48`. -/
def Low.err1 (z : Low) (M : Rat) : Rat :=
  let m := M*(1+1/2^20) + 1/8
  let b := 203/100*z.A + z.e
  6367/10000*((73/10*M+73/10)*(1001/1000*z.A)*z.Q + 1001/1000*m*b*z.Q + 607/100*(m*z.A*z.Q) + 705/100 + 303/100*(m*z.A*z.Q + 1) +
    721/100*(m*z.A*z.Q + 1)) + (203/100*z.B + z.f)*z.Q + 303/100*(6368/10000*(m*z.A*z.Q + 1) + z.B*z.Q)

/-- A bound of `|log x|` for `x` from `4/2^s` to `8/2^s` and up to 3/2. -/
def logM (s : Nat) : Rat := cond (Nat.ble s 3) (77/100) (((s-2 : Nat) : Rat)*(6932/10000))

/-! ### The parts of the range below 8 -/

/-- The inputs `lo ≤ w < hi` of one cell, which take the branch `r` of the code, with the error of `S`. -/
structure Part where
  lo : Nat
  hi : Nat
  r : Nat
  C : Cell
  S : Seg

/-- The branch `r` for words from `a` to `b`, in a cell of order `n`. -/
noncomputable def Part.place (p : Part) (n r a b : Nat) : Bool :=
  Nat.beq p.r r && Nat.ble a p.lo && Nat.ble p.hi b && Nat.beq p.C.n n && p.C.ok

/-- The error `err*2^-48` of a range with the logarithm. -/
def Part.fits (p : Part) (err : Rat) : Bool := Nat.beq p.S.b 0 && decide (1 ≤ p.S.a) && decide (err*4096/2^p.C.E + 1 ≤ p.S.a)

/-- `y0f` below `2^-26`. -/
noncomputable def Part.tiny (p : Part) : Bool :=
  p.place 0 0 1 0x32800000 && Nat.ble 4 p.C.s && Nat.ble p.C.s 151 && p.fits (tinyErr (logM p.C.s))

/-- `y0f` from `2^-26` to 3/4. -/
noncomputable def Part.low0 (p : Part) (z : Low) (X : Rat) : Bool :=
  p.place 0 1 0x32800000 0x3f400001 && Nat.ble 3 p.C.s && Nat.ble p.C.s 151 &&
    p.fits (z.err0 (logM p.C.s)) && decide (0 ≤ X ∧ X^2 ≤ z.top) && (decide (8/2^p.C.s ≤ X) || decide (3/4 ≤ X))

/-- `y1f` from `2^-26` to 3/2: the error is that of `x*Y_1 x`, and `x` is at least `(t-1)/2^s`. -/
noncomputable def Part.low1 (p : Part) (z : Low) (X : Rat) : Bool :=
  p.place 1 0 0x32800000 0x3fc00001 && Nat.ble 2 p.C.s && Nat.ble p.C.s 151 &&
    p.fits (z.err1 (logM p.C.s)*2^p.C.s/(p.C.t-1 : Nat)) && decide (0 ≤ X ∧ X^2 ≤ z.top) && (decide (8/2^p.C.s ≤ X) || decide (3/2 ≤ X))

/-- The code on the inputs `m*2^-149` for `a ≤ m < a+n`, which lie in the cell. -/
noncomputable def dotsOk (D : Local) (run : W → (Int → Bool) → Bool) (a n : Nat) : Bool :=
  Nat.ble D.s 151 && Nat.ble (a+n) (2^23) && Nat.ble (D.c*2^(151-D.s)) (4*a + 2^(151-D.s)) && Nat.ble (4*(a+n)) ((D.c+1)*2^(151-D.s) + 4) &&
  D.lineF false 151 fun L => forceNat (D.unit 151 - 100 - D.E) fun U => forceInt (D.start 151 : Nat) fun o =>
  (List.range n).all fun i => forceWord (BitVec.ofNat 32 (a+i)) fun x =>
    run x fun t => evalI L (((4*(a+i) : Nat) : Int)-o) fun S => forceInt (S >>> U) fun a => Run.sameR t a

/-- Single inputs in the cell `C` of order 0. -/
noncomputable def dotOk (run : W → (Int → Bool) → Bool) (C : Cell) (a n : Nat) : Bool := Nat.beq C.n 0 && C.ok && dotsOk C.loc run a n

/-- The checks of a zone in its part. -/
def Good (run : Nat → W → (Int → Bool) → Bool) (hard : List (List W)) (parts : List Part) (z : Zone) : Prop :=
  ∃ p ∈ parts, (p.lo ≤ z.at z.lo ∧ z.at z.hi ≤ p.hi) ∧ ∃ l, ZoneOk p.C.loc p.S (run p.r) hard z l

/-! ### The table of hard inputs -/

/-- The input with the bits `v` is `mOf v/2^(gOf v)`. -/
def gOf (v : Nat) : Nat := cond (Nat.ble 8388608 v) (150 - v/8388608) 149
def mOf (v : Nat) : Nat := cond (Nat.ble 8388608 v) (8388608 + v%8388608) v

/-- An input of the table with its result `w`; the input lies in the cell `C`. -/
noncomputable def Cell.entry (C : Cell) (n : Nat) (x w : W) : Bool :=
  Nat.beq C.n n && C.ok && Nat.blt x.toNat 0x41000000 && Nat.ble C.s (gOf x.toNat) && Nat.ble C.t (mOf x.toNat/2^(gOf x.toNat-C.s) + 1) &&
    Nat.ble (mOf x.toNat) ((C.t+1)*2^(gOf x.toNat-C.s)) && entryOk C.loc (gOf x.toNat) (mOf x.toNat) w

/-- The entries below 8, each with a cell. -/
noncomputable def entriesOk (n : Nat) : List (List W) → List Cell → Bool
  | l::ls, C::Cs => (Nat.ble 0x41000000 (l.getD 0 0).toNat || C.entry n (l.getD 0 0) (l.getD 1 0)) && entriesOk n ls Cs
  | [], _ => true
  | _::_, [] => false

theorem entriesOk_spec {n : Nat} : ∀ {ls : List (List W)} {Cs : List Cell}, entriesOk n ls Cs = true → ∀ l ∈ ls, (l.getD 0 0).toNat < 0x41000000 →
    ∃ C : Cell, C.entry n (l.getD 0 0) (l.getD 1 0) = true
  | [], _, _, _, m, _ => nomatch m
  | _::_, [], h, _, _, _ => nomatch h
  | k::ls, C::Cs, h, l, m, lt => by
    rw [entriesOk, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨C, h.1.resolve_left (Nat.not_le.mpr lt)⟩
    · exact entriesOk_spec h.2 l m lt

/-! ### Exact ties and other single inputs -/

/-- The inputs that are checked one by one: an exact tie, where the pair of the code lies exactly between two binary32 numbers and the last
addition rounds to even, or the last input of a branch at the end of a cell. For each entry `[x, w]`, `x` lies in a part and in its cell, and
the rounded sum of the pair is `w`. -/
noncomputable def tiesOk (run : Nat → W → (Int → Bool) → Bool) (parts : List Part) (l : List (List W)) : Bool := l.all fun l => parts.any fun p =>
  (Nat.ble p.lo (l.getD 0 0).toNat && Nat.blt (l.getD 0 0).toNat p.hi) &&
    (decide (((p.C.t:Int)-1)*2^149 ≤ 2^p.C.s*val (l.getD 0 0)) && decide (2^p.C.s*val (l.getD 0 0) ≤ ((p.C.t:Int)+1)*2^149)) &&
    run p.r (l.getD 0 0) fun t => Run.rnd 0 0 t fun _ v _ => decide (v = val (l.getD 1 0) ∧ v ≠ 0)

theorem tiesOk_spec {run : Nat → W → (Int → Bool) → Bool} {parts : List Part} {ls : List (List W)} (h : tiesOk run parts ls = true) {l : List W}
    (m : l ∈ ls) : ∃ p ∈ parts, p.lo ≤ (l.getD 0 0).toNat ∧ (l.getD 0 0).toNat < p.hi ∧
      (((p.C.t:Int)-1)*2^149 ≤ 2^p.C.s*val (l.getD 0 0) ∧ 2^p.C.s*val (l.getD 0 0) ≤ ((p.C.t:Int)+1)*2^149) ∧
      run p.r (l.getD 0 0) (fun t => Run.rnd 0 0 t fun _ v _ => decide (v = val (l.getD 1 0) ∧ v ≠ 0)) = true := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h l m)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨p, hp, h.1.1.1, h.1.1.2, ⟨of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, h.2⟩

theorem tie_word {r : DF} {s t : Int} {w : W} (h : Run.IsD r s t) (k : (Run.rnd 0 0 (s+t) fun _ v _ => decide (v = val w ∧ v ≠ 0)) = true) :
    fadd r.hi r.lo = w := by
  obtain ⟨_, small, e⟩ := Run.rnd_sound k
  obtain ⟨e, n⟩ := of_decide_eq_true e
  exact BesselI.word_inj ((Run.add_is h.hi h.lo small).eq.trans e) (e ▸ n)

/-! ### The values at 8, where the expansion for large arguments starts -/

/-- `v*2^-110` is the value of the cell at 8, up to `2^-110`. -/
noncomputable def at8 (C : Cell) (v : Int) : Bool :=
  C.ok && Nat.beq C.s 0 && Nat.beq C.t 7 && Nat.beq C.E 0 && C.wholeF fun l => decide ((eval (l.take C.m) 1 - 2^20*v).natAbs ≤ 2^20)

theorem at8_0 : at8 ⟨0, 0, 7, 36, 0, 42⟩ y0at8 = true := by decide +kernel
theorem at8_1 : at8 ⟨1, 0, 7, 36, 0, 43⟩ y1at8 = true := by decide +kernel

end AsIf.BesselY
