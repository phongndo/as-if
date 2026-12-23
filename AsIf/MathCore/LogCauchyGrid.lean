import AsIf.MathCore.AtanGrid
import AsIf.MathCore.LogfCore
import AsIf.MathCore.Log2Grid

/-!
The sweeps of `log π + log (1+x^2)`. The logarithm is computed with integers in units of `2^-100`: a table of 65
reciprocals and six terms of the series for `log ((1+u)/(1-u))`. For every block of inputs, a Taylor cubic around its
start stays away from the midpoints, except at listed inputs.
-/

namespace AsIf.LogCauchy
open Packed Sweep Alg
open Atan (residue_sub)

set_option exponentiation.threshold 1100

/-! ### The logarithm of a fraction -/

/-- `2^100`. -/
def U : Nat := 1267650600228229401496703205376
/-- `log π` and `log 2`. -/
def logPi : Nat := 1451117526896184657115818149554
def ln2 : Nat := 878668439483319573618263538048

/-- The reciprocals `r/256` for the centers of the cells, and `-log (r/256)`. -/
def inverses : List Nat := [
  256, 252, 248, 245, 241, 237, 234, 231, 228, 224, 221, 218, 216, 213, 210, 207, 205, 202, 200,
  197, 195, 193, 191, 188, 186, 184, 182, 180, 178, 176, 174, 172, 171, 169, 167, 165, 164, 162,
  161, 159, 158, 156, 155, 153, 152, 150, 149, 148, 146, 145, 144, 142, 141, 140, 139, 138, 137,
  135, 134, 133, 132, 131, 130, 129, 128]
def logs : List Nat := [
  0, 19963414163270036054256140654, 40246256474942693924483083943,
  55674243259058230942216528061, 76541390997175768088589469961, 97757795872550767122630473399,
  113906429545632485659512862361, 130263438430858957408431501423,
  146834270475946070473497664716, 169271150009787467764752465806,
  186363327157936878158669375810, 203689117596030146684335797188,
  215372615971883639243387281296, 233102284006099916916749169645,
  251083445067671834131347668703, 269323336735352305041942133931,
  281630720790898596767108551726, 300318783083798174264984092294,
  312932325962286164443686730944, 332091138003825790538572322628,
  345026460450034283736604390409, 358095139086064444129539880403,
  371299952240466181669825554335, 391368718624883765278597117297,
  404926608293343764878366690391, 418631072581869736752438459083,
  432485315401937385134761653319, 446492646876285437320478809344,
  460656488086029317800062027158, 474980376085989992308058967217,
  489467969206631234661752757373, 504123052662487168142705727550,
  511514622294347141427381271164, 526428330784299834740018375026,
  541519587592092862503514564179, 556792671143874358674654170113,
  564498777551415301354396955278, 580052967790284710197270887744,
  587902222591657204517190924890, 603748061422685791139926775740,
  611745883537469269787010404999, 627894517210550988323892793961,
  636046639197745562955458218439, 652509865402589102696427401193,
  660822358140864573137877596316, 677612677780687235397570337392,
  686091977624964071064000957882, 694628377561601104215181957441,
  711875590556605321100378501480, 720588000111033032738844285421,
  729360703636802141907767212896, 747090371671018419581129101245,
  756049070443284836232480723745, 765071532732590336795727600303,
  774158672722883272071189934813, 783311424400270807706322065531,
  792530742129094241094909674915, 811172998694686508274362415793,
  820597953637072775206236727822, 830093508150652040902630062122,
  839660727904391063261942573665, 849300702879559546061636110267,
  859014548114952786400984322009, 868803404480888239096589333998, 878668439483319573618263538048]

theorem tables_ok : U = 2^100 ∧ (ln2 : Int) = Logf.ln2 ∧ inverses = Log2.reciprocals ∧
    ∀ j < 65, ((logs.getD j 0 : Nat) : Int) = Logf.centers.getD j 0 := by decide +kernel

/-- The coefficients `1/(2*j+1)` of the series. -/
def terms : List Nat := [
  1267650600228229401496703205376, 422550200076076467165567735125,
  253530120045645880299340641075, 181092942889747057356671886482,
  140850066692025489055189245041, 115240963657111763772427564125]
theorem terms_eq : terms = (List.range 6).map fun j => U/(2*j+1) := by decide +kernel

/-- `l_0 + v*(l_1 + v*(l_2 + ...))`. -/
def rise : List Nat → Nat → Nat
  | [], _ => 0
  | c::l, v => c + v*rise l v/U

/-- `artanh u` for a small `u`. -/
def part (u : Nat) : Nat := u*rise terms (u*u/U)/U

/-- The cell of `S/2^N`, and that number times its reciprocal, times `2^(N+8)`. -/
def cell (S N : Nat) : Nat := (S/2^(N-7) - 127)/2
def scaled (S N : Nat) : Nat := S*inverses.getD (cell S N) 0

/-- The two parts of the logarithm: the center of the cell and the distance from it. -/
def center (S N e : Nat) : Nat := e*ln2 + logs.getD (cell S N) 0
def above (S N : Nat) : Nat := 2*part ((scaled S N - 2^(N+8))*U/(scaled S N + 2^(N+8)))
def below (S N : Nat) : Nat := 2*part ((2^(N+8) - scaled S N)*U/(scaled S N + 2^(N+8)))

/-- `S/2^N` is close to the center of its cell, and `value` does not go below 0. -/
def good (S N e : Nat) : Bool := Nat.blt (cell S N) 65 &&
  cond (Nat.ble (2^(N+8)) (scaled S N)) (Nat.ble (128*(scaled S N - 2^(N+8))) (scaled S N + 2^(N+8)))
    (Nat.ble (128*(2^(N+8) - scaled S N)) (scaled S N + 2^(N+8)) && Nat.ble (below S N) (center S N e))

/-- `log (S/2^N*2^e)`. -/
def value (S N e : Nat) : Nat :=
  cond (Nat.ble (2^(N+8)) (scaled S N)) (center S N e + above S N) (center S N e - below S N)

/-- The number of doublings that bring `S/2^n` below 2. -/
def excess (S n : Nat) : Nat := cond (Nat.blt S (2^(n+1))) 0 (cond (Nat.blt S (2^(n+2))) 1 2)

/-! The same for the kernel. -/

attribute [local irreducible] U logPi ln2 inverses logs terms part

noncomputable def riseF (l : List Nat) (v : Nat) : Nat :=
  List.rec 0 (fun c _ ih => Nat.add c (Nat.div (Nat.mul v ih) U)) l

theorem riseF_eq (l : List Nat) (v : Nat) : riseF l v = rise l v := by
  induction l with
  | nil => rfl
  | cons c l ih => unfold rise; rw [← ih]; unfold riseF; generalize U = D; rfl

noncomputable def partF (u : Nat) : Nat :=
  forceNat (Nat.div (Nat.mul u u) U) fun v => Nat.div (Nat.mul u (riseF terms v)) U

theorem partF_eq (u : Nat) : partF u = part u := by
  unfold partF part
  simp only [forceNat_eq, riseF_eq, Nat.mul_eq, Atan.div_eq]

/-- `value`, where it is good. -/
noncomputable def valueF (S N e : Nat) (f : Nat → Bool) : Bool :=
  forceNat (Nat.div (Nat.sub (Nat.div S (2^(N-7))) 127) 2) fun j => Nat.blt j 65 &&
  forceNat (Nat.mul S (inverses.getD j 0)) fun P => forceNat (2^(N+8)) fun Q => forceNat (Nat.add P Q) fun R =>
  forceNat (Nat.add (Nat.mul e ln2) (logs.getD j 0)) fun c =>
  cond (Nat.ble Q P)
    (forceNat (Nat.sub P Q) fun d => Nat.ble (Nat.mul 128 d) R &&
      forceNat (Nat.div (Nat.mul d U) R) fun u => forceNat (Nat.add c (Nat.mul 2 (partF u))) f)
    (forceNat (Nat.sub Q P) fun d => Nat.ble (Nat.mul 128 d) R &&
      forceNat (Nat.div (Nat.mul d U) R) fun u => forceNat (Nat.mul 2 (partF u)) fun p => Nat.ble p c &&
        forceNat (Nat.sub c p) f)

theorem split_and (f : Nat → Bool) (a q x y z : Bool) (u v : Nat) :
    (a && cond q (x && f u) (y && (z && f v))) = ((a && cond q x (y && z)) && f (cond q u v)) := by
  cases q <;> simp only [Bool.cond_true, Bool.cond_false, Bool.and_assoc]

theorem valueF_eq (S N e : Nat) (f : Nat → Bool) : valueF S N e f = (good S N e && f (value S N e)) := by
  unfold good value
  rw [← split_and f]
  simp only [valueF, forceNat_eq, partF_eq, Nat.mul_eq, Atan.div_eq, Nat.add_eq, Nat.sub_eq, cell, scaled, center, above, below]

theorem valueF_sound {S N e : Nat} {f : Nat → Bool} (h : valueF S N e f = true) :
    good S N e = true ∧ f (value S N e) = true := by
  rw [valueF_eq, Bool.and_eq_true] at h
  exact h

noncomputable def logF (S n e : Nat) (f : Nat → Bool) : Bool :=
  forceNat (excess S n) fun i => forceNat (n+i) fun N => forceNat (e+i) fun e => valueF S N e f

/-! ### The exact result -/

/-- `x = m*p/q` for the exponent field `b` and the significand `m`. `1+x^2` is `square/q^2`, at least `2^double`. -/
def top (b : Nat) : Nat := 2^(b-150)
def bot (b : Nat) : Nat := 2^(150-b)
def square (b m : Nat) : Nat := m*top b*(m*top b) + bot b*bot b
def double (b : Nat) : Nat := 2*(b-127)
def scale (b : Nat) : Nat := 2*(150-b) + double b

/-- `log π + log (1+x^2)` in units of `2^-100`, and whether the number is right. -/
def exact (b m : Nat) : Nat := logPi + value (square b m) (scale b + excess (square b m) (scale b))
  (double b + excess (square b m) (scale b))
def exactOk (b m : Nat) : Bool := good (square b m) (scale b + excess (square b m) (scale b))
  (double b + excess (square b m) (scale b))

/-! ### The Taylor cubic -/

/-- The cubic of `2^F*(log π + log (1+x^2))` in the number of the input. Here `x = X/q`. -/
structure Cubic (F b X : Nat) (c0 c1 c2 c3 : Int) : Prop where
  ok : exactOk b X = true
  c0 : c0 = (exact b X/2^(100-F) : Nat)
  c1 : c1 = (2^(F+1)*X/(X*X + bot b*bot b) : Nat)
  c2 : c2 = (2^F*(bot b*bot b)/((X*X + bot b*bot b)*(X*X + bot b*bot b)) : Nat) -
    ((2^F*(X*X)/((X*X + bot b*bot b)*(X*X + bot b*bot b)) : Nat) : Int)
  c3 : c3 = (2^(F+1)*(X*X*X)/(3*((X*X + bot b*bot b)*(X*X + bot b*bot b)*(X*X + bot b*bot b))) : Nat) -
    ((2^(F+1)*(X*(bot b*bot b))/((X*X + bot b*bot b)*(X*X + bot b*bot b)*(X*X + bot b*bot b)) : Nat) : Int)

/-- `s`, `C`, `C2` and `W` are `q^2`, `2^F`, `2^(F+1)` and `2^(100-F)`. -/
noncomputable def coef (s n e C C2 W M X _g : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceNat (Nat.mul X X) fun x => forceNat (Nat.add x s) fun S => logF S n e fun v =>
  forceNat (Nat.mul S S) fun S2 => forceNat (Nat.mul S2 S) fun S3 =>
  forceNat (Nat.div (Nat.add logPi v) W) fun c0 => forceNat (Nat.div (Nat.mul C2 X) S) fun c1 =>
  forceNat (Nat.div (Nat.mul C s) S2) fun a2 => forceNat (Nat.div (Nat.mul C x) S2) fun b2 =>
  forceNat (Nat.div (Nat.mul C2 (Nat.mul x X)) (Nat.mul 3 S3)) fun a3 =>
  forceNat (Nat.div (Nat.mul C2 (Nat.mul X s)) S3) fun b3 =>
  f (Nat.mod c0 M) (Nat.mod c1 M) (Nat.mod (Nat.add a2 (Nat.sub M (Nat.mod b2 M))) M)
    (Nat.mod (Nat.add a3 (Nat.sub M (Nat.mod b3 M))) M) 0

theorem coef_spec {F b M X g : Nat} (hb : b ≤ 150) (hM : 0 < M) {f : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : coef (bot b*bot b) (scale b) (double b) (2^F) (2^(F+1)) (2^(100-F)) M X g f = true) :
    ∃ c0 c1 c2 c3 g', Cubic F b X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  have sq : square b X = X*X + bot b*bot b := by
    unfold square top; rw [Nat.sub_eq_zero_of_le hb, Nat.pow_zero, Nat.mul_one]
  simp only [coef, logF, forceNat_eq, Nat.mul_eq, Atan.div_eq, Nat.add_eq] at h
  obtain ⟨ok, h⟩ := valueF_sound h
  simp only [Nat.sub_eq, Atan.mod_eq] at h
  have nat (n : Nat) : residue M n = n % M := by unfold residue; omega
  refine ⟨_, _, _, _, 0, ⟨by unfold exactOk; rw [sq]; exact ok, rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [nat, nat, residue_sub hM, residue_sub hM]
  unfold exact
  rw [sq]
  exact h

/-! ### The runs -/

/-- The significands from `lo` up to `hi` of the exponent field `b` in blocks of `2^k` from `X`. The midpoints are the
odd multiples of `2^-h`. In units of `2^-(26+3*k+h)`, the required distance is `D` and the rest of the Taylor series is
at most `E`. -/
structure Run where
  b : Nat
  h : Nat
  k : Nat
  X : Nat
  n : Nat
  lo : Nat
  hi : Nat
  D : Nat
  E : Nat
  skip : List Nat

def Run.full (u : Run) : Nat := 26+3*u.k+u.h

noncomputable def Run.clear (s : Moments) (u : Run) : Bool :=
  forceNat (bot u.b*bot u.b) fun q => forceNat (scale u.b) fun n => forceNat (double u.b) fun e =>
  forceNat (2^u.full) fun C => forceNat (2^(u.full+1)) fun C2 => forceNat (2^(100-u.full)) fun W =>
  sweep s (28+6*u.k) u.k (26+3*u.k) u.D (coef q n e C C2 W) u.n u.X 0 u.skip

/-- What the sweep says about one significand. -/
theorem run_cubic {u : Run} (hb : u.b ≤ 150) (clear : u.clear (moments (28+6*u.k) u.k) = true) {m : Nat}
    (lo : u.X ≤ m) (hi : m < u.X + u.n*2^u.k) (hl : m ∉ u.skip) :
    ∃ Z c0 c1 c2 c3, u.X ≤ Z ∧ Z ≤ m ∧ m < Z + 2^u.k ∧ Cubic u.full u.b Z c0 c1 c2 c3 ∧
      ∀ z : Int, z % 2 = 1 → u.D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)).natAbs := by
  simp only [Run.clear, forceNat_eq] at clear
  exact sweep_sound (moments_of _ _) (fun X g f h => coef_spec (X := X) (g := g) (f := f) hb
    (Nat.two_pow_pos _) h) clear lo hi hl

/-- The distance from the midpoints that a run gives, in units of `2^-100`. -/
def Run.slack (u : Run) : Nat := 3*powers (2^u.k) + u.E + 2^(u.full-78) + 8
def Run.margin (u : Run) : Nat := (u.D - u.slack)*2^(100-u.full)

/-- The error of the double word for the exact result `t`, both in units of `2^-100`. The second one is for
`x ≥ 2^57`. -/
def errAt (t : Nat) : Nat := (28*t + 30*U)/2^49 + 1
def errFar (t : Nat) : Nat := (28*t + 70*U)/2^49 + 1

/-- The sizes of a run: the rest of the Taylor series, the error of the arithmetic, the binade of the results. -/
def Run.ok (u : Run) : Bool :=
  Nat.ble 114 u.b && Nat.ble u.b 149 && Nat.ble u.full 92 && Nat.ble u.k 13 &&
  Nat.ble (2^23) u.X && Nat.ble u.X u.lo && Nat.blt u.lo u.hi && Nat.ble u.hi (u.X + u.n*2^u.k) &&
  Nat.ble (55*2^u.full*(2^u.k)^4) (100*u.E*(square u.b u.X*square u.b u.X)) &&
  Nat.ble u.slack u.D && Nat.ble (4*u.margin) (2^(100-u.h)) && Nat.ble 20 u.h && Nat.ble u.h 24 &&
  exactOk u.b u.lo && exactOk u.b (u.hi-1) && Nat.ble (errAt (exact u.b (u.hi-1)) + 2^23) u.margin &&
  Nat.ble (2^24*2^(100-u.h) + 2^23) (exact u.b u.lo) && Nat.ble (exact u.b (u.hi-1) + 2^23) (2^25*2^(100-u.h))

end AsIf.LogCauchy
