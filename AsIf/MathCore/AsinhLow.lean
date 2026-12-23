import AsIf.MathCore.Asinh
import AsIf.MathCore.AsinhPoly

/-! The polynomial of `asinhf` for small inputs, computed on pairs: its operations and its error. Operations, ranges and
bounds are written by `.local/verify/arcs/emit_low.py`. -/

namespace AsIf.Asinh
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools

set_option maxRecDepth 10000
set_option Elab.async false

/-- The part in single precision. Registers 0 and 1 hold the argument, 12 the result. -/
def lowOps : List Op := [
  .const 0x3af71fec#32, .const 0xbba399f3#32, .fused 0 2 3, .const 0x3bf9c491#32, .fused 0 4 5,
  .const 0xbc1d2577#32, .fused 0 6 7, .const 0x3c3cd86e#32, .fused 0 8 9, .const 0xbc64c1dc#32,
  .fused 0 10 11]

def lowM : List Macro := [
  .op (.const 0x3af71fec#32), .op (.const 0xbba399f3#32), .op (.fused 0 2 3),
  .op (.const 0x3bf9c491#32), .op (.fused 0 4 5), .op (.const 0xbc1d2577#32), .op (.fused 0 6 7),
  .op (.const 0x3c3cd86e#32), .op (.fused 0 8 9), .op (.const 0xbc64c1dc#32),
  .op (.fused 0 10 11)]

theorem low_macros : expand 2 lowM = lowOps := rfl

/-- The part on pairs. Registers 0 and 1 hold the argument, 2 the first part, 119 and 121 the result. -/
def polyOps : List Op := [
  .const 0x3c8e2704#32, .const 0xb050c924#32, .mul 0 2, .twoSum 3 5, .add 7 4, .add 6 8, .sub 9 6,
  .sub 8 10, .const 0xbcb745cd#32, .const 0xb034638f#32, .mul 9 0, .neg 14, .fused 9 0 15,
  .fused 11 0 16, .fused 9 1 17, .add 14 18, .sub 19 14, .sub 18 20, .twoSum 12 19, .twoSum 13 21,
  .add 23 24, .add 22 26, .sub 27 22, .sub 26 28, .add 29 25, .add 27 30, .sub 31 27, .sub 30 32,
  .const 0x3cf8e38e#32, .const 0x2f6fb809#32, .mul 31 0, .neg 36, .fused 31 0 37, .fused 33 0 38,
  .fused 31 1 39, .add 36 40, .sub 41 36, .sub 40 42, .twoSum 34 41, .twoSum 35 43, .add 45 46,
  .add 44 48, .sub 49 44, .sub 48 50, .add 51 47, .add 49 52, .sub 53 49, .sub 52 54,
  .const 0xbd36db6e#32, .const 0x3092a4ca#32, .mul 53 0, .neg 58, .fused 53 0 59, .fused 55 0 60,
  .fused 53 1 61, .add 58 62, .sub 63 58, .sub 62 64, .twoSum 56 63, .twoSum 57 65, .add 67 68,
  .add 66 70, .sub 71 66, .sub 70 72, .add 73 69, .add 71 74, .sub 75 71, .sub 74 76,
  .const 0x3d99999a#32, .const 0xb14ccd0a#32, .mul 75 0, .neg 80, .fused 75 0 81, .fused 77 0 82,
  .fused 75 1 83, .add 80 84, .sub 85 80, .sub 84 86, .twoSum 78 85, .twoSum 79 87, .add 89 90,
  .add 88 92, .sub 93 88, .sub 92 94, .add 95 91, .add 93 96, .sub 97 93, .sub 96 98,
  .const 0xbe2aaaab#32, .const 0x31aaaaab#32, .mul 97 0, .neg 102, .fused 97 0 103,
  .fused 99 0 104, .fused 97 1 105, .add 102 106, .sub 107 102, .sub 106 108, .twoSum 100 107,
  .twoSum 101 109, .add 111 112, .add 110 114, .sub 115 110, .sub 114 116, .add 117 113,
  .add 115 118, .sub 119 115, .sub 118 120]

/-- The same with its exact residuals. -/
def polyM : List Macro := [
  .op (.const 0x3c8e2704#32), .op (.const 0xb050c924#32), .op (.mul 0 2), .op (.twoSum 3 5),
  .op (.add 7 4), .fast 6 8, .op (.const 0xbcb745cd#32), .op (.const 0xb034638f#32), .prod 9 0,
  .op (.fused 11 0 16), .op (.fused 9 1 17), .fast 14 18, .op (.twoSum 12 19),
  .op (.twoSum 13 21), .op (.add 23 24), .fast 22 26, .op (.add 29 25), .fast 27 30,
  .op (.const 0x3cf8e38e#32), .op (.const 0x2f6fb809#32), .prod 31 0, .op (.fused 33 0 38),
  .op (.fused 31 1 39), .fast 36 40, .op (.twoSum 34 41), .op (.twoSum 35 43), .op (.add 45 46),
  .fast 44 48, .op (.add 51 47), .fast 49 52, .op (.const 0xbd36db6e#32),
  .op (.const 0x3092a4ca#32), .prod 53 0, .op (.fused 55 0 60), .op (.fused 53 1 61), .fast 58 62,
  .op (.twoSum 56 63), .op (.twoSum 57 65), .op (.add 67 68), .fast 66 70, .op (.add 73 69),
  .fast 71 74, .op (.const 0x3d99999a#32), .op (.const 0xb14ccd0a#32), .prod 75 0,
  .op (.fused 77 0 82), .op (.fused 75 1 83), .fast 80 84, .op (.twoSum 78 85),
  .op (.twoSum 79 87), .op (.add 89 90), .fast 88 92, .op (.add 95 91), .fast 93 96,
  .op (.const 0xbe2aaaab#32), .op (.const 0x31aaaaab#32), .prod 97 0, .op (.fused 99 0 104),
  .op (.fused 97 1 105), .fast 102 106, .op (.twoSum 100 107), .op (.twoSum 101 109),
  .op (.add 111 112), .fast 110 114, .op (.add 117 113), .fast 115 118]

theorem poly_macros : expand 3 polyM = polyOps := rfl

/-- The coefficients of the two parts of the C function, in units of `2^-100`. -/
def pairCoeffs : List Int := [
  -211275100038038045932799393792, 95073795017099978843678048256, -56591544649744052893589176320,
  38513689862770392940159172608, -28360071213891244133265178624, 21997018232676831679563694080]
def lowCoeffs : List Int := [
  -17699235960769632605478846464, 14611207320940687120742219776, -12158609689722094639258796032,
  9662425206162425691158609920, -6329021223291952723707035648, 2390043393899070084865851392]
def polyCoeffs : List Int := pairCoeffs ++ lowCoeffs

theorem low_ops (t : DF) :
    lowPoly t.hi = get (run lowOps [t.hi, t.lo]) 12 := by
  obtain ⟨a, b⟩ := t
  unfold lowPoly
  dsimp only
  have h := steps_run (p := lowOps) (l := [a, b]) (by rw [show [a, b].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [a, b] i = get (run lowOps [a, b]) i :=
    (get_run lowOps (l := [a, b]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := lowOps) (l := [a, b])
  rw [show [a, b].length = 2 from rfl] at h c
  generalize run lowOps [a, b] = R at *
  subst h0 h1
  simp only [lowOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [lowOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [h]

theorem poly_ops (t : DF) :
    let R := run polyOps [t.hi, t.lo, lowPoly t.hi]
    poly t = ⟨get R 119, get R 121⟩ ∧ poly t = asif_df_fast2sum (get R 115) (get R 118) := by
  obtain ⟨a, b⟩ := t
  unfold poly
  dsimp only
  generalize lowPoly a = q
  have h := steps_run (p := polyOps) (l := [a, b, q]) (by rw [show [a, b, q].length = 3 from rfl]; decide)
  have old (i : Nat) (lt : i < 3) : get [a, b, q] i = get (run polyOps [a, b, q]) i :=
    (get_run polyOps (l := [a, b, q]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  have h2 : q = _ := old 2 (by decide)
  clear old
  have c := consts_run (p := polyOps) (l := [a, b, q])
  rw [show [a, b, q].length = 3 from rfl] at h c
  generalize run polyOps [a, b, q] = R at *
  subst h0 h1 h2
  simp only [polyOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [polyOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  constructor <;> simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

/-- A range of the square of the input from `2*lo` to `2*top`. The first part is within `r` of `c`, its error is `d`, and that of the second
part `g`. The whole error is `gap`, in units of `2^-52`. -/
structure Range where
  lo : Nat
  top : Nat
  c : Int
  r : Nat
  d : Nat
  g : Nat
  gap : Nat

/-- The ranges from the top. -/
def ranges : List Range := [

  ⟨5708990770823839524233143877797980545530986496, 182687748222505830655583927401485128723322634240, -18445317409684993912250896041981023568055730256, 1829758111928118749825683425210471922579879943, 1769586662374409528035079879846329150690, 593317443258756445630484579592427119, 3160⟩,
  ⟨89202980794122492566142873090593446023921664, 51380916937414555718098294900181824909778878464, -19829484656272574791024146324057898580407484416, 574290253375869035762047690182673370513489477, 1361709378995125882002865436806539867596, 2731482168471663834882380404097770, 9⟩,
  ⟨1361129467683753853853498429727072845824, 89202980794122492566142873090593446023921664, -20404801618503270841278993460972152384075321023, 1029320806496454058034558577780643745765369, 1216528684999481398556168313109158962626, 2163921692311599807583967804257283, 7⟩]

noncomputable def lowFine (p : List Macro) (R : Range) : Bool :=
  analyzeM (2^90) p (span R.lo R.top) fun ms => lowOk (2^90) 12 R.c R.r R.d (2*R.top + R.top/2^23) ((at' ms 0).add (at' ms 1))
    (horner (2^90) ((at' ms 0).add (at' ms 1)) lowCoeffs) ms

def trio (R : Range) : List (Int × Nat) := [(((R.lo + R.top : Nat) : Int), R.top - R.lo), (0, R.top/2^23), (R.c, R.r)]

noncomputable def polyFine (p : List Macro) (R : Range) : Bool :=
  analyzeM (2^90) p (trio R) fun ms => polyOk (2^90) R.g (2^160) (2^137) 119 121 115 118
    (hornerOn (2^90) ((at' ms 0).add (at' ms 1)) (at' ms 2) pairCoeffs) ms

theorem low_ok : ranges.all (lowFine lowM) = true := by decide +kernel
theorem ranges_ok : ranges.all (polyFine polyM) = true := by decide +kernel
theorem gaps_ok : (ranges.all fun R => Nat.ble (R.g + carry (2*R.top + R.top/2^23) 6 R.d) (R.gap*2^108)) = true := by
  decide +kernel

/-- **The error of the polynomial.** -/
theorem poly_near {L T G : Nat} (some : ∃ R ∈ ranges, R.lo = L ∧ R.top = T ∧ R.gap ≤ G) {t : DF} (h : Inside [t.hi, t.lo] (span L T)) :
    ∃ S c : W, poly t = asif_df_fast2sum S c ∧ finite S ∧ finite c ∧ Within (rv c*unit) (2^137 : Nat) ∧
      Within (rv S*unit) (2^160 : Nat) ∧
      Within ((rv (poly t).hi + rv (poly t).lo - series polyCoeffs (rv t.hi + rv t.lo))*unit) (G*2^108 : Nat) := by
  obtain ⟨R, mem, rfl, rfl, less⟩ := some
  have ok := List.all_eq_true.mp low_ok R mem
  unfold lowFine at ok
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyzeM_sound ok (show 2 ≤ 128 by decide) h
  rw [show (span R.lo R.top).length = 2 from rfl, low_macros] at f
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run lowOps (by simp)] at a0 b0
  have x0 := Model.add_sound a0 b0
  obtain ⟨n1, n2, n3⟩ := lowOk_sound bd f x0 (horner_sound bd _ x0 lowCoeffs) ok
  have fq := (f.2 12).1
  rw [← low_ops t] at n1 n2 fq
  change Within ((_ - series lowCoeffs (rv t.hi + rv t.lo))*unit) _ at n2
  change Within ((rv t.hi + rv t.lo)*unit) _ at n3
  clear f a0 b0 x0 ok bd ms ρ
  have ok := List.all_eq_true.mp ranges_ok R mem
  unfold polyFine at ok
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyzeM_sound (ws := [t.hi, t.lo, lowPoly t.hi]) ok (show 3 ≤ 128 by decide)
    ⟨h.1, h.2.1, ⟨fq, n1⟩, trivial⟩
  rw [show (trio R).length = 3 from rfl, poly_macros] at f
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  have c0 := (f.2 2).2
  rw [get_run polyOps (by simp)] at a0 b0 c0
  obtain ⟨small, big, near⟩ := polyOk_sound bd f (hornerOn_sound bd _ (Model.add_sound a0 b0) c0 pairCoeffs) ok
  refine ⟨_, _, (poly_ops t).2, (f.2 115).1, (f.2 118).1, small, big, ?_⟩
  rw [(poly_ops t).1]
  change Within ((_ + _ - seriesOn (rv (lowPoly t.hi)) pairCoeffs (rv t.hi + rv t.lo))*unit) _ at near
  have all := (near.add (carry_sound n3 n2 pairCoeffs)).mono (s := ((G*2^108 : Nat) : Rat)) (by
    have le := Nat.le_trans (Nat.ble_eq.mp (List.all_eq_true.mp gaps_ok R mem)) (Nat.mul_le_mul_right (2^108) less)
    rw [← Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr le)
  refine cast (congrArg (fun y => Within y _) ?_) all
  rw [polyCoeffs, series_split, ← Rat.add_mul]
  congr 1
  try dsimp only
  grind

end AsIf.Asinh
