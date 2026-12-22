import AsIf.MathCore.AsinCell

/-!
The arithmetic that `asinf`, `acosf`, `asinpif` and `acospif` share, and its fast form for the kernel.
The argument is a magnitude `a`. Up to 1/2, the arcsine is a polynomial. Above, `asin a` is
`pi/2 - 2*asin(sqrt((1-a)/2))`.
-/

namespace AsIf.Arc
open Alg EFT.Lane MathCore

/-! The Taylor polynomials of the sine and the cosine, in units of `2^-160`. -/

def sinTaylor : List Int := [
  0, 1461501637330902918203684832716283019655932542976, 0,
  -243583606221817153033947472119380503275988757163, 0,
  12179180311090857651697373605969025163799437858, 0,
  -289980483597401372659461276332595837233319949, 0, 4027506716630574620270295504619386628240555, 0,
  -36613697423914314729729959132903514802187, 0, 234703188614835350831602302133996889758, 0,
  -1117634231499215956340963343495223285, 0, 4108949380511823368900600527555968, 0,
  -12014471872841588797954972302795, 0, 28605885411527592376083267388, 0,
  -56533370378513028411231754, 0, 94222283964188380685386, 0, -134219777726764075050, 0,
  165295292766950831, 0, -177736873942958, 0, 168311433658, 0, -141438180]

def cosTaylor : List Int := [
  1461501637330902918203684832716283019655932542976, 0,
  -730750818665451459101842416358141509827966271488, 0,
  60895901555454288258486868029845125818997189291, 0,
  -2029863385181809608616228934328170860633239643, 0, 36247560449675171582432659541574479654164994,
  0, -402750671663057462027029550461938662824055, 0, 3051141451992859560810829927741959566849, 0,
  -16764513472488239345114450152428349268, 0, 69852139468700997271310208968451455, 0,
  -228274965583990187161144473753109, 0, 600723593642079439897748615140, 0,
  -1300267518705799653458330336, 0, 2355557099104709517134656, 0, -3623933998622630026361, 0,
  4793563490241574109, 0, -5509843092231694, 0, 5554277310717, 0, -4950336284, 0]

def taylor (cos : Bool) : List Int := if cos then cosTaylor else sinTaylor

/-! The arithmetic. -/

/-- The arcsine of `a ≤ 1/2`. -/
def small (a : W) : DF :=
  asif_df_add ⟨a, 0x00000000#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a)
    (asif_asin_poly_df (asif_df_2prod a a)))

/-- `(1-a)/2`. -/
def rest (a : W) : W := fmul (fsub 0x3f800000#32 a) 0x3f000000#32

/-- The arcsine of `sqrt z`. -/
def root (z : W) : DF :=
  asif_df_add (asif_sqrt_df z) (asif_df_mul (asif_df_mul_f (asif_sqrt_df z) z)
    (asif_asin_poly_df ⟨z, 0x00000000#32⟩))

/-- The arccosine of `a > 1/2`. -/
def twice (a : W) : DF :=
  ⟨fmul 0x40000000#32 (root (rest a)).hi, fmul 0x40000000#32 (root (rest a)).lo⟩

def halfPi : DF := ⟨0x3fc90fdb#32, 0xb33bbd2e#32⟩
def opp (r : DF) : DF := ⟨fneg r.hi, fneg r.lo⟩

variable {α : Type}

noncomputable def polyF (t : DF) (k : DF → α) : α :=
  fmaF t.hi 0x3ceb9596#32 0xbc735554#32 fun p => fmaF t.hi p 0x3c8e8c4a#32 fun p =>
  fmaF t.hi p 0x3bb2d4e2#32 fun p => fmaF t.hi p 0x3c292106#32 fun p =>
  fmaF t.hi p 0x3c3c1329#32 fun p => fmaF t.hi p 0x3c64e784#32 fun p => mulF t.hi p fun p =>
  dfAddWordF ⟨0x3c8e269b#32, 0xaf41aaf8#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3cb745d9#32, 0xaf5f7d98#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3cf8e38e#32, 0x2eed8312#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3d36db6e#32, 0xb091ce0f#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3d99999a#32, 0xb14ccd13#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ p k

theorem polyF_eq (t : DF) (k : DF → α) : polyF t k = k (asif_asin_poly_df t) := by
  simp only [polyF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def sqrtDfF (z : W) (k : DF → α) : α :=
  sqrtF z fun h => negF h fun m => fmaF m h z fun r => mulF 0x40000000#32 h fun d =>
  divF r d fun l => twoSumF h l k

theorem sqrtDfF_eq (z : W) (k : DF → α) : sqrtDfF z k = k (asif_sqrt_df z) := by
  simp only [sqrtDfF, sqrtF_eq, negF_eq, fmaF_eq, mulF_eq, divF_eq, twoSumF_eq]; rfl

noncomputable def smallF (a : W) (k : DF → α) : α :=
  twoProdF a a fun t => dfMulWordF t a fun c => polyF t fun p => dfMulF c p fun p =>
  dfAddF ⟨a, 0x00000000#32⟩ p k

theorem smallF_eq (a : W) (k : DF → α) : smallF a k = k (small a) := by
  simp only [smallF, twoProdF_eq, dfMulWordF_eq, polyF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def twiceF (a : W) (k : DF → α) : α :=
  subF 0x3f800000#32 a fun z => mulF z 0x3f000000#32 fun z => sqrtDfF z fun s =>
  polyF ⟨z, 0x00000000#32⟩ fun p => dfMulWordF s z fun c => dfMulF c p fun p => dfAddF s p fun q =>
  mulF 0x40000000#32 q.hi fun h => mulF 0x40000000#32 q.lo fun l => k ⟨h, l⟩

theorem twiceF_eq (a : W) (k : DF → α) : twiceF a k = k (twice a) := by
  simp only [twiceF, subF_eq, mulF_eq, sqrtDfF_eq, polyF_eq, dfMulWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

/-- A table search that finds nothing, for any function of the entries. -/
theorem table_miss {t : List (List W)} {x : W} {v : Nat → W} (n : Nat) (h : x ∉ t.map fun l => at1 l 0#32)
    (all : ((List.range n).all fun i => (t.map fun l => at1 l 0#32).contains
      (at1 (at2 t (BitVec.ofNat 32 i)) 0#32)) = true) :
    search (fun k => cond (x == at1 (at2 t (BitVec.ofNat 32 k)) 0#32) (some (v k)) none) n = none := by
  apply search_none
  intro i hi
  have ne : x ≠ at1 (at2 t (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

end AsIf.Arc
