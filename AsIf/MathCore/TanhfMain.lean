import AsIf.MathCore.SigmoidDerivMain

/-! The branches of the C function `as_if_tanhf_cr`. -/

namespace AsIf.Tanhf
open MathCore EFT EFT.Lane Grid Alg Hyp

/-- The magnitudes in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_TANH.map fun l => at1 l 0#32

/-- `-1/3 + 2*y/15 - ...`, where `y` is the square of the argument. -/
def tail (y : DF) : DF :=
  let t : W := y.hi
  let pt : W := (fmaf t 0xbabed1b2#32 0x3b6b69e8#32)
  let pt := (fmaf t pt 0xbc11371b#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3cb327a4#32 0x3002c110#32) (fmul t pt))
  let p := (asif_df_add (DF.mk 0xbd5d0dd1#32 0x300bc8bd#32) (asif_df_mul p y))
  let p := (asif_df_add (DF.mk 0x3e088889#32 0xb1eeeeef#32) (asif_df_mul p y))
  (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p y))

/-- `tanh a - a`. -/
def delta (a : W) : DF := asif_df_mul (asif_df_mul ⟨a, 0x00000000#32⟩ (asif_df_2prod a a)) (tail (asif_df_2prod a a))

def sum (a : W) : DF := asif_df_add ⟨a, 0x00000000#32⟩ (delta a)

/-- The result below `1/8`. -/
def near (a : W) : W := fadd (sum a).hi (sum a).lo

/-- `(v*2^k - 1)/(v*2^k + 1)`. -/
def ratio (v : DF) (k : W) : DF :=
  asif_df_div (asif_df_add_f (Sech.shifted v k) (fneg 0x3f800000#32)) (asif_df_add_f (Sech.shifted v k) 0x3f800000#32)

/-- The result from `1/8` on, with the shared core at `2a`. -/
def middle (a : W) : W :=
  fadd (ratio (core (fmul 0x40000000#32 a)).1 (core (fmul 0x40000000#32 a)).2).hi
    (ratio (core (fmul 0x40000000#32 a)).1 (core (fmul 0x40000000#32 a)).2).lo

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := cond (BitVec.ult a 0x3e000000#32) (near a) (middle a)

/-- The shared core after its product with `1/ln 2`. -/
def rest (t : DF) : DF × W :=
  let kf : W := (rintf (fmul t.hi 0x42800000#32))
  let ki : W := (toInt kf)
  let r : DF := (asif_df_add_f t (fmul (fneg kf) 0x3c800000#32))
  let j : W := (ki &&& 63#32)
  let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
  let rh : W := r.hi
  let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
  let pt := (fmaf rh pt 0x3c1d955b#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
  let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
  let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
  let p := (asif_df_mul p r)
  ((asif_df_add T (asif_df_mul T p)), (ki - j).sshiftRight 6)

theorem core_rest (n : W) :
    core n = rest (asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨n, 0x00000000#32⟩) := rfl

/-- What the source computes from `1/8` on: its own copy of the core, which multiplies `a` by `2/ln 2`. -/
def direct (a : W) : W :=
  fadd (ratio (rest (asif_df_mul_f ⟨0x4038aa3b#32, 0x33257060#32⟩ a)).1 (rest (asif_df_mul_f ⟨0x4038aa3b#32, 0x33257060#32⟩ a)).2).hi
    (ratio (rest (asif_df_mul_f ⟨0x4038aa3b#32, 0x33257060#32⟩ a)).1 (rest (asif_df_mul_f ⟨0x4038aa3b#32, 0x33257060#32⟩ a)).2).lo

/-! The fast evaluation. -/

noncomputable def tailF (y : DF) (f : DF → Bool) : Bool :=
  fmaF y.hi 0xbabed1b2#32 0x3b6b69e8#32 fun pt => fmaF y.hi pt 0xbc11371b#32 fun pt => mulF y.hi pt fun q =>
  dfAddWordF ⟨0x3cb327a4#32, 0x3002c110#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0xbd5d0dd1#32, 0x300bc8bd#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0x3e088889#32, 0xb1eeeeef#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0xbeaaaaab#32, 0x322aaaab#32⟩ q f

theorem tailF_eq (y : DF) (f : DF → Bool) : tailF y f = f (tail y) := by
  simp only [tailF, tail, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]

noncomputable def nearF (a : W) (f : W → Bool) : Bool :=
  twoProdF a a fun y => dfMulF ⟨a, 0x00000000#32⟩ y fun z => tailF y fun p => dfMulF z p fun d =>
  dfAddF ⟨a, 0x00000000#32⟩ d fun s => addF s.hi s.lo f

theorem nearF_eq (a : W) (f : W → Bool) : nearF a f = f (near a) := by
  simp only [nearF, near, sum, delta, twoProdF_eq, tailF_eq, dfMulF_eq, dfAddF_eq, addF_eq]

noncomputable def farF (a : W) (f : W → Bool) : Bool := mulF 0x40000000#32 a fun n => coreF n fun k h l =>
  forceWord (Sech.power (BitVec.ofInt 32 k)) fun w => mulF h w fun p => mulF l w fun q =>
  dfAddWordF ⟨p, q⟩ (fneg 0x3f800000#32) fun m => dfAddWordF ⟨p, q⟩ 0x3f800000#32 fun d =>
  dfDivF m d fun r => addF r.hi r.lo f

theorem farF_sound {a : W} {f : W → Bool} (h : farF a f = true) : f (middle a) = true := by
  unfold farF at h
  rw [mulF_eq] at h
  have h := coreF_sound h
  unfold middle core
  generalize asif_exp_df_scaled ⟨fmul 0x40000000#32 a, 0#32⟩ = r at *
  obtain ⟨⟨p, q⟩, k⟩ := r
  dsimp only at h ⊢
  rw [forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, dfAddWordF_eq, dfDivF_eq, addF_eq, BitVec.ofInt_toInt] at h
  exact h

noncomputable def fast (a : W) (f : W → Bool) : Bool := cond (BitVec.ult a 0x3e000000#32) (nearF a f) (farF a f)

theorem fast_sound {a : W} {f : W → Bool} (h : fast a f = true) : f (outcome a) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ult a 0x3e000000#32 with
  | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
  | false => rw [c, cond_f] at h; rw [cond_f]; exact farF_sound h

/-! The branches. -/

/-- The function with `o` for the magnitude of an ordinary result. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (BitVec.ule 0x41102cb4#32 (x &&& 0x7fffffff#32)) ((x &&& 0x80000000#32) ||| 0x3f800000#32) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32) x <|
  cond ((((ASIF_BLOOM1_TANH >>> (((x &&& 0x7fffffff#32) * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_TANH >>> (((x &&& 0x7fffffff#32) * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond ((x &&& 0x7fffffff#32) == at1 (at2 ASIF_HARD_TANH (BitVec.ofNat 32 k)) 0#32)
        (some ((x &&& 0x80000000#32) ||| at1 (at2 ASIF_HARD_TANH (BitVec.ofNat 32 k)) 1#32)) none) 1 with
      | some r => r
      | none => (x &&& 0x80000000#32) ||| o) ((x &&& 0x80000000#32) ||| o)

theorem unfolded (x : W) : as_if_tanhf_cr x =
    body x (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3e000000#32) (near (x &&& 0x7fffffff#32)) (direct (x &&& 0x7fffffff#32))) := rfl

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    BitVec.ule 0x41102cb4#32 (x &&& 0x7fffffff#32) = decide (0x41102cb4 ≤ x.toNat % 2^31) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = decide (x.toNat % 2^31 < 0x39800000) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [BitVec.ule, mag_eq]; rfl
  · rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_tanhf_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

theorem of_high {x : W} (h1 : 0x41102cb4 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_tanhf_cr x = (x &&& 0x80000000#32) ||| 0x3f800000#32 := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h1, cond_t]

theorem of_tiny {x : W} (h : x.toNat % 2^31 < 0x39800000) : as_if_tanhf_cr x = x := by
  obtain ⟨c1, c2, c3⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_true h, cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem source {x : W} (h1 : 0x39800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x41102cb4)
    (soft : (x &&& 0x7fffffff#32) ∉ hardWords) :
    as_if_tanhf_cr x = (x &&& 0x80000000#32) |||
      cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3e000000#32) (near (x &&& 0x7fffffff#32)) (direct (x &&& 0x7fffffff#32)) := by
  obtain ⟨c1, c2, c3⟩ := tests x
  have none : search (fun k => cond ((x &&& 0x7fffffff#32) == at1 (at2 ASIF_HARD_TANH (BitVec.ofNat 32 k)) 0#32)
      (some ((x &&& 0x80000000#32) ||| at1 (at2 ASIF_HARD_TANH (BitVec.ofNat 32 k)) 1#32)) none) 1 = none := by
    apply search_none
    intro i hi
    have ne : (x &&& 0x7fffffff#32) ≠ at1 (at2 ASIF_HARD_TANH (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 1).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_TANH (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_false (by omega), cond_f, none]
  exact Bool.cond_self _ _

end AsIf.Tanhf
