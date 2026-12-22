import AsIf.MathCore.SincosWire

/-!
The error of `asif_mc_sincos_reduced`, the shared core of the trigonometric functions.
For a normalized pair `h + l` with `2^-40 ≤ |h| ≤ 51/64`, both results are finite, normalized,
and close to the Taylor polynomials of the sine and the cosine of the exact sum `h + l`.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane Real32 Model

/-- The magnitude of a word. -/
def size (w : W) : Rat := (val w).natAbs/2^149

/-- The bound for the sine: relative near zero, and almost constant elsewhere. -/
def sinError (x : Rat) : Rat := if x ≤ 1/41 then 5/2^44*x else 27/2^48*(x+1/8)

def cosError : Rat := 29/2^48

def sinPoly : Rat → Rat := horner sinCoeffs
def cosPoly : Rat → Rat := horner cosCoeffs

/-! ### The words of the table and of the step -/

noncomputable def stepFast (k : W) (f : W → W → Bool) : Bool :=
  forceWord (fneg k) fun b => forceWord (mulFast 0x3d490fdb#32 b) fun p =>
  forceWord (fusedFast 0xb0bbbd2e#32 b (fusedFast 0x3d490fdb#32 b (fneg p))) fun e =>
  forceWord (addFast p e) fun s => forceWord (addFast e (fneg (addFast s (fneg p)))) fun t => f s t

theorem stepFast_eq (k : W) (f : W → W → Bool) : stepFast k f = f (step k).hi (step k).lo := by
  simp only [stepFast, forceWord_eq, mulFast_eq, fusedFast_eq, addFast_eq]
  rfl

/-- The word of `n`. -/
def ofIndex (n : Int) : W := signed n ([0, 0x3f800000, 0x40000000, 0x40400000, 0x40800000,
  0x40a00000, 0x40c00000, 0x40e00000, 0x41000000, 0x41100000, 0x41200000, 0x41300000, 0x41400000,
  0x41500000, 0x41600000, 0x41700000, 0x41800000].getD n.natAbs 0)

noncomputable def stepOk (n : Int) (k : W) : Bool := stepFast k fun s t =>
  Nat.blt (s.toNat % F.sign) F.inf && Nat.blt (t.toNat % F.sign) F.inf &&
    decide (val s = val (stepHi n)) && decide (val t = val (stepLo n))

theorem step_check : all (fun n => stepOk n (ofIndex n) && decide (val (ofIndex n) = n*2^149) &&
    Nat.blt ((ofIndex n).toNat % F.sign) F.inf) = true := by decide +kernel
theorem step_zero : stepOk 0 0x80000000#32 = true := by decide +kernel
theorem table_check : all (fun n => [sinHi n, sinLo n, cosHi n, cosLo n].all fun w =>
    Nat.blt (w.toNat % F.sign) F.inf) = true := by decide +kernel

theorem zero_word {w : W} (h : val w = 0) : w = 0#32 ∨ w = 0x80000000#32 := by
  have c := (val_code w).1
  rw [h] at c
  have : w.toNat % 2^31 = 0 := value_inj (by rw [← c]; decide +kernel)
  have := w.isLt
  rcases (by omega : w.toNat = 0 ∨ w.toNat = 2^31) with e | e
  · exact .inl (BitVec.eq_of_toNat_eq e)
  · exact .inr (BitVec.eq_of_toNat_eq e)

theorem in_exactly {a b : W} (h : val a = val b) : In (exactly b) (rv a) := by
  unfold exactly
  rw [in_iff, h]; omega

variable {h l k : W} {n : Int}

theorem step_fits (ix : Index h k n) : Fits (step k) (exactly (stepHi n)) (exactly (stepLo n)) := by
  have c := all_spec step_check ix.bound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  have ok : stepOk n k = true := by
    by_cases z : n = 0
    · subst z
      rcases zero_word (show val k = 0 by rw [ix.value]; decide +kernel) with e | e
      · rw [e]; exact c.1.1
      · rw [e]; exact step_zero
    · rw [word_eq ix.fin ((finite_iff _).mpr c.2) (by rw [ix.value, c.1.2]) (by rw [ix.value]; omega)]
      exact c.1.1
  unfold stepOk at ok
  simp only [stepFast_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨(finite_iff _).mpr ok.1.1.1, (finite_iff _).mpr ok.1.1.2, in_exactly ok.1.2, in_exactly ok.2⟩

theorem entry_eq (ix : Index h k n) :
    sinEntry k = ⟨sinHi n, sinLo n⟩ ∧ cosEntry k = ⟨cosHi n, cosLo n⟩ := by
  have c := all_spec entries_check ix.bound
  rw [beq_iff_eq, ← ix.int] at c
  exact ⟨congrArg Prod.fst c, congrArg Prod.snd c⟩

theorem entry_fits (ix : Index h k n) :
    Fits (sinEntry k) (exactly (sinHi n)) (exactly (sinLo n)) ∧
    Fits (cosEntry k) (exactly (cosHi n)) (exactly (cosLo n)) ∧
    Fits (negate (sinEntry k)) (exactly (fneg (sinHi n))) (exactly (fneg (sinLo n))) := by
  have c := all_spec table_check ix.bound
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, ← finite_iff] at c
  rw [(entry_eq ix).1, (entry_eq ix).2]
  exact ⟨⟨c.1, c.2.1, in_exactly rfl, in_exactly rfl⟩,
    ⟨c.2.2.1, c.2.2.2, in_exactly rfl, in_exactly rfl⟩,
    ⟨finite_neg c.1, finite_neg c.2.1, in_exactly rfl, in_exactly rfl⟩⟩

/-! ### Rational identities -/

theorem In.add {a b : Nat} {x y : Rat} (hx : In (0, a) x) (hy : In (0, b) y) :
    In (0, a+b) (x+y) := by
  unfold In at *
  have := Within.add hx hy
  have e : (x+y)*unit - ((0:Int):Rat) = x*unit - ((0:Int):Rat) + (y*unit - ((0:Int):Rat)) := by
    rw [show ((0:Int):Rat) = 0 from rfl]; grind
  dsimp only at *
  rw [e]; push_cast; exact this

theorem entry_value (a b : W) : ((val a * 2^11 + val b * 2^11 : Int) : Rat)/unit = rv a + rv b := by
  unfold rv unit; push_cast; grind

theorem sin_identity (S C d q s c o r N : Rat) :
    S*(horner cosHalf (d*d + (q - d*d)) + (c - horner cosHalf q)) +
      C*(d*horner sinHalf (d*d + (q - d*d)) + (s - d*horner sinHalf q)) + (o - (S*c + C*s)) -
      horner sinCoeffs (N + d - (d - (r - N))) = o - horner sinCoeffs r := by
  rw [show d*d + (q - d*d) = q by grind, show N + d - (d - (r - N)) = r by grind]
  grind

theorem cos_identity (S C d q s c o r N : Rat) :
    C*(horner cosHalf (d*d + (q - d*d)) + (c - horner cosHalf q)) -
      S*(d*horner sinHalf (d*d + (q - d*d)) + (s - d*horner sinHalf q)) + (o - (C*c + -S*s)) -
      horner cosCoeffs (N + d - (d - (r - N))) = o - horner cosCoeffs r := by
  rw [show d*d + (q - d*d) = q by grind, show N + d - (d - (r - N)) = r by grind]
  grind

/-! ### One table index -/

/-- The value of `n*π/64` in the C function. -/
def angle (n : Int) : Rat := ((n*turn : Int) : Rat)/unit

structure Checks (n : Int) : Prop where
  add : addCheck n = true
  sum : sumCheck n = true
  dif : difCheck n = true
  cosTotal : cosTotal n = true
  difPair : difPair n = true
  cosBig : dominant (cosHi n) = true
  sin : n ≠ 0 → sinTotal n = true ∧ sumPair n = true ∧ dominant (sinHi n) = true

theorem checks (h : n.natAbs ≤ 16) : Checks n := by
  have c := cell_check h
  unfold cellCheck at c
  rw [show ((n+16).toNat : Int) - 16 = n by omega] at c
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := c
  exact ⟨a, b, c, d, e, f, fun ne => by
    rcases g with g | g
    · exact absurd g ne
    · exact ⟨g.1.1, g.1.2, g.2⟩⟩

/-- The numbers after the square, the sine and the cosine of `d`. -/
structure Stages (n : Int) (r : Rat) (d q : DF) : Prop where
  s : Fits (sinPart d q) sHi sLo
  c : Fits (cosPart q) cHi cLo
  dr : In (0, dHi.2 + dLo.2) (Sincos.sum d)
  ed : In (addErr n) (Sincos.sum d - (r - angle n))
  eq : In squareErr (Sincos.sum q - Sincos.sum d * Sincos.sum d)
  es : In sinErr (Sincos.sum (sinPart d q) - Sincos.sum d * horner sinHalf (Sincos.sum q))
  ec : In cosErr (Sincos.sum (cosPart q) - horner cosHalf (Sincos.sum q))

theorem stages (ix : Index h k n) (fh : finite h) (fl : finite l) (hl : In (0, lowPart n) (rv l)) :
    Stages n (rv h + rv l) (asif_df_add ⟨h, l⟩ (step k)) (square (asif_df_add ⟨h, l⟩ (step k))) := by
  obtain ⟨g, g0, g1, fd, ed⟩ := add_stage (checks ix.bound).add (a := ⟨h, l⟩)
    ⟨fh, fl, ix.cell, hl⟩ (step_fits ix)
  simp only [Ex.value, g0, g1] at ed
  generalize asif_df_add ⟨h, l⟩ (step k) = d at *
  obtain ⟨fq, eq⟩ := square_stage square_check fd
  obtain ⟨fs, es⟩ := sin_stage sin_check fd fq
  obtain ⟨fc, ec⟩ := cos_stage cos_check fq
  exact ⟨fs, fc, In.add fd.hi fd.lo, ed, eq, es, ec⟩

theorem sum_case {c : Range} {w : W} (hc : c = large w) (dom : dominant w = true) :
    c.2 + 2^137 < c.1.natAbs := by
  subst hc
  unfold dominant at dom
  exact Nat.blt_eq.mp dom

theorem sin_cell (ix : Index h k n) (ne : n ≠ 0) {r : Rat} {d q : DF} (st : Stages n r d q) :
    let o := combine (sinEntry k) (cosEntry k) (sinPart d q) (cosPart q)
    finite o.hi ∧ finite o.lo ∧ fadd o.hi o.lo = o.hi ∧ In (0, sinRadius n) (sum o - sinPoly r) := by
  have ck := checks ix.bound
  obtain ⟨tot, pr, dom⟩ := ck.sin ne
  obtain ⟨fs, fc, -⟩ := entry_fits ix
  have en := entry_eq ix
  have nm := combine_normal pr (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (sum_case rfl dom) fs fc st.s st.c
  obtain ⟨R, eq, -, -, -, ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, cl⟩ := combine_stage ck.sum fs fc st.s st.c
  have e := cl _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, r0, r1, r2, r3, r4, r5, r6, r7] at e
  refine ⟨nm.1, nm.2.1, nm.2.2, ?_⟩
  have so : sum (combine (sinEntry k) (cosEntry k) (sinPart d q) (cosPart q)) =
      rv (get R 33) + rv (get R 35) := by rw [eq]; rfl
  have t := relate_sound tot (v := [sum d, sum d - (r - angle n), sum q - sum d * sum d,
    sum (sinPart d q) - sum d * horner sinHalf (sum q), sum (cosPart q) - horner cosHalf (sum q),
    _]) ⟨st.dr, st.ed, st.eq, st.es, st.ec, e, trivial⟩ _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, List.getD_cons_zero, List.getD_cons_succ, entry_value] at t
  rw [so]
  rw [en.1, en.2] at t
  have id := sin_identity (rv (sinHi n) + rv (sinLo n)) (rv (cosHi n) + rv (cosLo n)) (sum d) (sum q)
    (sum (sinPart d q)) (sum (cosPart q)) (rv (get R 33) + rv (get R 35)) r (angle n)
  rw [← sinPoly] at id
  rw [← id]
  exact t

theorem cos_cell (ix : Index h k n) {r : Rat} {d q : DF} (st : Stages n r d q) :
    let o := combine (cosEntry k) (negate (sinEntry k)) (sinPart d q) (cosPart q)
    finite o.hi ∧ finite o.lo ∧ fadd o.hi o.lo = o.hi ∧ In (0, 29*2^112) (sum o - cosPoly r) := by
  have ck := checks ix.bound
  obtain ⟨-, fc, fs⟩ := entry_fits ix
  have en := entry_eq ix
  have nm := combine_normal ck.difPair (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (sum_case rfl ck.cosBig) fc fs st.s st.c
  obtain ⟨R, eq, -, -, -, ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, cl⟩ := combine_stage ck.dif fc fs st.s st.c
  have e := cl _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, r0, r1, r2, r3, r4, r5, r6, r7] at e
  refine ⟨nm.1, nm.2.1, nm.2.2, ?_⟩
  have so : sum (combine (cosEntry k) (negate (sinEntry k)) (sinPart d q) (cosPart q)) =
      rv (get R 33) + rv (get R 35) := by rw [eq]; rfl
  have t := relate_sound ck.cosTotal (v := [sum d, sum d - (r - angle n), sum q - sum d * sum d,
    sum (sinPart d q) - sum d * horner sinHalf (sum q), sum (cosPart q) - horner cosHalf (sum q),
    _]) ⟨st.dr, st.ed, st.eq, st.es, st.ec, e, trivial⟩ _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, List.getD_cons_zero, List.getD_cons_succ, entry_value] at t
  rw [so]
  rw [en.1, en.2] at t
  have ns : rv (negate ⟨sinHi n, sinLo n⟩).hi + rv (negate ⟨sinHi n, sinLo n⟩).lo =
      -(rv (sinHi n) + rv (sinLo n)) := by
    unfold negate
    rw [show rv (fneg (sinHi n)) = -rv (sinHi n) from rv_neg _,
      show rv (fneg (sinLo n)) = -rv (sinLo n) from rv_neg _]
    grind
  dsimp only at t ns
  rw [ns] at t
  have id := cos_identity (rv (sinHi n) + rv (sinLo n)) (rv (cosHi n) + rv (cosLo n)) (sum d) (sum q)
    (sum (sinPart d q)) (sum (cosPart q)) (rv (get R 33) + rv (get R 35)) r (angle n)
  rw [← cosPoly] at id
  rw [← id]
  exact t

/-! ### Near zero -/

theorem zero_entries : exactly (stepHi 0) = zero ∧ exactly (stepLo 0) = zero ∧
    exactly (sinHi 0) = zero ∧ exactly (sinLo 0) = zero ∧ exactly (cosHi 0) = one' ∧
    exactly (cosLo 0) = zero := by decide +kernel

theorem near_identity (r d q s o : Rat) :
    (r + (d - r))*horner sinHalf ((r + (d - r))*(r + (d - r)) + (q - d*d)) +
      (s - d*horner sinHalf q) + (o - s) - horner sinCoeffs r = o - horner sinCoeffs r := by
  rw [show r + (d - r) = d by grind, show d*d + (q - d*d) = q by grind]
  grind

theorem sin_near (ix : Index h k 0) {s : Int} (hs : s = 1 ∨ s = -1) {i : Nat} (i6 : 6 ≤ i)
    (i40 : i ≤ 40) (fh : finite h) (fl : finite l) (hh : In (nHi s i) (rv h))
    (hl : In (nLo i) (rv l)) (hl' : In (0, lowPart 0) (rv l))
    (hr : In (Sincos.near s i (2^22+1) 137) (rv h + rv l)) :
    let d := asif_df_add ⟨h, l⟩ (step k)
    let o := combine (sinEntry k) (cosEntry k) (sinPart d (square d)) (cosPart (square d))
    finite o.hi ∧ finite o.lo ∧ fadd o.hi o.lo = o.hi ∧
      In (lin i 5 116) (sum o - sinPoly (rv h + rv l)) := by
  have st := stages ix fh fl hl'
  have ck := near_check i6 i40
  unfold nearCheck at ck
  have ck := List.all_eq_true.mp ck s (by rcases hs with e | e <;> simp [e])
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := ck
  have z := zero_entries
  have fz := step_fits ix
  rw [z.1, z.2.1] at fz
  obtain ⟨g, g0, g1, fd, ed⟩ := add_stage c1 (a := ⟨h, l⟩) ⟨fh, fl, hh, hl⟩ fz
  simp only [Ex.value, g0, g1] at ed
  have fc := st.c
  clear st
  dsimp only
  generalize asif_df_add ⟨h, l⟩ (step k) = d at *
  obtain ⟨fq, eq⟩ := square_stage c2 fd
  obtain ⟨fs, es⟩ := sin_stage c3 fd fq
  obtain ⟨f1, f2, -⟩ := entry_fits ix
  rw [z.2.2.1, z.2.2.2.1] at f1
  rw [z.2.2.2.2.1, z.2.2.2.2.2] at f2
  have fc : Fits (cosPart (square d)) ncHi ncLo := by
    refine ⟨fc.fh, fc.fl, ?_, ?_⟩
    · have := in_iff.mp fc.hi
      unfold cHi at this
      unfold ncHi
      exact in_iff.mpr (by omega)
    · have := in_iff.mp fc.lo
      unfold cLo at this
      unfold ncLo
      exact in_iff.mpr (by omega)
  have dom : 129*2^(152-i) + 1*2^(138-i) < (s*((3*2^(159-i) : Nat) : Int)).natAbs := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i ≤ 119 by omega)
    have a : (2:Nat)^(159-i) = 2^j*2^40 := by rw [← Nat.pow_add]; congr 1; omega
    have b : (2:Nat)^(152-i) = 2^j*2^33 := by rw [← Nat.pow_add]; congr 1; omega
    have c : (2:Nat)^(138-i) = 2^j*2^19 := by rw [← Nat.pow_add]; congr 1; omega
    have p : 0 < 2^j := Nat.pow_pos (by decide)
    rw [a, b, c]
    generalize 2^j = J at *
    rcases hs with e | e <;> subst e <;> omega
  have m29 : (v 29, Sincos.near s i 129 152) ∈ ([(.sub (pair 33 35) (pair 4 5), lin i 2336 106),
      (v 29, Sincos.near s i 129 152), (v 32, lin i 1 138)] : List Claim) :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have m32 : (v 32, lin i 1 138) ∈ ([(.sub (pair 33 35) (pair 4 5), lin i 2336 106),
      (v 29, Sincos.near s i 129 152), (v 32, lin i 1 138)] : List Claim) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have nm := combine_normal c4 m29 m32 dom f1 f2 fs fc
  obtain ⟨R, er, -, -, -, ⟨-, -, -, -, r4, r5, -, -⟩, cl⟩ := combine_stage c4 f1 f2 fs fc
  have e := cl _ (List.mem_cons_self ..)
  simp only [Ex.value, r4, r5] at e
  refine ⟨nm.1, nm.2.1, nm.2.2, ?_⟩
  have so : sum (combine (sinEntry k) (cosEntry k) (sinPart d (square d)) (cosPart (square d))) =
      rv (get R 33) + rv (get R 35) := by rw [er]; rfl
  have t := relate_sound c5 (v := [rv h + rv l, sum d - (rv h + rv l), sum (square d) - sum d * sum d,
    sum (sinPart d (square d)) - sum d * horner sinHalf (sum (square d)), _])
    ⟨hr, ed, eq, es, e, trivial⟩ _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, List.getD_cons_zero, List.getD_cons_succ] at t
  rw [so]
  have id := near_identity (rv h + rv l) (sum d) (sum (square d)) (sum (sinPart d (square d)))
    (rv (get R 33) + rv (get R 35))
  rw [← sinPoly] at id
  rw [← id]
  exact t

/-! ### The theorem -/

/-- A normalized low part is small. -/
def Low (h l : W) : Prop := 2^24*(val l).natAbs ≤ (val h).natAbs

theorem low_part (ix : Index h k n) (lo : Low h l) : In (0, lowPart n) (rv l) := by
  have := in_iff.mp ix.cell
  have := ix.bound
  unfold Low at lo
  refine in_iff.mpr ?_
  unfold lowPart
  unfold halfCell turn at *
  omega

theorem binade {x : Nat} (lo : 2^120 ≤ x) (hi : x < 2^155) :
    ∃ i, 6 ≤ i ∧ i ≤ 40 ∧ 2*2^(159-i) ≤ x ∧ x ≤ 4*2^(159-i) := by
  have ne : x ≠ 0 := by omega
  have a := (Nat.le_log2 ne).mpr lo
  have b := (Nat.log2_lt ne).mpr hi
  have c := Nat.log2_self_le ne
  have d := Nat.lt_log2_self (n := x)
  refine ⟨160 - x.log2, by omega, by omega, ?_, ?_⟩
  · rw [Nat.mul_comm, ← Nat.pow_succ, show (159 - (160 - x.log2)).succ = x.log2 by omega]; exact c
  · rw [show 4*2^(159 - (160 - x.log2)) = 2^(x.log2+1) by
      rw [show 4 = 2^2 by rfl, ← Nat.pow_add]; congr 1; omega]
    omega

theorem within_of_in {r : Nat} {x e : Rat} (h : In (0, r) x) (le : (r:Rat) ≤ e*unit) : Within x e := by
  have up := unit_pos
  unfold In Within at *
  dsimp only at h
  rw [show ((0:Int):Rat) = 0 from rfl] at h
  constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

theorem size_unit (w : W) : size w * unit = (((val w).natAbs*2^11 : Nat) : Rat) := by
  unfold size unit; push_cast; grind

/-- Both results are finite, normalized, and close to the polynomials of `h + l`. -/
theorem sincos_reduced (fh : finite h) (fl : finite l) (lo : Low h l)
    (small : 1/2^40 ≤ size h) (big : size h ≤ 51/64) :
    Near (asif_mc_sincos_reduced ⟨h, l⟩).1 (sinPoly (rv h + rv l)) (sinError (size h)) ∧
    Near (asif_mc_sincos_reduced ⟨h, l⟩).2 (cosPoly (rv h + rv l)) cosError := by
  have up := unit_pos
  have su := size_unit h
  have small' : 2^120 ≤ (val h).natAbs*2^11 := by
    have := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt up)
    rw [su, show 1/2^40*unit = ((2^120 : Nat) : Rat) by decide +kernel] at this
    exact Rat.natCast_le_natCast.mp this
  have big' : (val h).natAbs*2^11 ≤ 51*2^154 := by
    have := Rat.mul_le_mul_of_nonneg_right big (Rat.le_of_lt up)
    rw [su, show 51/64*unit = ((51*2^154 : Nat) : Rat) by decide +kernel] at this
    exact Rat.natCast_le_natCast.mp this
  obtain ⟨n, ix⟩ := nearest_spec fh (in_iff.mpr (by omega))
  have low := low_part ix lo
  have st := stages ix fh fl low
  have cell := in_iff.mp ix.cell
  rw [core_eq]
  constructor
  · by_cases z : n = 0
    · subst z
      have half : (val h).natAbs*2^11 ≤ halfCell := by omega
      obtain ⟨i, i6, i40, b1, b2⟩ := binade small' (Nat.lt_of_le_of_lt half (by decide +kernel))
      have e1 : 2^(159-i) = 2^22*2^(137-i) := by rw [← Nat.pow_add]; congr 1; omega
      have p : 0 < 2^(137-i) := Nat.pow_pos (by decide)
      unfold Low at lo
      obtain ⟨s, hs, hv⟩ : ∃ s : Int, (s = 1 ∨ s = -1) ∧ val h = s*(val h).natAbs := by
        rcases Int.le_total 0 (val h) with g | g
        · exact ⟨1, .inl rfl, by omega⟩
        · exact ⟨-1, .inr rfl, by omega⟩
      have hh : In (nHi s i) (rv h) := by
        unfold nHi Sincos.near
        refine in_iff.mpr ?_
        generalize 2^(159-i) = G at *
        rcases hs with e | e <;> subst e <;> omega
      have hl : In (nLo i) (rv l) := by
        unfold nLo lin
        refine in_iff.mpr ?_
        rw [e1] at b2
        generalize 2^(137-i) = G at *
        omega
      have hr : In (Sincos.near s i (2^22+1) 137) (rv h + rv l) := by
        have a := in_iff.mp hh
        have b := in_iff.mp hl
        unfold nHi nLo lin Sincos.near at *
        have e : (rv h + rv l)*unit - ((s*((3*2^(159-i) : Nat) : Int) : Int) : Rat) =
            (((val h*2^11 - s*((3*2^(159-i) : Nat) : Int)) + (val l*2^11 - 0) : Int) : Rat) := by
          unfold rv unit; push_cast; grind
        unfold In Within
        dsimp only
        rw [e, ← Rat.intCast_natCast, ← Rat.intCast_neg, Rat.intCast_le_intCast, Rat.intCast_le_intCast]
        generalize val h*2^11 - s*((3*2^(159-i) : Nat) : Int) = X at *
        rw [e1] at a
        generalize 2^(137-i) = G at *
        omega
      have g := sin_near ix hs i6 i40 fh fl hh hl low hr
      refine ⟨g.1, g.2.1, g.2.2.1, within_of_in g.2.2.2 ?_⟩
      have e2 : ((5*2^(116-i) : Nat) : Rat) ≤ 5/2^44*(size h*unit) := by
        rw [su]
        have e3 : 2*2^(159-i) = 2^44*2^(116-i) := by
          rw [Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        rw [e3] at b1
        have := Rat.natCast_le_natCast.mpr b1
        push_cast at this ⊢
        grind
      have hx : size h*unit ≤ (halfCell : Nat) := by rw [su]; exact Rat.natCast_le_natCast.mpr half
      unfold sinError
      split
      · grind
      · have hc : ((halfCell : Nat) : Rat) ≤ 1/20*unit := by decide +kernel
        grind
    · have g := sin_cell ix z st
      refine ⟨g.1, g.2.1, g.2.2.1, within_of_in g.2.2.2 ?_⟩
      have far : n.natAbs*turn.toNat - halfCell ≤ (val h).natAbs*2^11 ∧
          turn.toNat ≤ n.natAbs*turn.toNat := by
        have t : (turn.toNat : Int) = turn := by decide +kernel
        have : halfCell ≤ turn.toNat := by decide +kernel
        refine ⟨?_, Nat.le_mul_of_pos_left _ (by omega)⟩
        have : ((n.natAbs*turn.toNat : Nat) : Int) = (n*turn).natAbs := by
          rw [Int.natAbs_mul, ← t]; rfl
        generalize n*turn = X at *
        omega
      have gt : 1/41 < size h := by
        apply Rat.lt_of_mul_lt_mul_right (c := unit) _ (Rat.le_of_lt up)
        have a : 1/41*unit < ((turn.toNat - halfCell : Nat) : Rat) := by decide +kernel
        have b : ((turn.toNat - halfCell : Nat) : Rat) ≤ size h*unit := by
          rw [su]; exact Rat.natCast_le_natCast.mpr (by omega)
        grind
      unfold sinError
      rw [ite_eq_right (by grind)]
      have r : sinRadius n*2^48 ≤ 27*((val h).natAbs*2^11 + 2^157) := by
        unfold sinRadius
        refine Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ (by omega))
      have r := Rat.natCast_le_natCast.mpr r
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add, ← su,
        show ((2^157 : Nat) : Rat) = 1/8*unit by decide +kernel,
        show ((2^48 : Nat) : Rat) = 2^48 by decide +kernel, show ((27 : Nat) : Rat) = 27 from rfl] at r
      have e : 27/2^48*(size h + 1/8)*unit = 1/2^48*(27*(size h*unit + 1/8*unit)) := by grind
      rw [e]
      generalize 27*(size h*unit + 1/8*unit) = X at *
      generalize ((sinRadius n : Nat) : Rat) = Y at *
      grind
  · have g := cos_cell ix st
    exact ⟨g.1, g.2.1, g.2.2.1, within_of_in g.2.2.2 (by decide +kernel)⟩

end AsIf.Sincos
