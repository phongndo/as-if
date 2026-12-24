import AsIf.X86.QuantColumns.Lanes

/-!
What a tile does with one packed block and one activation block: the expression of the lane in the
symbols of `Lanes.lean`, and its value in the model of `QuantDot`.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open Grid Format Fused IEEE754 QuantDot QuantScale

/-! ## The expressions -/

section
variable (mask : ZReg) (pl tl : Lin)

def lo (g : Nat) : E := .both (.load (pl.shift ((64*g : Nat) : Int))) (.lane mask)
def hi (g : Nat) : E := .both (.half (.load (pl.shift ((64*g : Nat) : Int))) 4) (.lane mask)
def quad (k : Nat) : E := .spread (tl.shift (k : Int))
def first : E := .start (tl.shift ((4 : Nat) : Int))

/-- The product of the two scales. -/
def scales : E :=
  .mul (.load (pl.shift ((256 : Nat) : Int))) (.spread (tl.shift ((0 : Nat) : Int)))

/-- The integer sum in the tiles for one token. -/
def dot1 : E :=
  .sum (.sum (.dp (.dp .zero (hi mask pl 0) (quad tl 24)) (hi mask pl 1) (quad tl 28))
    (.sum (.dp (.dp (first tl) (lo mask pl 0) (quad tl 8)) (lo mask pl 1) (quad tl 12))
      (.dp (.dp .zero (lo mask pl 2) (quad tl 16)) (lo mask pl 3) (quad tl 20))))
    (.dp (.dp .zero (hi mask pl 2) (quad tl 32)) (hi mask pl 3) (quad tl 36))

/-- The integer sum in the tiles for eight tokens. -/
def dot8 : E :=
  .sum
    (.dp (.dp (.dp (.dp .zero (hi mask pl 0) (quad tl 24)) (hi mask pl 1) (quad tl 28))
      (hi mask pl 2) (quad tl 32)) (hi mask pl 3) (quad tl 36))
    (.dp (.dp (.dp (.dp (first tl) (lo mask pl 0) (quad tl 8)) (lo mask pl 1) (quad tl 12))
      (lo mask pl 2) (quad tl 16)) (lo mask pl 3) (quad tl 20))

/-- The new accumulator, with a fused multiply-add or with a product and a sum. -/
def fusedLane (dot : ZReg → Lin → Lin → E) (a : ZReg) : E :=
  .fma (.cvt (dot mask pl tl)) (scales pl tl) (.lane a)
def separateLane (dot : ZReg → Lin → Lin → E) (a : ZReg) : E :=
  .plus (.lane a) (.mul (scales pl tl) (.cvt (dot mask pl tl)))

/-- What a block step reads: the packed block in five aligned loads, and ten words. -/
def panelReads : List Acc := (List.range 5).map fun g => .wide (pl.shift ((64*g : Nat) : Int))
def tokenReads : List Acc := (List.range 10).map fun k => .word (tl.shift ((4*k : Nat) : Int))

end

/-! ## Their values -/

/-- The packed block is at `w`, the activation block at `x`, and each byte of the mask register is
0x0f. -/
structure Place (o : Machine) (mask : ZReg) (pl tl : Lin) (w x : Nat) : Prop where
  pl : (pl.eval o).toNat = w
  tl : (tl.eval o).toNat = x
  wide : w + 320 < 2^64
  small : x + 40 < 2^64
  mask : ∀ i, o.zmm mask i = 0x0f0f0f0f#32

namespace Place

variable {o : Machine} {mask : ZReg} {pl tl : Lin} {w x : Nat}

theorem lo_eval (P : Place o mask pl tl w x) {g : Nat} (h : g < 4) (i : Fin 16) :
    (lo mask pl g).eval o i = low o.mem w i.val g := by
  have := P.wide
  show readD o.mem (((pl.shift ((64*g : Nat) : Int)).eval o).toNat + 4*i.val) &&& o.zmm mask i = _
  rw [Lin.toNat_shift o P.pl (by omega), P.mask]

theorem hi_eval (P : Place o mask pl tl w x) {g : Nat} (h : g < 4) (i : Fin 16) :
    (hi mask pl g).eval o i = high o.mem w i.val g := by
  have := P.wide
  show readD o.mem (((pl.shift ((64*g : Nat) : Int)).eval o).toNat + 4*i.val) >>> 4 &&&
    o.zmm mask i = _
  rw [Lin.toNat_shift o P.pl (by omega), P.mask]

theorem quad_eval (P : Place o mask pl tl w x) {k : Nat} (h : k < 40) (i : Fin 16) :
    (quad tl k).eval o i = readD o.mem (x + k) := by
  have := P.small
  show readD o.mem ((tl.shift (k : Int)).eval o).toNat = _
  rw [Lin.toNat_shift o P.tl (by omega)]

theorem first_eval (P : Place o mask pl tl w x) (i : Fin 16) :
    (first tl).eval o i = -(readD o.mem (x + 4) <<< 3) := by
  have := P.small
  show -(readD o.mem ((tl.shift ((4 : Nat) : Int)).eval o).toNat <<< 3) = _
  rw [Lin.toNat_shift o P.tl (by omega)]

theorem scales_eval (P : Place o mask pl tl w x) (i : Fin 16) :
    (scales pl tl).eval o i = mul32 (readD o.mem (w + 256 + 4*i.val)) (readD o.mem x) := by
  have := P.wide
  have := P.small
  show mul32 (readD o.mem (((pl.shift ((256 : Nat) : Int)).eval o).toNat + 4*i.val))
    (readD o.mem ((tl.shift ((0 : Nat) : Int)).eval o).toNat) = _
  rw [Lin.toNat_shift o P.pl (by omega), Lin.toNat_shift o P.tl (by omega)]
  rfl

/-- The integer that a lane converts. -/
abbrev dotOf (m : Memory) (w r x : Nat) : Int :=
  intDot ((List.range 32).map (weight m w r)) ((List.range 32).map (activation m x))

theorem dot1_eval (P : Place o mask pl tl w x) (S : SumStored o.mem x) (i : Fin 16) :
    (dot1 mask pl tl).eval o i = BitVec.ofInt 32 (dotOf o.mem w i.val x) := by
  unfold dot1
  simp only [E.eval]
  rw [P.lo_eval (g := 0) (by decide), P.lo_eval (g := 1) (by decide),
    P.lo_eval (g := 2) (by decide), P.lo_eval (g := 3) (by decide), P.hi_eval (g := 0) (by decide),
    P.hi_eval (g := 1) (by decide), P.hi_eval (g := 2) (by decide), P.hi_eval (g := 3) (by decide),
    P.quad_eval (k := 8) (by decide), P.quad_eval (k := 12) (by decide),
    P.quad_eval (k := 16) (by decide), P.quad_eval (k := 20) (by decide),
    P.quad_eval (k := 24) (by decide), P.quad_eval (k := 28) (by decide),
    P.quad_eval (k := 32) (by decide), P.quad_eval (k := 36) (by decide), P.first_eval,
    start_value S]
  simp only [dp_part, BitVec.zero_add, ← BitVec.ofInt_add]
  rw [dotOf, ← parts_dot]
  congr 1
  omega

theorem dot8_eval (P : Place o mask pl tl w x) (S : SumStored o.mem x) (i : Fin 16) :
    (dot8 mask pl tl).eval o i = BitVec.ofInt 32 (dotOf o.mem w i.val x) := by
  unfold dot8
  simp only [E.eval]
  rw [P.lo_eval (g := 0) (by decide), P.lo_eval (g := 1) (by decide),
    P.lo_eval (g := 2) (by decide), P.lo_eval (g := 3) (by decide), P.hi_eval (g := 0) (by decide),
    P.hi_eval (g := 1) (by decide), P.hi_eval (g := 2) (by decide), P.hi_eval (g := 3) (by decide),
    P.quad_eval (k := 8) (by decide), P.quad_eval (k := 12) (by decide),
    P.quad_eval (k := 16) (by decide), P.quad_eval (k := 20) (by decide),
    P.quad_eval (k := 24) (by decide), P.quad_eval (k := 28) (by decide),
    P.quad_eval (k := 32) (by decide), P.quad_eval (k := 36) (by decide), P.first_eval,
    start_value S]
  simp only [dp_part, BitVec.zero_add, ← BitVec.ofInt_add]
  rw [dotOf, ← parts_dot]
  congr 1
  omega

end Place

/-! ## The sum over the blocks -/

/-- The model of one output word after `n` blocks: row `r` of the panel at `p`, times the vector at
`x`. -/
def rows (nan : Nat) (m : Memory) (p r x n : Nat) : Nat :=
  q4q8DotRow nan dotWord (row m p r n) (vector m x n)

theorem rows_succ (nan : Nat) (m : Memory) (p r x n : Nat) :
    rows nan m p r x (n+1) =
      tiledStepCell nan dotWord (rows nan m p r x n) (rowBlock m p r n) (xBlock m x n) := by
  unfold rows q4q8DotRow row vector
  rw [List.range_succ, List.map_append, List.map_append,
    List.zip_append (by rw [List.length_map, List.length_map]), List.foldl_append]
  rfl

theorem weights_length (m : Memory) (p r : Nat) :
    ((List.range 32).map (weight m p r)).length = 32 := by
  rw [List.length_map, List.length_range]

theorem weightBlock {m : Memory} {p r b : Nat} (h : Weight (rowBlock m p r b).scale) :
    WeightBlock (rowBlock m p r b) := by
  refine ⟨h, weights_length .., fun q hq => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hq
  exact weight_range ..

theorem activationBlock {m : Memory} {x b : Nat} (h : Activation (xBlock m x b).scale) :
    ActivationBlock (xBlock m x b) := by
  refine ⟨h, by unfold xBlock; rw [List.length_map, List.length_range], fun q hq => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hq
  have := activation_range m (x + 40*b) k
  exact ⟨this.1, this.2⟩

/-! The model reads only the bytes of the two blocks. -/

theorem readD_congr {m m' : Memory} {a : Nat} (h : ∀ k < 4, m (a+k) = m' (a+k)) :
    readD m a = readD m' a := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [readD, readLE, Nat.add_assoc, Nat.reduceAdd]
  rw [show m a = m' a from h0, h1, h2, h3]

theorem rowBlock_congr {m m' : Memory} {p r b : Nat} (hr : r < 16)
    (h : ∀ k < 320, m (p + 320*b + k) = m' (p + 320*b + k)) :
    rowBlock m p r b = rowBlock m' p r b := by
  unfold rowBlock
  congr 1
  · refine congrArg _ (readD_congr fun k hk => ?_)
    have := h (256 + 4*r + k) (by omega)
    simpa only [Nat.add_assoc] using this
  · refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.1 hk
    have := h (64*(k%16/4) + 4*r + k%4) (by omega)
    simp only [← Nat.add_assoc] at this
    simp only [weight, this]

theorem activations_congr {m m' : Memory} {x : Nat} (h : ∀ k < 40, m (x + k) = m' (x + k)) :
    (List.range 32).map (activation m x) = (List.range 32).map (activation m' x) := by
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  have := h (8 + k) (by omega)
  simp only [← Nat.add_assoc] at this
  simp only [activation, this]

theorem xBlock_congr {m m' : Memory} {x b : Nat}
    (h : ∀ k < 40, m (x + 40*b + k) = m' (x + 40*b + k)) : xBlock m x b = xBlock m' x b := by
  unfold xBlock
  rw [activations_congr h, readD_congr fun k hk => h k (by omega)]

theorem sumStored_congr {m m' : Memory} {x : Nat} (h : ∀ k < 40, m (x + k) = m' (x + k))
    (s : SumStored m' x) : SumStored m x := by
  unfold SumStored
  rw [activations_congr h, readD_congr (m' := m') fun k hk => ?_]
  · exact s
  · have := h (4 + k) (by omega)
    simpa only [Nat.add_assoc] using this

theorem rows_congr {nan : Nat} {m m' : Memory} {p r x n : Nat}
    (hw : ∀ b < n, rowBlock m p r b = rowBlock m' p r b)
    (hx : ∀ b < n, xBlock m x b = xBlock m' x b) : rows nan m p r x n = rows nan m' p r x n := by
  unfold rows row vector
  rw [List.map_congr_left fun b hb => hw b (List.mem_range.1 hb),
    List.map_congr_left fun b hb => hx b (List.mem_range.1 hb)]

/-- What the accumulator holds in the fused tile: the word of the model, which is no NaN. -/
def Same (nan : Nat) (m : Memory) (p r x n : Nat) (v : DWord) : Prop :=
  v.toNat = rows nan m p r x n ∧ Sound (rows nan m p r x n)

/-- And in the separate tile: the same word, or both are NaN. -/
def Near (nan : Nat) (m : Memory) (p r x n : Nat) (v : DWord) : Prop :=
  Like v.toNat (rows nan m p r x n)

section
variable {nan : Nat} {m : Memory} {p r x n : Nat} {a : DWord}

theorem same_zero : Same nan m p r x 0 0 := ⟨rfl, show ¬ IsNaN 0 by unfold IsNaN; decide⟩
theorem near_zero : Near nan m p r x 0 0 := .inl rfl

theorem same_succ (hn : IsNaN nan) (h : Same nan m p r x n a)
    (hw : Weight (rowBlock m p r n).scale) (hx : Activation (xBlock m x n).scale) :
    Same nan m p r x (n+1) (fmadd32
      (cvtdq2ps .rn (BitVec.ofInt 32 (Place.dotOf m (p + 320*n) r (x + 40*n))))
      (mul32 (readD m (p + 320*n + 256 + 4*r)) (readD m (x + 40*n))) a) := by
  have L : Like _ (fusedStep nan (rows nan m p r x n) (rowBlock m p r n, xBlock m x n)) :=
    fma_like hn (.inl (cvt_dot (Place.dotOf m (p + 320*n) r (x + 40*n))))
      (mul_like hn (a := readD m (p + 320*n + 256 + 4*r)) (b := readD m (x + 40*n))
        (.refl _) (.refl _)) (.inl h.1)
  have S := fused_sound (nan := nan) (weightBlock hw) (activationBlock hx) h.2
  unfold Same
  rw [rows_succ, ← guarded_block nan _ (weightBlock hw) (activationBlock hx)]
  exact ⟨L.eq S, S⟩

theorem near_succ (hn : IsNaN nan) (h : Near nan m p r x n a) :
    Near nan m p r x (n+1) (add32 a
      (mul32 (mul32 (readD m (p + 320*n + 256 + 4*r)) (readD m (x + 40*n)))
        (cvtdq2ps .rn (BitVec.ofInt 32 (Place.dotOf m (p + 320*n) r (x + 40*n)))))) := by
  unfold Near
  rw [rows_succ]
  exact add_like hn h (mul_like hn (mul_like hn (.refl _) (.refl _)) (.inl (cvt_dot _)))

end

end AsIf.X86.QuantColumns
