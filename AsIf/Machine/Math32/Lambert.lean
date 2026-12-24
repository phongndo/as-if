import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Scale

/-!
# The loop of `as_if_lambert_w0f_cr`

The function starts from a guess (`guess`) and does 3 or 4 rounds of Halley's method (`round`).
`source` is its definition with these parts, and `Go x c w` says that `c` rounds from the pair `w`
on give the result. The body of the loop does not use the number of the round.

Each round converts a number near `w/ln 2*64` to an integer. C leaves this conversion open for a
number that does not fit, and there the two CPUs differ. So the proofs about the code have the
premise `InRange`. It says nothing about a machine, and real/AsIfReal/Machine/LambertW0f.lean proves
it.
-/

namespace AsIf.Machine.Math32.Lambert

open AsIf.MathCore

def guess (x : W) : W :=
  cond (flt x (fneg 0x3ea3d70a#32))
    (let e : DF := asif_df_add_f (asif_df_mul_f ⟨0x402df854#32, 0x33a2bb56#32⟩ x) 0x3f800000#32
    let p2 : W := fmul 0x40000000#32 (fadd e.hi e.lo)
    let p : W := cond (flt 0x00000000#32 p2) (fmul p2 (as_if_rsqrtf_cr p2)) 0x00000000#32
    fadd (fneg 0x3f800000#32) (fmul p (fadd 0x3f800000#32
      (fmul p (fadd (fneg 0x3eaaaaab#32) (fmul p 0x3e1c71c7#32))))))
    (cond (flt x 0x40400000#32)
      (fdiv
        (fmul x (fadd 0x3f800000#32 (fmul x (fadd 0x3fcccccd#32 (fmul 0x3eb33333#32 x)))))
        (fadd 0x3f800000#32 (fmul x (fadd 0x40266666#32
          (fmul x (fadd 0x3fb9999a#32 (fmul 0x3e0f5c29#32 x)))))))
      (let lx : W := as_if_logf_cr x
      let llx : W := as_if_logf_cr lx
      fadd (fsub lx llx) (fdiv llx lx)))

def round (x : W) (w : DF) : DF :=
  let r : DF × W := asif_exp_df_scaled w
  let xs : DF := ⟨fmul x ((127#32 - r.2) <<< 23), 0x00000000#32⟩
  let f : DF := asif_df_add (asif_df_mul w r.1) ⟨fneg xs.hi, fneg xs.lo⟩
  let wp1 : DF := asif_df_add_f w 0x3f800000#32
  let wp2 : DF := asif_df_add_f w 0x40000000#32
  let denom : DF := asif_df_add (asif_df_mul r.1 wp1)
    (asif_df_mul_f (asif_df_div (asif_df_mul wp2 f) wp1) (fneg 0x3f000000#32))
  let dw : DF := asif_df_div f denom
  asif_df_add w ⟨fneg dw.hi, fneg dw.lo⟩

/-- `n` rounds and the sum of the pair. -/
def finish (x : W) : Nat → DF → W
  | 0, w => fadd w.hi w.lo
  | n+1, w => finish x n (round x w)

def start (x : W) : W :=
  cond (flt x (fneg 0x3eb33333#32)) (finish x 4 ⟨guess x, 0#32⟩) (finish x 3 ⟨guess x, 0#32⟩)

theorem rounds (x : W) : ∀ (n : Nat) (w : DF), finish x n w =
    fadd (loop (fun _ w => round x w) n w).hi (loop (fun _ w => round x w) n w).lo
  | 0, _ => rfl
  | n+1, w => by
    have shift : ∀ n w, loop (fun _ w => round x w) (n+1) w =
        loop (fun _ w => round x w) n (round x w) := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun w => congrArg (round x) (ih w)
    rw [shift]; exact rounds x n (round x w)

/-- The cases without a loop. The result in the last case is `r`. -/
def outer (x r : W) : W :=
  let ax : W := x &&& 0x7fffffff#32
  let sgn : W := x &&& 0x80000000#32
  cond (BitVec.ult 0x7f800000#32 ax) (fadd x x) <|
  cond (ax == 0#32) x <|
  cond (ax == 0x7f800000#32) (cond (sgn != 0) 0x7fc00000#32 x) <|
  cond ((sgn != 0) && (BitVec.ule 0x3ebc5ab2#32 ax)) 0x7fc00000#32 <|
  cond (BitVec.ult ax 0x32800000#32) x <|
  let h1 : W := (x * 0x9e3779b1#32) >>> 24
  let h2 : W := (x * 0x85ebca6b#32) >>> 24
  cond (((((at1 ASIF_BLOOM1_LAMBERT_W0 (h1 >>> 5)) >>> (h1 &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_LAMBERT_W0 (h2 >>> 5)) >>> (h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k =>
        cond (x == at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 k)) 0#32)
          (some (at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 k)) 1#32)) none) 34 with
      | some r => r
      | none => r)
    r

/-- The definition in Source.lean. -/
theorem source (x : W) : as_if_lambert_w0f_cr x = outer x (start x) := by
  have e : start x =
      let w := loop (fun _ w => round x w)
        (steps 0#32 (cond (flt x (fneg 0x3eb33333#32)) 4#32 3#32)) ⟨guess x, 0#32⟩
      fadd w.hi w.lo := by
    unfold start
    cases flt x (fneg 0x3eb33333#32) with
    | true => exact rounds x 4 _
    | false => exact rounds x 3 _
  rw [e]; rfl

/-! ### The premise -/

/-- An iterate that `asif_exp_df_scaled` can convert: both words are from `-2^22` to `2^22`. -/
def Fits (w : DF) : Prop :=
  Span.Is w.hi [(0, 0x4a800000), (0x80000000, 0xca800000)] ∧
    Span.Is w.lo [(0, 0x4a800000), (0x80000000, 0xca800000)]

/-- `n` rounds from `w` on convert only numbers that fit. -/
def Runs (x : W) : Nat → DF → Prop
  | 0, _ => True
  | n+1, w => Fits w ∧ Runs x n (round x w)

/-- The arguments that reach the loop: from `2^-26` to the largest number, and from `-1/e` to
`-2^-26`. -/
def inputs : Span := [(0x32800000, 0x7f7fffff), (0xb2800000, 0xbebc5ab1)]

/-- **The premise of the proofs about the code of `as_if_lambert_w0f_cr`.** For every argument that
reaches the loop, the first guess and each iterate that is converted lie between `-2^22` and `2^22`.
In particular they are no NaN. `in_range` in real/AsIfReal/Machine/LambertW0f.lean proves it from
the error bounds of the iteration. -/
def InRange : Prop := ∀ x : W, Span.Is x inputs →
  Runs x (cond (flt x (fneg 0x3eb33333#32)) 4 3) ⟨guess x, 0x00000000#32⟩

/-! ### The invariant -/

/-- `c` rounds are left, and they convert only numbers that fit. -/
def Go (x c : W) (w : DF) : Prop :=
  1 ≤ c.toNat ∧ Runs x c.toNat w ∧ as_if_lambert_w0f_cr x = finish x c.toNat w

variable {x c : W} {w : DF}

theorem Go.less (h : Go x c w) : (c - 1#32).toNat + 1 = c.toNat := by
  have low := c.isLt
  have pos := h.1
  rw [BitVec.toNat_sub]
  show (2^32 - 1 + c.toNat) % 2^32 + 1 = _
  omega

theorem Go.now (h : Go x c w) : Fits w := by
  have r := h.2.1
  rw [← h.less] at r
  exact r.1

theorem Go.next (h : Go x c w) (g : (c == 1#32) = false) : Go x (c - 1#32) (round x w) := by
  have g : c.toNat ≠ 1 := fun e => beq_eq_false_iff_ne.mp g (BitVec.eq_of_toNat_eq e)
  have l := h.less
  obtain ⟨p, r, e⟩ := h
  rw [← l] at r e
  exact ⟨by omega, r.2, e⟩

theorem Go.done (h : Go x c w) (g : (c == 1#32) = true) :
    as_if_lambert_w0f_cr x = fadd (round x w).hi (round x w).lo := by
  have e := h.2.2
  rw [eq_of_beq g] at e
  exact e

/-- The start of the loop, where the special cases and the table do not have `x`. -/
theorem Go.start (H : InRange) (s : Span.Is x inputs) (e : as_if_lambert_w0f_cr x = start x) :
    Go x (bit (flt x 0xbeb33333#32) + 3#32) ⟨guess x, 0x00000000#32⟩ := by
  have r := H x s
  rw [show fneg 0x3eb33333#32 = 0xbeb33333#32 from rfl] at r
  unfold Lambert.start at e
  rw [show fneg 0x3eb33333#32 = 0xbeb33333#32 from rfl] at e
  cases t : flt x 0xbeb33333#32 with
  | true => rw [t] at r e; exact ⟨by decide, r, e⟩
  | false => rw [t] at r e; exact ⟨by decide, r, e⟩

/-- `Go.start` for the code, which has its own forms of the guess and of the count. -/
theorem Go.enter (H : InRange) (g z : W)
    (s : Span.Is x [(0x32800000, 0x7f7fffff), (0xb2800000, 0xbebc5ab1)])
    (e : outer x (Lambert.start x) = Lambert.start x)
    (hg : g = guess x) (hc : c = bit (flt x 0xbeb33333#32) + 3#32) (hz : z = 0#32) :
    Go x c ⟨g, z⟩ := by
  subst hg hc hz
  exact Go.start H s ((source x).trans e)

/-- The logarithm in the guess for `x ≥ 3` is a number, since the guess is one. -/
theorem log_number (H : InRange)
    (s : Span.Is x [(0x32800000, 0x7f7fffff), (0xb2800000, 0xbebc5ab1)])
    (t0 : flt x (fneg 0x3ea3d70a#32) = false) (t1 : flt x 0x40400000#32 = false) :
    isNaN32 (as_if_logf_cr x) = false := by
  cases n : isNaN32 (as_if_logf_cr x) with
  | false => rfl
  | true =>
    have f : Fits ⟨guess x, 0x00000000#32⟩ := by
      have r := H x s
      cases t : flt x (fneg 0x3eb33333#32) with
      | true => rw [t] at r; exact r.1
      | false => rw [t] at r; exact r.1
    have g : guess x = 0x7fc00000#32 := by
      have d : fsub (as_if_logf_cr x) (as_if_logf_cr (as_if_logf_cr x)) = 0x7fc00000#32 :=
        Math32.fadd_nan (.inl n)
      unfold guess
      rw [t0, t1, Bool.cond_false, Bool.cond_false]
      dsimp only
      rw [d]
      exact Math32.fadd_nan (.inl (by decide +kernel))
    rw [g] at f
    exact absurd f.1 (by unfold Span.Is; decide +kernel)

/-! ### Rules for the code -/

/-- The code has the sign in one factor. For a NaN the two products are different words, and the sum
does not see it. -/
theorem fadd_product (a b y : W) : fadd y (fnmul a b) = fadd y (fneg (fmul a b)) := by
  rw [fadd_eq, fadd_eq, show see32 (fnmul a b) = _ from see32_fmul_fneg a b]

theorem fsub_product (a b y : W) : fsub (fnmul a b) y = fsub (fneg (fmul a b)) y := by
  show fadd _ (fneg y) = fadd _ (fneg y)
  rw [fadd_eq, fadd_eq, show see32 (fnmul a b) = _ from see32_fmul_fneg a b]

theorem add_product (p : DF) (a b z : W) :
    asif_df_add p ⟨fnmul a b, z⟩ = asif_df_add p ⟨fneg (fmul a b), z⟩ := by
  unfold asif_df_add asif_df_2sum
  dsimp only
  rw [fadd_product, fsub_product]

/-- The code takes the root of a number above zero, and that is no NaN. -/
theorem number_above {a : W} (h : flt 0x00000000#32 a = true) : isNaN32 a = false := by
  rw [flt_rank, decide_eq_true_eq] at h
  rw [isNaN32_rank, decide_eq_false_iff_not]
  omega

/-- `add_product` for the other order of the factors. -/
theorem add_product' (p : DF) (a b z : W) :
    asif_df_add p ⟨fnmul b a, z⟩ = asif_df_add p ⟨fneg (fmul a b), z⟩ := by
  rw [fnmul_comm, add_product]

/-- The test for the last round on the whole register, whose upper half is zero. -/
theorem last_round {c : W64} (h : c = up (lo c)) : (c == 1#64) = (lo c == 1#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e; rw [e]; rfl
  · intro e; rw [h, e]; rfl

theorem eta (p : DF) : (⟨p.hi, p.lo⟩ : DF) = p := rfl
theorem minus_zero : fneg 0x00000000#32 = 0x80000000#32 := rfl
theorem minus_half : fneg 0x3f000000#32 = 0xbf000000#32 := rfl

/-- `-2^(-k)` in one subtraction. -/
theorem minus_power (k : W) : 0xbf800000#32 - k <<< 23 = fneg ((127#32 - k) <<< 23) := by
  have e : (127#32 - k) <<< 23 = 0x3f800000#32 - k <<< 23 := by
    apply BitVec.eq_of_toNat_eq
    have l := k.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show (2^32 - k.toNat + 127) % 2^32 * 2^23 % 2^32 =
      (2^32 - k.toNat * 2^23 % 2^32 + 0x3f800000) % 2^32
    omega
  rw [e, show (0xbf800000#32 : W) = 0x3f800000#32 + 0x80000000#32 by decide]
  show _ = (0x3f800000#32 - k <<< 23) ^^^ 0x80000000#32
  generalize k <<< 23 = a
  have f : ∀ b : W, b ^^^ 0x80000000#32 = b + 0x80000000#32 := fun b => by
    apply BitVec.eq_of_toNat_eq
    have l := b.isLt
    have m : (b.toNat ^^^ 2^31) % 2^31 = b.toNat % 2^31 := by
      rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
    have d : (b.toNat ^^^ 2^31) / 2^31 = (b.toNat / 2^31) ^^^ 1 := by
      rw [Nat.xor_div_two_pow]
    rw [BitVec.toNat_xor, BitVec.toNat_add]
    show b.toNat ^^^ 2^31 = (b.toNat + 2^31) % 2^32
    have c : b.toNat / 2^31 = 0 ∨ b.toNat / 2^31 = 1 := by omega
    rcases c with c | c
    · rw [c] at d; change _ = 1 at d; omega
    · rw [c] at d; change _ = 0 at d; omega
  rw [f, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm 0x80000000#32, ← BitVec.add_assoc]

end AsIf.Machine.Math32.Lambert
