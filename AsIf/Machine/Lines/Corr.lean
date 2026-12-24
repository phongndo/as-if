import AsIf.Machine.Lines.Columns
import AsIf.Optimizations.SharedCorr
import AsIf.Optimizations.SharedCorrWords

/-!
The loops of the shared correlation as contracts of machine code.

The operations are those of the machine on doubles, and `SharedCorr` says what they compute. The
outputs are up to which NaN: a word is the one of the model, or both are NaN.
-/

namespace AsIf.Machine.Lines.Corr

open AsIf.Math64 AsIf.Optimizations Sym

/-- The operations of the code. `inv` is what it reads or gets for `1 / n`. -/
def ops (inv : Nat → W64) : SharedCorr.Ops W64 := ⟨dadd, dsub, dmul, inv, 0#64⟩

/-! ## One row of the columns -/

namespace Columns

/-- The means, the sums of squares, and the two distances from the mean. -/
def place (mean ssq d e : W64) : Nat → Nat
  | 0 => mean.toNat
  | 1 => ssq.toNat
  | 2 => d.toNat
  | _ => e.toNat

/-- What one row makes of a column with the number `x`, the mean `m` and the sum `s`. -/
def next (rec x m s : W64) : Nat → W64
  | 0 => dadd m (dmul rec (dsub x m))
  | 1 => dadd s (dmul (dsub x (dadd m (dmul rec (dsub x m)))) (dsub x m))
  | 2 => dsub x m
  | _ => dsub x (dadd m (dmul rec (dsub x m)))

/-- `K` numbers of the row at `v`, and four arrays that do not meet it or each other. -/
def pre : List W64 → Heap → Prop
  | [v, _, mean, ssq, d, e, n], h => n.toNat < 2^63 ∧ h.Array 8 v.toNat n.toNat false ∧
      Places h 4 n.toNat (place mean ssq d e) ∧
      ∀ c < 4, Apart v.toNat (8*n.toNat) (place mean ssq d e c) (8*n.toNat)
  | _, _ => False

def new (h : Heap) (v rec mean ssq : W64) (c i : Nat) : W64 :=
  next rec (view h v.toNat (i : Nat)) (view h mean.toNat (i : Nat)) (view h ssq.toNat (i : Nat)) c

def old (h : Heap) (mean ssq d e : W64) (c i : Nat) : W64 :=
  view h (place mean ssq d e c) (i : Nat)

/-- The four arrays when the columns below `b` are done. -/
def Stage (h : Heap) (v rec mean ssq d e n : W64) (b : Nat) (K : Heap) : Prop :=
  Cols h 4 n.toNat (place mean ssq d e) (fun _ => .d)
    (stage (new h v rec mean ssq) (old h mean ssq d e) b) K

/-- The four arrays have what `next` makes of the numbers that were there at the start. -/
def post : List W64 → Heap → List W64 → Heap → Prop
  | [v, rec, mean, ssq, d, e, n], h, vs, K => vs = [] ∧
      Cols h 4 n.toNat (place mean ssq d e) (fun _ => .d) (new h v rec mean ssq) K
  | _, _, _, _ => False

def callee (c : Call) : HCallee := ⟨{ c with heap := true }, pre, post⟩

/-- **One row of the shared columns.** If a column has the mean and the sum of squares of its first
`n` numbers, the code makes those of the first `n+1`, and the two distances for the products of
pairs. -/
theorem next_eq (inv : Nat → W64) (x : Nat → W64) (n : Nat) :
    let o := ops inv
    let y := next (inv (n+1)) (x n) (SharedCorr.mean o x n)
      (SharedCorr.cross o (SharedCorr.late o x) (SharedCorr.early o x) n)
    y 0 = SharedCorr.mean o x (n+1) ∧
      y 1 = SharedCorr.cross o (SharedCorr.late o x) (SharedCorr.early o x) (n+1) ∧
      y 2 = SharedCorr.early o x n ∧ y 3 = SharedCorr.late o x n := ⟨rfl, rfl, rfl, rfl⟩

end Columns

/-! ## The products of a block of rows -/

namespace Cross

/-- The word at `p` in row `r`. -/
def far (p step : W64) (r : Nat) : W64 := p + BitVec.ofNat 64 (8*(r*step.toNat))

/-- The sums after `r` rows: `w` has the weight of each row, and `m` its numbers. -/
def row (h : Heap) (c m w step : W64) (r : Nat) : LineBatch.Mem W64 := fun y =>
  SharedCorr.crossFrom (ops fun _ => 0#64) (fun k => view h w.toNat (k*step.toNat : Nat))
    (fun k => view h m.toNat ((k*step.toNat : Nat) + y)) (view h c.toNat y) 0 r

/-- The next row. -/
theorem row_next {h : Heap} {c m w step : W64} {r : Nat} {y : Int} :
    row h c m w step (r+1) y = Bi.dadd.eval (row h c m w step r y)
      (Bi.dmul.eval (view h w.toNat (r*step.toNat : Nat))
        (view h m.toNat ((r*step.toNat : Nat) + y))) := by
  unfold row
  rw [SharedCorr.crossFrom, Nat.zero_add]; rfl

/-- `n` sums at `c`. The rows of `n` numbers start at `m`, and those of the weights at `w`, with
`step` words from one row to the next. -/
def pre : List W64 → Heap → Prop
  | [c, m, w, step, rows, n], h => n.toNat < 2^63 ∧ rows.toNat + 4 < 2^63 ∧
      h.Array 8 c.toNat n.toNat true ∧ ∀ r < rows.toNat,
        (h.Array 8 (m.toNat + 8*(r*step.toNat)) n.toNat false ∧
          Apart (m.toNat + 8*(r*step.toNat)) (8*n.toNat) c.toNat (8*n.toNat)) ∧
        h.Array 8 (w.toNat + 8*(r*step.toNat)) 1 false ∧
          Apart (w.toNat + 8*(r*step.toNat)) (8*1) c.toNat (8*n.toNat)
  | _, _ => False

/-- The sums have all rows, in the order of the rows, and nothing else has changed. -/
def post : List W64 → Heap → List W64 → Heap → Prop
  | [c, m, w, step, rows, n], h, vs, K => vs = [] ∧
      Out h c.toNat n.toNat (row h c m w step rows.toNat) K
  | _, _, _, _ => False

def callee (c : Call) : HCallee := ⟨{ c with heap := true }, pre, post⟩

/-- **A block of rows.** If the sums at `c` are those of `SharedCorr.cross` for the first `a` rows,
and the block has the next ones, the code makes the sums for `a + b` rows. -/
theorem row_eq {h : Heap} {c m w step : W64} {y : Int} (inv : Nat → W64) (u v : Nat → W64)
    (a b : Nat) (hc : view h c.toNat y = SharedCorr.cross (ops inv) u v a)
    (hu : ∀ k < b, view h w.toNat (k*step.toNat : Nat) = u (a+k))
    (hv : ∀ k < b, view h m.toNat ((k*step.toNat : Nat) + y) = v (a+k)) :
    row h c m w step b y = SharedCorr.cross (ops inv) u v (a+b) := by
  induction b with
  | zero => exact hc
  | succ b ih =>
    rw [row_next, ih (fun k lt => hu k (by omega)) (fun k lt => hv k (by omega)),
      hu b (by omega), hv b (by omega)]
    rfl

/-- The first `y` sums have the new rows, and the others the old ones. -/
def mix (y : Nat) (a b : LineBatch.Mem W64) : LineBatch.Mem W64 := fun i =>
  cond (decide (i < y)) (a i) (b i)

variable {h K : Heap} {p N : Nat} {a b : LineBatch.Mem W64}

theorem mix_at {y : Nat} : mix y a b y = b y := by
  unfold mix; rw [decide_eq_false (by omega)]; rfl

theorem mix_start (o : Out h p N b K) : Out h p N (mix 0 a b) K :=
  o.congr fun i _ => by unfold mix; rw [decide_eq_false (by omega)]; rfl

theorem mix_done (o : Out h p N (mix N a b) K) : Out h p N a K :=
  o.congr fun i _ => by unfold mix; rw [decide_eq_true (by omega)]; rfl

theorem mix_next {y : Nat} (o : Out h p N (LineBatch.set (mix y a b) y (a y)) K) :
    Out h p N (mix (y+1) a b) K := by
  refine o.congr fun i _ => ?_
  by_cases c : i = y
  · subst c
    rw [LineBatch.set_same]
    unfold mix; rw [decide_eq_true (by omega)]; rfl
  · rw [LineBatch.set_other (by omega)]
    unfold mix
    rw [show (decide ((i : Int) < (y+1 : Nat))) = decide ((i : Int) < y) from by
      rw [decide_eq_decide]; omega]

/-! ### Addresses -/

variable {q r step : W64} {k : Nat}

theorem far_zero : far q step 0 = q := by
  unfold far; rw [Nat.zero_mul]; exact BitVec.add_zero q

theorem far_at (lt : q.toNat + 8*(k*step.toNat) < 2^64) :
    (far q step k).toNat = q.toNat + 8*(k*step.toNat) := by
  unfold far
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt lt]

/-- `j` rows on. -/
theorem far_on {d : W64} (j : Nat) (e : d = BitVec.ofNat 64 (8*j) * step) :
    Bi.add.eval (far q step k) d = far q step (k+j) := by
  subst e
  show q + _ + _ = q + _
  rw [BitVec.add_assoc]
  refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, ← Nat.add_mod, Nat.add_mul, Nat.mul_add, Nat.mul_assoc 8 j]

/-- A row by its number. -/
theorem far_mul (e : r.toNat = k) :
    Bi.add.eval q (Bi.shl.eval (Bi.mul.eval r step) 3#64) = far q step k := by
  subst e
  show q + (r * step) <<< (3#64 % 64#64 : W64) = q + _
  refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
  rw [show (3#64 % 64#64 : W64) = 3#64 from rfl, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    show (3#64 : W64).toNat = 3 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm _ (2^3)]

/-- The address of the word at `q` in row `k`. -/
theorem word_at (e : r.toNat = k) (lt : q.toNat + 8*(k*step.toNat) < 2^64) :
    (Bi.add.eval q (Bi.shl.eval (Bi.mul.eval r step) 3#64)).toNat = q.toNat + 8*(k*step.toNat) := by
  rw [far_mul e, far_at lt]

/-- The place `y` of a row, `j` rows on. -/
theorem row_at {a d : W64} {y : Nat} (j : Nat) (ha : a.toNat = q.toNat + 8*(k*step.toNat) + 8*y)
    (e : d = BitVec.ofNat 64 (8*j) * step)
    (lt : q.toNat + 8*((k+j)*step.toNat) + 8*y < 2^64) :
    (Bi.add.eval a d).toNat = q.toNat + 8*((k+j)*step.toNat) + 8*y := by
  show (a + d).toNat = _
  rw [BitVec.toNat_add, ha, e, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod,
    Nat.add_mod_mod, Nat.mul_assoc 8 j]
  rw [Nat.add_mul, Nat.mul_add] at lt ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem steps_one : Bi.shl.eval step 3#64 = BitVec.ofNat 64 (8*1) * step := by
  show step <<< (3#64 % 64#64 : W64) = _
  refine BitVec.eq_of_toNat_eq ?_
  rw [show (3#64 % 64#64 : W64) = 3#64 from rfl, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    show (3#64 : W64).toNat = 3 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem steps_two : Bi.shl.eval step 4#64 = BitVec.ofNat 64 (8*2) * step := by
  show step <<< (4#64 % 64#64 : W64) = _
  refine BitVec.eq_of_toNat_eq ?_
  rw [show (4#64 % 64#64 : W64) = 4#64 from rfl, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    show (4#64 : W64).toNat = 4 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem steps_four : Bi.shl.eval step 5#64 = BitVec.ofNat 64 (8*4) * step := by
  show step <<< (5#64 % 64#64 : W64) = _
  refine BitVec.eq_of_toNat_eq ?_
  rw [show (5#64 % 64#64 : W64) = 5#64 from rfl, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    show (5#64 : W64).toNat = 5 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem steps_three : Bi.shl.eval (Bi.add.eval step (Bi.shl.eval step 1#64)) 3#64 =
    BitVec.ofNat 64 (8*3) * step := by
  show (step + step <<< (1#64 % 64#64 : W64)) <<< (3#64 % 64#64 : W64) = _
  refine BitVec.eq_of_toNat_eq ?_
  rw [show (3#64 % 64#64 : W64) = 3#64 from rfl, show (1#64 % 64#64 : W64) = 1#64 from rfl,
    BitVec.shiftLeft_eq', BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, show (3#64 : W64).toNat = 3 from rfl,
    show (1#64 : W64).toNat = 1 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- `orr` of a multiple of 4 with a number below 4 is the sum. -/
theorem or_low {j : Nat} (h : r.toNat % 4 = 0) (lt : j < 4) :
    (Bi.or.eval r (BitVec.ofNat 64 j)).toNat = r.toNat + j := by
  show (r ||| BitVec.ofNat 64 j).toNat = _
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega)]
  obtain ⟨t, ht⟩ : ∃ t, r.toNat = 4*t := ⟨r.toNat/4, by omega⟩
  rw [ht]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 2) lt t).symm

/-! ### Tests -/

theorem not_zero (v : W64) : (Bi.eq.eval v 0#64 == 0#64) = !(v == 0#64) := by
  show (bit64 (v == 0#64) == 0#64) = _
  cases v == 0#64 <;> rfl

/-- `cmp x, 4` and `b.ge`. -/
theorem arm_four {x : W64} (hx : x.toNat < 2^63) :
    (Bi.eq.eval (Bi.shr.eval (x + 18446744073709551612#64) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x 4#64) (Bi.xor.eval x (x + 18446744073709551612#64))) 63#64) == 0#64) =
      decide (x.toNat < 4) := by
  have e : x + 18446744073709551612#64 = Bi.sub.eval x 4#64 := by
    show _ = x - 4#64
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [e, arm_lt hx (by decide)]; rfl

/-- `cmp x, k` and `b.gt`, for two numbers below `2^63`. -/
theorem arm_over {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.and.eval (Bi.eq.eval (Bi.eq.eval x k) 0#64)
      (Bi.eq.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64)
      (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64))
      == 0#64) = decide (x.toNat ≤ k.toNat) := by
  have e := arm_gt (x := x) (k := k)
  rw [not_zero, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)] at e
  rw [← Bool.not_not (_ == _), e, ← decide_not, decide_eq_decide]
  omega

/-- `cmp n, 1`, `ccmp r, m, 0, ge` and `b.ge`. -/
theorem arm_tail {n r m : W64} (hn : n.toNat < 2^63) (hr : r.toNat < 2^63) (hm : m.toNat < 2^63) :
    let c := Bi.eq.eval (Bi.shr.eval (n + 18446744073709551615#64) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval n 1#64) (Bi.xor.eval n (n + 18446744073709551615#64))) 63#64)
    (Bi.eq.eval (Tr.sel.eval c (Bi.shr.eval (Bi.sub.eval r m) 63#64) 0#64) (Tr.sel.eval c
      (Bi.shr.eval (Bi.and.eval (Bi.xor.eval r m) (Bi.xor.eval r (Bi.sub.eval r m))) 63#64) 0#64)
      == 0#64) = decide (1 ≤ n.toNat ∧ r.toNat < m.toNat) := by
  intro c
  have a := arm_one hn
  have b := arm_lt hr hm
  rw [not_zero] at a
  change (!(c == 0#64)) = _ at a
  show (Bi.eq.eval (cond (c == 0#64) _ _) (cond (c == 0#64) _ _) == 0#64) = _
  cases e : c == 0#64
  · rw [e] at a
    have a := of_decide_eq_true a.symm
    refine Eq.trans b (decide_eq_decide.2 ?_)
    omega
  · rw [e] at a
    have a := of_decide_eq_false a.symm
    rw [decide_eq_false (by omega)]
    rfl

/-- `cmp x, 4` and `jge`. -/
theorem x86_four {x : W64} (hx : x.toNat < 2^63) :
    (Bi.xor.eval (Bi.xor.eval (Bi.shr.eval (x + 18446744073709551612#64) 63#64) (Bi.shr.eval
      (Bi.and.eval (Bi.xor.eval x 4#64) (Bi.xor.eval x (x + 18446744073709551612#64))) 63#64)) 1#64
      == 0#64) = decide (x.toNat < 4) := by
  have e : x + 18446744073709551612#64 = Bi.sub.eval x 4#64 := by
    show _ = x - 4#64
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [e, x86_lt hx (by decide)]; rfl

/-- `cmp x, k` and `jg`, for two numbers below `2^63`. -/
theorem x86_over {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.xor.eval (Bi.or.eval (Bi.eq.eval x k) (Bi.xor.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64)
      (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64))) 1#64
      == 0#64) = decide (x.toNat ≤ k.toNat) := by
  have e : Bi.xor.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64) = bit64 (BitVec.slt x k) := by
    show (x - k) >>> 63 ^^^ ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63 = _
    rw [sub_over, top64, ← slt_x86 x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e, slt_nat hx hk]
  show ((bit64 (x == k) ||| bit64 (decide (x.toNat < k.toNat))) ^^^ 1#64 == 0#64) = _
  by_cases c : x = k
  · subst c
    rw [beq_self_eq_true, decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.le_refl _)]; rfl
  · have d : x.toNat ≠ k.toNat := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.2 c]
    by_cases l : x.toNat < k.toNat
    · rw [decide_eq_true l, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false l, decide_eq_false (by omega)]; rfl

/-- `setcc` puts a word below 256 in the low byte of a register, and `movzx` or a test reads it. -/
theorem low8 (x : W64) {b : W64} (h : b.toNat < 256) :
    (Un.zext 8).eval (Bi.or.eval (Bi.and.eval x 0xffffffffffffff00#64) b) = b := by
  show ((x &&& 0xffffffffffffff00#64 ||| b).setWidth 8).setWidth 64 = b
  rw [BitVec.setWidth_or, BitVec.setWidth_and,
    show (0xffffffffffffff00#64 : W64).setWidth 8 = 0#8 by decide, BitVec.and_zero,
    BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- `cmp r, k` with `setge`, `test n, n` with `setle`, and the `or` of the two bytes with `jne`. -/
theorem x86_tail {x y r k n : W64} (hn : n.toNat < 2^63) (hr : r.toNat < 2^63)
    (hk : k.toNat < 2^63) :
    (Bi.xor.eval (Bi.eq.eval (Bi.or.eval
      ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval x 0xffffffffffffff00#64)
        (Bi.or.eval (Bi.eq.eval n 0#64) (Bi.shr.eval n 63#64))))
      ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval y 0xffffffffffffff00#64)
        (Bi.xor.eval (Bi.xor.eval (Bi.shr.eval (Bi.sub.eval r k) 63#64) (Bi.shr.eval (Bi.and.eval
          (Bi.xor.eval r k) (Bi.xor.eval r (Bi.sub.eval r k))) 63#64)) 1#64)))) 0#64) 1#64 == 0#64)
      = decide (1 ≤ n.toNat ∧ r.toNat < k.toNat) := by
  have e1 : Bi.or.eval (Bi.eq.eval n 0#64) (Bi.shr.eval n 63#64) = bit64
    (!decide (1 ≤ n.toNat)) := by
    have g : ¬ n.toNat < (0#64 : W64).toNat := Nat.not_lt_zero _
    show (bit64 (n == 0#64) ||| n >>> 63) = _
    rw [top64, slt_nat hn (by decide), decide_eq_false g]
    by_cases c : n = 0#64
    · subst c; rfl
    · rw [beq_eq_false_iff_ne.2 c, decide_eq_true (Nat.one_le_iff_ne_zero.2 fun e =>
        c (BitVec.eq_of_toNat_eq e))]
      rfl
  have e2 : Bi.xor.eval (Bi.xor.eval (Bi.shr.eval (Bi.sub.eval r k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval r k) (Bi.xor.eval r (Bi.sub.eval r k))) 63#64)) 1#64 =
      bit64 (!decide (r.toNat < k.toNat)) := by
    have e : Bi.xor.eval (Bi.shr.eval (Bi.sub.eval r k) 63#64) (Bi.shr.eval (Bi.and.eval
        (Bi.xor.eval r k) (Bi.xor.eval r (Bi.sub.eval r k))) 63#64) = bit64 (BitVec.slt r k) := by
      show (r - k) >>> 63 ^^^ ((r ^^^ k) &&& (r ^^^ (r - k))) >>> 63 = _
      rw [sub_over, top64, ← slt_x86 r k _ rfl]
      cases BitVec.slt (r - k) 0#64 <;> cases subOver r k (r - k) <;> rfl
    rw [e, slt_nat hr hk]
    cases decide (r.toNat < k.toNat) <;> rfl
  have b (c : Bool) : (bit64 c).toNat < 256 := by cases c <;> decide
  rw [e1, e2, low8 x (b _), low8 y (b _), Bool.decide_and]
  cases decide (1 ≤ n.toNat) <;> cases decide (r.toNat < k.toNat) <;> rfl

/-! ### Between the loops -/

/-- The sums have `r` rows. -/
def Rows (h : Heap) (c m w step rows n : W64) (r : Nat) (K : Heap) : Prop :=
  r ≤ rows.toNat ∧ Out h c.toNat n.toNat (row h c m w step r) K

/-- The first `y` sums have `r + k` rows, and the others have `r`. -/
def Part (h : Heap) (c m w step rows n : W64) (r k y : Nat) (K : Heap) : Prop :=
  r + k ≤ rows.toNat ∧ y < n.toNat ∧
    Out h c.toNat n.toNat (mix y (row h c m w step (r+k)) (row h c m w step r)) K

/-- With no columns the sums have any number of rows. -/
theorem Rows.none {h K : Heap} {c m w step rows n : W64} {r r' : Nat}
    (o : Rows h c m w step rows n r K) (z : n.toNat = 0) (le : r' ≤ rows.toNat) :
    Rows h c m w step rows n r' K := ⟨le, o.2.congr fun i li => by omega⟩

theorem Rows.part {h K : Heap} {c m w step rows n : W64} {r k : Nat}
    (o : Rows h c m w step rows n r K) (z : 1 ≤ n.toNat) (le : r + k ≤ rows.toNat) :
    Part h c m w step rows n r k 0 K := ⟨le, z, mix_start o.2⟩

/-- What is left to do: `t` rows count `n + 10` each. -/
def much (n rows : W64) (r e : Nat) : Nat := (n.toNat + 10) * (rows.toNat - r) + e

theorem much_lt {n rows : W64} {r r' e e' : Nat} (le : r + r' ≤ rows.toNat)
    (lt : e < (n.toNat + 10) * r' + e') : much n rows (r + r') e < much n rows r e' := by
  unfold much
  have s : rows.toNat - r = (rows.toNat - (r + r')) + r' := by omega
  rw [s, Nat.mul_add]
  omega

section
variable {X : HCtx} {Q : Post} {ρ : Defs} {a : Val} {k : Prog} {n : Nat} {f : LineBatch.Mem W64}

/-- A load of the place `i` of the output, where `v` is. -/
theorem load_own (o : Out h p n f K) (ar : h.Array 8 p n true) (i : Nat) {j : Nat} {v : W64}
    (e : (a.eval X.base ρ).toNat = p + 8*i) (lt : i < n) (at_ : f i = v)
    (next : ∀ u, Like u v → k.wpH X Q K (ρ.set j u)) : (Prog.peek j 8 a k).wpH X Q K ρ := by
  have l := Out.back o ar e lt
  exact Prog.peek_at _ rfl l.1 fun u hu => next u (hu ▸ at_ ▸ l.2)

end

end Cross

/-! ## Several pairs side by side -/

namespace Lanes

/-- What the struct has: the numbers of one column and whether they are there, the panel of the
other columns with a number, 1.0 or 0.0, and 1 or 0 for each, the words from one row to the next,
the table of `1 / k`, and the numbers of rows and columns. -/
structure Args where
  x : W64
  xone : W64
  vy : W64
  ok : W64
  one : W64
  step : W64
  table : W64
  rows : W64
  n : W64

def args (h : Heap) (a : W64) : Args :=
  ⟨view h a.toNat (0 : Nat), view h a.toNat (1 : Nat), view h a.toNat (2 : Nat),
    view h a.toNat (3 : Nat), view h a.toNat (4 : Nat), view h a.toNat (5 : Nat),
    view h a.toNat (6 : Nat), view h a.toNat (7 : Nat), view h a.toNat (8 : Nat)⟩

/-- The means, the sums of squares and the sums of products are 32 words apart, and the counts have
an array of their own. -/
def place (state count : W64) (c : Nat) : Nat :=
  cond (Nat.blt c 5) (state.toNat + 256*c) count.toNat

def tag (c : Nat) : Tag := cond (Nat.blt c 5) .d .word

/-- One row of a lane: `s` has the five sums and then the count. -/
def next (x y ok rec k : W64) (s : Nat → W64) : Nat → W64
  | 0 => Bi.dadd.eval (s 0) (Bi.dmul.eval rec (Bi.dmul.eval (Bi.dsub.eval x (s 0)) ok))
  | 1 => Bi.dadd.eval (s 1) (Bi.dmul.eval rec (Bi.dmul.eval (Bi.dsub.eval y (s 1)) ok))
  | 2 => Bi.dadd.eval (s 2) (Bi.dmul.eval (Bi.dsub.eval x (Bi.dadd.eval (s 0) (Bi.dmul.eval rec
      (Bi.dmul.eval (Bi.dsub.eval x (s 0)) ok)))) (Bi.dmul.eval (Bi.dsub.eval x (s 0)) ok))
  | 3 => Bi.dadd.eval (s 3) (Bi.dmul.eval (Bi.dsub.eval y (Bi.dadd.eval (s 1) (Bi.dmul.eval rec
      (Bi.dmul.eval (Bi.dsub.eval y (s 1)) ok)))) (Bi.dmul.eval (Bi.dsub.eval y (s 1)) ok))
  | 4 => Bi.dadd.eval (s 4) (Bi.dmul.eval (Bi.dsub.eval x (Bi.dadd.eval (s 0) (Bi.dmul.eval rec
      (Bi.dmul.eval (Bi.dsub.eval x (s 0)) ok)))) (Bi.dmul.eval (Bi.dsub.eval y (s 1)) ok))
  | _ => k

/-- The words of lane `y` after `i` rows. A row in which the one column misses changes nothing. -/
def lane (h : Heap) (l : Args) (state count : W64) (y : Nat) : Nat → Nat → W64
  | 0 => fun c => view h (place state count c) (y : Nat)
  | i+1 => cond (view h l.xone.toNat (i*l.step.toNat : Nat) == 0#64) (lane h l state count y i)
      (next (view h l.x.toNat (i*l.step.toNat : Nat)) (view h l.vy.toNat (i*l.step.toNat + y : Nat))
        (view h l.ok.toNat (i*l.step.toNat + y : Nat))
        (view h l.table.toNat ((lane h l state count y i 5 +
          view h l.one.toNat (i*l.step.toNat + y : Nat)).toNat : Nat))
        (lane h l state count y i 5 + view h l.one.toNat (i*l.step.toNat + y : Nat))
        (lane h l state count y i))

/-- An array that the function reads. -/
def Reads (h : Heap) (state count n : W64) (q M : Nat) : Prop :=
  h.Array 8 q M false ∧ ∀ c < 6, Apart q (8*M) (place state count c) (8*n.toNat)

/-- At most 32 lanes. All counts are places of the table of `1 / k`. -/
structure Good (h : Heap) (a state count : W64) (l : Args) : Prop where
  args : l = args h a
  fields : h.Array 8 a.toNat 9 false
  small : l.n.toNat ≤ 32
  rows : l.rows.toNat < 2^63
  out : Places h 6 l.n.toNat (place state count)
  xone : ∀ i < l.rows.toNat, Reads h state count l.n (l.xone.toNat + 8*(i*l.step.toNat)) 1
  x : ∀ i < l.rows.toNat, Reads h state count l.n (l.x.toNat + 8*(i*l.step.toNat)) 1
  vy : ∀ i < l.rows.toNat, Reads h state count l.n (l.vy.toNat + 8*(i*l.step.toNat)) l.n.toNat
  ok : ∀ i < l.rows.toNat, Reads h state count l.n (l.ok.toNat + 8*(i*l.step.toNat)) l.n.toNat
  one : ∀ i < l.rows.toNat, Reads h state count l.n (l.one.toNat + 8*(i*l.step.toNat)) l.n.toNat
  table : ∃ R, Reads h state count l.n l.table.toNat R ∧
    ∀ i < l.rows.toNat, ∀ y < l.n.toNat, (lane h l state count y (i+1) 5).toNat < R

def pre : List W64 → Heap → Prop
  | [a, state, count], h => ∃ l, Good h a state count l
  | _, _ => False

/-- Each lane has all rows, in place, and nothing else has changed. -/
def post : List W64 → Heap → List W64 → Heap → Prop
  | [a, state, count], h, vs, K => vs = [] ∧ Cols h 6 (args h a).n.toNat (place state count) tag
      (fun c y => lane h (args h a) state count y (args h a).rows.toNat c) K
  | _, _, _, _ => False

def callee (c : Call) : HCallee := ⟨{ c with heap := true }, pre, post⟩

/-- The lanes have `i` rows. -/
def Rows (h : Heap) (l : Args) (state count : W64) (i : Nat) (K : Heap) : Prop :=
  Cols h 6 l.n.toNat (place state count) tag (fun c y => lane h l state count y i c) K

/-- The lanes below `y` have the row `i` too. -/
def Cells (h : Heap) (l : Args) (state count : W64) (i y : Nat) (K : Heap) : Prop :=
  Cols h 6 l.n.toNat (place state count) tag (stage (fun c y => lane h l state count y (i+1) c)
    (fun c y => lane h l state count y i c) y) K

variable {h K : Heap} {l : Args} {state count : W64} {i : Nat}

theorem lane_skip {y : Nat} (z : view h l.xone.toNat (i*l.step.toNat : Nat) = 0#64) :
    lane h l state count y (i+1) = lane h l state count y i := by
  rw [lane, z]; rfl

theorem lane_next {y : Nat} (z : view h l.xone.toNat (i*l.step.toNat : Nat) ≠ 0#64) :
    lane h l state count y (i+1) = next (view h l.x.toNat (i*l.step.toNat : Nat))
        (view h l.vy.toNat (i*l.step.toNat + y : Nat))
        (view h l.ok.toNat (i*l.step.toNat + y : Nat))
        (view h l.table.toNat ((lane h l state count y i 5 +
          view h l.one.toNat (i*l.step.toNat + y : Nat)).toNat : Nat))
        (lane h l state count y i 5 + view h l.one.toNat (i*l.step.toNat + y : Nat))
        (lane h l state count y i) := by
  rw [lane, beq_eq_false_iff_ne.2 z]; rfl

theorem Rows.skip (o : Rows h l state count i K)
    (z : view h l.xone.toNat (i*l.step.toNat : Nat) = 0#64) : Rows h l state count (i+1) K :=
  Cols.congr o fun c _ _ _ => (congrFun (lane_skip z) c).symm

theorem Rows.none (o : Rows h l state count i K) (z : l.n.toNat = 0) :
    Rows h l state count (i+1) K := Cols.congr o fun c _ y ly => by omega

/-- The five sums of a lane as a state of `SharedCorr`. -/
def pair (s : Nat → W64) : SharedCorr.Pair W64 := ⟨s 0, s 1, s 2, s 3, s 4⟩

/-- **One row is `SharedCorr.laneStep`.** -/
theorem next_eq (inv : Nat → W64) (x y ok k : W64) (s : Nat → W64) :
    pair (next x y ok (inv k.toNat) k s) = SharedCorr.laneStep (ops inv) k.toNat (pair s) x y ok ∧
      next x y ok (inv k.toNat) k s 5 = k := ⟨rfl, rfl⟩

/-! ### Block after block

`corr_masked` cuts the rows into blocks and calls the code for each of them. `codeLane` is the loop
over all rows. The memory has its state up to which NaN, and the next block starts from there. -/

open SharedCorrWords (codeLane)

/-- A lane counts at most one for each row. -/
theorem codeLane_le {α : Type} (o : SharedCorr.Ops α) (one : α) (mx my : Nat → Bool)
    (x y : Nat → α) :
    ∀ n, (codeLane o one mx my x y n).1 ≤ n
  | 0 => Nat.le_refl 0
  | n+1 => by
    have := codeLane_le o one mx my x y n
    unfold codeLane
    cases mx n <;> cases my n <;> simp <;> omega

/-- The block has the `b` rows from row `a` on, as `corr_masked` writes them for lane `y`: `vy` has
0 for a missing number, `ok` is the word `unit` or 0, and `one` is 1 or 0. Nothing is said about
the number of `x` in a row where it misses. -/
structure Block (h : Heap) (l : Args) (y : Nat) (unit : W64) (mx my : Nat → Bool) (u v : Nat → W64)
    (a b : Nat) : Prop where
  xone : ∀ k < b, (view h l.xone.toNat (k*l.step.toNat : Nat) == 0#64) = !mx (a+k)
  x : ∀ k < b, mx (a+k) = true → view h l.x.toNat (k*l.step.toNat : Nat) = u (a+k)
  vy : ∀ k < b, view h l.vy.toNat (k*l.step.toNat + y : Nat) = if my (a+k) then v (a+k) else 0#64
  ok : ∀ k < b, view h l.ok.toNat (k*l.step.toNat + y : Nat) = if my (a+k) then unit else 0#64
  one : ∀ k < b, view h l.one.toNat (k*l.step.toNat + y : Nat) = if my (a+k) then 1#64 else 0#64

/-- A relation that `laneStep` keeps holds after the block if it holds before. -/
theorem lane_rel {R : SharedCorr.Pair W64 → SharedCorr.Pair W64 → Prop} {h : Heap} {l : Args}
    {state count : W64} {y : Nat} {inv : Nat → W64} {unit : W64} {mx my : Nat → Bool}
    {u v : Nat → W64} {a : Nat} (keep : ∀ k s t x z ok, R s t →
      R (SharedCorr.laneStep (ops inv) k s x z ok) (SharedCorr.laneStep (ops inv) k t x z ok))
    (first : R (pair (lane h l state count y 0)) (codeLane (ops inv) unit mx my u v a).2)
    (count0 : lane h l state count y 0 5 =
      BitVec.ofNat 64 (codeLane (ops inv) unit mx my u v a).1) :
    ∀ b, a + b < 2^64 → (∀ k ≤ a + b, view h l.table.toNat (k : Nat) = inv k) →
      Block h l y unit mx my u v a b →
      R (pair (lane h l state count y b)) (codeLane (ops inv) unit mx my u v (a+b)).2 ∧
        lane h l state count y b 5 = BitVec.ofNat 64 (codeLane (ops inv) unit mx my u v (a+b)).1
  | 0, _, _, _ => ⟨first, count0⟩
  | b+1, small, table, B => by
    obtain ⟨p, c⟩ := lane_rel keep first count0 b (by omega) (fun k le => table k (by omega))
      ⟨fun k lt => B.xone k (by omega), fun k lt => B.x k (by omega), fun k lt => B.vy k (by omega),
        fun k lt => B.ok k (by omega), fun k lt => B.one k (by omega)⟩
    have le := codeLane_le (ops inv) unit mx my u v (a+b)
    rw [← Nat.add_assoc, lane, codeLane, B.xone b (by omega)]
    cases ex : mx (a+b)
    · exact ⟨p, c⟩
    · have k : lane h l state count y b 5 + view h l.one.toNat (b*l.step.toNat + y : Nat) =
          BitVec.ofNat 64 (if my (a+b) then (codeLane (ops inv) unit mx my u v (a+b)).1 + 1
            else (codeLane (ops inv) unit mx my u v (a+b)).1) := by
        rw [c, B.one b (by omega)]
        cases my (a+b)
        · exact BitVec.add_zero _
        · exact (BitVec.ofNat_add _ 1).symm
      have t : (BitVec.ofNat 64 (if my (a+b) then (codeLane (ops inv) unit mx my u v (a+b)).1 + 1
            else (codeLane (ops inv) unit mx my u v (a+b)).1)).toNat =
          if my (a+b) then (codeLane (ops inv) unit mx my u v (a+b)).1 + 1
            else (codeLane (ops inv) unit mx my u v (a+b)).1 := by
        rw [BitVec.toNat_ofNat]; refine Nat.mod_eq_of_lt ?_; split <;> omega
      have r := table (if my (a+b) then (codeLane (ops inv) unit mx my u v (a+b)).1 + 1
            else (codeLane (ops inv) unit mx my u v (a+b)).1) (by split <;> omega)
      have e := next_eq inv (u (a+b)) (if my (a+b) then v (a+b) else 0#64)
        (if my (a+b) then unit else 0#64) (BitVec.ofNat 64 (if my (a+b) then
          (codeLane (ops inv) unit mx my u v (a+b)).1 + 1
            else (codeLane (ops inv) unit mx my u v (a+b)).1)) (lane h l state count y b)
      rw [k, t, r, B.x b (by omega) ex, B.vy b (by omega), B.ok b (by omega)]
      rw [t] at e
      exact ⟨e.1 ▸ keep _ _ _ _ _ _ p, e.2⟩

/-- Each of the five sums is the same double, or both are a NaN. -/
def Near (s t : SharedCorr.Pair W64) : Prop :=
  Tag.d.Same s.mx t.mx ∧ Tag.d.Same s.my t.my ∧ Tag.d.Same s.sx t.sx ∧ Tag.d.Same s.sy t.sy ∧
    Tag.d.Same s.c t.c

theorem Near.trans {r s t : SharedCorr.Pair W64} (p : Near r s) (q : Near s t) : Near r t :=
  ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.1.trans q.2.2.1, p.2.2.2.1.trans q.2.2.2.1,
    p.2.2.2.2.trans q.2.2.2.2⟩

/-- No result depends on which NaN an operand is. -/
theorem laneStep_near {s t : SharedCorr.Pair W64} (inv : Nat → W64) (k : Nat) (x y ok : W64)
    (h : Near s t) : SharedCorr.laneStep (ops inv) k s x y ok =
      SharedCorr.laneStep (ops inv) k t x y ok := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have number {a b : W64} (e : Tag.d.Same a b) : see a = see b := by
    rcases e with rfl | ⟨p, q⟩
    · rfl
    · rw [Math64.Exact.see_nan p, Math64.Exact.see_nan q]
  have sub {a b : W64} (z : W64) (e : Tag.d.Same a b) : dsub z a = dsub z b :=
    (dadd_see z ((see_neg a).trans ((congrArg _ (number e)).trans (see_neg b).symm))).2
  simp only [SharedCorr.laneStep, ops, sub _ h1, sub _ h2, (dadd_see _ (number h1)).1,
    (dadd_see _ (number h2)).1, (dadd_see _ (number h3)).1, (dadd_see _ (number h4)).1,
    (dadd_see _ (number h5)).1]

/-- What the memory has for lane `y`: the five sums, and at 5 the count. -/
def held (h : Heap) (state count : W64) (y : Nat) (c : Nat) : W64 :=
  view h (place state count c) (y : Nat)

section
variable {h K : Heap} {p state count : W64} {vs : List W64} {y : Nat} {inv : Nat → W64} {unit : W64}
  {mx my : Nat → Bool} {u v : Nat → W64} {a : Nat}

/-- **The code computes `codeLane`, block after block.** If the memory has state and count of
`codeLane` after `a` rows and the block has the next ones, it has them after all these rows when the
code returns. The doubles are up to which NaN, before and after. -/
theorem held_next (o : post [p, state, count] h vs K) (lt : y < (args h p).n.toNat)
    (small : a + (args h p).rows.toNat < 2^64)
    (table : ∀ k ≤ a + (args h p).rows.toNat, view h (args h p).table.toNat (k : Nat) = inv k)
    (B : Block h (args h p) y unit mx my u v a (args h p).rows.toNat)
    (first : Near (pair (held h state count y)) (codeLane (ops inv) unit mx my u v a).2)
    (count0 : held h state count y 5 = BitVec.ofNat 64 (codeLane (ops inv) unit mx my u v a).1) :
    Near (pair (held K state count y))
        (codeLane (ops inv) unit mx my u v (a + (args h p).rows.toNat)).2 ∧
      held K state count y 5 =
        BitVec.ofNat 64 (codeLane (ops inv) unit mx my u v (a + (args h p).rows.toNat)).1 := by
  obtain ⟨-, o⟩ := o
  generalize args h p = l at *
  have r := lane_rel (l := l) (R := Near) (fun k _ _ x z ok n => by
    rw [laneStep_near inv k x z ok n]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩) first count0 _ small table B
  have g c (lc : c < 6 := by decide) := o.same c lc y lt
  exact ⟨Near.trans (s := pair (lane h l state count y l.rows.toNat)) ⟨g 0, g 1, g 2, g 3, g 4⟩ r.1,
    (g 5).trans r.2⟩

/-- **A lane that ends finite has the words and the count of the loop over one pair**, whatever the
table has. The pair loop takes the rows in which both columns have a number. -/
theorem held_words {n : Nat}
    (e : Near (pair (held K state count y)) (codeLane (ops inv) SharedCorrWords.one mx my u v n).2)
    (c : held K state count y 5 =
      BitVec.ofNat 64 (codeLane (ops inv) SharedCorrWords.one mx my u v n).1)
    (f : SharedCorr.All Float64.finite (pair (held K state count y))) :
    pair (held K state count y) =
        (SharedCorr.runMasked (ops inv) u v (fun i => mx i && my i) n).2 ∧
      held K state count y 5 =
        BitVec.ofNat 64 (SharedCorr.runMasked (ops inv) u v (fun i => mx i && my i) n).1 := by
  have word {x v : W64} (e : Tag.d.Same x v) (f : Float64.finite x) : x = v := by
    rcases e with e | ⟨e, -⟩
    · exact e
    · have e : 0x7ff0000000000000 < x.toNat % 2^63 := of_decide_eq_true e
      have f : x.toNat % 2^63 < 0x7ff0000000000000 := f
      omega
  have s : pair (held K state count y) =
      (codeLane (ops inv) SharedCorrWords.one mx my u v n).2 := by
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨f1, f2, f3, f4, f5⟩ := f
    generalize (codeLane (ops inv) SharedCorrWords.one mx my u v n).2 = t at *
    cases t
    simp only at e1 e2 e3 e4 e5
    rw [← word e1 f1, ← word e2 f2, ← word e3 f3, ← word e4 f4, ← word e5 f5]
  have w : codeLane (ops inv) SharedCorrWords.one mx my u v n =
      SharedCorr.runMasked (ops inv) u v (fun i => mx i && my i) n :=
    SharedCorrWords.lane_words inv mx my u v n (s ▸ f)
  exact ⟨s.trans (congrArg Prod.snd w), c.trans (congrArg (fun q => BitVec.ofNat 64 q.1) w)⟩

end

end Lanes

end AsIf.Machine.Lines.Corr
