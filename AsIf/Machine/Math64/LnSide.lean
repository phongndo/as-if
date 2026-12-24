import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbBlocks
import AsIf.Math64.DefinedLnSide

/-!
The contracts of the functions of `kernels/math64/ln_side.h`, in the form of
`AsIf.Machine.Math64.LimbCalls`. The contract of `ln_side` itself is in
`AsIf.Machine.Math64.Shared`, because its callers see no memory.

`two_atanh`, `ln_ratio`, `ln_mantissa` and `ln_term` add to arrays of the caller. They allocate and
free other arrays, and in all they change only the arrays of the caller. `ln_try` gives the heap
back as it was.

The code computes with 64-bit sizes and reads a table, so each `pre` has the ranges in which the
source definition and the code agree. The theorems `NAME.defined` say that they imply the
conditions of C.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- `asif_m64_two_atanh(r, a, b, terms, n)`: add `2*atanh(a/b)` to `r`. With 2 limbs there is no
fraction and an array without limbs, which no caller asks for. -/
def TwoAtanh.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, _, b, terms, n] => h.Array 8 r.toNat n.toNat true ∧ 3 ≤ n.toNat ∧ n.toNat < 2^60 ∧
      terms.toNat < 2^62 ∧ b ≠ 0#64
  | _ => False

def TwoAtanh.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, a, b, terms, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_two_atanh (h.words 8 r.toNat n.toNat) a b terms.toNat n.toNat)
  | _ => False

/-- `asif_m64_ln_ratio(r, c, n)`: add `ln(c/32)` to `r`, or set the lowest 5 limbs to it if there
are 7 limbs. The table has the numbers for `c` from 32 to 64. -/
def LnRatio.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, c, n] => h.Array 8 r.toNat n.toNat true ∧ 7 ≤ n.toNat ∧ n.toNat < 2^55 ∧
      32 ≤ c.toNat ∧ c.toNat ≤ 64
  | _ => False

def LnRatio.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, c, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_ln_ratio (h.words 8 r.toNat n.toNat) c n.toNat)
  | _ => False

/-- `asif_m64_ln_mantissa(r, m, n)`: add `ln(m/2^57)` to `r`. -/
def LnMantissa.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, m, n] => h.Array 8 r.toNat n.toNat true ∧ 7 ≤ n.toNat ∧ n.toNat < 2^55 ∧ Mantissa m
  | _ => False

def LnMantissa.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, m, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_ln_mantissa (h.words 8 r.toNat n.toNat) m n.toNat)
  | _ => False

/-- `asif_m64_ln_term(pos, neg, v, c, d, s, minus, n)`: add `v*c*d/2^s` to `neg` if `minus` is not
0, and to `pos` else. The upper halves of `s` and `minus` are free. -/
def LnTerm.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [pos, neg, v, _, _, _, _, n] => h.Array 8 pos.toNat n.toNat true ∧
      h.Array 8 neg.toNat n.toNat true ∧ h.Array 8 v.toNat n.toNat false ∧
      Apart pos.toNat (8*n.toNat) neg.toNat (8*n.toNat) ∧ 0 < n.toNat
  | _ => False

/-- The two totals after the function. -/
def LnTerm.totals (h : Heap) (pos neg v c d s minus n : W64) : List W64 × List W64 :=
  asif_m64_ln_term (h.words 8 pos.toNat n.toNat) (h.words 8 neg.toNat n.toNat)
    (h.words 8 v.toNat n.toNat) c d (lo s) (lo minus) n.toNat

def LnTerm.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [pos, neg, v, c, d, s, minus, n] => vs = [] ∧
      h' = (h.fill 8 pos.toNat (LnTerm.totals h pos neg v c d s minus n).1).fill 8 neg.toNat
        (LnTerm.totals h pos neg v c d s minus n).2
  | _ => False

/-- `asif_m64_ln_try(minus, y, s, mb, eb, mz, ez, n)`. It needs nothing of the heap. -/
def LnTry.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, mb, _, mz, _, n] => 7 ≤ n.toNat ∧ n.toNat < 2^55 ∧ (mb = 0#64 ∨ Mantissa mb) ∧
      Mantissa mz
  | _ => False

def LnTry.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [minus, y, s, mb, eb, mz, ez, n] =>
      vs = [asif_m64_ln_try (lo minus) y (lo s) mb (lo eb) mz (lo ez) n.toNat] ∧ h' = h
  | _ => False

def TwoAtanh.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, TwoAtanh.pre, TwoAtanh.post⟩
def LnRatio.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, LnRatio.pre, LnRatio.post⟩
def LnMantissa.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, LnMantissa.pre, LnMantissa.post⟩
def LnTerm.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, LnTerm.pre, LnTerm.post⟩
def LnTry.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, LnTry.pre, LnTry.post⟩

/-! ## Calls in a proof about bytes -/

namespace LnSide

open Sym

section
variable {X : HCtx} {Q : Post} {l : Callees} {hs : HCallees} {g i : Nat} {a : List Val} {k : Prog}
  {K : Heap} {ρ : Defs} {d : HCallee}

/-- `Prog.heap0` with a lemma `t` that gives the precondition, and `S` from the postcondition. -/
theorem call0 {S : Heap → Prop} (e : X.specs = HeapCalls.specs l hs) (hd : hs.look g = some d)
    (args : List W64) (ha : a.map (·.eval X.base ρ) = args)
    (t : d.pre args K ∧ ∀ K', d.post args K [] K' → S K') (h : ∀ K', S K' → k.wpH X Q K' ρ) :
    (Prog.heap g a i 0 k).wpH X Q K ρ :=
  Prog.heap0 e hd args ha t.1 fun K' p => h K' (t.2 K' p)

/-- `Prog.heap1` in the same way. -/
theorem call1 {S : W64 → Heap → Prop} (e : X.specs = HeapCalls.specs l hs)
    (hd : hs.look g = some d) (args : List W64) (ha : a.map (·.eval X.base ρ) = args)
    (t : d.pre args K ∧ ∀ v K', d.post args K [v] K' → S v K')
    (h : ∀ v K', S v K' → k.wpH X Q K' (ρ.set i v)) : (Prog.heap g a i 1 k).wpH X Q K ρ :=
  Prog.heap1 e hd args ha t.1 fun v K' p => h v K' (t.2 v K' p)

end

/-- The list of the blocks after a call. -/
macro "ln_list " v:ident : tactic => `(tactic| try dsimp only [List.nil_append,
  List.cons_append, List.set_cons_zero, List.set_cons_succ, List.eraseIdx_cons_zero,
  List.eraseIdx_cons_succ] at $v:ident)

/-- `ln_call e v := t` does one call without a result. `e` says what the calls do, and
`v : Blocks ..` becomes the state of the heap after the call, from the lemma `t` for it.
`ln_call e v u q := t` is for a call with the result `u`, and `q : ..` is what `t` says of it. -/
syntax "ln_call " ident ident " := " term : tactic
syntax "ln_call " ident ident ident ident " := " term : tactic

/-- `ln_args e v [a, b] := t` is `ln_call e v := t` with the arguments in the given form. The first
goal is that the code has these arguments. -/
syntax "ln_args " ident ident term:max " := " term : tactic

macro_rules
  | `(tactic| ln_args $e $v $a := $t) => `(tactic| (
      refine LnSide.call0 (S := ?S) $e rfl $a ?ha ?ht ?hk
      case ht => exact $t
      rotate_left
      clear $v
      intro K' $v:ident
      ln_list $v
      repeat wp_step
      rotate_right
      simp only [List.map_cons, List.map_nil]))

macro_rules
  | `(tactic| ln_call $e $v := $t) => `(tactic| (
      refine LnSide.call0 (S := ?S) $e rfl ?args ?ha ?ht ?hk
      case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
      case ht => exact $t
      clear $v
      intro K' $v:ident
      ln_list $v
      repeat wp_step))
  | `(tactic| ln_call $e $v $u $q := $t) => `(tactic| (
      refine LnSide.call1 (S := ?S) $e rfl ?args ?ha ?ht ?hk
      case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
      case ht => exact $t
      clear $v
      intro $u:ident K' p
      obtain ⟨$q:ident, $v:ident⟩ := p
      ln_list $v
      repeat wp_step))

/-- `cmp n, m` and `je`. -/
theorem eq_iff {n m : W64} : (Bi.eq.eval n m == 0#64) = false ↔ n = m := by
  show ((cond (n == m) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [← beq_iff_eq (a := n)]
  cases n == m <;> decide

theorem ne_iff {n m : W64} : (Bi.eq.eval n m == 0#64) = true ↔ n ≠ m := by
  rw [← Bool.not_eq_false, eq_iff]

/-- The limb `n - 2` of an array of `n` limbs, as both machines compute it. -/
theorem second_at {t : W64} (h : 3 ≤ n.toNat) (room : t.toNat + 8*n.toNat ≤ 2^64) :
    (t + Bi.shl.eval n 3#64 + 0xfffffffffffffff0#64).toNat = t.toNat + 8*(n.toNat-2) := by
  have e : (Bi.shl.eval n 3#64).toNat = n.toNat * 2^3 % 2^64 := by
    show (n <<< (3 % 64)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have c : (0xfffffffffffffff0#64 : W64).toNat = 2^64 - 16 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, e, c]
  omega

/-- The arrays all have `n` limbs. -/
macro "ln_len" : tactic => `(tactic| simp only [Defined.copy_length, Defined.shr_length,
  Defined.mul_limb_length, Defined.div_limb_length, Defined.add_length, Defined.sub_length,
  Defined.mul_length, Defined.setNth_length, Defined.ln_ratio_length, Defined.ln_mantissa_length,
  Defined.ln_term_length, Defined.ln_term_length_2, Heap.words_length, Blocks.limbs_len] <;> rfl)

end LnSide

/-- An array of the caller that was not touched yet, with its contents. -/
theorem Blocks.lend {h K : Heap} {bs : List Block} {q n : Nat} (v : Blocks h bs K)
    (a : h.Array 8 q n true) (n0 : 0 < n)
    (o : ∀ b ∈ bs, b.own = false → Apart b.pos b.size q (8*n)) :
    Blocks h (⟨q, h.words 8 q n, false⟩ :: bs) K := by
  have s := v.kept a.read n0 o (i := 0)
  have off (b : Block) (m : b ∈ bs) : Apart b.pos b.size q (8*n) := by
    cases w : b.own with
    | false => exact o b m w
    | true => exact (v.fresh b m w).apart a (v.some b m) (by omega)
  rw [← s.words]
  refine v.borrow ⟨a.room, fun x i => ?_⟩ n0 fun b m => (off b m).symm
  exact ((v.perms x fun b m _ => (off b m).symm.not i).2).trans (a.ok x i)

/-- A register that the code reads as 32 bits. -/
theorem LnSide.lo_zext (x : W64) : lo ((Un.zext 32).eval x) = lo x := Machine.lo_up (lo x)

/-- Both sides of the choice of a total. -/
theorem LnTerm.totals_neg {h : Heap} {pos neg v c d s minus n : W64} (z : lo minus ≠ 0#32) :
    LnTerm.totals h pos neg v c d s minus n = (h.words 8 pos.toNat n.toNat,
      (asif_m64_add (h.words 8 neg.toNat n.toNat) (asif_m64_shr (asif_m64_mul_limb
        (asif_m64_mul_limb (asif_m64_copy (limbs n.toNat) (h.words 8 v.toNat n.toNat) n.toNat)
          n.toNat c).2 n.toNat d).2 n.toNat (lo s)) n.toNat).2) := by
  unfold LnTerm.totals asif_m64_ln_term
  rw [bne_iff_ne.2 z]
  rfl

theorem LnTerm.totals_pos {h : Heap} {pos neg v c d s minus n : W64} (z : lo minus = 0#32) :
    LnTerm.totals h pos neg v c d s minus n = (
      (asif_m64_add (h.words 8 pos.toNat n.toNat) (asif_m64_shr (asif_m64_mul_limb
        (asif_m64_mul_limb (asif_m64_copy (limbs n.toNat) (h.words 8 v.toNat n.toNat) n.toNat)
          n.toNat c).2 n.toNat d).2 n.toNat (lo s)) n.toNat).2,
      h.words 8 neg.toNat n.toNat) := by
  unfold LnTerm.totals asif_m64_ln_term
  rw [z]
  rfl

/-- The heap after `ln_term`, from the two totals. -/
theorem LnTerm.done {h K : Heap} {pos neg v c d s minus n : W64} {l m : List W64}
    (w : Blocks h [⟨pos.toNat, l, false⟩, ⟨neg.toNat, m, false⟩] K)
    (e : (l, m) = LnTerm.totals h pos neg v c d s minus n) :
    LnTerm.post [pos, neg, v, c, d, s, minus, n] h [] K := by
  refine ⟨rfl, ?_⟩
  rw [← e]
  exact ((w.give rfl).give rfl).nil

/-! ## The arguments of `two_atanh` in its two callers -/

theorem LnRatio.terms {n : W64} (lo : 7 ≤ n.toNat) (hi : n.toNat < 2^55) :
    (n * 21#64 - 42#64).toNat = 21*(n.toNat - 2) := by
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The code adds `-42`. The second form is that of the x86-64 code. -/
theorem LnRatio.minus (n : W64) :
    n + 0xffffffffffffffd6#64 = n - 42#64 := by rw [BitVec.sub_eq_add_neg]; rfl

theorem LnRatio.lea (n : W64) : Bi.add.eval n
    (Bi.shl.eval (Bi.add.eval n (Bi.shl.eval n 2#64)) 2#64) = n * 21#64 := by
  show n + (n + n <<< 2) <<< 2 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

theorem LnRatio.below (c : W64) :
    c + 0xffffffffffffffe0#64 = c - 32#64 := by rw [BitVec.sub_eq_add_neg]; rfl

/-- What `ln_ratio` asks of `two_atanh`, and what it makes of it. -/
theorem LnRatio.wide {h h' : Heap} {r c n : W64} {vs : List W64} (p : LnRatio.pre [r, c, n] h)
    (ne : n ≠ 7#64) :
    TwoAtanh.pre [r, c - 32#64, c + 32#64, n * 21#64 - 42#64, n] h ∧
      (TwoAtanh.post [r, c - 32#64, c + 32#64, n * 21#64 - 42#64, n] h vs h' →
        LnRatio.post [r, c, n] h vs h') := by
  obtain ⟨a, h7, hn, c0, c1⟩ := p
  have t := LnRatio.terms h7 hn
  refine ⟨⟨a, by omega, by omega, by omega, fun e => ?_⟩, fun q => ⟨q.1, q.2.trans ?_⟩⟩
  · have e := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  · have e : (n.toNat == 7) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun e => ne (BitVec.eq_of_toNat_eq e)
    unfold asif_m64_ln_ratio
    rw [t, e]
    rfl

open Sym in
/-- Entry `m` of a row goes from the table to the array of the caller: a load from the constants and
a store. -/
theorem LnRatio.entry {X : HCtx} {Q : Post} {h K : Heap} {ρ : Defs} {R : Chunk} {i j off : Nat}
    {a : Val} {k : Prog} {q : Nat} {l : List W64} {o : Bool} (rom : X.rom = R)
    (v : Blocks h [⟨q, l, o⟩] K) (m : Nat) (lt : m < l.length) (s x : W64) (hs : ρ i = s)
    (t : (R.off ≤ (BitVec.ofNat 64 off + s).toNat ∧
      (BitVec.ofNat 64 off + s).toNat + 8 ≤ R.off + R.size) ∧
        R.get 8 (BitVec.ofNat 64 off + s) = x)
    (ha : (a.eval X.base (ρ.set j x)).toNat = q + 8*m)
    (w : ∀ K', Blocks h [⟨q, setNth l m x, o⟩] K' → k.wpH X Q K' (ρ.set j x)) :
    (Prog.need (.table 8 off i) (.bind j (.rom 8 off i) (.put 8 a (.node j) k))).wpH X Q K ρ := by
  have ⟨al, v⟩ := v.store 0 rfl lt x
  refine Prog.rom_atH rom s x hs t.1 t.2 (Prog.put_at _ x ha ?_ al (w _ v))
  simp only [Val.eval, Defs.set, Nat.beq_refl, Bool.cond_true]

/-- The 7 limbs after the 5 entries of the row. -/
theorem LnRatio.small {h K : Heap} {r c : W64} {l : List W64}
    (v : Blocks h [⟨r.toNat, l, false⟩] K)
    (e : l = loop (fun i r => setNth r i (nth (get ASIF_M64_LN (c - 32#64)) i)) 5
      (h.words 8 r.toNat 7)) : LnRatio.post [r, c, 7#64] h [] K :=
  ⟨rfl, by rw [v.back, e]; rfl⟩

/-- The number of terms for `n` limbs. -/
def LnMantissa.terms (n : W64) : W64 := BitVec.ofNat 64 (16*(n.toNat - 2)/3 + 1)

/-- The code divides by 3 with a multiplication. -/
theorem LnMantissa.third {n : W64} (lo : 7 ≤ n.toNat) (hi : n.toNat < 2^55) :
    Bi.shr.eval (Bi.mulhu.eval (Bi.shl.eval n 4#64 + 0xffffffffffffffe0#64)
      0xaaaaaaaaaaaaaaab#64) 1#64 + 1#64 = terms n := by
  rw [LnRatio.below]
  have e : (Bi.shl.eval n 4#64 - 32#64).toNat = 16*(n.toNat - 2) := by
    show (n <<< 4 - 32#64).toNat = _
    simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have g : (0xaaaaaaaaaaaaaaab#64 : W64).toNat = 12297829382473034411 := rfl
  show (BitVec.ofNat 64 ((Bi.shl.eval n 4#64 - 32#64).toNat *
    (0xaaaaaaaaaaaaaaab#64 : W64).toNat / 2^64)) >>> 1 + 1#64 = _
  rw [e, g]
  have small : 16*(n.toNat - 2) < 2^59 := by omega
  unfold terms
  generalize 16*(n.toNat - 2) = x at *
  have k : x * 12297829382473034411 / 2^64 / 2 = x/3 := by
    rw [Nat.div_div_eq_div_mul]
    omega
  have b : x * 12297829382473034411 / 2^64 < 2^64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt b, Nat.pow_one, k]
  exact (BitVec.toNat_ofNat ..).symm

/-- What `ln_mantissa` asks of `ln_ratio` and `two_atanh`, and what it makes of them. -/
theorem LnMantissa.steps {h : Heap} {r m n : W64} (p : LnMantissa.pre [r, m, n] h) :
    LnRatio.pre [r, m >>> 52, n] h ∧ ∀ K, LnRatio.post [r, m >>> 52, n] h [] K →
      TwoAtanh.pre [r, m <<< 5 - (m >>> 52) <<< 57, m <<< 5 + (m >>> 52) <<< 57, terms n, n] K ∧
        ∀ K', TwoAtanh.post [r, m <<< 5 - (m >>> 52) <<< 57, m <<< 5 + (m >>> 52) <<< 57,
          terms n, n] K [] K' → LnMantissa.post [r, m, n] h [] K' := by
  obtain ⟨a, h7, hn, lo, hi⟩ := p
  have cv : (m >>> 52).toNat = m.toNat / 2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have tv : (terms n).toNat = 16*(n.toNat - 2)/3 + 1 := by
    unfold terms
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨a, h7, hn, by omega, by omega⟩, ?_⟩
  rintro K ⟨-, rfl⟩
  have len : (asif_m64_ln_ratio (h.words 8 r.toNat n.toNat) (m >>> 52) n.toNat).length
      = n.toNat := by rw [Defined.ln_ratio_length, Heap.words_length]
  refine ⟨⟨a.fill, by omega, by omega, by omega, fun e => ?_⟩, ?_⟩
  · have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, cv, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq] at e
    have z : (0#64 : W64).toNat = 0 := rfl
    omega
  · rintro K' ⟨-, rfl⟩
    refine ⟨rfl, ?_⟩
    have w := Heap.words_fill_limbs (h := h) (p := r.toNat)
      (l := asif_m64_ln_ratio (h.words 8 r.toNat n.toNat) (m >>> 52) n.toNat) (by rw [len]; exact a)
    rw [len] at w
    rw [w, tv, Heap.fill_fill (by rw [Defined.two_atanh_length])]
    rfl

/-! ## The conditions of C -/

section Defined

open Defined

variable {h : Heap} {r a b n c d s m v pos neg minus terms y mb eb mz ez : W64}

theorem TwoAtanh.defined (p : TwoAtanh.pre [r, a, b, terms, n] h) : asif_m64_two_atanh_defined
    (h.words 8 r.toNat n.toNat) a b terms.toNat n.toNat = true :=
  two_atanh_defined (by simp) (Nat.le_of_succ_le p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem LnRatio.defined (p : LnRatio.pre [r, c, n] h) : asif_m64_ln_ratio_defined
    (h.words 8 r.toNat n.toNat) c n.toNat = true :=
  ln_ratio_defined (by simp) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem LnMantissa.defined (p : LnMantissa.pre [r, m, n] h) : asif_m64_ln_mantissa_defined
    (h.words 8 r.toNat n.toNat) m n.toNat = true :=
  ln_mantissa_defined (by simp) p.2.1 p.2.2.1 p.2.2.2

theorem LnTerm.defined (p : LnTerm.pre [pos, neg, v, c, d, s, minus, n] h) :
    asif_m64_ln_term_defined (h.words 8 pos.toNat n.toNat) (h.words 8 neg.toNat n.toNat)
      (h.words 8 v.toNat n.toNat) c d (lo s) (lo minus) n.toNat = true :=
  ln_term_defined _ _ _ _ (by simp) (by simp) (by simp) (by have := limbs_le p.1; omega)

theorem LnTry.defined (p : LnTry.pre [minus, y, s, mb, eb, mz, ez, n] h) :
    asif_m64_ln_try_defined (lo minus) y (lo s) mb (lo eb) mz (lo ez) n.toNat = true :=
  ln_try_defined _ _ _ _ _ p.1 p.2.1 p.2.2.1 p.2.2.2

end Defined

end AsIf.Machine
