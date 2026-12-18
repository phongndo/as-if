import AsIf.Optimizations.BFOne.Bits

/-!
LLVM 23, ordinary `llvm.fma` on x86-64. An output NaN may have either
sign; the other bits are preferred, propagated unchanged, or propagated
with the quiet bit set. There are no target-specific extra payloads.
For shifted inputs this lets us omit the NaN branch in BFOne.bits.
-/

namespace AsIf.BFOne
open Fused X86

def propagate (f : Format) (x m : Nat) :=
  let y := x % f.sign
  f.inf < y ∧ (m = y ∨ (y < f.inf + f.n / 2 ∧ m = y + f.n / 2))

def allowed (f : Format) (a b c n : Nat) :=
  let m := n % f.sign
  m = f.inf + f.n / 2 ∨ propagate f a m ∨ propagate f b m ∨ propagate f c m

def permitted (a b c : Word) (n : DWord) :=
  allowed .binary32 (Odd.shiftIn a).toNat (Odd.shiftIn b).toNat (Odd.shiftIn c).toNat n.toNat

private theorem copy {x : Word} {n : DWord}
    (h : propagate .binary32 (Odd.shiftIn x).toNat (n.toNat % 0x80000000)) :
    Odd.wideNaN n ∧ n.toNat % 65536 = 0 ∧
    propagate .bfloat16 x.toNat (n.toNat/65536 % 32768) := by
  simp only [propagate, Odd.shiftIn_nat, Odd.wideNaN, Format.bfloat16, Format.binary32] at h ⊢
  omega

theorem transfer {a b c : Word} {n : DWord} (hn : permitted a b c n) :
    Odd.wideNaN n ∧ n.toNat % 65536 = 0 ∧
    allowed .bfloat16 a.toNat b.toNat c.toNat (n.toNat / 65536) := by
  rcases hn with pref|a'|b'|c'
  · refine ⟨?_, ?_, .inl ?_⟩
    all_goals change n.toNat % 0x80000000 = 0x7fc00000 at pref
    · exact Nat.lt_of_lt_of_eq (by decide : 0x7f800000 < 0x7fc00000) pref.symm
    · omega
    · change n.toNat / 65536 % 32768 = 0x7fc0; omega
  · obtain ⟨p,q,r⟩ := copy (n := n) a'; exact ⟨p,q,.inr (.inl r)⟩
  · obtain ⟨p,q,r⟩ := copy (n := n) b'; exact ⟨p,q,.inr (.inr (.inl r))⟩
  · obtain ⟨p,q,r⟩ := copy (n := n) c'; exact ⟨p,q,.inr (.inr (.inr r))⟩

/-- One nearest FMA, then the high halfword of a biased integer sum. -/
def simple (add x : DWord) : Word :=
  ((x + 32767 + bit add x) >>> 16).setWidth 16

theorem aligned {x : DWord} (h : x.toNat % 65536 = 0) (c : Word) :
    (simple (Odd.shiftIn c) x).toNat = x.toNat / 65536 := by
  have b : x.toNat < 4294967296 := x.isLt
  have u := bump_bound (x.toNat%0x80000000/65536) (c.toNat%32768)
    (decide (0x80000000 ≤ x.toNat) == decide (32768 ≤ c.toNat))
  simp only [simple, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_add, bit_eq]
  change ((x.toNat + 32767) % 4294967296 + _)%4294967296/65536%65536 = _
  omega

private theorem agree {x : DWord} (h : x.toNat % 0x80000000 ≤ 0x7f800000) (c : Word) :
    simple (Odd.shiftIn c) x = bits (Odd.shiftIn c) x := by
  have m : (x &&& 0x7fffffff).toNat = x.toNat % 0x80000000 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  simp only [bits, BitVec.lt_def, m, show (0x7f800000 : DWord).toNat = 0x7f800000 by rfl,
    Nat.not_lt.mpr h, ↓reduceIte]
  rfl

private theorem finish_ir {n : DWord} (hn : n.toNat % 65536 = 0)
    (c : Word) (v : Exact)
    (h : (bits (Odd.shiftIn c)
        (BitVec.ofNat 32 (write .binary32 .nearest n.toNat (v.scale 32)))).toNat =
        write .bfloat16 .nearest (BF16.spec n) v) :
    (simple (Odd.shiftIn c)
        (BitVec.ofNat 32 (write .binary32 .nearest n.toNat (v.scale 32)))).toNat =
        write .bfloat16 .nearest (n.toNat / 65536) v := by
  cases v with
  | nan =>
    change (simple (Odd.shiftIn c) (BitVec.ofNat 32 n.toNat)).toNat = _
    rw [BitVec.ofNat_toNat]
    exact aligned hn c
  | infinity s | finite _ _ =>
    rw [agree _ c]
    · exact h
    · have bound (w : Exact) : write .binary32 .nearest n.toNat w < 2^32 :=
        write_bound (f := .binary32) n.isLt _ _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound _)]
      change _ % Format.binary32.sign ≤ Format.binary32.inf
      simp only [Exact.scale, write]
      first
        | rw [(Format.packed (f := .binary32) _ Format.binary32.room).1]; exact Nat.le_refl _
        | rw [(Format.packed (f := .binary32) _ (Nat.lt_of_le_of_lt
            (magnitude_bound _ _ _ _) Format.binary32.room)).1]
          exact magnitude_bound ..

def ir (n : DWord) (a b c : Word) : Word :=
  simple (Odd.shiftIn c) (rn n a b c)

/-- All defined BF16 operands. Every allowed FMA result in the lowered
lane maps to an allowed result of the source, including NaN payloads. -/
theorem ir_correct {a b c : Word} {n : DWord} (hn : permitted a b c n) :
    allowed .bfloat16 a.toNat b.toNat c.toNat (n.toNat/65536) ∧
    (ir n a b c).toNat =
      fma .bfloat16 .nearest (n.toNat/65536) (read .bfloat16 a.toNat)
        (read .bfloat16 b.toNat) (read .bfloat16 c.toNat) := by
  obtain ⟨h,z,ok⟩ := transfer hn
  refine ⟨ok, ?_⟩
  have eq := (lane_correct h a b c).2
  simp only [lane, ir, rn, Odd.read_shift, fma, Odd.mul_scale, Odd.bfloat.units, Odd.twice,
    Odd.add_scale] at eq ⊢
  exact finish_ir z c _ eq

end AsIf.BFOne
