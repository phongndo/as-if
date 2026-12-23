import AsIf.MathCore.E1Cover
import AsIf.MathCore.E1Log

/-!
Fast programs for the listed inputs of `e1f`. The kernel would need seconds to run the C program on one input, because the
continued fraction takes up to 52 steps. The programs here work with one number per word, as those for `lambert_w0f` do.
-/

namespace AsIf.E1
open MathCore EFT EFT.Lane Grid
open Program (forceNat forceNat_eq)
open Lam (Is Two B B2 S frc frc_eq isWord is_word code code_is wordOk withK withK_sound addK addK_sound mulK mulK_sound
  fmaK fmaK_sound negK negK_sound divK divK_sound rndS subK_sound twoSumK twoSumK_sound dfAddK dfAddK_sound
  dfAddWK dfAddWK_sound dfMulK dfMulK_sound dfMulWK dfMulWK_sound dfNegK dfNegK_sound dfDivK dfDivK_sound expK expK_sound)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {X : Nat} {x : W} {f : Nat → Nat → Bool} {k : Nat → Bool}

theorem zero_is : Is B 0x00000000#32 := is_word (by decide +kernel)

/-! ### The continued fraction -/

/-- The numbers of `2j+1` and of `j^2`. -/
noncomputable def oddN (j : Nat) : Nat := Nat.add B (Nat.mul (Nat.add (Nat.mul 2 j) 1) S)
noncomputable def squareN (j : Nat) : Nat := Nat.add B (Nat.mul (Nat.mul j j) S)

theorem levels_ok : ((List.range 53).all fun j => isWord (oddN j) (ofInt (2#32*BitVec.ofNat 32 j + 1#32)) &&
    (isWord (squareN j) (ofInt (BitVec.ofNat 32 j*BitVec.ofNat 32 j)) &&
      isWord (squareN j) (fmul (ofInt (BitVec.ofNat 32 j)) (ofInt (BitVec.ofNat 32 j))))) = true := by decide +kernel

theorem level_is {j : Nat} (h : j < 53) : Is (oddN j) (ofInt (2#32*BitVec.ofNat 32 j + 1#32)) ∧
    Is (squareN j) (ofInt (BitVec.ofNat 32 j*BitVec.ofNat 32 j)) ∧
    Is (squareN j) (fmul (ofInt (BitVec.ofNat 32 j)) (ofInt (BitVec.ofNat 32 j))) := by
  have t := List.all_eq_true.mp levels_ok j (List.mem_range.mpr h)
  rw [Bool.and_eq_true, Bool.and_eq_true] at t
  exact ⟨is_word t.1, is_word t.2.1, is_word t.2.2⟩

noncomputable def oneK (X j c : Nat) (k : Nat → Bool) : Bool :=
  frc (oddN j) fun o => frc (squareN j) fun q => addK X o fun s => rndS 1 s c fun d => divK q d k

/-- `m` divisions in single precision, the last one with 17. -/
noncomputable def onesK (X : Nat) (k : Nat → Bool) (m : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) k (fun i g c => oneK X (Nat.add i 17) c g) m

noncomputable def pairK (X j ch cl : Nat) (f : Nat → Nat → Bool) : Bool :=
  frc (oddN j) fun o => frc (squareN j) fun q => twoSumK X o fun s e => dfNegK ch cl fun h l =>
  dfAddK s e h l fun dh dl => dfDivK q B dh dl f

/-- `m` divisions of pairs, the last one with 1. -/
noncomputable def pairsK (X : Nat) (f : Nat → Nat → Bool) (m : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) f (fun i g ch cl => pairK X (Nat.add i 1) ch cl g) m

noncomputable def levelsK (X n p : Nat) (f : Nat → Nat → Bool) : Bool :=
  onesK X (fun c => pairsK X (fun ch cl => withK 0x3f800000#32 fun o => twoSumK X o fun s e => dfNegK ch cl fun h l =>
    dfAddK s e h l fun dh dl => dfDivK o B dh dl f) p c B) (Nat.sub n p) B

/-- `asif_e1e_gt_df` of the word with the code `c`. -/
noncomputable def gtK (c X : Nat) (f : Nat → Nat → Bool) : Bool :=
  cond (Nat.ble 0x41800000 c) (levelsK X 10 10 f) (cond (Nat.ble 0x40c00000 c) (levelsK X 18 16 f)
    (cond (Nat.ble 0x40200000 c) (levelsK X 32 16 f) (levelsK X 52 16 f)))

theorem onesK_sound (hx : Is X x) {n : Nat} (hn : n < 53) {c0 : W} (m : Nat) : ∀ (i : Nat) {c : Nat}, i + m + 16 = n →
    Is c (loop (bodyF (BitVec.ofNat 32 n) x) i c0) → onesK X k m c = true →
    ∃ c', Is c' (loop (bodyF (BitVec.ofNat 32 n) x) (n-16) c0) ∧ k c' = true := by
  induction m with
  | zero => intro i c e t h; obtain rfl : i = n - 16 := by omega
            exact ⟨_, t, h⟩
  | succ m ih =>
    intro i c e t h
    obtain ⟨o, -, q⟩ := level_is (j := Nat.add m 17) (by change m + 17 < 53; omega)
    change oneK X (Nat.add m 17) c (onesK X k m) = true at h
    unfold oneK at h
    rw [frc_eq, frc_eq] at h
    generalize oddN (Nat.add m 17) = O at *
    generalize squareN (Nat.add m 17) = Q at *
    obtain ⟨_, s, h⟩ := addK_sound hx o h
    obtain ⟨_, d, h⟩ := subK_sound s t h
    obtain ⟨_, v, h⟩ := divK_sound q d h
    refine ih (i+1) (by omega) ?_ h
    rw [show Nat.add m 17 = n - i by change m + 17 = _; omega, ← sub_word (show i ≤ n by omega) (by omega)] at v
    exact v

theorem pairsK_sound (hx : Is X x) {p : Nat} (hp : p < 53) {c0 : DF} (m : Nat) : ∀ (i : Nat) {ch cl : Nat}, i + m = p →
    Two ch cl (loop (bodyP (BitVec.ofNat 32 p) x) i c0) → pairsK X f m ch cl = true →
    ∃ h l, Two h l (loop (bodyP (BitVec.ofNat 32 p) x) p c0) ∧ f h l = true := by
  induction m with
  | zero => intro i ch cl e t h; obtain rfl : i = p := by omega
            exact ⟨_, _, t, h⟩
  | succ m ih =>
    intro i ch cl e t h
    obtain ⟨o, q, -⟩ := level_is (j := Nat.add m 1) (by change m + 1 < 53; omega)
    change pairK X (Nat.add m 1) ch cl (pairsK X f m) = true at h
    unfold pairK at h
    rw [frc_eq, frc_eq] at h
    generalize oddN (Nat.add m 1) = O at *
    generalize squareN (Nat.add m 1) = Q at *
    obtain ⟨_, _, s, h⟩ := twoSumK_sound hx o h
    obtain ⟨_, _, g, h⟩ := dfNegK_sound t h
    obtain ⟨_, _, d, h⟩ := dfAddK_sound s g h
    obtain ⟨_, _, v, h⟩ := dfDivK_sound (u := ⟨_, 0x00000000#32⟩) ⟨q, zero_is⟩ d h
    refine ih (i+1) (by omega) ?_ h
    rw [show Nat.add m 1 = p - i by change m + 1 = _; omega, ← sub_word (show i ≤ p by omega) (by omega)] at v
    exact v

theorem levelsK_sound (hx : Is X x) {n p : Nat} (hn : n < 53) (hp : (p = 16 ∧ 16 ≤ n) ∨ p = n)
    (h : levelsK X n p f = true) : ∃ a b, Two a b (levels n p x) ∧ f a b = true := by
  unfold levelsK at h
  have first : ∃ c, Is c (loop (bodyF (BitVec.ofNat 32 n) x) (n-p) 0x00000000#32) ∧
      pairsK X (fun ch cl => withK 0x3f800000#32 fun o => twoSumK X o fun s e => dfNegK ch cl fun h l =>
        dfAddK s e h l fun dh dl => dfDivK o B dh dl f) p c B = true := by
    rcases hp with ⟨rfl, n1⟩ | rfl
    · exact onesK_sound hx hn (n-16) 0 (by omega) (c0 := 0x00000000#32) zero_is h
    · rw [show Nat.sub p p = 0 from Nat.sub_self p] at h
      rw [Nat.sub_self]
      exact ⟨B, zero_is, h⟩
  obtain ⟨_, c, h⟩ := first
  obtain ⟨_, _, t, h⟩ := pairsK_sound hx (p := p) (by omega)
    (c0 := ⟨loop (bodyF (BitVec.ofNat 32 n) x) (n-p) 0x00000000#32, 0x00000000#32⟩) p 0 (Nat.zero_add p) ⟨c, zero_is⟩ h
  obtain ⟨_, o, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, _, s, h⟩ := twoSumK_sound hx o h
  obtain ⟨_, _, g, h⟩ := dfNegK_sound t h
  obtain ⟨_, _, d, h⟩ := dfAddK_sound s g h
  exact dfDivK_sound (u := ⟨0x3f800000#32, 0x00000000#32⟩) ⟨o, zero_is⟩ d h

theorem ble_decide (a b : Nat) : decide (a ≤ b) = Nat.ble a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]

theorem gtK_sound (hx : Is X x) (fx : x.toNat < 0x7f800000) (h : gtK x.toNat X f = true) :
    ∃ a b, Two a b (asif_e1e_gt_df x) ∧ f a b = true := by
  unfold gtK at h
  rw [gt_is, fle_code (by decide) fx, fle_code (by decide) fx, fle_code (by decide) fx, ble_decide, ble_decide, ble_decide,
    show (0x41800000#32).toNat = 0x41800000 from rfl, show (0x40c00000#32).toNat = 0x40c00000 from rfl,
    show (0x40200000#32).toNat = 0x40200000 from rfl]
  cases c1 : Nat.ble 0x41800000 x.toNat with
  | true => rw [c1, cond_t] at h; rw [cond_t]; exact levelsK_sound hx (by decide) (.inr rfl) h
  | false =>
    rw [c1, cond_f] at h; rw [cond_f]
    cases c2 : Nat.ble 0x40c00000 x.toNat with
    | true => rw [c2, cond_t] at h; rw [cond_t]; exact levelsK_sound hx (by decide) (.inl ⟨rfl, by decide⟩) h
    | false =>
      rw [c2, cond_f] at h; rw [cond_f]
      cases c3 : Nat.ble 0x40200000 x.toNat with
      | true => rw [c3, cond_t] at h; rw [cond_t]; exact levelsK_sound hx (by decide) (.inl ⟨rfl, by decide⟩) h
      | false => rw [c3, cond_f] at h; rw [cond_f]; exact levelsK_sound hx (by decide) (.inl ⟨rfl, by decide⟩) h

/-! ### The logarithm -/

noncomputable def bodyK (zh zl : Nat) (f : Nat → Nat → Bool) : Bool :=
  withK 0x3e124925#32 fun a => withK (fneg 0x3e2aaaab#32) fun b => withK 0x3e4ccccd#32 fun c =>
  withK (fneg 0x3e800000#32) fun d => withK 0x3eaaaaab#32 fun t => withK 0xb22aaaab#32 fun u =>
  withK (fneg 0x3f000000#32) fun v => withK 0x3f800000#32 fun o =>
  fmaK zh a b fun p => fmaK zh p c fun p => fmaK zh p d fun p => mulK zh p fun p => dfAddWK t u p fun ph pl =>
  dfMulK ph pl zh zl fun ph pl => dfAddWK ph pl v fun ph pl => dfMulK ph pl zh zl fun ph pl => dfAddWK ph pl o fun ph pl =>
  dfMulK ph pl zh zl f

theorem bodyK_sound {zh zl : Nat} {z : DF} (hz : Two zh zl z) (h : bodyK zh zl f = true) :
    ∃ a b, Two a b (Logcosh.logBody z) ∧ f a b = true := by
  obtain ⟨_, a, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, b, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, c, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, d, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, t, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, u, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, v, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, o, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, p, h⟩ := fmaK_sound hz.hi a b h
  obtain ⟨_, p, h⟩ := fmaK_sound hz.hi p c h
  obtain ⟨_, p, h⟩ := fmaK_sound hz.hi p d h
  obtain ⟨_, p, h⟩ := mulK_sound hz.hi p h
  obtain ⟨_, _, p, h⟩ := dfAddWK_sound (u := ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩) ⟨t, u⟩ p h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound p hz h
  obtain ⟨_, _, p, h⟩ := dfAddWK_sound p v h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound p hz h
  obtain ⟨_, _, p, h⟩ := dfAddWK_sound p o h
  exact dfMulK_sound p hz h

/-- The index of the table entry. -/
def entryOf (m : W) : Nat := (((m &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat

/-- The logarithm from the significand, the exponent and the three words of the table. -/
noncomputable def partsK (m e th tl c : W) (f : Nat → Nat → Bool) : Bool :=
  wordOk m && (wordOk e && (wordOk th && (wordOk tl && (wordOk c &&
  withK m fun m => withK e fun e => withK th fun th => withK tl fun tl => withK c fun c =>
  withK 0x3f317218#32 fun a => withK 0xb102e308#32 fun b => withK 0xa4ca86c4#32 fun t => withK (fneg 0x3f800000#32) fun o =>
  dfAddWK th tl e fun bh bl => dfMulK bh bl a b fun ph pl => fmaK bh t pl fun pl =>
  dfMulWK m B c fun zh zl => dfAddWK zh zl o fun zh zl => bodyK zh zl fun lh ll => dfAddK ph pl lh ll f))))

noncomputable def logK (x : W) (f : Nat → Nat → Bool) : Bool :=
  forceWord (Logf.fields x).1 fun m => forceWord (ofInt (Logf.fields x).2) fun e => forceNat (entryOf m) fun j =>
  forceWord (ASIF_LOG2_HI.getD j 0) fun th => forceWord (ASIF_LOG2_LO.getD j 0) fun tl =>
  forceWord (ASIF_LOG2_INVC.getD j 0) fun c => partsK m e th tl c f

theorem partsK_sound {m e th tl c : W} (h : partsK m e th tl c f = true) : ∃ a b,
    Two a b (asif_df_add ⟨(asif_df_mul (asif_df_add_f ⟨th, tl⟩ e) ⟨0x3f317218#32, 0xb102e308#32⟩).hi,
      fmaf (asif_df_add_f ⟨th, tl⟩ e).hi 0xa4ca86c4#32 (asif_df_mul (asif_df_add_f ⟨th, tl⟩ e) ⟨0x3f317218#32, 0xb102e308#32⟩).lo⟩
      (Logcosh.logBody (Logcosh.reduced ⟨m, 0x00000000#32⟩ c))) ∧ f a b = true := by
  unfold partsK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨o1, o2, o3, o4, o5, h⟩ := h
  obtain ⟨_, m, h⟩ := withK_sound o1 h
  obtain ⟨_, e, h⟩ := withK_sound o2 h
  obtain ⟨_, th, h⟩ := withK_sound o3 h
  obtain ⟨_, tl, h⟩ := withK_sound o4 h
  obtain ⟨_, c, h⟩ := withK_sound o5 h
  obtain ⟨_, a, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, b, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, t, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, o, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, _, s, h⟩ := dfAddWK_sound (u := ⟨_, _⟩) ⟨th, tl⟩ e h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound (v := ⟨0x3f317218#32, 0xb102e308#32⟩) s ⟨a, b⟩ h
  obtain ⟨_, q, h⟩ := fmaK_sound s.hi t p.lo h
  obtain ⟨_, _, z, h⟩ := dfMulWK_sound (u := ⟨_, 0x00000000#32⟩) ⟨m, zero_is⟩ c h
  obtain ⟨_, _, z, h⟩ := dfAddWK_sound z o h
  obtain ⟨_, _, l, h⟩ := bodyK_sound z h
  exact dfAddK_sound (u := ⟨_, _⟩) ⟨p.hi, q⟩ l h

/-- The exponent of a word up to 5/4 is not positive. -/
theorem small_exponent {x : W} {e : Int} {m : Nat} (d : Log2.Decoded x e m) (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) :
    e ≤ 0 := by
  have v := Log2.val_pos (x := x) (by omega)
  apply Int.not_lt.mp
  intro c
  have eq := d.value
  have top : value F.n x.toNat ≤ value F.n 0x3fa00000 := value_le.mpr x1
  have top2 : value F.n 0x3fa00000 < 2^150 := by decide +kernel
  rw [show (-126-e).toNat = 0 by omega, v, Nat.pow_zero, Int.natCast_one, Int.mul_one, ← Int.natCast_mul] at eq
  have eq := Int.ofNat.inj eq
  have := Nat.mul_le_mul (show 2^23 ≤ 2^23+m by omega) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 127 ≤ (e+126).toNat by omega))
  have : 2^23*2^127 = 2^150 := by decide +kernel
  omega

theorem logK_sound (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) (h : logK x f = true) :
    ∃ a b, Two a b (asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩) ∧ f a b = true := by
  obtain ⟨e, m, d⟩ := Log2.decoded x0 (by omega)
  have e0 := small_exponent d x0 x1
  obtain ⟨n, hn⟩ : ∃ n : Nat, e = -(n:Int) := ⟨(-e).toNat, by omega⟩
  subst hn
  have m23 := d.bound
  have idx : entryOf (Log2.significand m) = (m+2^16)/2^17 := by
    unfold entryOf
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, frac_eq, (significand_val m23).1]
    simp only [BitVec.toNat_ofNat]
    omega
  unfold logK at h
  rw [forceWord_eq, forceWord_eq, forceNat_eq, forceWord_eq, forceWord_eq, forceWord_eq, Logf.fields_eq d] at h
  dsimp only at h
  rw [idx] at h
  rw [log_word d (by omega)]
  exact partsK_sound h

/-! ### The series -/

noncomputable def rootN (i : Nat) : Nat := Nat.add B (Nat.mul (Nat.add i 1) S)
noncomputable def nextN (i : Nat) : Nat := Nat.add B (Nat.mul (Nat.mul (Nat.add i 2) (Nat.add i 2)) S)

theorem passes_ok : ((List.range 17).all fun i => isWord (rootN i) (ofInt (2#32 + BitVec.ofNat 32 i - 1#32)) &&
    isWord (nextN i) (ofInt ((2#32 + BitVec.ofNat 32 i)*(2#32 + BitVec.ofNat 32 i)))) = true := by decide +kernel

theorem pass_is {i : Nat} (h : i < 17) : Is (rootN i) (ofInt (2#32 + BitVec.ofNat 32 i - 1#32)) ∧
    Is (nextN i) (ofInt ((2#32 + BitVec.ofNat 32 i)*(2#32 + BitVec.ofNat 32 i))) := by
  have t := List.all_eq_true.mp passes_ok i (List.mem_range.mpr h)
  rw [Bool.and_eq_true] at t
  exact ⟨is_word t.1, is_word t.2⟩

/-- One pass, where `Y` is the number of `-x`. -/
noncomputable def passK (Y i th tl sh sl : Nat) (g : Nat → Nat → Nat → Nat → Bool) : Bool :=
  frc (rootN i) fun a => frc (nextN i) fun q => dfMulWK th tl Y fun h l => dfMulWK h l a fun h l =>
  dfDivK h l q B fun th tl => dfAddK sh sl th tl fun sh sl => g th tl sh sl

/-- The last `m` of the 17 passes. -/
noncomputable def passesK (Y : Nat) (f : Nat → Nat → Bool) (m : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ sh sl => f sh sl)
    (fun m g th tl sh sl => passK Y (Nat.sub 16 m) th tl sh sl g) m

theorem passesK_sound {Y : Nat} (hy : Is Y (fneg x)) {s0 : DF × DF} (m : Nat) : ∀ (i : Nat) {th tl sh sl : Nat}, i + m = 17 →
    Two th tl (loop (pass x) i s0).1 → Two sh sl (loop (pass x) i s0).2 → passesK Y f m th tl sh sl = true →
    ∃ h l, Two h l (loop (pass x) 17 s0).2 ∧ f h l = true := by
  induction m with
  | zero => intro i th tl sh sl e _ t h; obtain rfl : i = 17 := by omega
            exact ⟨_, _, t, h⟩
  | succ m ih =>
    intro i th tl sh sl e t s h
    change passK Y (Nat.sub 16 m) th tl sh sl (passesK Y f m) = true at h
    rw [show Nat.sub 16 m = i by change 16 - m = _; omega] at h
    obtain ⟨a, q⟩ := pass_is (i := i) (by omega)
    unfold passK at h
    rw [frc_eq, frc_eq] at h
    generalize rootN i = A at *
    generalize nextN i = Q at *
    obtain ⟨_, _, n, h⟩ := dfMulWK_sound t hy h
    obtain ⟨_, _, n, h⟩ := dfMulWK_sound n a h
    obtain ⟨_, _, n, h⟩ := dfDivK_sound (v := ⟨_, 0x00000000#32⟩) n ⟨q, zero_is⟩ h
    obtain ⟨_, _, v, h⟩ := dfAddK_sound s n h
    exact ih (i+1) (by omega) n v h

/-- `asif_e1_le_df`. -/
noncomputable def leK (x : W) (X : Nat) (f : Nat → Nat → Bool) : Bool :=
  logK x fun lh ll => dfNegK lh ll fun lh ll => withK 0xbf13c468#32 fun a => withK 0x31e4127a#32 fun b =>
  dfAddK a b lh ll fun bh bl => cond (flt x 0x32800000#32) (dfAddWK bh bl X f)
    (negK X fun Y => passesK Y (fun sh sl => dfAddK bh bl sh sl f) 17 X B X B)

theorem leK_sound (hx : Is X x) (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) (h : leK x X f = true) :
    ∃ a b, Two a b (asif_e1_le_df x) ∧ f a b = true := by
  obtain ⟨_, _, l, h⟩ := logK_sound x0 x1 h
  obtain ⟨_, _, l, h⟩ := dfNegK_sound l h
  obtain ⟨_, a, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, b, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, _, s, h⟩ := dfAddK_sound (u := ⟨0xbf13c468#32, 0x31e4127a#32⟩) ⟨a, b⟩ l h
  rw [le_is]
  dsimp only
  cases c : flt x 0x32800000#32 with
  | true => rw [c, cond_t] at h; rw [cond_t]; exact dfAddWK_sound s hx h
  | false =>
    rw [c, cond_f] at h; rw [cond_f]
    obtain ⟨_, y, h⟩ := negK_sound hx h
    obtain ⟨_, _, t, h⟩ := passesK_sound y (s0 := (⟨x, 0x00000000#32⟩, ⟨x, 0x00000000#32⟩)) 17 0 rfl ⟨hx, zero_is⟩ ⟨hx, zero_is⟩ h
    exact dfAddK_sound s t h

/-! ### Back to words -/

/-- The code of the positive number `v`. -/
def codeOf (v : Nat) : Nat := cond (Nat.blt v 8388608) v ((v.log2 - 22)*8388608 + (v/2^(v.log2 - 23) - 8388608))

/-- The word with the number `n`, which is not zero. The check compares it with the number. -/
noncomputable def wordK (n : Nat) (k : W → Bool) : Bool :=
  forceWord (BitVec.ofNat 32 (cond (Nat.ble B n) (codeOf (Nat.sub n B)) (Nat.add 2147483648 (codeOf (Nat.sub B n))))) fun w =>
  wordOk w && (Nat.beq (code w) n && (!(Nat.beq n B) && k w))

theorem wordK_sound {n : Nat} {w : W} {k : W → Bool} (hw : Is n w) (h : wordK n k = true) : k w = true := by
  unfold wordK at h
  rw [forceWord_eq] at h
  generalize BitVec.ofNat 32 _ = v at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  obtain ⟨ok, e, ne, h⟩ := h
  have hv := code_is ok
  rw [e] at hv
  have e1 := hv.eq
  have e2 := hw.eq
  have ne : (n:Int) ≠ (B:Int) := fun c => Nat.ne_of_beq_eq_false ne (Int.ofNat.inj c)
  generalize (B:Int) = b at *
  rw [word_eq hw.fin hv.fin (by omega) (by omega)]
  exact h

/-- The scaling of a pair by the exponent of `expK`. -/
noncomputable def scaleK (h l q : Nat) (k : W → Bool) : Bool :=
  wordK h fun h => wordK l fun l =>
  forceWord (BitVec.ofInt 32 ((q:Int) - 2722258935367507707706996859454145691648)) fun q =>
  forceWord (asif_mc_scale_df_pow2 ⟨h, l⟩ q) k

theorem scaleK_sound {h l q : Nat} {u : DF} {e : W} {k : W → Bool} (hu : Two h l u)
    (hq : (q:Int) = e.toInt + (2722258935367507707706996859454145691648:Nat)) (t : scaleK h l q k = true) :
    k (asif_mc_scale_df_pow2 u e) = true := by
  have t := wordK_sound hu.lo (wordK_sound hu.hi t)
  rw [forceWord_eq, forceWord_eq, show (q:Int) - 2722258935367507707706996859454145691648 = e.toInt by omega,
    BitVec.ofInt_toInt] at t
  exact t

/-! ### The function -/

noncomputable def lowK (x : W) (X : Nat) (k : W → Bool) : Bool := leK x X fun h l => addK h l fun z => wordK z k

noncomputable def highK (x : W) (X : Nat) (k : W → Bool) : Bool :=
  gtK x.toNat X fun gh gl => negK X fun Y => expK Y B fun eh el q => dfMulK gh gl eh el fun h l => scaleK h l q k

theorem lowK_sound {k : W → Bool} (hx : Is X x) (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) (h : lowK x X k = true) :
    k (low x) = true := by
  obtain ⟨_, _, t, h⟩ := leK_sound hx x0 x1 h
  obtain ⟨_, z, h⟩ := addK_sound t.hi t.lo h
  exact wordK_sound z h

theorem highK_sound {k : W → Bool} (hx : Is X x) (fx : x.toNat < 0x7f800000) (h : highK x X k = true) :
    k (high x) = true := by
  obtain ⟨_, _, g, h⟩ := gtK_sound hx fx h
  obtain ⟨_, y, h⟩ := negK_sound hx h
  obtain ⟨_, _, _, e, hq, h⟩ := expK_sound (u := ⟨fneg x, 0x00000000#32⟩) ⟨y, zero_is⟩ h
  obtain ⟨_, _, t, h⟩ := dfMulK_sound g e h
  exact scaleK_sound t hq h

/-- The result of `x` is the word with the code `w`. -/
noncomputable def fastOk (x : W) (w : Nat) : Bool :=
  cond (hardWords.contains x) (Nat.beq (as_if_e1f_cr x).toNat w)
    (Nat.blt 0 x.toNat && (Nat.blt x.toNat 0x42c80000 && (wordOk x && forceNat (code x) fun X =>
      cond (Nat.ble x.toNat 0x3fa00000) (lowK x X fun r => Nat.beq r.toNat w) (highK x X fun r => Nat.beq r.toNat w))))

theorem fastOk_sound (x : W) (w : Nat) (h : fastOk x w = true) : Nat.beq (as_if_e1f_cr x).toNat w = true := by
  unfold fastOk at h
  cases c : hardWords.contains x with
  | true => rw [c, cond_t] at h; exact h
  | false =>
    rw [c, cond_f] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, forceNat_eq] at h
    obtain ⟨x0, x1, ok, h⟩ := h
    have hx := code_is ok
    rw [ordinary x0 x1 (fun m => by rw [List.contains_iff_mem.mpr m] at c; exact absurd c (by decide))]
    cases t : Nat.ble x.toNat 0x3fa00000 with
    | true => rw [t, cond_t] at h; rw [cond_t]; exact lowK_sound hx x0 (Nat.le_of_ble_eq_true t) h
    | false => rw [t, cond_f] at h; rw [cond_f]; exact highK_sound hx (by omega) h

/-! ### The lists -/

noncomputable def Run.fast (t : W → Nat → Bool) (u : Run) : Bool :=
  u.list.all fun p => forceWord (BitVec.ofNat 32 (u.base + p.1)) fun x => t x p.2
noncomputable def Back.fast (t : W → Nat → Bool) (u : Back) : Bool :=
  u.list.all fun p => cond (Nat.beq p.x 0) true (forceWord (BitVec.ofNat 32 p.x) fun x => t x p.w)

theorem Run.points_of {t : W → Nat → Bool} {g : W → W} (ht : ∀ x w, t x w = true → Nat.beq (g x).toNat w = true) {u : Run}
    (h : u.fast t = true) : u.points g = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have h := List.all_eq_true.mp h p hp
  rw [forceWord_eq] at h
  exact ht _ _ h

theorem Back.points_of {t : W → Nat → Bool} {g : W → W} (ht : ∀ x w, t x w = true → Nat.beq (g x).toNat w = true) {u : Back}
    (h : u.fast t = true) : u.points g = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have h := List.all_eq_true.mp h p hp
  rw [forceWord_eq] at h
  cases c : Nat.beq p.x 0 with
  | true => rfl
  | false => rw [c, cond_f] at h; rw [cond_f]; exact ht _ _ h

end AsIf.E1
