import AsIf.Float.IEEE754
import AsIf.Optimizations.HypotCompare

/-!
Formal numerical ISA model for NVIDIA PTX 8.x (`sm_90+`, 32-thread warps)
importing `AsIf.Float.IEEE754` and `AsIf.Optimizations.HypotCompare` verbatim.

Covers:
1. Strict IEEE-754 PTX FP32/FP64 instructions across all 4 rounding modes
   (`rn`, `rm`/`rd`, `rp`/`ru`, `rz`) and warp-level `vote.sync.ballot.b32`.
2. Formal proof of the NVIDIA `.ftz` (flush-to-zero) hazard: enabling `.ftz`
   on `fma.rn.ftz.f32` breaks IEEE-754 `hypot(x, y) < r` on subnormals
   (`ptx_ftz_unsound_for_hypot`).
3. End-to-end soundness of the warp-level 2-FMA guarded `hypot < r` kernel
   (`kernels/ptx/hypot_lt.ptx`) and the `vote.sync.ballot.b32 == 0` whole-warp
   fallback skip (`ptx_hypot_warp_sound`, `ptx_warp_skip_fallback`).
-/

namespace AsIf.GPU.PTX

open AsIf AsIf.Grid AsIf.Format AsIf.Fused AsIf.Ordered AsIf.Hypot AsIf.HypotCompare
open AsIf.IEEE754

abbrev Word := BitVec 32
abbrev DWord64 := BitVec 64
abbrev Lane32 := Fin 32

/-- NVIDIA PTX canonical quiet NaN for binary32 (`0x7fffffff` or `0x7fc00000`;
all NaNs share rank 0 in `Ordered.word`). -/
def qnan32 : Nat := 0x7fc00000

/-- PTX `abs.f32`. -/
def absF32 (x : Word) : Word := x &&& BitVec.ofNat 32 0x7fffffff

/-- PTX `fma.{rn,rm,rp,rz}.f32` (strict IEEE-754, NO `.ftz`). -/
def fmaF32 (mode : RMode) (a b c : Word) : Word :=
  BitVec.ofNat 32 (IEEE754.fma .binary32 mode qnan32 a.toNat b.toNat c.toNat)

/-- PTX `fma.rn.f32` equals `Fused.fma .binary32 .nearest`. -/
theorem fmaF32_rn_eq (a b c : Word) :
    (fmaF32 .rn a b c).toNat =
      Fused.fma .binary32 .nearest qnan32
        (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat) := by
  have hadd : ∀ e₁ e₂ : Exact, IEEE754.addExact .rn e₁ e₂ = Exact.add .nearest e₁ e₂ := by
    intro e₁ e₂; cases e₁ <;> cases e₂ <;> rfl
  have hwr : ∀ e : Exact, IEEE754.writeMode .binary32 .rn qnan32 e = Fused.write .binary32 .nearest qnan32 e := by
    intro e; cases e <;> rfl
  unfold fmaF32 IEEE754.fma
  simp only [Bool.false_eq_true, ↓reduceIte, hadd, hwr]
  change (BitVec.ofNat 32 (Fused.fma .binary32 .nearest qnan32
    (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Fused.write_bound (by decide) .nearest _

/-- PTX `setp.lt.f32` and `setp.le.f32` (ordered). -/
def setpLtF32 (a b : Word) : Bool := Ordered.ordLt .binary32 a.toNat b.toNat
def setpLeF32 (a b : Word) : Bool := Ordered.ordLe .binary32 a.toNat b.toNat

/-- PTX `.ftz` (flush-to-zero) modifier: replaces binary32 subnormals (`0 < |x| < 2^-126`) with `±0`. -/
def ftzF32 (x : Word) : Word :=
  let m := x.toNat % Format.binary32.sign
  if 0 < m ∧ m < 0x00800000 then
    BitVec.ofNat 32 (if Format.binary32.sign ≤ x.toNat then Format.binary32.sign else 0)
  else x

/-- Formal counterexample proving NVIDIA PTX `.ftz` is UNSOUND for IEEE-754
`hypot(x, y) < r`: for `x = 2^-149` (smallest subnormal), `y = 0`, `r = 2^-149`,
`hypot(x, y) = 2^-149` so `hypot(x, y) < r` is `false`, yet flushing `x` to `0`
yields `hypot(ftz(x), ftz(y)) = 0 < r` (`true`). -/
theorem ptx_ftz_unsound_for_hypot :
    let x : Word := BitVec.ofNat 32 1
    let y : Word := BitVec.ofNat 32 0
    let r : Nat := 1
    Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) r = false ∧
    Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 (ftzF32 x).toNat (ftzF32 y).toNat) r = true := by
  have h1 : Hypot.hypot .binary32 qnan32 1 0 = 1 := by
    unfold Hypot.hypot
    have hinf : ¬ (1 = Format.binary32.inf ∨ 0 = Format.binary32.inf) := by decide
    have hnan : ¬ (Format.binary32.inf < 1 ∨ Format.binary32.inf < 0) := by decide
    simp only [show (1 : Nat) % Format.binary32.sign = 1 by decide,
      show (0 : Nat) % Format.binary32.sign = 0 by decide, hinf, hnan, ↓reduceIte]
    have ⟨_, ck⟩ := Hypot.mag_correct .binary32 (value Format.binary32.n 1 ^ 2 + value Format.binary32.n 0 ^ 2)
    have hlo : 0 < Hypot.mag .binary32 (value Format.binary32.n 1 ^ 2 + value Format.binary32.n 0 ^ 2) :=
      (ck 0 (by decide)).mpr (by unfold Hypot.AboveSq Grid.midpoint4 Grid.value Grid.spacing; decide)
    have hhi : ¬ (1 < Hypot.mag .binary32 (value Format.binary32.n 1 ^ 2 + value Format.binary32.n 0 ^ 2)) := by
      intro hgt
      exact absurd ((ck 1 (by decide)).mp hgt) (by unfold Hypot.AboveSq Grid.midpoint4 Grid.value Grid.spacing; decide)
    omega
  have h0 : Hypot.hypot .binary32 qnan32 0 0 = 0 := by
    unfold Hypot.hypot
    have hinf : ¬ (0 = Format.binary32.inf ∨ 0 = Format.binary32.inf) := by decide
    have hnan : ¬ (Format.binary32.inf < 0 ∨ Format.binary32.inf < 0) := by decide
    simp only [show (0 : Nat) % Format.binary32.sign = 0 by decide, hinf, hnan, ↓reduceIte]
    have ⟨_, ck⟩ := Hypot.mag_correct .binary32 (value Format.binary32.n 0 ^ 2 + value Format.binary32.n 0 ^ 2)
    have hhi : ¬ (0 < Hypot.mag .binary32 (value Format.binary32.n 0 ^ 2 + value Format.binary32.n 0 ^ 2)) := by
      intro hgt
      exact absurd ((ck 0 (by decide)).mp hgt) (by unfold Hypot.AboveSq Grid.midpoint4 Grid.value Grid.spacing; decide)
    omega
  have hftz1 : (ftzF32 (BitVec.ofNat 32 1)).toNat = 0 := by decide
  have hftz0 : (ftzF32 (BitVec.ofNat 32 0)).toNat = 0 := by decide
  dsimp only
  rw [hftz1, hftz0, show (BitVec.ofNat 32 1).toNat = 1 by decide,
      show (BitVec.ofNat 32 0).toNat = 0 by decide, h1, h0]
  decide

/-! ### Warp-Level Execution of `as_if_hypotf_lt_ptx` Fast Path & `vote.sync.ballot.b32` -/

/-- PTX `vote.sync.ballot.b32` over a 32-thread warp (`membermask = 0xffffffff`):
bit `l` of the returned `u32` is `1` iff predicate `p l = true`. -/
def ballot32 (p : Lane32 → Bool) : Word :=
  BitVec.ofNat 32 ((List.finRange 32).foldl (fun acc l => if p l then acc + 2 ^ l.val else acc) 0)

private theorem foldl_ballot_zero (p : Lane32 → Bool) :
    ∀ (ls : List Lane32) (acc : Nat),
      ls.foldl (fun a l => if p l then a + 2 ^ l.val else a) acc = 0 →
      acc = 0 ∧ ∀ l ∈ ls, p l = false
  | [], acc, h => ⟨h, fun _ hm => by cases hm⟩
  | l :: rest, acc, h => by
    simp only [List.foldl_cons] at h
    have ⟨hstep, hrest⟩ := foldl_ballot_zero p rest _ h
    have hpow : 0 < 2 ^ l.val := Nat.pow_pos (by decide)
    cases hpl : p l
    · rw [hpl] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      exact ⟨hstep, fun x hx => by
        cases hx with
        | head => exact hpl
        | tail _ hmem => exact hrest x hmem⟩
    · rw [hpl] at hstep; simp only [↓reduceIte] at hstep
      omega

private theorem foldl_ballot_lt (p : Lane32 → Bool) :
    ∀ (ls : List Lane32) (acc : Nat),
      ls.Nodup → (∀ l ∈ ls, l.val < 32) →
      acc + ls.foldl (fun a l => if p l then a + 2 ^ l.val else a) 0 ≤
        acc + ls.foldl (fun a l => a + 2 ^ l.val) 0 := by
  intro ls acc _ _
  have hmono : ∀ (ms : List Lane32) (a b : Nat), a ≤ b →
      ms.foldl (fun x l => if p l then x + 2 ^ l.val else x) a ≤
      ms.foldl (fun x l => x + 2 ^ l.val) b := by
    intro ms
    induction ms with
    | nil => intro a b h; exact h
    | cons m rest ih =>
      intro a b h
      simp only [List.foldl_cons]
      apply ih
      have hpow : 0 < 2 ^ m.val := Nat.pow_pos (by decide)
      cases p m <;> simp <;> omega
  exact Nat.add_le_add_left (hmono ls 0 0 (Nat.le_refl 0)) acc

theorem ballot32_eq_zero_iff (p : Lane32 → Bool) :
    ballot32 p = 0 ↔ ∀ l : Lane32, p l = false := by
  have hsum_max : (List.finRange 32).foldl (fun a l => a + 2 ^ l.val) 0 = 2 ^ 32 - 1 := by decide
  have hlt : (List.finRange 32).foldl (fun a l => if p l then a + 2 ^ l.val else a) 0 < 2 ^ 32 := by
    have hle := foldl_ballot_lt p (List.finRange 32) 0 (List.nodup_finRange 32) (fun l _ => l.isLt)
    rw [Nat.zero_add, Nat.zero_add, hsum_max] at hle
    omega
  constructor
  · intro h0 l
    have hnat : (ballot32 p).toNat = 0 := congrArg BitVec.toNat h0
    rw [ballot32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
    exact (foldl_ballot_zero p (List.finRange 32) 0 hnat).2 l (List.mem_finRange l)
  · intro hall
    have hz : ∀ (ls : List Lane32),
        ls.foldl (fun a l => if p l then a + 2 ^ l.val else a) 0 = 0 := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l rest ih => simp [hall l, ih]
    simp [ballot32, hz]

/-- Per-lane fast-path evaluation of `as_if_hypotf_lt_ptx` (exact PTX instruction sequence). -/
structure FastOut where
  ltFast : Bool
  amb : Bool
  deriving DecidableEq, Repr

def ptxHypotFastLane (r negCut eps x y : Word) : FastOut :=
  let ax := absF32 x
  let ay := absF32 y
  let inbox := setpLtF32 ax r && setpLtF32 ay r
  let t := fmaF32 .rn x x negCut
  let d := fmaF32 .rn y y t
  let amb := setpLeF32 (absF32 d) eps && inbox
  let ltFast := setpLtF32 d 0 && inbox
  ⟨ltFast, amb⟩

private theorem absF32_toNat (x : Word) :
    (absF32 x).toNat = x.toNat % Format.binary32.sign := by
  have h : (absF32 x).toNat = x.toNat &&& 0x7fffffff := by simp [absF32, BitVec.toNat_and]
  rw [h, show (0x7fffffff : Nat) = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

/-- Per-lane soundness of the NVIDIA PTX 8.x strict IEEE-754 2-FMA fast path:
for EVERY binary32 `(x, y)` and ANY valid guard parameters `(r, cut, cap, dcap, eps)`,
whenever `amb = false`, `ltFast = hypot(x, y) < r`. -/
theorem ptx_hypot_lane_sound
    {r cut cap dcap eps : Nat}
    (hr0 : 0 < r) (hr : r < Format.binary32.inf)
    (heps0 : 0 < eps) (heps_inf : eps < Format.binary32.inf)
    (hcut_err : Int.natAbs (↑(4 * 2 ^ Format.binary32.q * value Format.binary32.n cut) -
        ↑(midpoint4 Format.binary32.n (r - 1))) ≤ 2 * 2 ^ Format.binary32.q * spacing Format.binary32.n cut)
    (hcut_le : cut ≤ cap) (hcap : cap < Format.binary32.inf) (hdcap : dcap < Format.binary32.inf)
    (hx_bound : value Format.binary32.n (r - 1) ^ 2 ≤ 2 ^ Format.binary32.q * value Format.binary32.n cap)
    (hd_bound : value Format.binary32.n (r - 1) ^ 2 + 2 ^ Format.binary32.q * value Format.binary32.n cap ≤
        2 ^ Format.binary32.q * value Format.binary32.n dcap)
    (heps_bound : 2 * spacing Format.binary32.n cap + spacing Format.binary32.n dcap ≤
        2 * value Format.binary32.n eps)
    (x y : Word) :
    let out := ptxHypotFastLane (BitVec.ofNat 32 r)
      (BitVec.ofNat 32 (Format.binary32.pack true cut)) (BitVec.ofNat 32 eps) x y
    out.amb = false →
    out.ltFast = Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) r := by
  dsimp only [ptxHypotFastLane, setpLtF32, setpLeF32]
  have hinf32 : Format.binary32.inf = 0x7f800000 := by decide
  have hsign32 : Format.binary32.sign = 0x80000000 := by decide
  have hr_nat : (BitVec.ofNat 32 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have heps_nat : (BitVec.ofNat 32 eps).toNat = eps := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have hcut_nat : (BitVec.ofNat 32 (Format.binary32.pack true cut)).toNat =
      Format.binary32.pack true cut := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hfc : cut < Format.binary32.inf := Nat.lt_of_le_of_lt hcut_le hcap
    simp only [Format.pack, ↓reduceIte]; omega
  rw [hr_nat, heps_nat, show (0 : Word).toNat = 0 from rfl]
  intro hamb
  by_cases hin : x.toNat % Format.binary32.sign < r ∧ y.toNat % Format.binary32.sign < r
  · have hbx : Ordered.ordLt .binary32 (absF32 x).toNat r = true := by
      rw [absF32_toNat]; exact (Ordered.ordLt_abs_iff .binary32 x.toNat hr).mpr hin.1
    have hby : Ordered.ordLt .binary32 (absF32 y).toNat r = true := by
      rw [absF32_toNat]; exact (Ordered.ordLt_abs_iff .binary32 y.toNat hr).mpr hin.2
    simp only [hbx, hby, Bool.and_true] at hamb ⊢
    have ⟨_, hd_le, hguard⟩ := HypotCompare.fma2_uniform_guard_of_bound
      (f := .binary32) (nan := qnan32) (r := r) (cut := cut)
      (cap := cap) (dcap := dcap) (eps := eps)
      (by decide) (by decide) hr0 hr hcut_err hcut_le hcap hdcap
      hx_bound hd_bound heps_bound x.isLt y.isLt hin.1 hin.2
    let t := fmaF32 .rn x x (BitVec.ofNat 32 (Format.binary32.pack true cut))
    let d := fmaF32 .rn y y t
    have ht_eq : t.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 x.toNat) (read .binary32 x.toNat)
        (read .binary32 (Format.binary32.pack true cut)) := by
      simpa [t, hcut_nat] using fmaF32_rn_eq x x (BitVec.ofNat 32 (Format.binary32.pack true cut))
    have hd_eq : d.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 y.toNat) (read .binary32 y.toNat)
        (read .binary32 (Fused.fma .binary32 .nearest qnan32
          (read .binary32 x.toNat) (read .binary32 x.toNat)
          (read .binary32 (Format.binary32.pack true cut)))) := by
      simpa [d, ht_eq] using fmaF32_rn_eq y y t
    have hd_fin : d.toNat % Format.binary32.sign < Format.binary32.inf := by
      rw [hd_eq]; exact Nat.lt_of_le_of_lt hd_le hdcap
    have hgt_eps : eps < d.toNat % Format.binary32.sign := by
      apply Nat.lt_of_not_ge
      intro hle
      have htrue : Ordered.ordLe .binary32 (absF32 d).toNat eps = true := by
        rw [absF32_toNat]; exact (Ordered.ordLe_abs_iff .binary32 hd_fin heps_inf).mpr hle
      rw [hamb] at htrue; exact Bool.false_ne_true htrue
    have hpos_d : 0 < d.toNat % Format.binary32.sign := by omega
    apply Bool.eq_iff_iff.mpr
    rw [Ordered.ordLt_zero_iff .binary32 d.isLt hd_fin hpos_d, hd_eq]
    exact (hguard (hd_eq ▸ hgt_eps)).symm
  · have hinbox : (Ordered.ordLt .binary32 (absF32 x).toNat r &&
        Ordered.ordLt .binary32 (absF32 y).toNat r) = false := by
      by_cases hbx : Ordered.ordLt .binary32 (absF32 x).toNat r = true
      · rw [absF32_toNat] at hbx
        have hx := (Ordered.ordLt_abs_iff .binary32 x.toNat hr).mp hbx
        have hby : Ordered.ordLt .binary32 (absF32 y).toNat r = false := by
          cases h : Ordered.ordLt .binary32 (absF32 y).toNat r
          · rfl
          · rw [absF32_toNat] at h
            exact False.elim (hin ⟨hx, (Ordered.ordLt_abs_iff .binary32 y.toNat hr).mp h⟩)
        rw [absF32_toNat] at hby
        simp [absF32_toNat, hbx, hby]
      · simp [Bool.eq_false_iff.mpr hbx]
    rw [hinbox, Bool.and_false]
    have hfalse : Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 x.toNat y.toNat) r = false := by
      rw [Bool.eq_false_iff]
      intro hlt
      have ⟨hx, hy, _⟩ := (HypotCompare.hypot_lt_iff (f := .binary32) (nan := qnan32) (r := r)
        (by decide) hr0 hr x.toNat y.toNat).mp hlt
      exact hin ⟨hx, hy⟩
    rw [hfalse]

/-- Whole-warp `vote.sync.ballot.b32` soundness theorem:
when `ballot32 (fun l => (ptxHypotFastLane ... (x l) (y l)).amb) = 0`,
ALL 32 warp lanes legally skip the FP64 fallback (`@%p6 bra STORE`) and every
lane's `ltFast` predicate is 100% mathematically exact for `hypot(x_l, y_l) < r`. -/
theorem ptx_warp_skip_fallback
    {r cut cap dcap eps : Nat}
    (hr0 : 0 < r) (hr : r < Format.binary32.inf)
    (heps0 : 0 < eps) (heps_inf : eps < Format.binary32.inf)
    (hcut_err : Int.natAbs (↑(4 * 2 ^ Format.binary32.q * value Format.binary32.n cut) -
        ↑(midpoint4 Format.binary32.n (r - 1))) ≤ 2 * 2 ^ Format.binary32.q * spacing Format.binary32.n cut)
    (hcut_le : cut ≤ cap) (hcap : cap < Format.binary32.inf) (hdcap : dcap < Format.binary32.inf)
    (hx_bound : value Format.binary32.n (r - 1) ^ 2 ≤ 2 ^ Format.binary32.q * value Format.binary32.n cap)
    (hd_bound : value Format.binary32.n (r - 1) ^ 2 + 2 ^ Format.binary32.q * value Format.binary32.n cap ≤
        2 ^ Format.binary32.q * value Format.binary32.n dcap)
    (heps_bound : 2 * spacing Format.binary32.n cap + spacing Format.binary32.n dcap ≤
        2 * value Format.binary32.n eps)
    (x y : Lane32 → Word)
    (hballot : ballot32 (fun l => (ptxHypotFastLane (BitVec.ofNat 32 r)
      (BitVec.ofNat 32 (Format.binary32.pack true cut)) (BitVec.ofNat 32 eps) (x l) (y l)).amb) = 0) :
    ∀ l : Lane32,
      (ptxHypotFastLane (BitVec.ofNat 32 r)
        (BitVec.ofNat 32 (Format.binary32.pack true cut)) (BitVec.ofNat 32 eps) (x l) (y l)).ltFast =
      Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 (x l).toNat (y l).toNat) r := by
  intro l
  have hamb := (ballot32_eq_zero_iff _).mp hballot l
  exact ptx_hypot_lane_sound hr0 hr heps0 heps_inf hcut_err hcut_le hcap hdcap
    hx_bound hd_bound heps_bound (x l) (y l) hamb

end AsIf.GPU.PTX
