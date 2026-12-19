import AsIf.AArch64.ISA
import AsIf.Optimizations.HypotCompare

/-!
End-to-end ELF machine-code verification of `as_if_hypotf_lt_block4`
(`kernels/aarch64/hypot_lt.S`, 80 bytes, cross-assembled with Clang 23
`--target=aarch64-unknown-linux-gnu`) in `AsIf.AArch64.ISA`.

Proves that for ALL 4 NEON lanes `i : Fin 4`, ALL binary32 inputs `(x_i, y_i)`,
and ANY valid guard parameters `(r, cut, cap, dcap, eps)` satisfying
`AsIf.HypotCompare.fma2_uniform_guard_of_bound`:
whenever `amb_out[i] = 0`, `lt_out[i] = 0xffffffff ↔ hypot(x_i, y_i) < r`.
-/

namespace AsIf.AArch64.HypotBlock

open AsIf AsIf.Grid AsIf.Format AsIf.Fused AsIf.Ordered AsIf.Hypot AsIf.HypotCompare
open AsIf.AArch64.ISA

/-- Exact 80-byte `.text` section of `as_if_hypotf_lt_block4` (`build/hypot_lt-aarch64.o`),
pinned to the ELF object by `tools/check_text.py`. -/
def bytes : List Byte :=
  [ 0x00, 0x04, 0x04, 0x4e, 0x21, 0x04, 0x04, 0x4e, 0x42, 0x04, 0x04, 0x4e,
    0x03, 0x00, 0xc0, 0x3d, 0x24, 0x00, 0xc0, 0x3d, 0x65, 0xf8, 0xa0, 0x4e,
    0x86, 0xf8, 0xa0, 0x4e, 0x05, 0xe4, 0xa5, 0x6e, 0x06, 0xe4, 0xa6, 0x6e,
    0xa5, 0x1c, 0x26, 0x4e, 0x61, 0xcc, 0x23, 0x4e, 0x81, 0xcc, 0x24, 0x4e,
    0x26, 0xf8, 0xa0, 0x4e, 0x46, 0xe4, 0x26, 0x6e, 0xc6, 0x1c, 0x25, 0x4e,
    0x27, 0xe8, 0xa0, 0x4e, 0xe7, 0x1c, 0x25, 0x4e, 0x47, 0x00, 0x80, 0x3d,
    0x66, 0x00, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6 ]

private abbrev x0 : XReg := ⟨0, by decide⟩
private abbrev x1 : XReg := ⟨1, by decide⟩
private abbrev x2 : XReg := ⟨2, by decide⟩
private abbrev x3 : XReg := ⟨3, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩
private abbrev v7 : VReg := ⟨7, by decide⟩

def ops : List Instr :=
  [ .dup4s v0 v0, .dup4s v1 v1, .dup4s v2 v2,
    .ldrQ v3 x0, .ldrQ v4 x1,
    .fabs4s v5 v3, .fabs4s v6 v4,
    .fcmgt4s v5 v0 v5, .fcmgt4s v6 v0 v6, .and16b v5 v5 v6,
    .fmla4s v1 v3 v3, .fmla4s v1 v4 v4,
    .fabs4s v6 v1, .fcmge4s v6 v2 v6, .and16b v6 v6 v5,
    .fcmlt4sZero v7 v1, .and16b v7 v7 v5,
    .strQ v7 x2, .strQ v6 x3, .ret ]

theorem decoded : decodeBytes bytes = some ops := by decide

private theorem mask32_and (a b : Bool) : mask32 a &&& mask32 b = mask32 (a && b) := by
  cases a <;> cases b <;> decide

private theorem fabs32_toNat (x : DWord) :
    (fabs32 x).toNat = x.toNat % Format.binary32.sign := by
  have h : (fabs32 x).toNat = x.toNat &&& 0x7fffffff := by
    simp [fabs32, BitVec.toNat_and]
  rw [h, show (0x7fffffff : Nat) = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem ordLt_fabs_iff (x : DWord) {r : Nat} (hr : r < Format.binary32.inf) :
    Ordered.ordLt .binary32 (fabs32 x).toNat r = true ↔ x.toNat % Format.binary32.sign < r := by
  rw [fabs32_toNat]; exact Ordered.ordLt_abs_iff .binary32 x.toNat hr

private theorem ordLe_fabs_iff (d : DWord) (hd : d.toNat % Format.binary32.sign < Format.binary32.inf)
    {eps : Nat} (heps : eps < Format.binary32.inf) :
    Ordered.ordLe .binary32 (fabs32 d).toNat eps = true ↔ d.toNat % Format.binary32.sign ≤ eps := by
  rw [fabs32_toNat]; exact Ordered.ordLe_abs_iff .binary32 hd heps

private theorem ordLt_zero_iff (d : DWord) (hd : d.toNat % Format.binary32.sign < Format.binary32.inf)
    (hpos : 0 < d.toNat % Format.binary32.sign) :
    Ordered.ordLt .binary32 d.toNat 0 = true ↔ Format.binary32.sign ≤ d.toNat :=
  Ordered.ordLt_zero_iff .binary32 d.isLt hd hpos

private theorem fma32_eq_nat (a b c : DWord) :
    (fma32 a b c).toNat =
      Fused.fma .binary32 .nearest qnan32
        (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat) := by
  unfold fma32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Fused.write_bound (by decide) .nearest _

/-- End-to-end AArch64 NEON ELF machine-code correctness theorem for `as_if_hypotf_lt_block4`:
decoding the exact 80-byte ELF `.text` image and running it on disjoint `lt_out`/`amb_out`
buffers produces 4 lane masks such that for EVERY lane `i : Fin 4` and EVERY binary32
pair `(x_i, y_i)`: whenever `amb_out[i] = 0`, `lt_out[i] = 0xffffffff ↔ hypot(x_i, y_i) < r`
and `lt_out[i] = 0 ↔ hypot(x_i, y_i) < r` is false. -/
theorem block4_correct (s : State)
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
    (hr_reg : s.v v0 ⟨0, by decide⟩ = BitVec.ofNat 32 r)
    (hcut_reg : s.v v1 ⟨0, by decide⟩ = BitVec.ofNat 32 (Format.binary32.pack true cut))
    (heps_reg : s.v v2 ⟨0, by decide⟩ = BitVec.ofNat 32 eps)
    (hdisj : (s.x x2).toNat + 16 ≤ (s.x x3).toNat ∨ (s.x x3).toNat + 16 ≤ (s.x x2).toNat) :
    ∃ p, decodeBytes bytes = some p ∧
      let s' := eval s p
      ∀ i : Fin 4,
        let xi := loadVec4 s.mem (s.x x0).toNat i
        let yi := loadVec4 s.mem (s.x x1).toNat i
        let ltMask := loadVec4 s'.mem (s.x x2).toNat i
        let ambMask := loadVec4 s'.mem (s.x x3).toNat i
        (ambMask = 0 →
          ltMask = mask32 (Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 xi.toNat yi.toNat) r)) := by
  refine ⟨ops, decoded, ?_⟩
  dsimp only
  intro i
  have hmem : (eval s ops).mem =
      storeVec4 (storeVec4 s.mem (s.x x2).toNat
        (fun j =>
          let xj := loadVec4 s.mem (s.x x0).toNat j
          let yj := loadVec4 s.mem (s.x x1).toNat j
          let d := fma32 yj yj (fma32 xj xj (s.v v1 ⟨0, by decide⟩))
          let inbox := fcmgt32 (s.v v0 ⟨0, by decide⟩) (fabs32 xj) &&&
                       fcmgt32 (s.v v0 ⟨0, by decide⟩) (fabs32 yj)
          fcmltZero32 d &&& inbox))
        (s.x x3).toNat
        (fun j =>
          let xj := loadVec4 s.mem (s.x x0).toNat j
          let yj := loadVec4 s.mem (s.x x1).toNat j
          let d := fma32 yj yj (fma32 xj xj (s.v v1 ⟨0, by decide⟩))
          let inbox := fcmgt32 (s.v v0 ⟨0, by decide⟩) (fabs32 xj) &&&
                       fcmgt32 (s.v v0 ⟨0, by decide⟩) (fabs32 yj)
          fcmge32 (s.v v2 ⟨0, by decide⟩) (fabs32 d) &&& inbox) := by
    simp [eval, ops, ISA.step, State.setV, x0, x1, x2, x3, v0, v1, v2, v3, v4, v5, v6, v7]
  rw [hmem, loadVec4_storeVec4_same, loadVec4_storeVec4_disjoint _ _ (hdisj.symm), loadVec4_storeVec4_same]
  rw [hr_reg, hcut_reg, heps_reg]
  let xi := loadVec4 s.mem (s.x x0).toNat i
  let yi := loadVec4 s.mem (s.x x1).toNat i
  change (fcmge32 (BitVec.ofNat 32 eps) (fabs32 (fma32 yi yi (fma32 xi xi (BitVec.ofNat 32 (Format.binary32.pack true cut))))) &&&
      (fcmgt32 (BitVec.ofNat 32 r) (fabs32 xi) &&& fcmgt32 (BitVec.ofNat 32 r) (fabs32 yi))) = 0 →
    (fcmltZero32 (fma32 yi yi (fma32 xi xi (BitVec.ofNat 32 (Format.binary32.pack true cut)))) &&&
      (fcmgt32 (BitVec.ofNat 32 r) (fabs32 xi) &&& fcmgt32 (BitVec.ofNat 32 r) (fabs32 yi))) =
    mask32 (Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 xi.toNat yi.toNat) r)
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
  simp only [fcmgt32, fcmge32, fcmltZero32, hr_nat, heps_nat, mask32_and]
  intro hamb
  by_cases hin : xi.toNat % Format.binary32.sign < r ∧ yi.toNat % Format.binary32.sign < r
  · have hbx : Ordered.ordLt .binary32 (fabs32 xi).toNat r = true :=
      (ordLt_fabs_iff xi hr).mpr hin.1
    have hby : Ordered.ordLt .binary32 (fabs32 yi).toNat r = true :=
      (ordLt_fabs_iff yi hr).mpr hin.2
    simp only [hbx, hby, Bool.and_true] at hamb ⊢
    have ⟨_, hd_le, hguard⟩ := HypotCompare.fma2_uniform_guard_of_bound
      (f := .binary32) (nan := qnan32) (r := r) (cut := cut)
      (cap := cap) (dcap := dcap) (eps := eps)
      (by decide) (by decide) hr0 hr hcut_err hcut_le hcap hdcap
      hx_bound hd_bound heps_bound xi.isLt yi.isLt hin.1 hin.2
    let t := fma32 xi xi (BitVec.ofNat 32 (Format.binary32.pack true cut))
    let d := fma32 yi yi t
    have ht_eq : t.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 xi.toNat) (read .binary32 xi.toNat)
        (read .binary32 (Format.binary32.pack true cut)) := by
      simpa [t, hcut_nat] using fma32_eq_nat xi xi (BitVec.ofNat 32 (Format.binary32.pack true cut))
    have hd_eq : d.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 yi.toNat) (read .binary32 yi.toNat)
        (read .binary32 (Fused.fma .binary32 .nearest qnan32
          (read .binary32 xi.toNat) (read .binary32 xi.toNat)
          (read .binary32 (Format.binary32.pack true cut)))) := by
      simpa [d, ht_eq] using fma32_eq_nat yi yi t
    have hd_fin : d.toNat % Format.binary32.sign < Format.binary32.inf := by
      rw [hd_eq]; exact Nat.lt_of_le_of_lt hd_le hdcap
    have hnot_le : Ordered.ordLe .binary32 (fabs32 d).toNat eps = false := by
      cases h : Ordered.ordLe .binary32 (fabs32 d).toNat eps
      · rfl
      · rw [h] at hamb; exact absurd hamb (by decide)
    have hgt_eps : eps < d.toNat % Format.binary32.sign := by
      apply Nat.lt_of_not_ge
      intro hle
      have htrue := (ordLe_fabs_iff d hd_fin heps_inf).mpr hle
      rw [hnot_le] at htrue
      exact Bool.false_ne_true htrue
    have hpos_d : 0 < d.toNat % Format.binary32.sign := by omega
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [ordLt_zero_iff d hd_fin hpos_d, hd_eq]
    exact (hguard (hd_eq ▸ hgt_eps)).symm
  · have hinbox : (Ordered.ordLt .binary32 (fabs32 xi).toNat r &&
        Ordered.ordLt .binary32 (fabs32 yi).toNat r) = false := by
      by_cases hbx : Ordered.ordLt .binary32 (fabs32 xi).toNat r = true
      · have hx := (ordLt_fabs_iff xi hr).mp hbx
        have hby : Ordered.ordLt .binary32 (fabs32 yi).toNat r = false := by
          cases h : Ordered.ordLt .binary32 (fabs32 yi).toNat r
          · rfl
          · exact False.elim (hin ⟨hx, (ordLt_fabs_iff yi hr).mp h⟩)
        simp [hbx, hby]
      · simp [Bool.eq_false_iff.mpr hbx]
    rw [hinbox, Bool.and_false]
    have hfalse : Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 xi.toNat yi.toNat) r = false := by
      rw [Bool.eq_false_iff]
      intro hlt
      have ⟨hx, hy, _⟩ := (HypotCompare.hypot_lt_iff (f := .binary32) (nan := qnan32) (r := r)
        (by decide) hr0 hr xi.toNat yi.toNat).mp hlt
      exact hin ⟨hx, hy⟩
    rw [hfalse]

end AsIf.AArch64.HypotBlock
