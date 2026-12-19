import AsIf.RISCV.ISA
import AsIf.Optimizations.HypotCompare

/-!
End-to-end Vector-Length-Agnostic (VLA) ELF machine-code verification of
`as_if_hypotf_lt_rvv` (`kernels/riscv64/hypot_lt.S`, 78 bytes, cross-assembled
with Clang 23 `--target=riscv64-unknown-linux-gnu -march=rv64gcv`) in
`AsIf.RISCV.ISA`.

Proves that for **ANY hardware vector length `vlmax`** (VLEN = 128, 256, 512,
1024, …), ANY requested count `n`, EVERY active lane `i < min n vlmax`, EVERY
binary32 pair `(x_i, y_i)`, and ANY valid guard parameters `(r, cut, cap, dcap, eps)`:
whenever `amb_bit[i] = false`, `lt_bit[i] = true ↔ hypot(x_i, y_i) < r`.
-/

namespace AsIf.RISCV.HypotBlock

open AsIf AsIf.Grid AsIf.Format AsIf.Fused AsIf.Ordered AsIf.Hypot AsIf.HypotCompare
open AsIf.RISCV.ISA

/-- Exact 78-byte `.text` section of `as_if_hypotf_lt_rvv` (`build/hypot_lt-riscv64.o`),
pinned to the ELF object by `tools/check_text.py`. -/
def bytes : List Byte :=
  [ 0x57, 0x75, 0x05, 0x0d, 0x87, 0xe0, 0x05, 0x02, 0x07, 0x61, 0x06, 0x02,
    0xd7, 0x91, 0x10, 0x2a, 0x57, 0x12, 0x21, 0x2a, 0xd7, 0x52, 0x35, 0x6e,
    0x57, 0x53, 0x45, 0x6e, 0xd7, 0x22, 0x53, 0x66, 0xd7, 0xd3, 0x05, 0x5e,
    0xd7, 0x93, 0x10, 0xb2, 0xd7, 0x13, 0x21, 0xb2, 0x57, 0x94, 0x73, 0x2a,
    0x57, 0x53, 0x86, 0x66, 0x57, 0xa3, 0x62, 0x66, 0x53, 0x00, 0x00, 0xf0,
    0xd7, 0x54, 0x70, 0x6e, 0xd7, 0xa4, 0x92, 0x66, 0xa7, 0x84, 0xb6, 0x02,
    0x27, 0x03, 0xb7, 0x02, 0x82, 0x80 ]

private abbrev x0 : Reg := ⟨0, by decide⟩
private abbrev a0 : Reg := ⟨10, by decide⟩
private abbrev a1 : Reg := ⟨11, by decide⟩
private abbrev a2 : Reg := ⟨12, by decide⟩
private abbrev a3 : Reg := ⟨13, by decide⟩
private abbrev a4 : Reg := ⟨14, by decide⟩
private abbrev ft0 : FReg := ⟨0, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev fa2 : FReg := ⟨12, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩
private abbrev v7 : VReg := ⟨7, by decide⟩
private abbrev v8 : VReg := ⟨8, by decide⟩
private abbrev v9 : VReg := ⟨9, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 a0 a0,
    .vle32 v1 a1, .vle32 v2 a2,
    .vfabs v3 v1, .vfabs v4 v2,
    .vmfltVf v5 v3 fa0, .vmfltVf v6 v4 fa0, .vmandMm v5 v5 v6,
    .vfmvVf v7 fa1,
    .vfmaccVv v7 v1 v1, .vfmaccVv v7 v2 v2,
    .vfabs v8 v7, .vmfleVf v6 v8 fa2, .vmandMm v6 v6 v5,
    .fmvWX ft0 x0, .vmfltVf v9 v7 ft0, .vmandMm v9 v9 v5,
    .vsm v9 a3, .vsm v6 a4, .ret ]

theorem decoded : decodeBytes bytes = some ops := by decide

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

/-- End-to-end Vector-Length-Agnostic RISC-V RVV 1.0 ELF machine-code correctness
theorem for `as_if_hypotf_lt_rvv`: holds simultaneously for ALL hardware vector
lengths `s.vlmax`, ALL requested element counts `s.x a0`, ALL active lanes
`i < min (s.x a0).toNat s.vlmax`, and ALL binary32 inputs `(x_i, y_i)`. -/
theorem block_rvv_correct (s : State)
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
    (hr_reg : s.f fa0 = BitVec.ofNat 32 r)
    (hcut_reg : s.f fa1 = BitVec.ofNat 32 (Format.binary32.pack true cut))
    (heps_reg : s.f fa2 = BitVec.ofNat 32 eps)
    (hdisj : (s.x a3).toNat + maskBytes (min (s.x a0).toNat s.vlmax) ≤ (s.x a4).toNat ∨
             (s.x a4).toNat + maskBytes (min (s.x a0).toNat s.vlmax) ≤ (s.x a3).toNat) :
    ∃ p, decodeBytes bytes = some p ∧
      let s' := eval s p
      let vl := min (s.x a0).toNat s.vlmax
      s'.vl = vl ∧
      ∀ i, i < vl →
        let xi := readD s.mem ((s.x a1).toNat + 4 * i)
        let yi := readD s.mem ((s.x a2).toNat + 4 * i)
        let ltBit := readMaskBit s'.mem (s.x a3).toNat i
        let ambBit := readMaskBit s'.mem (s.x a4).toNat i
        (ambBit = false →
          ltBit = Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 xi.toNat yi.toNat) r) := by
  refine ⟨ops, decoded, rfl, ?_⟩
  dsimp only
  intro i hi
  have hmem : (eval s ops).mem =
      storeMask (storeMask s.mem (s.x a3).toNat (min (s.x a0).toNat s.vlmax)
        (fun j =>
          let xj := readD s.mem ((s.x a1).toNat + 4 * j)
          let yj := readD s.mem ((s.x a2).toNat + 4 * j)
          let d := fma32 yj yj (fma32 xj xj (s.f fa1))
          let inbox := Ordered.ordLt .binary32 (fabs32 xj).toNat (s.f fa0).toNat &&
                       Ordered.ordLt .binary32 (fabs32 yj).toNat (s.f fa0).toNat
          Ordered.ordLt .binary32 d.toNat 0 && inbox))
        (s.x a4).toNat (min (s.x a0).toNat s.vlmax)
        (fun j =>
          let xj := readD s.mem ((s.x a1).toNat + 4 * j)
          let yj := readD s.mem ((s.x a2).toNat + 4 * j)
          let d := fma32 yj yj (fma32 xj xj (s.f fa1))
          let inbox := Ordered.ordLt .binary32 (fabs32 xj).toNat (s.f fa0).toNat &&
                       Ordered.ordLt .binary32 (fabs32 yj).toNat (s.f fa0).toNat
          Ordered.ordLe .binary32 (fabs32 d).toNat (s.f fa2).toNat && inbox) := by
    simp [eval, ops, ISA.step, State.readX, State.setX, State.setF, State.setV, State.setM,
      x0, a0, a1, a2, a3, a4, ft0, fa0, fa1, fa2, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  rw [hmem, readMaskBit_storeMask_same _ _ _ _ hi,
      readMaskBit_storeMask_disjoint _ _ hdisj.symm hi,
      readMaskBit_storeMask_same _ _ _ _ hi]
  rw [hr_reg, hcut_reg, heps_reg]
  let xi := readD s.mem ((s.x a1).toNat + 4 * i)
  let yi := readD s.mem ((s.x a2).toNat + 4 * i)
  change (Ordered.ordLe .binary32 (fabs32 (fma32 yi yi (fma32 xi xi (BitVec.ofNat 32 (Format.binary32.pack true cut))))).toNat
      (BitVec.ofNat 32 eps).toNat &&
      (Ordered.ordLt .binary32 (fabs32 xi).toNat (BitVec.ofNat 32 r).toNat &&
       Ordered.ordLt .binary32 (fabs32 yi).toNat (BitVec.ofNat 32 r).toNat)) = false →
    (Ordered.ordLt .binary32 (fma32 yi yi (fma32 xi xi (BitVec.ofNat 32 (Format.binary32.pack true cut)))).toNat 0 &&
      (Ordered.ordLt .binary32 (fabs32 xi).toNat (BitVec.ofNat 32 r).toNat &&
       Ordered.ordLt .binary32 (fabs32 yi).toNat (BitVec.ofNat 32 r).toNat)) =
    Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 xi.toNat yi.toNat) r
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
  rw [hr_nat, heps_nat]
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
    have hgt_eps : eps < d.toNat % Format.binary32.sign := by
      apply Nat.lt_of_not_ge
      intro hle
      have htrue := (ordLe_fabs_iff d hd_fin heps_inf).mpr hle
      rw [hamb] at htrue
      exact Bool.false_ne_true htrue
    have hpos_d : 0 < d.toNat % Format.binary32.sign := by omega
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

end AsIf.RISCV.HypotBlock
