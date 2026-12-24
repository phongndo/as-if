import AsIf.GPU.PTX64.Math64.Arc
import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.ArcWays

/-!
`as_if_asinh_cr`, `as_if_atanh_cr` and `as_if_acosh_cr` in the PTX module, over the search
`asif_m64_hyper_above` of the slow path.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound AsIf.Machine.Math64.ArcWays

/-- `abs.f64` gives `|x|`. For a NaN it may give any NaN, and each is above all numbers. -/
theorem Arc.abs_cases {x u : W64} (h : Tag.d.Same u (x &&& 0x7fffffffffffffff#64)) :
    (∀ c : W64, c.toNat ≤ 0x7ff0000000000001 → BitVec.ult u c = false ∧
      BitVec.ult (x &&& 0x7fffffffffffffff#64) c = false) ∨
      u = x &&& 0x7fffffffffffffff#64 :=
  h.symm.imp_left fun n _ l => ⟨nan_ult n.1 l, nan_ult n.2 l⟩

theorem Arc.ule_of {u c : W64} {p : Bool} (h : BitVec.ult u c = p) : BitVec.ule c u = !p := by
  rw [BitVec.ule_eq_not_ult, h]

/-- What is not below `c` and not below the next number is not `c`. -/
theorem Arc.ne_of {u c d : W64} (h : BitVec.ult u d = false) (l : BitVec.ult c d = true) :
    (u == c) = false :=
  beq_false_of_ne fun e => by rw [e, l] at h; cases h

theorem Arc.kinds : lo 2#64 = 2#32 ∧ lo 3#64 = 3#32 ∧ lo 4#64 = 4#32 := by decide

ptx_lift as_if_asinh_cr

theorem asinh {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_asinh_cr Specs.as_if_asinh_cr := by
  ptx_start as_if_asinh_cr [asinh_core h, normalize, ln h, dd_near h, arc_near h above] [x]
  intro u hu
  obtain ⟨-, big, rest⟩ := guess_ways (asinh_eq · x) (arc_near_mono ..)
  rcases Arc.abs_cases hu with n | rfl
  · obtain ⟨n0, n1⟩ := n 0x7ff0000000000000#64 (by decide)
    exact ⟨fun p => (by rw [n0] at p; cases p), fun _ => big (Arc.ule_of n1)⟩
  dsimp only
  simp only [lo_accuracy, Arc.kinds.1]
  refine ⟨fun p => ?_, fun p => big (Arc.ule_of p)⟩
  have p := Arc.ule_of p
  refine ⟨(rest p).1, fun q => ?_⟩
  have way := (rest p).2 q
  obtain ⟨b0, b1⟩ := between (a := 0x3e50000000000000) (by decide) p q
  have pos : 0 < (x &&& 0x7fffffffffffffff#64).toNat := by omega
  obtain ⟨small, normal⟩ := positive_normal pos b1
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have k1 := below k
    refine ⟨⟨b0, k1⟩, near_pre (Places.asinh_core
      (range_of_bits b0 (Nat.le_of_lt k1) (by decide))) _, ?_⟩
    rw [asinhR, k, Bool.cond_true] at way
    exact arc_end (F := fun c => c ||| x &&& 0x8000000000000000#64)
      (G := fun c => c ||| x &&& 0x8000000000000000#64)
      way hp small (fun _ => BitVec.or_comm ..) (fun _ => BitVec.or_comm ..)
  · have fin := ln_twice_finite pos b1
    rw [asinhR, k, Bool.cond_false, ln_twice_form] at way
    rw [ln_twice_form] at fin
    refine ⟨small, normal, near_pre fin _, ?_⟩
    exact arc_end (F := fun c => c ||| x &&& 0x8000000000000000#64)
      (G := fun c => c ||| x &&& 0x8000000000000000#64)
      way hp small (fun _ => BitVec.or_comm ..) (fun _ => BitVec.or_comm ..)

ptx_lift as_if_atanh_cr

theorem atanh {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_atanh_cr Specs.as_if_atanh_cr := by
  ptx_start as_if_atanh_cr [atanh_core h, dd_near h, arc_near h above] [x]
  intro u hu
  obtain ⟨-, edge, rest⟩ := guess_ways (atanh_eq · x) (arc_near_mono ..)
  rcases Arc.abs_cases hu with n | rfl
  · obtain ⟨n0, n1⟩ := n 0x3ff0000000000000#64 (by decide)
    obtain ⟨m0, m1⟩ := n 0x7ff0000000000000#64 (by decide)
    refine ⟨fun p => (by rw [n0] at p; cases p), fun _ => ?_⟩
    have edge := edge (Arc.ule_of n1)
    rw [Arc.ne_of m1 (by decide)] at edge
    rw [Arc.ne_of m0 (by decide)]
    exact edge
  dsimp only
  simp only [lo_accuracy, Arc.kinds.2.2]
  refine ⟨fun p => ?_, fun p => edge (Arc.ule_of p)⟩
  have p := Arc.ule_of p
  refine ⟨(rest p).1, fun q => ?_⟩
  have way := (rest p).2 q
  obtain ⟨b0, b1⟩ := between (a := 0x3e40000000000000) (by decide) p q
  rw [atanhR] at way
  refine ⟨b1, near_pre (Places.atanh_core
    (range_of_bits (Nat.zero_le _) (Nat.le_pred_of_lt b1) (by decide))) _, ?_⟩
  exact arc_end (F := fun c => c ||| x &&& 0x8000000000000000#64)
    (G := fun c => c ||| x &&& 0x8000000000000000#64)
    way hp ⟨by omega, by omega⟩ (fun _ => BitVec.or_comm ..) (fun _ => BitVec.or_comm ..)

ptx_lift as_if_acosh_cr

theorem acosh {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_acosh_cr Specs.as_if_acosh_cr := by
  ptx_start as_if_acosh_cr [acosh_core h, normalize, ln h, dd_near h, arc_near h above] [x]
  obtain ⟨-, edge, rest⟩ := guess_ways (acosh_eq · x) (arc_near_mono ..)
  dsimp only
  simp only [lo_accuracy, Arc.kinds.2.1]
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have p : acoshOut x = false := Arc.ule_of p
    have way := (rest p).2 rfl
    obtain ⟨b0, b1⟩ := (acosh_test x).2 p
    have pos : 0 < x.toNat := by omega
    obtain ⟨small, normal⟩ := positive_normal pos b1
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have k1 := below k
      have fin := Places.acosh_core (range_of_bits b0 (Nat.le_of_lt k1) (by decide))
      rw [acoshR, k, Bool.cond_true] at way
      exact ⟨⟨b0, k1⟩, near_pre fin _, arc_end_plain way hp small⟩
    · have fin := ln_twice_finite pos b1
      rw [acoshR, k, Bool.cond_false, ln_twice_form] at way
      rw [ln_twice_form] at fin
      exact ⟨small, normal, near_pre fin _, arc_end_plain way hp small⟩
  · have edge := edge (Arc.ule_of p)
    unfold asif_m64_acosh_special at edge
    refine Eq.trans ?_ edge
    cases k : x == 0x7ff0000000000000#64
    · rfl
    · rw [beq_iff_eq.mp k]

end AsIf.GPU.PTX64.Machine64
