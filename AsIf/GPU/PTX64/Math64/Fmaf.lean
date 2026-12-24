import AsIf.GPU.PTX64.Specs

/-!
**The PTX text of `as_if_fmaf_cr` computes the Lean definition**, for all words.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-! The code reads the bits of the three arguments and of a sum, which can be a NaN. The registers
are any words that a GPU can have there. -/
ptx_lift as_if_fmaf_cr loose [(1, 0), (3, 8), (5, 16), (15, 172)]

open Math64.Exact in
theorem fmaf {W : World} : Fulfils W Lib.as_if_fmaf_cr Specs.as_if_fmaf_cr := by
  ptx_start as_if_fmaf_cr [] [x, y, z]
  have r := word_lt (as_if_fmaf_cr (lo x) (lo y) (lo z))
  intro u1 s1 u2 s2 u3 s3
  rw [show f2d (lo u1) = f2d (lo x) from f2d_eq s1, show f2d (lo u2) = f2d (lo y) from f2d_eq s2,
    show f2d (lo u3) = f2d (lo z) from f2d_eq s3]
  intro x1 x2 x3 u same
  have q : _ = d2f (odd x2 (rest x1 (f2d (lo z)) x2)) := fmaf_eq (lo x) (lo y) (lo z)
  have e3 : x3 = rest x1 (f2d (lo z)) x2 := rfl
  rw [← e3] at q
  cases n : isNaN64 x2 with
  | true =>
    have nu : isNaN64 u = true := same.elim (fun e => e ▸ n) (·.1)
    have n3 : isNaN64 x3 = true := by rw [e3, rest_nan _ _ n]; decide +kernel
    refine ⟨fun _ => ⟨(d2f_of_nan nu).trans (fmaf_nan n).symm, r⟩, fun v => ?_⟩
    rw [n3, Bool.true_or, Bool.or_true, Bool.or_true] at v
    cases v
  | false =>
    obtain rfl : u = x2 := same_d same n
    refine ⟨fun v => ⟨?_, r⟩, fun v => ?_⟩
    · rw [q]
      refine congrArg d2f (Eq.symm ?_)
      cases o : x2 &&& 1#64 == 0#64 with
      | false => exact odd_odd _ o
      | true =>
        rw [o, show isNaN64 0#64 = false by decide, Bool.not_true, Bool.false_or, Bool.or_false,
          Bool.or_eq_true] at v
        exact odd_stay (v.elim zero_arm zero_nan)
    · rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
        Bool.not_eq_false'] at v
      obtain ⟨o, v, w, -⟩ := v
      have f1 := (flags_arm w).1
      rw [v] at f1
      have m := odd_move (r := x3) o f1.symm
      rw [not_beq]
      refine ⟨fun w => ⟨?_, r⟩, fun w => ⟨?_, r⟩⟩
      · rw [Bool.not_eq_true'] at w
        rw [w, Bool.cond_false] at m
        rw [q]; exact congrArg d2f m.symm
      · rw [Bool.not_eq_false'] at w
        rw [w, Bool.cond_true] at m
        rw [q, or_eq_add (eq_of_beq o)]; exact congrArg d2f m.symm

end AsIf.GPU.PTX64.Machine64
