import AsIf.MathCore.E1Const

/-!
Error bounds for the continued fraction of `asif_e1e_gt_df`, in units of `2^-90`, for all inputs between `a` and `b`.
`lo` and `hi` enclose the exact tail of the fraction, and the computed tail is within `δ` of it.
-/

namespace AsIf.E1
open Program (forceNat forceNat_eq)

/-- One division in single precision: `k^2/(x + 2k+1 - c)`. -/
noncomputable def stepF (a b k lo hi δ : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  forceNat ((2*k+1)*2^90) fun o => forceNat (a + o - hi) fun sl => forceNat (b + o - lo) fun sh =>
  forceNat ((b+o)/16777215 + 1 + δ) fun e => forceNat (e + (sh+e)/16777215 + 1) fun E =>
  Nat.ble (hi + E + 2^90) (a+o) && (Nat.ble (b+o+hi+δ) (2^116) &&
  forceNat (sl - E) fun dl => forceNat (k*k*2^180) fun K =>
  forceNat (K/sh) fun lo => forceNat (K/sl + 1) fun hi => forceNat (K*E/(dl*sl) + K/(dl*16777213) + 2) fun δ => f lo hi δ)

/-- One division of pairs: `K0/(x + 2k+1 - c)`. -/
noncomputable def stepP (a b k K0 lo hi δ : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  forceNat ((2*k+1)*2^90) fun o => forceNat (a + o - hi) fun sl => forceNat (b + o - lo) fun sh =>
  forceNat (δ + (2*sh + (b+o) + hi + 3*δ)/280900000000000 + 1) fun E =>
  Nat.ble (hi + E + 2^90) (a+o) && (Nat.ble (b+o+hi+δ) (2^116) && (Nat.ble (b+o+hi+δ) (2^10*(sl-E)) &&
  forceNat (sl - E) fun dl => forceNat (K0*2^180) fun K =>
  forceNat (K/sh) fun lo => forceNat (K/sl + 1) fun hi => forceNat (K*E/(dl*sl) + K/(dl*93000000000000) + 2) fun δ => f lo hi δ))

/-- `m` divisions in single precision, from `k` downwards. -/
noncomputable def runF (a b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool
  | 0, _, lo, hi, δ, f => f lo hi δ
  | m+1, k, lo, hi, δ, f => stepF a b k lo hi δ fun lo hi δ => runF a b m (Nat.pred k) lo hi δ f

/-- `m` divisions of pairs, from `k` downwards. -/
noncomputable def runP (a b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool
  | 0, _, lo, hi, δ, f => f lo hi δ
  | m+1, k, lo, hi, δ, f => stepP a b k (k*k) lo hi δ fun lo hi δ => runP a b m (Nat.pred k) lo hi δ f

/-- The whole fraction with `n` levels. The truncation error `t` is in units of `2^-120`. The result is within
`T*2^-52` of the function, as a relative error. -/
noncomputable def fracOk (n a b t T : Nat) : Bool :=
  runF a b (n-16) n 0 0 0 fun lo hi δ => runP a b (Nat.min n 16) (Nat.min n 16) lo hi δ fun lo hi δ =>
  stepP a b 0 1 lo hi δ fun lo _ δ => Nat.ble (2^52*(δ*2^30 + t)) (T*(lo*2^30))

/-- Denominators of the convergents at `A/2^s`, scaled to integers. -/
noncomputable def dens (A s : Nat) : Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, d, k => k d
  | m+1, i, c, d, k => forceNat (i+1) fun j => forceNat ((A + (2*j+1)*2^s)*d - j*j*2^(2*s)*c) fun d' => dens A s m j d d' k

/-- `t` covers the residual at `A/2^s` over the distance `w/2^s`, on top of `u`. -/
noncomputable def gapOk (n s A w u t : Nat) : Bool :=
  factN (n+1) 1 fun f => dens A s n 0 1 (A + 2^s) fun d => Nat.blt 0 A && (Nat.ble u t &&
    Nat.ble (f^2*2^(120 + (2*(n+1))*s)*w) ((t-u)*A*d^2))

/-- Rows `(A, t, T)`: from `A/2^s` to the next row the truncation error is at most `t*2^-120`, and the computed value is
within `T*2^-52` of the function, as a relative error. The last row only bounds the truncation error. -/
noncomputable def rowsOk (n s : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | p::l => List.rec (motive := fun _ => Bool) (gapOk n s p.1 (2^s) 0 p.2.1)
      (fun q _ _ => Nat.blt p.1 q.1 && (gapOk n s p.1 (q.1 - p.1) q.2.1 p.2.1 &&
        fracOk n (p.1*2^(90-s)) (q.1*2^(90-s)) p.2.1 p.2.2)) l && rowsOk n s l

end AsIf.E1
