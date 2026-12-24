import AsIf.Machine.Math64.LimbCalls

/-!
The contracts of the functions of `kernels/math64/trig_side.h` that work on numbers of `n` limbs:
the series for pi, `1 - cos t` and `t - sin t`, the reduction of an angle, and the comparisons.

Each function allocates arrays and frees them all. So it leaves the heap as it is, with the result
in the array that it writes. `n` is not 0, and below the bound that `NAME_defined` in
`AsIf.Math64.DefinedTrigSide` needs. The program aborts long before that (`More.post`). The
arguments that C has as `uint32_t` are the lower half of a register, and so are the results.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- `asif_m64_arctan(s, q2, terms, n)` -/
def Arctan.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [s, q2, terms, n] => h.Array 8 s.toNat n.toNat true ∧ 0 < n.toNat ∧ q2 ≠ 0#64 ∧
      terms.toNat < 2^62
  | _ => False

def Arctan.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [s, q2, terms, n] => vs = [] ∧ h' = h.fill 8 s.toNat
      (asif_m64_arctan (h.words 8 s.toNat n.toNat) q2 terms.toNat n.toNat)
  | _ => False

/-- `asif_m64_pi(p, n)` -/
def Pi.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [p, n] => h.Array 8 p.toNat n.toNat true ∧ 0 < n.toNat ∧ n.toNat < 2^57
  | _ => False

def Pi.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [p, n] => vs = [] ∧ h' = h.fill 8 p.toNat (asif_m64_pi (h.words 8 p.toNat n.toNat) n.toNat)
  | _ => False

/-- `asif_m64_tail(w, q, e, n)` -/
def Tail.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [w, q, e, n] => h.Array 8 w.toNat n.toNat true ∧ h.Array 8 q.toNat n.toNat false ∧
      Apart w.toNat (8*n.toNat) q.toNat (8*n.toNat) ∧ 0 < n.toNat ∧ n.toNat < 2^57 ∧
      e.toNat < 2^60
  | _ => False

def Tail.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [w, q, e, n] => vs = [] ∧ h' = h.fill 8 w.toNat
      (asif_m64_tail (h.words 8 w.toNat n.toNat) (h.words 8 q.toNat n.toNat) e.toNat n.toNat)
  | _ => False

/-- `asif_m64_cos_rest(r, t, n)` and `asif_m64_sin_rest(r, t, n)`. -/
def SeriesRest.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, t, n] => h.Array 8 r.toNat n.toNat true ∧ h.Array 8 t.toNat n.toNat false ∧
      Apart r.toNat (8*n.toNat) t.toNat (8*n.toNat) ∧ 0 < n.toNat ∧ n.toNat < 2^57
  | _ => False

/-- With the source definition `f`. -/
def SeriesRest.post (f : List W64 → List W64 → Nat → List W64) (args : List W64) (h : Heap)
    (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, t, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (f (h.words 8 r.toNat n.toNat) (h.words 8 t.toNat n.toNat) n.toNat)
  | _ => False

/-- `asif_m64_angle_side(cosine, t, ym, yk, n)` -/
def AngleSide.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [_, t, _, _, n] => h.Array 8 t.toNat n.toNat false ∧ 0 < n.toNat ∧ n.toNat < 2^57
  | _ => False

def AngleSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [c, t, ym, yk, n] => vs = [up (asif_m64_angle_side (lo c) (h.words 8 t.toNat n.toNat) ym (lo yk)
      n.toNat)] ∧ h' = h
  | _ => False

/-- `asif_m64_sinpi_side(cosine, m, k, ym, yk, n)`. It has only arrays of its own. -/
def SinpiSide.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, _, _, n] => 0 < n.toNat ∧ n.toNat < 2^57
  | _ => False

def SinpiSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [c, m, k, ym, yk, n] => vs = [up (asif_m64_sinpi_side (lo c) m (lo k) ym (lo yk) n.toNat)] ∧
      h' = h
  | _ => False

/-- `asif_m64_quarter(t, m, up, down, n)`. The result is the number of quarter turns modulo 4. -/
def Quarter.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [t, _, _, _, n] => h.Array 8 t.toNat n.toNat true ∧ 0 < n.toNat ∧ n.toNat < 2^56
  | _ => False

def Quarter.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [t, m, u, d, n] =>
    let (q, l) := asif_m64_quarter (h.words 8 t.toNat n.toNat) m (lo u) (lo d) n.toNat
    vs = [up q] ∧ h' = h.fill 8 t.toNat l
  | _ => False

/-- `asif_m64_trig_side(cosine, m, up, down, ym, yk, n)`. It has only arrays of its own. -/
def TrigSide.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, _, _, _, n] => 0 < n.toNat ∧ n.toNat < 2^56
  | _ => False

def TrigSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [c, m, u, d, ym, yk, n] =>
    vs = [up (asif_m64_trig_side (lo c) m (lo u) (lo d) ym (lo yk) n.toNat)] ∧ h' = h
  | _ => False

/-! ## The contracts with their calls -/

def Arctan.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Arctan.pre, Arctan.post⟩
def Pi.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Pi.pre, Pi.post⟩
def Tail.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Tail.pre, Tail.post⟩
def CosRest.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, SeriesRest.pre, SeriesRest.post asif_m64_cos_rest⟩
def SinRest.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, SeriesRest.pre, SeriesRest.post asif_m64_sin_rest⟩
def AngleSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, AngleSide.pre, AngleSide.post⟩
def SinpiSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, SinpiSide.pre, SinpiSide.post⟩
def Quarter.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Quarter.pre, Quarter.post⟩
def TrigSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, TrigSide.pre, TrigSide.post⟩

/-! ## The conditions of C -/

section Defined

open Defined

variable {h : Heap} {r s t p q q2 w m c u d k e n terms ym yk : W64}

theorem Arctan.defined (a : Arctan.pre [s, q2, terms, n] h) : asif_m64_arctan_defined
    (h.words 8 s.toNat n.toNat) q2 terms.toNat n.toNat = true :=
  arctan_defined (by simp) a.2.1 a.2.2.1 a.2.2.2

theorem Pi.defined (a : Pi.pre [p, n] h) :
    asif_m64_pi_defined (h.words 8 p.toNat n.toNat) n.toNat = true :=
  pi_defined (by simp) a.2.1 a.2.2

theorem Tail.defined (a : Tail.pre [w, q, e, n] h) : asif_m64_tail_defined
    (h.words 8 w.toNat n.toNat) (h.words 8 q.toNat n.toNat) e.toNat n.toNat = true :=
  tail_defined (by simp) (by simp) a.2.2.2.2.2 a.2.2.2.1 a.2.2.2.2.1

theorem CosRest.defined (a : SeriesRest.pre [r, t, n] h) : asif_m64_cos_rest_defined
    (h.words 8 r.toNat n.toNat) (h.words 8 t.toNat n.toNat) n.toNat = true :=
  cos_rest_defined (by simp) (by simp) a.2.2.2.1 a.2.2.2.2

theorem SinRest.defined (a : SeriesRest.pre [r, t, n] h) : asif_m64_sin_rest_defined
    (h.words 8 r.toNat n.toNat) (h.words 8 t.toNat n.toNat) n.toNat = true :=
  sin_rest_defined (by simp) (by simp) a.2.2.2.1 a.2.2.2.2

theorem AngleSide.defined (a : AngleSide.pre [c, t, ym, yk, n] h) : asif_m64_angle_side_defined
    (lo c) (h.words 8 t.toNat n.toNat) ym (lo yk) n.toNat = true :=
  angle_side_defined _ _ _ (by simp) a.2.1 a.2.2

theorem SinpiSide.defined (a : SinpiSide.pre [c, m, k, ym, yk, n] h) :
    asif_m64_sinpi_side_defined (lo c) m (lo k) ym (lo yk) n.toNat = true :=
  sinpi_side_defined _ _ _ _ _ a.1 a.2

theorem Quarter.defined (a : Quarter.pre [t, m, u, d, n] h) : asif_m64_quarter_defined
    (h.words 8 t.toNat n.toNat) m (lo u) (lo d) n.toNat = true :=
  quarter_defined _ _ _ (by simp) a.2.1 a.2.2

theorem TrigSide.defined (a : TrigSide.pre [c, m, u, d, ym, yk, n] h) :
    asif_m64_trig_side_defined (lo c) m (lo u) (lo d) ym (lo yk) n.toNat = true :=
  trig_side_defined _ _ _ _ _ _ a.1 a.2

end Defined

end AsIf.Machine
