import AsIf.MathCore.ErffRuns
import AsIf.MathCore.ErfcfFit
import AsIf.MathCore.ErfcfOnce
import AsIf.MathCore.ExpPoints
import AsIf.MathCore.Expm1Eval

/-!
Tails of the Gaussian at consecutive inputs. A patch holds the inputs near one point `i/32` of the tables, where the
tail is a polynomial. The kernel keeps the polynomial away from the midpoints and runs the code on the listed inputs.
-/

namespace AsIf.Mills
open MathCore EFT EFT.Lane Grid Alg Packed Sweep Poly Erf
open Cell (forceInts forceInts_eq)
open Arc (lineFrom)
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### The code for the kernel -/

/-- `asif_exp_df_scaled` at a pair. `f` receives the exponent and the pair. -/
noncomputable def expF (a : DF) (f : Int → W → W → Bool) : Bool :=
  runFast 9 11 Exp.reduction [a.lo, a.hi] 2 fun th tl => Exp.powerFast th tl fun n h l => forceInt (n/64) fun k => f k h l

theorem expF_sound {a : DF} {f : Int → W → W → Bool} (h : expF a f = true) :
    f (asif_exp_df_scaled a).2.toInt (asif_exp_df_scaled a).1.hi (asif_exp_df_scaled a).1.lo = true := by
  have c : (Exp.reduction.map width).sum = 10 := by decide +kernel
  unfold expF at h
  rw [runFast_eq (n := 2) Exp.reduction _ rfl (by decide +kernel) (by simp [run_length, c]) (by simp [run_length, c]),
    show [a.lo, a.hi].reverse = [a.hi, a.lo] from rfl] at h
  obtain ⟨n, -, e, ok⟩ := Exp.powerFast_sound (t := Exp.product a) h
  rw [forceInt_eq] at ok
  rw [Exp.core_eq, e]
  exact ok

/-- `scale_near` for smaller pairs. -/
theorem scale_wide {h l k : W} {p q : Nat} (fh : finite h) (fl : finite l) (n : fadd h l = h)
    (lo : 2^120 ≤ val h + val l) (hi : val h + val l ≤ 2^151)
    (hk : k.toInt = (p:Int) - q) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    (asif_mc_scale_df_pow2 ⟨h, l⟩ k).toNat = round F (2^q) ((val h + val l).natAbs*2^p) := by
  have code : h.toNat = round F 1 (val h + val l).natAbs := by
    have := congrArg BitVec.toNat n
    rw [show fadd h l = add h l from rfl, add_val fh fl, stored] at this
    rw [← this]
    unfold Fused.negative
    simp only [Format.pack]
    rw [ite_eq_right]
    simp
    omega
  have := round_between (T := (val h + val l).natAbs) (b := 98*2^23) (c := 129*2^23)
    (by rw [value_fields (by decide)]; simp; omega) (by rw [value_fields (by decide)]; simp; omega)
    (by decide)
  rw [← code] at this
  rw [scale_spec fh fl n (by omega) (by omega) hk k1 k2, Nat.div_eq_of_lt (by omega)]
  omega

theorem scaled_length (c : Int) (l : List Int) : (scaled c l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [scaled, List.length_cons, ih, List.length_cons]

theorem tailPoly_length (c i : Nat) : (tailPoly c i).length = 28 := by
  rw [tailPoly, List.length_cons, List.length_map, integral_length, gaussCell, grow_length]

/-! ### Patches -/

/-- The inputs `m/2^g` for `first ≤ m < last`, near `i/32`. The argument of the exponential is at most `2^e`. -/
structure Patch where
  i : Nat
  first : Nat
  last : Nat
  e : Nat
  pieces : List Piece

/-- The tail as a polynomial in `m - i*2^(g-5)`, in units of `2^-(318+27*(g-5))`. The constant factor is `K*2^-98`. -/
def tailLine (c K i g : Nat) : List Int :=
  lineFrom (g-5) 27 (scaled ((K*(gaussAt c i).1 : Nat) : Int) (tailPoly c i))
def tailScale (g : Nat) : Nat := 318+27*(g-5)

noncomputable def tailLineI (c K i g : Nat) (f : List Int → α) : α :=
  tailI c i fun T => forceInt ((K*(gaussAt c i).1 : Nat) : Int) fun A => scaledI A T fun T => forceInts (lineFrom (g-5) 27 T) f

theorem tailLineI_eq (c K i g : Nat) (f : List Int → α) : tailLineI c K i g f = f (tailLine c K i g) := by
  simp only [tailLineI, tailI_eq, forceInt_eq, scaledI_eq, forceInts_eq, tailLine]

/-- A relative error of `eps*2^-48` at the value `A*2^-U`, in units of `2^-(60+g)`. -/
def needOf (eps U g : Nat) (A : Int) : Nat := eps*A.toNat/2^(U-12-g) + 140

noncomputable def Patch.clear (ok : Test) (c K base g : Nat) (p : Patch) : Bool :=
  Nat.ble p.e 7 && Nat.ble (c*p.last^2) (2^(p.e+1+2*g)) && Nat.ble (p.i*2^(g-5)) (p.first+2^(g-5)) &&
  Nat.ble p.last ((p.i+1)*2^(g-5)) && chain p.last p.pieces p.first &&
  tailLineI c K p.i g fun L => forceNat (tailScale g) fun U =>
  p.pieces.all fun u => Nat.beq u.g g && Arc.evalI L ((u.band.lo:Int)-(p.i*2^(g-5) : Nat)) fun A =>
    forceNat (needOf (base+5*2^p.e) U g A) fun need =>
    ok L U ((p.i*2^(g-5) : Nat) : Int) (-((gaussAt c p.i).2 : Int)) need u

/-- The code on the listed inputs. -/
noncomputable def Patch.runs (c K g : Nat) (hard : List W) (code : W → (W → Bool) → Bool) (p : Patch) : Bool :=
  tailLineI c K p.i g fun L => forceNat (tailScale g) fun U => forceNat (U+(gaussAt c p.i).2) fun T =>
  forceNat (2^(U-77)) fun R => p.pieces.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    forceWord (wordOf g m) fun a => hard.contains a || code a fun y =>
      Arc.evalI L ((m:Int)-(p.i*2^(g-5) : Nat)) fun S => inside T S R y.toNat

theorem Patch.clear_spec {ok : Test} (sound : ok.Sound) {c K base g : Nat} {p : Patch} (h : p.clear ok c K base g = true) :
    p.e ≤ 7 ∧ c*p.last^2 ≤ 2^(p.e+1+2*g) ∧ p.i*2^(g-5) ≤ p.first+2^(g-5) ∧ p.last ≤ (p.i+1)*2^(g-5) ∧
    chain p.last p.pieces p.first = true ∧ ∀ u ∈ p.pieces, u.g = g ∧
      u.Fine (tailLine c K p.i g) (tailScale g) ((p.i*2^(g-5) : Nat) : Int) (-((gaussAt c p.i).2 : Int))
        (needOf (base+5*2^p.e) (tailScale g) g (eval (tailLine c K p.i g) ((u.band.lo:Int)-(p.i*2^(g-5) : Nat)))) := by
  simp only [Patch.clear, tailLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, fun u hu => ⟨(f u hu).1, sound (f u hu).2⟩⟩

theorem Patch.runs_spec {c K g : Nat} {hard : List W} {code : W → (W → Bool) → Bool} {p : Patch}
    (h : p.runs c K g hard code = true) {u : Piece} (hu : u ∈ p.pieces) {m : Nat} (hm : m ∈ u.band.skip)
    (lt : m < u.band.lo+u.band.n) (soft : wordOf g m ∉ hard) :
    code (wordOf g m) (fun y => inside (tailScale g+(gaussAt c p.i).2) (eval (tailLine c K p.i g) ((m:Int)-(p.i*2^(g-5) : Nat)))
      (2^(tailScale g-77) : Nat) y.toNat) = true := by
  simp only [Patch.runs, tailLineI_eq, forceNat_eq, forceWord_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, List.contains_iff_mem] at h
  rcases h u hu m hm with le | h | h
  · omega
  · exact absurd h soft
  · exact h

theorem chain_inner {l : List Piece} {a z : Nat} (h : chain z l a = true) :
    a ≤ z ∧ ∀ u ∈ l, a ≤ u.band.lo ∧ u.band.lo+u.band.n ≤ z := by
  induction l generalizing a with
  | nil => exact ⟨Nat.le_of_eq (Nat.beq_eq.mp h), fun u hu => absurd hu List.not_mem_nil⟩
  | cons u l ih =>
    rw [Erf.chain, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨le, r⟩ := ih h.2
    refine ⟨by omega, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · have := r v hv; omega

/-- The patches are adjacent, from `a` up to `z`. -/
def covers (z : Nat) : List Patch → Nat → Bool
  | [], a => Nat.beq a z
  | p::l, a => Nat.beq p.first a && Nat.ble a p.last && covers z l p.last

theorem covers_spec {l : List Patch} {a z m : Nat} (h : covers z l a = true) (lo : a ≤ m) (hi : m < z) :
    ∃ p ∈ l, p.first ≤ m ∧ m < p.last := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons p l ih =>
    rw [covers, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    by_cases c : m < p.last
    · exact ⟨p, List.mem_cons_self, by omega, c⟩
    · obtain ⟨q, hq, r⟩ := ih h.2 (by omega)
      exact ⟨q, List.mem_cons_of_mem _ hq, r⟩

/-- The code on an entry of the table of hard inputs. -/
noncomputable def hardAt (c K i g m : Nat) (y : W) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) &&
  tailLineI c K i g fun L => forceNat (tailScale g) fun U => Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S =>
    inside (U+(gaussAt c i).2) S (2^(U-77) : Nat) y.toNat

/-- The tail at `m` is below `2^-150`, also with a relative error of `eps*2^-48`. -/
noncomputable def goneAt (c K eps i g m : Nat) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) &&
  tailLineI c K i g fun L => forceNat (tailScale g) fun U => Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S =>
    decide ((S+(2^(U-77) : Nat))*(2^48+eps : Nat)*2^150 < ((2^(U+(gaussAt c i).2+48) : Nat) : Int))

theorem hardAt_spec {c K i g m : Nat} {y : W} (h : hardAt c K i g m y = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧
    inside (tailScale g+(gaussAt c i).2) (eval (tailLine c K i g) ((m:Int)-(i*2^(g-5) : Nat))) (2^(tailScale g-77) : Nat) y.toNat = true := by
  simp only [hardAt, tailLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem goneAt_spec {c K eps i g m : Nat} (h : goneAt c K eps i g m = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧
    (eval (tailLine c K i g) ((m:Int)-(i*2^(g-5) : Nat)) + (2^(tailScale g-77) : Nat))*(2^48+eps : Nat)*2^150 <
      ((2^(tailScale g+(gaussAt c i).2+48) : Nat) : Int) := by
  simp only [goneAt, tailLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end AsIf.Mills
