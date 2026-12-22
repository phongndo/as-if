import AsIf.MathCore.SincosAll
import AsIf.MathCore.SincosMono

/-!
On every run, the last addition of the C function rounds the polynomial correctly, except for the
hard cases of the table.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT EFT.Lane Real32 Model Poly Packed Grid Fused

variable {i : Nat} {s : Int} {t : W} {m : Nat}

/-- A result closer to `P` than every midpoint is on the right side of each. -/
theorem agree_of_far {P V H d z : Int} {D : Nat} (hd : 0 ≤ d) (near : (V - P).natAbs + d < D)
    (far : D ≤ (P - z*H).natAbs) : (z*H < V ∧ z*H + d < P) ∨ (V < z*H ∧ P + d < z*H) := by
  omega

/-- Which inputs the point checks cover. -/
def Covered (cos three : Bool) (s : Int) (g m : Nat) : Prop :=
  (s = 1 ∧ three = !cos) ∨ coarse g m = true

theorem signPoint_sound {u : Run} {c : Nat} {P : Int} {three : Bool}
    (w : BitVec.ofNat 32 (c + (if s = 1 then 0 else 2^31)) = t)
    (fin : finite (argOf three t).hi) (ok : signPoint three s u c P = true) {z : Int}
    (hz : z % 2 = 1) :
    Agree P (total (result three u.cos t) u.cos s u.g) ((2^(u.unit-u.h) : Nat) : Int)
      ((2^(120+24*u.g) : Nat) : Int) z := by
  unfold signPoint at ok
  rw [forceWord_eq, w, argPoint_eq, force2_eq] at ok
  have a := corePoint_sound fin ok
  rw [forceInt_eq] at a
  exact Exp2.between_sound (by exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)) a hz

theorem word_of_code {c x : Nat} (hs : s = 1 ∨ s = -1) (hc : c < 0x7f800000) (px : 0 < x)
    (e : val t = s*(x : Nat)) (v : value F.n c = x) :
    BitVec.ofNat 32 (c + (if s = 1 then 0 else 2^31)) = t := by
  have w := val_code t
  have lt := t.isLt
  have a : (val t).natAbs = x := by rcases hs with h | h <;> subst h <;> omega
  have code : t.toNat % 2^31 = c := value_inj (by rw [← w.1, a, v])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rcases hs with h | h <;> subst h
  · have : ¬ 2^31 ≤ t.toNat := fun g => by have := w.2.2 g; omega
    simp only [↓reduceIte]
    omega
  · have : 2^31 ≤ t.toNat := by
      apply Nat.le_of_not_lt
      intro g
      have := w.2.1 g
      omega
    rw [ite_eq_right (by decide)]
    omega

theorem agree_run (h : i < 60) (hs : s = 1 ∨ s = -1) (three : Bool) (ft : finite t)
    (lo : (nth i).m0 ≤ m) (pos : 0 < m) (hi : m < (nth i).m1)
    (e : val t = s*(m*2^(149-(nth i).g) : Nat)) (cov : Covered (nth i).cos three s (nth i).g m)
    (soft : m - (nth i).m0 ∈ (nth i).skip → hardWords.contains (t.toNat % 2^31) = false) {z : Int} (hz : z % 2 = 1) :
    let u := nth i
    Agree (eval (line u.cos u.g) m) (total (result three u.cos t) u.cos s u.g)
      ((2^(u.unit-u.h) : Nat) : Int) ((2^(120+24*u.g) : Nat) : Int) z := by
  have rg := ranged h
  have clear := clear_run h
  have points := points_run h
  generalize nth i = u at *
  have lo' : u.first ≤ m := by unfold Run.first; omega
  dsimp only
  by_cases mem : m - u.m0 ∈ u.skip
  · have soft := soft mem
    have ok := List.all_eq_true.mp points _ mem
    have inside : Nat.ble u.m1 m = false := by
      rw [Bool.eq_false_iff]; intro b; have := Nat.le_of_ble_eq_true b; omega
    simp only [pointOk, forceNat_eq, forceInt_eq, show u.m0 + (m-u.m0) = m by omega, inside,
      Bool.false_or, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ok
    obtain ⟨⟨⟨-, v⟩, small⟩, ok⟩ := ok
    generalize codeOf 23 u.g m = c at *
    have w := word_of_code hs small (Nat.mul_pos pos (Nat.pow_pos (by decide))) e v
    have code : t.toNat % 2^31 = c := by
      rw [← w, BitVec.toNat_ofNat]; split <;> omega
    rw [code] at soft
    rw [soft, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    have fin := (arg_near rg hs three ft lo' hi e).fh
    have all : signPoint three s u c (eval (line u.cos u.g) m) = true := by
      rcases cov with ⟨s1, th⟩ | co
      · rw [th, s1]; exact ok.1
      · rcases ok.2 with n | n
        · rw [co] at n; exact absurd n (by decide)
        · by_cases th : three = !u.cos
          · rw [th]
            rcases hs with h | h <;> rw [h]
            · exact ok.1
            · exact n.1.1
          · have th : three = u.cos := by cases three <;> cases hc : u.cos <;> simp_all
            rw [th]
            rcases hs with h | h <;> rw [h]
            · exact n.1.2
            · exact n.2
    exact signPoint_sound w fin all hz
  · unfold Run.clear at clear
    rw [Sweep.forceMoments_eq] at clear
    have b := rg.shape.1.1.2
    have hh := rg.shape.1.2
    have far := Sweep.sweep_sound (moments_of (73+3*u.k) u.k) clear
      (show m - u.m0 < u.blocks*2^u.k by omega) mem hz
    rw [Sweep.eval_move, show ((m-u.m0 : Nat) : Int) + (u.m0 : Nat) = m by omega,
      show u.unit - u.h - 71 + 71 = u.unit - u.h by unfold Run.unit; omega] at far
    have near := (value_near rg hs three ft lo' hi e).2.2.2
    have cast : ((2:Int)^(u.unit-u.h)) = ((2^(u.unit-u.h) : Nat) : Int) := by push_cast; rfl
    rw [cast] at far
    have := agree_of_far (d := ((2^(120+24*u.g) : Nat) : Int)) (Int.natCast_nonneg _)
      (by exact_mod_cast near) far
    unfold Agree
    rcases this with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- What the last addition returns. -/
theorem add_word {h l : W} (fh : finite h) (fl : finite l) (ne : val h + val l ≠ 0) :
    (fadd h l).toNat = round F 1 (val h + val l).natAbs +
      (if 0 < val h + val l then 0 else 2^31) := by
  have e := congrArg BitVec.toNat (add_val fh fl)
  rw [stored] at e
  rw [show fadd h l = add h l from rfl, e]
  unfold negative Format.pack
  rw [F_sign]
  by_cases p : 0 < val h + val l
  · simp [p, ne, show ¬ val h + val l < 0 by omega]
  · simp [p, show val h + val l < 0 by omega]; omega

/-- The rounding of a run: `y` is the correctly rounded polynomial, and the C function returns it
with the sign of the sine. -/
theorem right_run (h : i < 60) (hs : s = 1 ∨ s = -1) (three : Bool) (ft : finite t)
    (lo : (nth i).m0 ≤ m) (pos : 0 < m) (hi : m < (nth i).m1)
    (e : val t = s*(m*2^(149-(nth i).g) : Nat)) (cov : Covered (nth i).cos three s (nth i).g m)
    (soft : m - (nth i).m0 ∈ (nth i).skip → hardWords.contains (t.toNat % 2^31) = false) :
    let u := nth i
    let o := result three u.cos t
    ∃ y : W, Right (eval (line u.cos u.g) m) (3*u.g) 0 0 y ∧
      (fadd o.hi o.lo).toNat = y.toNat + (if sigma u.cos s = 1 then 0 else 2^31) := by
  have agree := fun z hz => agree_run (z := z) h hs three ft lo pos hi e cov soft hz
  have bin := binade_run h lo hi
  have rg := ranged h
  generalize nth i = u at *
  dsimp only at agree bin ⊢
  have lo' : u.first ≤ m := by unfold Run.first; omega
  obtain ⟨fh, fl, -, near⟩ := value_near rg hs three ft lo' hi e
  have hsig := sigma_cases hs u.cos
  generalize result three u.cos t = o at *
  generalize hP : eval (line u.cos u.g) m = P at *
  have gg : 24*u.g = 8*(3*u.g) := by omega
  have g48 := rg.shape.1.1.1.1.2
  have hh := rg.shape.1.2
  change _ < u.margin at near
  have p51 : (0:Int) < ((2^(51+24*u.g) : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)
  have vpos : 0 < total o u.cos s u.g := by
    have : (0:Int) ≤ u.half := Int.natCast_nonneg _
    have : (0:Int) ≤ ((2^(120+24*u.g) : Nat) : Int) := Int.natCast_nonneg _
    generalize total o u.cos s u.g = V at *
    omega
  -- `v` is the magnitude of the unrounded sum.
  have spos : 0 < sigma u.cos s*(val o.hi + val o.lo) := by
    unfold total at vpos
    apply Int.lt_of_not_ge
    intro h
    have := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt p51)
    omega
  have mag : ((val o.hi + val o.lo).natAbs : Int) = sigma u.cos s*(val o.hi + val o.lo) := by
    rcases hsig with h | h <;> rw [h] at spos ⊢ <;> omega
  have V : total o u.cos s u.g =
      (((val o.hi + val o.lo).natAbs*2^(51+8*(3*u.g)) : Nat) : Int) := by
    unfold total; rw [← mag, gg]; push_cast; rfl
  have top : round F 1 (val o.hi + val o.lo).natAbs ≤ F.inf :=
    (round_correct F (show 0 < 1 by decide) _).1
  have code : (BitVec.ofNat 32 (round F 1 (val o.hi + val o.lo).natAbs)).toNat =
      round F 1 (val o.hi + val o.lo).natAbs := by
    rw [F_inf] at top; rw [BitVec.toNat_ofNat]; omega
  refine ⟨BitVec.ofNat 32 (round F 1 (val o.hi + val o.lo).natAbs), ?_, ?_⟩
  · have half : u.half = 2^(200+8*(3*u.g)-u.h) := by
      unfold Run.half Run.unit; rw [gg]
    have half' : 2^(u.unit-u.h) = 2^(200+8*(3*u.g)-u.h) := by unfold Run.unit; rw [gg]
    rw [V] at near agree
    rw [gg] at near agree
    rw [half'] at agree
    rw [half] at bin
    refine right_normal (v := (val o.hi + val o.lo).natAbs) (a := u.h) ?_ (by omega) (by omega)
      agree ?_ ?_ bin.2
    · rw [code, Nat.pow_zero, Nat.mul_one]
    all_goals
      generalize ((val o.hi + val o.lo).natAbs*2^(51+8*(3*u.g)) : Nat) = X at *
      generalize 2^(200+8*(3*u.g)-u.h) = H at *
      generalize 2^(120+8*(3*u.g)) = E at *
      omega
  · rw [add_word fh fl (by intro z; rw [z, Int.mul_zero] at spos; omega), code]
    congr 1
    rcases hsig with h | h <;> rw [h] at spos ⊢
    · rw [ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by decide)]

end AsIf.Sincos
