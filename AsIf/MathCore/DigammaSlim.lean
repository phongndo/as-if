import AsIf.MathCore.DigammaPlane

/-!
`Plane.run` for a part of the fractions, and with fewer powers of the place in a tile than of the fraction. The lanes are
narrower, because the largest place is raised to small powers only.
-/

namespace AsIf.Digamma
open Packed Poly Sweep Stirling EFT.Lane
open Cell (forceInts forceInts_eq spec double up value_up up_length dot ones value_le divs divs_eq split_value moveI moveI_eq
  blendI blendI_eq stretchI stretchI_eq)

variable {α : Type}

theorem once2_slim {w v t D O Bx Br n d1 d2 : Nat} {fx fr : Nat → Nat} {p q : List Int} {ph qh l : List Nat} (hp : p.length ≤ d1)
    (hq : q.length ≤ d2) (pos : 0 < d1) (bx : ∀ i < n, fx i ≤ Bx) (br : ∀ i < n, fr i ≤ Br) (hO : ones Bx p.length + ones Br q.length ≤ O)
    (sp : Same (v+t+1) ph p) (sq : Same (v+t+1) qh q)
    (h : once2 (specOf w fx n 0 d1) (specOf w fr n 0 d2) O w v t D n ph qh l = true) {i : Nat} (hi : i < n) (hl : i ∉ l)
    {z : Int} (hz : z % 2 = 1) : D ≤ (eval p (fx i) + eval q (fr i) - z*2^(v+t)).natAbs := by
  simp only [once2, forceNat_eq, reduceF_eq, sp.reduce, sq.reduce, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨size, wide⟩, small⟩, few⟩, inside⟩, h⟩ := h
  have head : (specOf w fx n 0 d1).headD 0 = pack w (fun _ => 1) n := by
    cases d1 with
    | zero => omega
    | succ d => simp [specOf]
  generalize hG : D/2^v + 1 + O = G at *
  obtain ⟨U1, F1, s1, l1⟩ := split_value (v := v) (t := t) (fx i) p
  obtain ⟨U2, F2, s2, l2⟩ := split_value (v := v) (t := t) (fr i) q
  have l1 := l1 _ (bx i hi)
  have l2 := l2 _ (br i hi)
  have fit : ∀ j < n, 2^t + G + valueN (p.map fun a => residue (2^(v+t+1)) a/2^v) (fx j) +
      valueN (q.map fun a => residue (2^(v+t+1)) a/2^v) (fr j) + 2^t * List.count j l < 2^w := fun j hj => by
    have a := value_le (bx j hj) _ (residue_small v t p)
    have b := value_le (br j hj) _ (residue_small v t q)
    rw [List.length_map] at a b
    have := Nat.mul_le_mul_left (2^t) (Nat.le_trans (List.count_le_length (a := j) (l := l)) few)
    have c := Nat.mul_le_mul_left (2^(t+1)) hO
    rw [Nat.mul_add] at c
    omega
  rw [head, dot_specOf _ _ (by simpa using hp), dot_specOf _ _ (by simpa using hq), marks_eq _ inside, ← pack_const] at h
  simp only [Nat.pow_zero, Nat.one_mul] at h
  rw [← pack_add, ← pack_add, ← pack_add] at h
  have h := clear_sound wide small fit h hi
  simp only [List.count_eq_zero.mpr hl, Nat.mul_zero, Nat.add_zero] at h
  generalize valueN (p.map fun a => residue (2^(v+t+1)) a/2^v) (fx i) = L1 at *
  generalize valueN (q.map fun a => residue (2^(v+t+1)) a/2^v) (fr i) = L2 at *
  have V0 : 0 < 2^v := Nat.pow_pos (by decide)
  have cut := Nat.lt_mul_div_succ D V0
  apply Nat.le_of_not_lt
  intro close
  obtain ⟨z', rfl⟩ : ∃ z', z = 2*z'+1 := ⟨z/2, by omega⟩
  -- The distance from the midpoint, in units of the lanes.
  generalize hY : 2^(t+1)*(U1 + U2 - z') + (L1 + L2) - 2^t = Y
  have two : (2:Int)^(t+1) = 2*2^t := by rw [Int.pow_succ]; omega
  have key : (2:Int)^v*Y = (eval p (fx i) + eval q (fr i) - (2*z'+1)*2^(v+t)) - (F1 + F2) := by
    rw [s1, s2, ← hY, two, Int.pow_add]; grind
  have bound : ((F1 + F2 : Nat):Int) ≤ 2^v*O := by
    have : F1 + F2 ≤ 2^v*O := Nat.le_trans (by rw [Nat.mul_add]; omega) (Nat.mul_le_mul_left (2^v) hO)
    exact_mod_cast this
  have cut : (D:Int) < 2^v*((D/2^v : Nat) + 1) := by exact_mod_cast cut
  have room : (((D/2^v : Nat) : Int) + 1 + O) = G := by exact_mod_cast hG
  have Vpos : (0:Int) < 2^v := by exact_mod_cast V0
  have mul : (2:Int)^v*G = 2^v*((D/2^v : Nat) + 1) + 2^v*O := by rw [← room]; grind
  have O0 : (0:Int) ≤ 2^v*O := by omega
  have hiY : Y < G := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt Vpos)
    omega
  have loY : -(G:Int) < Y := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt Vpos)
    rw [Int.mul_neg]
    omega
  have cast : ((2^t + G + L1 + L2 : Nat) : Int) = (Y + G) + 2^(t+1)*(1 - (U1 + U2 - z')) := by
    push_cast; rw [← hY, two]; grind
  have res : (((2^t + G + L1 + L2) % 2^(t+1) : Nat) : Int) = Y + G := by
    push_cast at cast ⊢
    rw [cast, Int.add_mul_emod_self_left]
    have small : (2*G : Int) ≤ 2^(t+1) := by exact_mod_cast small
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

noncomputable def lanesS (w N b : Nat) (S S' : List Nat) : Nat → (List Nat → List Nat → α) → α
  | 0, f => f S S'
  | i+1, f => lanesS w N b S S' i fun X R => forceNat (2^i*N) fun s => forceNat (2^(w*2^(b+i))) fun B =>
    double s B X [1] X fun X => forceNat (1+B) fun B => dupF B R fun R => f X R

theorem lanesS_eq (w N b d d' i : Nat) (f : List Nat → List Nat → α) : lanesS w N b (spec w (2^b) 0 d) (spec w (2^b) 0 d') i f =
    f (specOf w (at2 N b) (2^(b+i)) 0 d) (specOf w (fun k => k%2^b) (2^(b+i)) 0 d') := by
  induction i generalizing f with
  | zero =>
    rw [lanesS, Nat.add_zero, specOf_congr (g := fun i => i) (fun i hi => by unfold at2; rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; omega),
      specOf_congr (f := fun k => k%2^b) (g := fun i => i) (fun i hi => Nat.mod_eq_of_lt hi), specOf_id, specOf_id]
  | succ i ih =>
    have p : 0 < 2^b := Nat.pow_pos (by decide)
    have e : 2^(b+i) = 2^b*2^i := Nat.pow_add 2 b i
    have q : 2^(b+(i+1)) = 2*2^(b+i) := by rw [← Nat.add_assoc, Nat.pow_succ']
    simp only [lanesS, ih, forceNat_eq]
    rw [double_of (m := 0) (fun k _ => by
        unfold at2; rw [e, Nat.mul_add_div p, Nat.mul_add_mod, Nat.add_mul, Nat.add_assoc]) (by simp [valueN]) rfl (by omega),
      dupF_eq (fun k _ => by rw [e, Nat.mul_add_mod]), q]

theorem spec_take (w n m : Nat) {d d' : Nat} (h : d' ≤ d) : (spec w n m d).take d' = spec w n m d' := by
  induction d' generalizing m d with
  | zero => rfl
  | succ d' ih => cases d with
    | zero => omega
    | succ d => rw [spec, spec, List.take_succ_cons, ih _ (by omega)]

variable (z : Plane)

/-- `Plane.walk` with at most `dX` coefficients in `p`. -/
noncomputable def Plane.walkS (dX : Nat) (tabs : List Tab) (skip : List Nat) (E1 E2 : Nat) : Tree → (a b start : Nat) → (p q : List Int) → Bool
  | .cell, a, b, s, p, q => findTab a b (fun T => forceNat (last (2^z.g) T.a T.b) fun Bx => forceNat (2^T.b-1) fun Br => forceNat (2^z.W) fun M =>
      modF M p fun ph => modF M q fun qh => forceNat (Bx*size Bx p.tail + E1) fun v1 => forceNat (Br*size Br q.tail + E2) fun v2 =>
      Nat.blt 0 p.length && Nat.ble p.length dX && Nat.ble q.length z.d && z.leaf T skip s ph (p.headD 0) v1 E1 qh (q.headD 0) v2 E2) tabs
  | .gone, a, b, s, _, _ => (List.range (2^(b+a))).all fun k => skip.contains (s + at2 (2^z.g) b k)
  | .rows t u, a, b, s, p, q => Nat.blt 0 a && forceNat (a-1) fun a => walkS dX tabs skip E1 E2 t a b s p q &&
      forceNat (2^a*2^z.g) fun h => moveI h p fun p => forceNat (s+h) fun s => walkS dX tabs skip E1 E2 u a b s p q
  | .cols t u, a, b, s, p, q => Nat.blt 0 b && forceNat (b-1) fun b => walkS dX tabs skip E1 E2 t a b s p q &&
      forceNat (2^b) fun h => moveI h p fun p => moveI h q fun q => forceNat (s+h) fun s => walkS dX tabs skip E1 E2 u a b s p q

/-- `Plane.row` with at most `dX` coefficients in `p`. -/
noncomputable def Plane.rowS (dX : Nat) (tabs : List Tab) (skip : List Nat) (a start : Nat) (p : List Int) (r : Row) :
    List Col → Nat → List (Nat × Tree) → Bool
  | [], _, _ => true
  | c::l, k, ex => forceNat (k+1) fun k => forceNat (start + c.c) fun s => cond (Nat.beq (ex.headD (0, .cell)).1 k)
      (moveI c.c p (fun p => forceInts (p.take r.K) fun p => z.walkS dX tabs skip r.e c.e (ex.headD (0, .cell)).2 a c.b s p c.q) &&
        Plane.rowS dX tabs skip a start p r l k ex.tail)
      (findTab a c.b (fun T => z.whole T skip r c s) tabs && Plane.rowS dX tabs skip a start p r l k ex)

/-- `Plane.tabs` with `dX` powers for `p`. -/
noncomputable def Plane.tabsS (dX k : Nat) (T : List (List Nat)) : List (Nat × Nat) → (List Tab → Bool) → Bool
  | [], f => f []
  | (a, b)::l, f => Nat.ble b k && forceNat (2^z.g) fun N => forceList (T.getD (k-b) []) fun S => forceList (S.take dX) fun S' => lanesS z.w N b S' S a fun X R =>
    forceNat (ones (last N a b) dX + ones (2^b-1) z.d) fun O => Plane.tabsS dX k T l fun r => f (⟨a, b, X, R, O⟩::r)

/-- `Plane.cols` up to the fraction number `c1`. -/
noncomputable def Plane.colsS (c1 K : Nat) (S : Row) : List (Nat × Nat) → Nat → List Col → (List Col → Bool) → Bool
  | [], c, r, f => Nat.beq c c1 && Nat.ble c1 (2^z.g) && f r
  | (b, m)::l, c, r, f => z.cols1 K S b m c r fun c r => colsS c1 K S l c r f

/-- `Plane.rows` with at most `dX` coefficients. -/
noncomputable def Plane.rowsS (dX : Nat) (tabs : List Tab) (hard : List Nat) (cs : List Col) (K Kt Y : Nat) (L : Model) (n e a m stop : Nat) :
    Marks → Nat → Bool
  | [], i => Nat.beq i stop
  | ex::l, i => forceNat (2^z.g) (fun N => forceNat (2^(a+z.g-1)) fun H => forceNat ((1+m+i*2^a)*N + H) fun A =>
      psiOk n e N H A && psiF (2^z.P) K L n e N H A fun u => lineF z.J (a+z.g-1) u.c fun p => forceNat (u.e*2^z.J) fun e =>
      z.rowF Kt (2^a*N) Y e p fun r => Nat.ble r.K dX && forceNat (i*2^a*N) fun s =>
      forceList (hard ++ ex.2.map fun h => h.1) (fun skip => z.rowS dX tabs skip a s p r cs 0 ex.1) && z.hits p e a s cs ex.2) &&
    forceNat (i+1) fun i => Plane.rowsS dX tabs hard cs K Kt Y L n e a m stop l i

/-- The numbers `m + y/2^g` for `start*2^a ≤ y/2^g < stop*2^a` with fractions from `c/2^g` to `c1/2^g`: `dX` coefficients at most for the integers, tables for the listed sizes with
`b ≤ k`, blocks of fractions `cs`, `n` steps of the recurrence. `K0`, `K1` and `K2` coefficients for the smooth part, the
poles and the integers, `Kt` for a tile with places up to `Y`. -/
noncomputable def Plane.slim (dX k K0 K1 K2 Kt Y n e a m c c1 : Nat) (sizes cs : List (Nat × Nat)) (hard : List Nat)
    (cuts : Marks) (start stop : Nat) : Bool :=
  Nat.blt 0 z.g && Nat.blt 0 dX && Nat.ble dX z.d && withLog z.P fun L => z.smooth K0 L fun S => specsF z.w z.d k fun T => z.tabsS dX k T sizes fun ts =>
  z.colsS c1 K1 S cs c [] fun cs => forceNat (2^z.g) (fun N => cs.all fun u => Nat.ble (last N a u.b) Y) &&
  z.rowsS dX ts hard cs K2 Kt Y L n e a m stop cuts start

end AsIf.Digamma
