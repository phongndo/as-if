import AsIf.MathCore.DigammaCell
import AsIf.MathCore.Cut

/-!
Tiles for `digamma (-(n+r)) = C r + digamma (1+n+r)`. A tile is a block of `2^a` integers `n` and `2^b` fractions `r`.
One polynomial in `r` for `C` and one in `n+r` for the other part cover it, and one step in packed lanes tests it.
-/

namespace AsIf.Digamma
open Packed Poly Sweep Stirling EFT.Lane
open Cell (forceInts forceInts_eq spec double up value_up up_length dot ones value_le divs divs_eq split_value moveI moveI_eq
  blendI blendI_eq stretchI stretchI_eq)

open MathCore (mid)

variable {α : Type}

/-! ### Packed powers of a function of the lane -/

def specOf (w : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, d+1 => pack w (fun i => f i^m) n :: specOf w f n (m+1) d

theorem specOf_congr {w n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) (m d : Nat) : specOf w f n m d = specOf w g n m d := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih => rw [specOf, specOf, ih, pack_congr fun i hi => by rw [h i hi]]

theorem specOf_id (w n m d : Nat) : specOf w (fun i => i) n m d = spec w n m d := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih => rw [specOf, ih]; rfl

theorem dot_specOf {w n d : Nat} {f : Nat → Nat} (l : List Nat) (m : Nat) (h : l.length ≤ d) :
    dot l (specOf w f n m d) = pack w (fun i => f i^m * valueN l (f i)) n := by
  induction l generalizing m d with
  | nil => simp [dot, valueN, pack_const 0]
  | cons c l ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      rw [specOf, dot, ih _ (by simpa using h), ← pack_mul, ← pack_add]
      apply pack_congr
      intro i _
      rw [valueN, Nat.pow_succ]; grind

/-- Twice as many lanes, when the second half is the first one moved by `s`. -/
theorem double_of {w n s d e m : Nat} {r : List Nat} {f : Nat → Nat} (step : ∀ k < n, f (n+k) = s + f k)
    (hr : ∀ x, valueN r x = (s+x)^m) (len : r.length = m+1) (he : m+e = d) (F : List Nat → α) :
    double s (2^(w*n)) (specOf w f n 0 d) r (specOf w f n m e) F = F (specOf w f (2*n) m e) := by
  induction e generalizing m r F with
  | zero => rfl
  | succ e ih =>
    simp only [specOf, double, forceNat_eq, forceList_eq]
    rw [ih (m := m+1) (fun x => by rw [value_up, hr, Nat.pow_succ]; grind) (by rw [up_length, len])
      (by omega), dot_specOf _ _ (by omega), Nat.two_mul, pack_append]
    simp only [Nat.pow_zero, Nat.one_mul, hr]
    rw [pack_congr (f := fun i => f (n+i)^m) fun k hk => by rw [step k hk]]

noncomputable def dupF (B : Nat) : List Nat → (List Nat → α) → α
  | [], f => f []
  | s::l, f => forceNat (s*B) fun s => dupF B l fun l => f (s::l)

theorem dupF_map (B : Nat) (l : List Nat) (F : List Nat → α) : dupF B l F = F (l.map (· * B)) := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih => simp only [dupF, forceNat_eq, ih, List.map_cons]

theorem dupF_eq {w n : Nat} {g : Nat → Nat} (step : ∀ k < n, g (n+k) = g k) (m d : Nat) (F : List Nat → α) :
    dupF (1+2^(w*n)) (specOf w g n m d) F = F (specOf w g (2*n) m d) := by
  induction d generalizing m F with
  | zero => rfl
  | succ d ih =>
    simp only [specOf, dupF, forceNat_eq, ih]
    rw [Nat.two_mul, pack_append, pack_congr (f := fun i => g (n+i)^m) fun k hk => by rw [step k hk]]
    congr 2; grind

/-- The place of lane `k` with `2^b` lanes in a row, for rows that are `N` apart. -/
def at2 (N b k : Nat) : Nat := k/2^b*N + k%2^b

noncomputable def lanesF (w N b : Nat) (S : List Nat) : Nat → (List Nat → List Nat → α) → α
  | 0, f => f S S
  | i+1, f => lanesF w N b S i fun X R => forceNat (2^i*N) fun s => forceNat (2^(w*2^(b+i))) fun B =>
    double s B X [1] X fun X => forceNat (1+B) fun B => dupF B R fun R => f X R

theorem lanesF_eq (w N b d i : Nat) (f : List Nat → List Nat → α) : lanesF w N b (spec w (2^b) 0 d) i f =
    f (specOf w (at2 N b) (2^(b+i)) 0 d) (specOf w (fun k => k%2^b) (2^(b+i)) 0 d) := by
  induction i generalizing f with
  | zero =>
    rw [lanesF, Nat.add_zero, specOf_congr (g := fun i => i) (fun i hi => by unfold at2; rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; omega),
      specOf_congr (f := fun k => k%2^b) (g := fun i => i) (fun i hi => Nat.mod_eq_of_lt hi), specOf_id]
  | succ i ih =>
    have p : 0 < 2^b := Nat.pow_pos (by decide)
    have e : 2^(b+i) = 2^b*2^i := Nat.pow_add 2 b i
    have q : 2^(b+(i+1)) = 2*2^(b+i) := by rw [← Nat.add_assoc, Nat.pow_succ']
    simp only [lanesF, ih, forceNat_eq]
    rw [double_of (m := 0) (fun k _ => by
        unfold at2; rw [e, Nat.mul_add_div p, Nat.mul_add_mod, Nat.add_mul, Nat.add_assoc]) (by simp [valueN]) rfl (by omega),
      dupF_eq (fun k _ => by rw [e, Nat.mul_add_mod]), q]

/-! ### One step for two polynomials -/

/-- The coefficients modulo `m`, without the bits below `v`. -/
noncomputable def reduceF (m v : Nat) : List Nat → (List Nat → α) → α
  | [], f => f []
  | a::l, f => forceNat (Nat.div (Nat.mod a m) v) fun c => reduceF m v l fun l => f (c::l)

theorem reduceF_eq (m v : Nat) (l : List Nat) (f : List Nat → α) : reduceF m v l f = f (l.map fun a => a%m/v) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [reduceF, forceNat_eq, ih, List.map_cons]; rfl

/-- `p (fx i) + q (fr i)` is at least `D` from every odd multiple of `2^(v+t)` for the lanes `i < n` that are not in `l`.
The coefficients are given modulo a larger power of two. `O` bounds the sums of the powers. -/
noncomputable def once2 (X R : List Nat) (O w v t D n : Nat) (p q l : List Nat) : Bool :=
  forceNat (D/2^v + 1 + O) fun G =>
  Nat.blt (2^t + G + 2^(t+1)*O + 2^t*cap) (2^w) && Nat.ble (t+2) w && Nat.ble (2*G) (2^(t+1)) && Nat.ble l.length cap &&
  l.all (Nat.blt · n) && forceNat (2^v) fun V => forceNat (2^(v+t+1)) fun M => reduceF M V p fun p => reduceF M V q fun q =>
  clear (t+1) (2*G) (X.headD 0) ((2^t+G)*X.headD 0 + dot p X + dot q R + marks w (2^t) l)

/-- The numbers `a` stand for the integers `b` modulo `2^m`. -/
def Same (m : Nat) (a : List Nat) (b : List Int) : Prop := a.map (fun x => ((x % 2^m : Nat) : Int)) = b.map (· % ((2^m : Nat) : Int))

theorem residue_small (v t : Nat) (p : List Int) : ∀ a ∈ p.map (fun a => residue (2^(v+t+1)) a/2^v), a ≤ 2^(t+1) := by
  intro a ha
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
  apply Nat.le_of_lt
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, show v+(t+1) = v+t+1 by omega]
  have pos : 0 < 2^(v+t+1) := Nat.pow_pos (by decide)
  have := residue_cast pos c
  have := Int.emod_lt_of_pos c (show (0:Int) < (2^(v+t+1) : Nat) by exact_mod_cast pos)
  omega

theorem Same.reduce {m v : Nat} {a : List Nat} {b : List Int} (h : Same m a b) :
    a.map (fun x => x%2^m/v) = b.map fun x => residue (2^m) x/v := by
  unfold Same at h
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons c b => simp at h
  | cons x a ih => cases b with
    | nil => simp at h
    | cons c b =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      refine ⟨?_, ih h.2⟩
      unfold residue
      rw [← h.1, Int.toNat_natCast]

theorem once2_sound {w v t D O Bx Br n d : Nat} {fx fr : Nat → Nat} {p q : List Int} {ph qh l : List Nat} (hp : p.length ≤ d)
    (hq : q.length ≤ d) (pos : 0 < d) (bx : ∀ i < n, fx i ≤ Bx) (br : ∀ i < n, fr i ≤ Br) (hO : ones Bx p.length + ones Br q.length ≤ O)
    (sp : Same (v+t+1) ph p) (sq : Same (v+t+1) qh q)
    (h : once2 (specOf w fx n 0 d) (specOf w fr n 0 d) O w v t D n ph qh l = true) {i : Nat} (hi : i < n) (hl : i ∉ l)
    {z : Int} (hz : z % 2 = 1) : D ≤ (eval p (fx i) + eval q (fr i) - z*2^(v+t)).natAbs := by
  simp only [once2, forceNat_eq, reduceF_eq, sp.reduce, sq.reduce, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨size, wide⟩, small⟩, few⟩, inside⟩, h⟩ := h
  have head : (specOf w fx n 0 d).headD 0 = pack w (fun _ => 1) n := by
    cases d with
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

/-- The listed inputs in a tile, as lanes. -/
noncomputable def ownP (start N a b : Nat) : List Nat → (List Nat → α) → α
  | [], f => f []
  | s::l, f => cond (Nat.ble start s) (forceNat (s - start) fun y => forceNat (y%N) fun j => forceNat (y/N) fun i =>
      cond (Nat.blt j (2^b) && Nat.blt i (2^a)) (forceNat (i*2^b+j) fun k => ownP start N a b l fun l => f (k::l)) (ownP start N a b l f))
    (ownP start N a b l f)

theorem ownP_eq {start N a b : Nat} (l : List Nat) (f : List Nat → α) : ∃ r : List Nat, ownP start N a b l f = f r ∧
    ∀ k ∈ r, start + at2 N b k ∈ l := by
  induction l generalizing f with
  | nil => exact ⟨[], rfl, fun k h => by simp at h⟩
  | cons s l ih =>
    have p : 0 < 2^b := Nat.pow_pos (by decide)
    simp only [ownP, forceNat_eq]
    cases c1 : Nat.ble start s
    · obtain ⟨r, e, m⟩ := ih f
      exact ⟨r, by rw [Bool.cond_false, e], fun k h => List.mem_cons_of_mem _ (m k h)⟩
    rw [Bool.cond_true]
    cases c2 : Nat.blt ((s-start)%N) (2^b) && Nat.blt ((s-start)/N) (2^a)
    · obtain ⟨r, e, m⟩ := ih f
      exact ⟨r, by rw [Bool.cond_false, e], fun k h => List.mem_cons_of_mem _ (m k h)⟩
    obtain ⟨r, e, m⟩ := ih fun l => f (((s-start)/N*2^b + (s-start)%N)::l)
    refine ⟨((s-start)/N*2^b + (s-start)%N)::r, by rw [Bool.cond_true, e], fun k h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · rw [Bool.and_eq_true, Nat.blt_eq] at c2
      have c1 := Nat.ble_eq.mp c1
      refine List.mem_cons.mpr (.inl ?_)
      unfold at2
      rw [Nat.mul_comm _ (2^b), Nat.mul_add_div p, Nat.div_eq_of_lt c2.1, Nat.mul_add_mod, Nat.mod_eq_of_lt c2.1, Nat.add_zero,
        Nat.mul_comm, Nat.div_add_mod]
      omega
    · exact List.mem_cons_of_mem _ (m k h)

theorem ownP_true {start N a b : Nat} {l : List Nat} {f : List Nat → Bool} (H : ownP start N a b l f = true) :
    ∃ r, f r = true ∧ ∀ k ∈ r, start + at2 N b k ∈ l := by
  obtain ⟨r, e, m⟩ := ownP_eq l f
  exact ⟨r, e ▸ H, m⟩

/-! ### Tiles -/

/-- The size of the values of a polynomial up to `B`. -/
def size (B : Nat) : List Int → Nat
  | [] => 0
  | a::l => a.natAbs + B*size B l

/-- How a tile is cut: `rows` halves the integers, `cols` halves the fractions, and all inputs of `gone` are listed. -/
inductive Tree where
  | cell | gone
  | rows (t u : Tree)
  | cols (t u : Tree)

/-- The largest place in a tile. -/
def last (N a b : Nat) : Nat := (2^a-1)*N + (2^b-1)

/-- The packed powers for tiles of `2^a` integers and `2^b` fractions, and the bound of their sums. -/
structure Tab where
  a : Nat
  b : Nat
  X : List Nat
  R : List Nat
  O : Nat

/-- The unit of the models is `2^-P`, that of the polynomials `2^-(P+J)`. The lanes have `w` bits with `t` bits below the
midpoints, for up to `d` coefficients. The fractions are multiples of `1/2^g`. The coefficients have less than `W` bits.
`margin` gives `2^48` times the least distance from the midpoints, from bounds of the parts `C` and `digamma (1+n+r)` and of the sum. -/
structure Plane where
  P : Nat
  J : Nat
  w : Nat
  t : Nat
  d : Nat
  g : Nat
  W : Nat
  margin : Nat → Nat → Nat → Nat → Nat

variable (z : Plane)

/-- The test of a tile. `p` and `q` hold the coefficients modulo `2^(W-1)`, `p0` and `q0` the first ones, `v1` and `v2` bound the
rest of the values with the errors `E1` and `E2`. -/
noncomputable def Plane.leaf (T : Tab) (skip : List Nat) (start : Nat) (p : List Nat) (p0 : Int) (v1 E1 : Nat)
    (q : List Nat) (q0 : Int) (v2 E2 : Nat) : Bool :=
  forceNat (p0+q0).natAbs fun c => forceNat (v1+v2) fun r => forceNat (c-r) fun lo => forceNat (c+r) fun hi =>
  forceNat (z.margin (z.P+z.J) (q0.natAbs+v2) (p0.natAbs+v1) hi) fun m => forceNat (m/2^48 + 1 + E1 + E2) fun D =>
  forceNat (Nat.log2 lo) fun h => forceNat (h-24-z.t) fun v =>
  Nat.ble (2^h) lo && Nat.blt (D*2^25) (2^h) && Nat.beq (v+z.t+24) h && Nat.blt (v+z.t+1) z.W &&
  Nat.ble (z.P+z.J) (h+100) && ownP start (2^z.g) T.a T.b skip fun l =>
  cond (Nat.blt hi (2^(h+1))) (once2 T.X T.R T.O z.w v z.t D (2^(T.b+T.a)) p q l)
    (dupF 2 p fun p => forceNat (p.headD 0 + 2^(h-24)) fun a => dupF 2 q fun q => once2 T.X T.R T.O z.w v z.t (2*D) (2^(T.b+T.a)) (a::p.tail) q l)

noncomputable def findTab (a b : Nat) (f : Tab → Bool) : List Tab → Bool
  | [] => false
  | T::l => cond (Nat.beq T.b b && Nat.beq T.a a) (f T) (findTab a b f l)

/-- The coefficients modulo `M`. -/
noncomputable def modF (M : Nat) : List Int → (List Nat → α) → α
  | [], f => f []
  | a::l, f => forceNat (residue M a) fun a => modF M l fun l => f (a::l)

/-- A tile that is cut. -/
noncomputable def Plane.walk (tabs : List Tab) (skip : List Nat) (E1 E2 : Nat) : Tree → (a b start : Nat) → (p q : List Int) → Bool
  | .cell, a, b, s, p, q => findTab a b (fun T => forceNat (last (2^z.g) T.a T.b) fun Bx => forceNat (2^T.b-1) fun Br => forceNat (2^z.W) fun M =>
      modF M p fun ph => modF M q fun qh => forceNat (Bx*size Bx p.tail + E1) fun v1 => forceNat (Br*size Br q.tail + E2) fun v2 =>
      Nat.blt 0 p.length && Nat.ble p.length z.d && Nat.ble q.length z.d && z.leaf T skip s ph (p.headD 0) v1 E1 qh (q.headD 0) v2 E2) tabs
  | .gone, a, b, s, _, _ => (List.range (2^(b+a))).all fun k => skip.contains (s + at2 (2^z.g) b k)
  | .rows t u, a, b, s, p, q => Nat.blt 0 a && forceNat (a-1) fun a => walk tabs skip E1 E2 t a b s p q &&
      forceNat (2^a*2^z.g) fun h => moveI h p fun p => forceNat (s+h) fun s => walk tabs skip E1 E2 u a b s p q
  | .cols t u, a, b, s, p, q => Nat.blt 0 b && forceNat (b-1) fun b => walk tabs skip E1 E2 t a b s p q &&
      forceNat (2^b) fun h => moveI h p fun p => moveI h q fun q => forceNat (s+h) fun s => walk tabs skip E1 E2 u a b s p q

/-- `2^J*p ((x-2^L)/2^L)` as a polynomial in `x`. -/
noncomputable def lineF (J L : Nat) (c : List Int) (f : List Int → Bool) : Bool :=
  forceNat (L*(c.length-1)) fun n => Nat.ble n J && forceInts (Arc.lineFrom L (c.length-1) c) fun l =>
  stretchI 1 (2^(J-n)) l fun l => moveI (-(2:Int)^L) l f

/-! ### Polynomials in one number -/

/-- The value at `S` modulo `M`, the last coefficient first. -/
noncomputable def hornerN (M S : Nat) : List Nat → Nat → (Nat → α) → α
  | [], p, f => f p
  | a::l, p, f => forceNat (Nat.mod (Nat.add (Nat.mul p S) a) M) fun p => hornerN M S l p f

noncomputable def digitsF (B : Nat) : Nat → Nat → (List Nat → α) → α
  | 0, _, f => f []
  | n+1, p, f => forceNat (Nat.mod p B) fun a => forceNat (Nat.div p B) fun p => digitsF B n p fun l => f (a::l)

/-- What all tiles of a row share: the coefficients modulo `2^(W*K)`, the last one first, the numbers `2^(W*K)` and
`2^(W-1)*(1+2^W+…)`, and the bounds. -/
structure Row where
  K : Nat
  p : List Nat
  M : Nat
  half : Nat
  v : Nat
  e : Nat

/-- The polynomial `p` with the error `E`, moved by at most `X`, with `K` coefficients for the places up to `Y`. -/
noncomputable def Plane.rowF (K X Y E : Nat) (p : List Int) (f : Row → Bool) : Bool :=
  moveI X (p.map fun a => (a.natAbs : Int)) fun t => forceNat (2^(z.W*K)) fun M => modF M p fun q =>
  forceNat (Y*size Y ((t.take K).tail)) fun v => forceNat (E + Y^K*size Y (t.drop K)) fun e =>
  (t.take K).all (fun a => decide (a < 2^(z.W-1))) && Nat.blt 0 K && Nat.ble K p.length && Nat.blt 0 z.W &&
  forceNat (2^(z.W-1)*ones (2^z.W) K) fun half => forceNat (v+e) fun v => forceList q.reverse fun q => f ⟨K, q, M, half, v, e⟩

/-- The polynomial of `C` for `2^b` fractions from `c/2^g` on, with its coefficients modulo `2^W` and the bounds. -/
structure Col where
  b : Nat
  c : Nat
  q : List Int
  r : List Nat
  v : Nat
  e : Nat

/-- A tile that is not cut. -/
noncomputable def Plane.whole (T : Tab) (skip : List Nat) (r : Row) (c : Col) (start : Nat) : Bool :=
  forceNat (2^z.W) fun B => hornerN r.M (B + c.c) r.p 0 fun p => digitsF B r.K (p + r.half) fun p =>
  forceInt (Int.subNatNat (p.headD 0) (2^(z.W-1))) fun p0 => z.leaf T skip start p p0 r.v r.e c.r (c.q.headD 0) c.v c.e

/-- All blocks of fractions with one block of `2^a` integers. `ex` lists the blocks that are cut, by number from 1 on. -/
noncomputable def Plane.row (tabs : List Tab) (skip : List Nat) (a start : Nat) (p : List Int) (r : Row) :
    List Col → Nat → List (Nat × Tree) → Bool
  | [], _, _ => true
  | c::l, k, ex => forceNat (k+1) fun k => forceNat (start + c.c) fun s => cond (Nat.beq (ex.headD (0, .cell)).1 k)
      (moveI c.c p (fun p => forceInts (p.take r.K) fun p => z.walk tabs skip r.e c.e (ex.headD (0, .cell)).2 a c.b s p c.q) &&
        Plane.row tabs skip a start p r l k ex.tail)
      (findTab a c.b (fun T => z.whole T skip r c s) tabs && Plane.row tabs skip a start p r l k ex)

noncomputable def Plane.tabs (k : Nat) (T : List (List Nat)) : List (Nat × Nat) → (List Tab → Bool) → Bool
  | [], f => f []
  | (a, b)::l, f => Nat.ble b k && forceNat (2^z.g) fun N => lanesF z.w N b (T.getD (k-b) []) a fun X R =>
    forceNat (ones (last N a b) z.d + ones (2^b-1) z.d) fun O => Plane.tabs k T l fun r => f (⟨a, b, X, R, O⟩::r)

/-! ### Listed inputs -/

noncomputable def evalF : List Int → Int → (Int → Bool) → Bool
  | [], _, f => f 0
  | a::l, x, f => evalF l x fun t => forceInt (a + x*t) f

/-- All numbers up to `E/2^M` away from `v/2^M` round to the word `w`. -/
noncomputable def inside (M : Nat) (v : Int) (E w : Nat) : Bool :=
  forceNat (w % 2147483648) fun c => forceInt (cond (Nat.ble 2147483648 w) (-v) v) fun v => forceNat (2^M) fun U => forceNat (2^150) fun T =>
  Nat.blt 0 c && Nat.blt c 2139095040 && decide ((mid (c-1)*U : Nat) < (v-E)*(T:Int)) && decide ((v+E)*(T:Int) < (mid c*U : Nat))

/-- Block number `k`. -/
noncomputable def pick (f : Col → Bool) : List Col → Nat → Bool
  | [], _ => false
  | c::_, 0 => f c
  | _::l, k+1 => pick f l k

/-- The inputs `(y, w, k)`: the value at number `y`, in the block of fractions `k`, rounds to the word `w`. -/
noncomputable def Plane.hits (p : List Int) (e a s : Nat) (cs : List Col) (l : List (Nat × Nat × Nat)) : Bool := l.all fun h =>
  forceNat (h.1 - s) fun x => forceNat (2^z.g) fun N => Nat.beq h.1 (s+x) && Nat.blt x (2^a*N) && pick (fun u => forceNat (x%N - u.c) fun j =>
    Nat.beq (x%N) (u.c+j) && Nat.blt j (2^u.b) && evalF p x fun v => evalF u.q j fun t => forceInt (v+t) fun v => inside (z.P+z.J) v (e+u.e) h.2.1)
    cs h.2.2

/-- For each part of a sweep, the tiles that are cut and the listed inputs. -/
abbrev Marks := List (List (Nat × Tree) × List (Nat × Nat × Nat))

/-- The inputs that the tiles leave out. -/
def listed (hard : List Nat) (l : Marks) : List Nat := hard ++ l.flatMap fun ex => ex.2.map fun h => h.1

/-! ### Between two integers -/

/-- The sum of two polynomials. -/
def addL : List Int → List Int → List Int
  | [], l => l
  | a::m, l => (a + l.headD 0) :: addL m l.tail

noncomputable def addI : List Int → List Int → (List Int → α) → α
  | [], l, f => f l
  | a::m, l, f => forceInt (a + l.headD 0) fun c => addI m l.tail fun r => f (c::r)

theorem addI_eq (m l : List Int) (f : List Int → α) : addI m l f = f (addL m l) := by
  induction m generalizing l f with
  | nil => rfl
  | cons a m ih => simp only [addI, forceInt_eq, ih, addL]

noncomputable def lessF (h : Nat) : List Nat → (List Int → α) → α
  | [], f => f []
  | a::l, f => forceInt (Int.subNatNat a h) fun a => lessF h l fun l => f (a::l)

/-- The first `r.K` coefficients of the polynomial moved by `c`. -/
noncomputable def Plane.shifted (r : Row) (c : Nat) (f : List Int → Bool) : Bool :=
  forceNat (2^z.W) fun B => hornerN r.M (B + c) r.p 0 fun p => digitsF B r.K (p + r.half) fun l => lessF (2^(z.W-1)) l f

/-- `digamma (2-r) - digamma (1+r)` for all fractions. -/
noncomputable def Plane.smooth (K0 : Nat) (L : Model) (f : Row → Bool) : Bool :=
  forceNat (2^z.g) fun N => forceNat (2^(z.g-1)) fun H => forceNat (N+H) fun A => forceInt (-(H:Int)) fun G => psiOk 9 3 N H A &&
  psiF (2^z.P) K0 L 9 3 N G A fun a => psiF (2^z.P) K0 L 9 3 N H A fun b => modelAxpyF a (-1) b fun m =>
  lineF z.J (z.g-1) m.c fun p => forceNat (m.e*2^z.J) fun e => z.rowF p.length N 1 e p f

/-- `(b, m)` stands for `m` blocks of `2^b` fractions. The blocks go from `c` to the end. `K` coefficients. -/
noncomputable def Plane.cols1 (K : Nat) (S : Row) (b : Nat) : Nat → Nat → List Col → (Nat → List Col → Bool) → Bool
  | 0, c, r, f => f c r
  | m+1, c, r, f => forceNat (2^b/2) fun H => forceNat (c+H) fun R => forceNat (2^z.g) fun N =>
    (Nat.ble (2*H) R && Nat.ble (R+2*H) N && Nat.blt 0 R && Nat.blt R N) &&
    polesF (2^z.P) K N H R fun a => lineF z.J (b-1) a.c fun q => forceNat (a.e*2^z.J + S.e) fun e => z.shifted S c fun s => addI q s fun q =>
    forceNat (2^b-1) fun B => forceNat (e + B^K*size B (q.drop K)) fun e => forceInts (q.take K) fun q => modF (2^z.W) q fun u =>
    forceNat (B*size B q.tail + e) fun v => Nat.ble q.length z.d && forceNat (c+2^b) fun c' => cols1 K S b m c' (⟨b, c, q, u, v, e⟩::r) f

noncomputable def Plane.cols (K : Nat) (S : Row) : List (Nat × Nat) → Nat → List Col → (List Col → Bool) → Bool
  | [], c, r, f => Nat.beq c (2^z.g) && f r
  | (b, m)::l, c, r, f => z.cols1 K S b m c r fun c r => cols K S l c r f

/-- The blocks of `2^a` integers from `m + i*2^a` on, up to number `stop`. -/
noncomputable def Plane.rows (tabs : List Tab) (hard : List Nat) (cs : List Col) (K Kt Y : Nat) (L : Model) (n e a m stop : Nat) :
    Marks → Nat → Bool
  | [], i => Nat.beq i stop
  | ex::l, i => forceNat (2^z.g) (fun N => forceNat (2^(a+z.g-1)) fun H => forceNat ((1+m+i*2^a)*N + H) fun A =>
      psiOk n e N H A && psiF (2^z.P) K L n e N H A fun u => lineF z.J (a+z.g-1) u.c fun p => forceNat (u.e*2^z.J) fun e =>
      z.rowF Kt (2^a*N) Y e p fun r => Nat.ble r.K z.d && forceNat (i*2^a*N) fun s =>
      forceList (hard ++ ex.2.map fun h => h.1) (fun skip => z.row tabs skip a s p r cs 0 ex.1) && z.hits p e a s cs ex.2) &&
    forceNat (i+1) fun i => Plane.rows tabs hard cs K Kt Y L n e a m stop l i

/-- The numbers `m + y/2^g` for `start*2^a ≤ y/2^g < stop*2^a` with fractions from `c/2^g` on: tables for the listed sizes with
`b ≤ k`, blocks of fractions `cs`, `n` steps of the recurrence. `K0`, `K1` and `K2` coefficients for the smooth part, the
poles and the integers, `Kt` for a tile with places up to `Y`. -/
noncomputable def Plane.run (k K0 K1 K2 Kt Y n e a m c : Nat) (sizes cs : List (Nat × Nat)) (hard : List Nat)
    (cuts : Marks) (start stop : Nat) : Bool :=
  Nat.blt 0 z.g && withLog z.P fun L => z.smooth K0 L fun S => specsF z.w z.d k fun T => z.tabs k T sizes fun ts =>
  z.cols K1 S cs c [] fun cs => forceNat (2^z.g) (fun N => cs.all fun u => Nat.ble (last N a u.b) Y) &&
  z.rows ts hard cs K2 Kt Y L n e a m stop cuts start

/-! ### One polynomial for each part of a binade -/

/-- `m` blocks of `2^b` inputs. -/
noncomputable def blocksF (b : Nat) : Nat → Nat → List Col → (List Col → Bool) → Bool
  | 0, _, r, f => f r
  | m+1, c, r, f => forceNat (c+2^b) fun c' => blocksF b m c' (⟨b, c, [], [], 0, 0⟩::r) f

/-- The functions: `digamma x` from 1 on, `digamma x = digamma (1+x) - 1/x` below 1, and `digamma (-x)` for `x < 1`. -/
inductive Kind where
  | far | low | left

noncomputable def Kind.model (k : Kind) (P K : Nat) (L : Model) (n e N H A : Nat) (f : Model → Bool) : Bool :=
  match k with
  | .far => psiOk n e N H A && psiF (2^P) K L n e N H A f
  | .low => Nat.ble (2*H) A && forceNat (N+A) fun B => psiOk n e N H B && psiF (2^P) K L n e N H B fun a =>
      recipF (2^P) K N H A fun q _ => modelAxpyF a (-1) q f
  | .left => Nat.ble (2*H) A && Nat.ble (A+2*H) N && Nat.blt A N && forceNat (2*N-A) fun B => forceInt (-H) fun G => psiOk n e N H B &&
      psiF (2^P) K L n e N G B fun a => polesF (2^P) K N H A fun q => addF q a f

/-- The part `[i*2^u, (i+1)*2^u)` of the binade `2^(c-64)`, in tiles of `2^b` inputs with `Kt` coefficients. -/
noncomputable def Plane.part (ts : List Tab) (cs : List Col) (hard : List Nat) (k : Kind) (L : Model) (K Kt n e c u b : Nat)
    (ex : List (Nat × Tree) × List (Nat × Nat × Nat)) (i : Nat) : Bool :=
  forceNat (unitS c) fun s => forceNat (2^(u-1)*s) fun H => forceNat ((2^23 + i*2^u + 2^(u-1))*s) fun A => forceNat (unitN c) fun N =>
  k.model z.P K L n e N H A fun m => lineF z.J (u-1) m.c fun p => forceNat (m.e*2^z.J) fun e =>
  z.rowF Kt (2^u) (2^b) e p fun r => Nat.ble r.K z.d && forceNat (i*2^u) fun s =>
  forceList (hard ++ ex.2.map fun h => h.1) (fun skip => z.row ts skip 0 s p r cs 0 ex.1) && z.hits p e 0 s cs ex.2

noncomputable def Plane.parts (ts : List Tab) (cs : List Col) (hard : List Nat) (k : Kind) (L : Model) (K Kt n e c u b stop : Nat) :
    Marks → Nat → Bool
  | [], i => Nat.beq i stop
  | ex::l, i => z.part ts cs hard k L K Kt n e c u b ex i && forceNat (i+1) fun i => Plane.parts ts cs hard k L K Kt n e c u b stop l i

/-- The parts `start ≤ i < stop` of a binade. -/
noncomputable def Plane.sweep (k : Kind) (K Kt n e c u b top : Nat) (sizes : List (Nat × Nat)) (hard : List Nat) (cuts : Marks)
    (start stop : Nat) : Bool :=
  Nat.ble b u && Nat.blt 0 u && withLog z.P fun L => specsF z.w z.d top fun T => z.tabs top T sizes fun ts =>
  blocksF b (2^(u-b)) 0 [] fun cs => z.parts ts cs hard k L K Kt n e c u b stop cuts start

/-! ### The margins, in units of `2^-48` -/

/-- `q` times the size of the sum. -/
def byValue (q : Nat) : Nat → Nat → Nat → Nat → Nat := fun _ _ _ v => q*v

/-- `130*(|y|+1)` for a sum `y`, for inputs between `-2^-8` and `-2^-26`. -/
def nearZero : Nat → Nat → Nat → Nat → Nat := fun P _ _ v => 130*(v + 2^P)

/-- The error of `digamma (-a)` for `a` up to `1/2`, from the sum. -/
noncomputable def fromSum : Nat → Nat → Nat → Nat → Nat := fun P _ _ v => weigh P (v + 6*2^P/10) + 18*2^P

/-- The error of `digamma (-a)` from both parts. -/
noncomputable def byParts : Nat → Nat → Nat → Nat → Nat := fun P q s _ => weigh P q + 30*s

/-- One unit, for inputs from `2^48` on, where the code returns the logarithm. -/
def byConst : Nat → Nat → Nat → Nat → Nat := fun P _ _ _ => 2^P

end AsIf.Digamma
