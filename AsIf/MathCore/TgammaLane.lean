import AsIf.MathCore.TgammaCell

/-!
Packed lanes for a function with a pole. Its value at the distance `M = M0+j` is `C*2^T/M` plus a polynomial of `j`.
One number `V` packs `2^T/M` for all lanes and serves many functions.
-/

namespace AsIf.Tgamma
open Packed Poly Sweep EFT.Lane
open Cell (spec dot dot_spec ones value_le)
set_option exponentiation.threshold 2000

variable {α : Type}

/-- What `V` packs: `r j` modulo `2^τ`. -/
def Packs (w τ B V : Nat) (r : Nat → Int) : Prop := V = pack w (fun j => residue (2^τ) (r j)) B

/-- `r j` is `2^T/(M0+j)` up to `E`. -/
def Recip (T E B M0 : Nat) (r : Nat → Int) : Prop := ∀ j < B, (r j*(M0+j : Nat) - 2^T).natAbs ≤ E*(M0+j)

/-- The numbers of a sweep: lanes of `w` bits, reciprocals modulo `N = 2^τ`, `A = 2^T`, blocks of `B` reciprocals, which are
off by at most `E`, the packed powers of the lane number for a block, `(N-1)*s0`, and `R = 2^(w*B)`. -/
structure Comb where
  w : Nat
  N : Nat
  A : Nat
  B : Nat
  E : Nat
  R : Nat
  mask : Nat
  s : Moments

/-- The reciprocals of `M, ..., M+B-1` from a cubic in `j`. -/
noncomputable def Comb.cubic (u : Comb) (M : Nat) (f : Nat → Bool) : Bool :=
  forceNat (Nat.div u.A M) fun p0 => forceNat (Nat.div p0 M) fun p1 =>
  forceNat (Nat.div p1 M) fun p2 => forceNat (Nat.div p2 M) fun p3 =>
  Nat.ble (powers u.B + Nat.div (p3*(u.B*u.B*u.B*u.B)) M + 1) u.E &&
  forceNat (Nat.land (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mod p0 u.N) u.s.s0)
    (Nat.mul (Nat.sub u.N (Nat.mod p1 u.N)) u.s.s1)) (Nat.mul (Nat.mod p2 u.N) u.s.s2))
    (Nat.mul (Nat.sub u.N (Nat.mod p3 u.N)) u.s.s3)) u.mask) f

/-- The reciprocal of one number. -/
noncomputable def Comb.single (u : Comb) (M : Nat) (f : Nat → Bool) : Bool :=
  forceNat (Nat.mod (Nat.div u.A M) u.N) f

/-- The reciprocals of `2^d` blocks from `M` on, joined in pairs: the kernel keeps every number, and a running sum would cost `2^d` full ones. -/
noncomputable def Comb.tree (u : Comb) (one : Bool) (d : Nat) : Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun M f => cond one (u.single M f) (u.cubic M f)) (fun d ih M f =>
    ih M fun lo => forceNat (M + 2^d*u.B) fun M' => ih M' fun hi => forceNat (Nat.add (Nat.shiftLeft hi (u.w*(2^d*u.B))) lo) f) d

/-- Masks for the midpoints `odd*2^t`. -/
structure Grid where
  t : Nat
  mask : Nat
  top : Nat

/-- `X` packs `C` times the reciprocals and `c` the polynomial. Every lane that is not in `l` is at least `G` away from
the odd multiples of `2^t`. Those in `l` are moved by `2^t/4`, away from the midpoints for `t-1`, `t` and `t+1`. `ones` is 1 in every lane and `P` the powers from the first on. -/
noncomputable def clearOf (w : Nat) (g : Grid) (s0 : Nat) (P : List Nat) (X G : Nat) (c : List Nat) (l : List Nat) : Bool :=
  match c with
  | [] => false
  | a::c => Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.mul (Nat.add a (Nat.add (Nat.pow 2 g.t) G)) s0)
      (dot c P + (X + marks w (2^g.t/4) l))) g.mask) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ g.t)) (Nat.mul 2 G)) s0)) g.top) g.top

/-- `a/d` modulo `N`. -/
noncomputable def resF (N d : Nat) (a : Int) (f : Nat → α) : α :=
  Int.rec (motive := fun _ => α) (fun a => forceNat (Nat.mod (Nat.div a d) N) f)
    (fun a => forceNat (Nat.sub (Nat.pred N) (Nat.mod (Nat.div a d) N)) f) a

/-- The coefficients `l_i/(d*K^i)` modulo `N`. -/
noncomputable def coefs (N K : Nat) (l : List Int) : Nat → (List Nat → α) → α :=
  List.rec (motive := fun _ => Nat → (List Nat → α) → α) (fun _ f => f []) (fun a _ ih d f =>
    resF N d a fun a => forceNat (Nat.mul d K) fun d => ih d fun l => f (a::l)) l

/-- The lanes of a block: `2^k` of them with `w` bits, the powers of the lane number, and the grid that fits most functions. -/
structure Lanes where
  w : Nat
  k : Nat
  n : Nat
  τ : Nat
  s0 : Nat
  P : List Nat
  g : Grid

noncomputable def Lanes.test (u : Lanes) (t C X G : Nat) (z : List Int) (δ : Nat) (l : List Nat) : Bool :=
  Nat.blt (C*2^u.τ + 2^t + G + 2^(t+1)*ones (2^u.k) u.n + 2^t*cap) (2^u.w) && Nat.ble (t+2) u.w &&
  Nat.ble (2*G) (2^(t+1)) && Nat.ble (t+1) u.τ &&
  coefs (2^(t+1)) (2^u.k) z (2^δ) fun c =>
  cond (Nat.beq t u.g.t) (clearOf u.w u.g u.s0 u.P X G c l)
    (clearOf u.w ⟨t, Nat.mul (Nat.pred (2^(t+1))) u.s0, Nat.mul (2^(t+1)) u.s0⟩ u.s0 u.P X G c l)

/-- One block of one function. The pole contributes `X`, between `lo` and `hi`, with the error `E`, and the rest is the
part `(y+c)/2^γ` of the polynomial `L`, in units of `2^-δ`. The computed values may be off by `need*2^-60`. `low` is the exponent of
the smallest midpoint. -/
noncomputable def Lanes.block (u : Lanes) (C X lo hi E : Nat) (γ : Nat) (c : Int) (L : List Int) (e δ need low : Nat)
    (l : List Nat) : Bool :=
  part γ c u.n L e fun z e => List.rec (motive := fun _ => Bool) false (fun a r _ =>
    totalF r e fun b => forceNat (2^δ) fun D =>
    mulAdd a 1 b fun h => mulAdd a (-1) b fun g => divI D h fun h => divI D g fun g =>
    mulAdd hi 1 h fun h => mulAdd lo 1 g fun g =>
    forceNat (Nat.succ h.toNat) fun hi => forceNat g.toNat fun lo => forceNat (length lo) fun h =>
    forceNat (hi*need/2^60 + (C*E + ones (2^u.k) u.n + e/D + 3)) fun G =>
    Nat.ble (2^h) lo && Nat.ble 24 h && Nat.ble z.length u.n && l.all (Nat.blt · (2^u.k)) && Nat.ble l.length cap &&
    u.test (max (h-24) low) C X G z δ l &&
    (Nat.blt hi (2^(h+1)) || (Nat.blt hi (2^(h+2)) && u.test (max (h-23) low) C X G z δ l))) z

/-! ### What the tests prove -/

theorem residue_lt {N : Nat} (h : 0 < N) (a : Int) : residue N a < N := by
  have := residue_cast h a
  have := Int.emod_lt_of_pos a (show (0:Int) < N by omega)
  omega

/-- Two lists of coefficients that agree modulo `N`. -/
theorem value_residue {N : Nat} (h : 0 < N) (l : List Int) (j : Nat) :
    ∃ q : Int, eval l j = valueN (l.map (residue N)) j + N*q := by
  induction l with
  | nil => exact ⟨0, by simp [eval, valueN]⟩
  | cons a l ih =>
    obtain ⟨q, e⟩ := ih
    refine ⟨a/N + j*q, ?_⟩
    have r := residue_cast h a
    have m := Int.mul_ediv_add_emod a N
    simp only [eval, List.map_cons, valueN, e]
    push_cast
    rw [r]
    grind

theorem clearOf_sound {w t τ B V G C d : Nat} {g : Grid} {s0 : Nat} {P : List Nat} {r : Nat → Int} {z : List Int} {l : List Nat}
    (hg : g = ⟨t, (2^(t+1)-1)*s0, 2^(t+1)*s0⟩) (hS : s0 :: P = spec w B 0 (d+1)) (hz : z.length ≤ d+1)
    (hV : Packs w τ B V r) (hτ : t+1 ≤ τ) (hw : t+2 ≤ w) (hG : 2*G ≤ 2^(t+1))
    (room : C*2^τ + 2^t + G + 2^(t+1)*ones B (d+1) + 2^t*cap < 2^w) (few : l.length ≤ cap) (inside : ∀ i ∈ l, i < B)
    (h : clearOf w g s0 P (C*V) G (z.map (residue (2^(t+1)))) l = true) {j : Nat} (hj : j < B) (hl : j ∉ l)
    {m : Int} (hm : m % 2 = 1) : G ≤ (C*r j + eval z j - m*2^t).natAbs := by
  have N0 : 0 < 2^(t+1) := Nat.pow_pos (by decide)
  have Tp : 0 < 2^τ := Nat.pow_pos (by decide)
  match z, hz, h with
  | [], _, h => exact Bool.noConfusion h
  | a::z, hz, h =>
    subst hg
    simp only [spec, List.cons.injEq] at hS
    obtain ⟨h0, hP⟩ := hS
    have h0 : s0 = pack w (fun _ => 1) B := by simpa using h0
    have len : (z.map (residue (2^(t+1)))).length ≤ d := by simpa using hz
    set_option linter.unusedVariables false in
    generalize hc : z.map (residue (2^(t+1))) = c at *
    simp only [List.map_cons, clearOf, hc] at h
    -- the packed numbers
    let f : Nat → Nat := fun i => (residue (2^(t+1)) a + (2^t + G)) + (i^1*valueN c i + (C*residue (2^τ) (r i) + 2^t/4*l.count i))
    have shape : Nat.add (Nat.mul (Nat.add (residue (2^(t+1)) a) (Nat.add (Nat.pow 2 t) G)) s0) (dot c P + (C*V + marks w (2^t/4) l)) =
        pack w f B := by
      change (residue (2^(t+1)) a + (2^t + G))*s0 + (dot c P + (C*V + marks w (2^t/4) l)) = _
      rw [hP, dot_spec _ _ len, marks_eq _ inside, hV, h0, ← pack_mul, ← pack_mul, ← pack_add, ← pack_add, ← pack_add]
      apply pack_congr
      intro i _
      simp only [f, Nat.mul_one]
    have bound : ∀ i < B, f i < 2^w := by
      intro i hi
      have b1 := residue_lt N0 a
      have b2 := Nat.mul_le_mul_left C (Nat.le_of_lt (residue_lt Tp (r i)))
      have b3 := Nat.mul_le_mul (Nat.div_le_self (2^t) 4) (Nat.le_trans (List.count_le_length (a := i) (l := l)) few)
      have b4 : valueN c i ≤ 2^(t+1)*ones B d := by
        refine Nat.le_trans (value_le (b := 2^(t+1)) (Nat.le_of_lt hi) c fun x hx => ?_) (Nat.mul_le_mul_left _ ?_)
        · rw [← hc] at hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
          exact Nat.le_of_lt (residue_lt N0 y)
        · have mono : ∀ {m n : Nat}, m ≤ n → ones B m ≤ ones B n := by
            intro m n h
            induction m generalizing n with
            | zero => exact Nat.zero_le _
            | succ m ih =>
              cases n with
              | zero => omega
              | succ n => simp only [ones]; have := Nat.mul_le_mul_left B (ih (show m ≤ n by omega)); omega
          exact mono len
      have b5 := Nat.mul_le_mul (Nat.le_of_lt hi) b4
      have b6 : B*(2^(t+1)*ones B d) = 2^(t+1)*(B*ones B d) := by grind
      simp only [f, Nat.pow_one]
      simp only [ones, Nat.mul_add, Nat.mul_one] at room
      omega
    have test : clear (t+1) (2*G) (pack w (fun _ => 1) B) (pack w f B) = true := by
      rw [shape, h0] at h
      exact h
    have res := clear_sound (by omega) hG bound test hj
    -- the lane and the number behind it
    obtain ⟨q, eq⟩ := value_residue N0 (a::z) j
    simp only [List.map_cons, valueN, hc] at eq
    have rj := residue_cast Tp (r j)
    have dj := Int.mul_ediv_add_emod (r j) ((2^τ : Nat) : Int)
    have fj : f j = residue (2^(t+1)) a + j*valueN c j + 2^t + G + C*residue (2^τ) (r j) := by
      simp only [f, List.count_eq_zero.mpr hl, Nat.pow_one, Nat.mul_zero, Nat.add_zero]; omega
    have split : ((2^τ : Nat) : Int) = (2^(t+1) : Nat)*(2^(τ-(t+1)) : Nat) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]; congr 2; omega
    obtain ⟨m', rfl⟩ : ∃ m', m = 2*m'+1 := ⟨m/2, by omega⟩
    have two : ((2^(t+1) : Nat) : Int) = 2*2^t := by push_cast; rw [Int.pow_succ]; omega
    apply Nat.le_of_not_lt
    intro close
    have key : ((f j : Nat) : Int) = (C*r j + eval (a::z) j - (2*m'+1)*2^t + G) +
        ((2^(t+1) : Nat) : Int)*(m' + 1 - q - C*((2^(τ-(t+1)) : Nat)*(r j/((2^τ : Nat) : Int)))) := by
      rw [fj, eq]
      push_cast at dj rj split two ⊢
      rw [rj]
      grind
    have mod : ((f j % 2^(t+1) : Nat) : Int) = C*r j + eval (a::z) j - (2*m'+1)*2^t + G := by
      rw [Int.natCast_emod, key, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega

theorem resF_eq {N d : Nat} (hN : 0 < N) (hd : 0 < d) (a : Int) (f : Nat → α) : resF N d a f = f (residue N (a/(d:Int))) := by
  cases a with
  | ofNat a =>
    change forceNat (a/d % N) f = _
    rw [forceNat_eq]; rfl
  | negSucc a =>
    change forceNat (N - 1 - a/d % N) f = _
    rw [forceNat_eq]
    congr 1
    have c := residue_cast hN (Int.negSucc a/(d:Int))
    rw [Int.negSucc_ediv _ (by omega)] at c ⊢
    have lt := Nat.mod_lt (a/d) hN
    have e : (-(Int.ediv (a:Int) d + 1)) % (N:Int) = ((N - 1 - a/d % N : Nat) : Int) := by
      have dm := Nat.div_add_mod (a/d) N
      have dm' : ((N:Int)*(a/d/N : Nat) + (a/d % N : Nat)) = (a/d : Nat) := by exact_mod_cast dm
      have ed : Int.ediv (a:Int) d = ((a/d : Nat) : Int) := rfl
      rw [ed, show -(((a/d : Nat) : Int) + 1) = ((N - 1 - a/d % N : Nat) : Int) + (N:Int)*(-(a/d/N : Nat) - 1) by grind,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e] at c
    exact_mod_cast c.symm

/-- The coefficients `l_i/(d*2^(k*i))`, rounded down. -/
def scaled (K : Nat) : List Int → Nat → List Int
  | [], _ => []
  | a::l, d => a/(d:Int) :: scaled K l (d*K)

theorem scaled_length (K : Nat) (l : List Int) (d : Nat) : (scaled K l d).length = l.length := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => simp [scaled, ih]

theorem coefs_eq {N K : Nat} (hN : 0 < N) (hK : 0 < K) (l : List Int) {d : Nat} (hd : 0 < d) (f : List Nat → α) :
    coefs N K l d f = f ((scaled K l d).map (residue N)) := by
  induction l generalizing d f with
  | nil => rfl
  | cons a l ih =>
    change resF N d a (fun a => forceNat (d*K) fun d => coefs N K l d fun l => f (a::l)) = _
    rw [resF_eq hN hd, forceNat_eq, ih (Nat.mul_pos hd hK)]; rfl

/-- What a record of lanes must hold. -/
structure Lanes.Ok (u : Lanes) : Prop where
  pos : 0 < u.n
  spec : u.s0 :: u.P = Cell.spec u.w (2^u.k) 0 u.n
  grid : u.g = ⟨u.g.t, (2^(u.g.t+1)-1)*u.s0, 2^(u.g.t+1)*u.s0⟩

theorem Lanes.test_sound {u : Lanes} (ok : u.Ok) {t C V G δ : Nat} {z : List Int} {l : List Nat} {r : Nat → Int}
    (hz : z.length ≤ u.n) (hV : Packs u.w u.τ (2^u.k) V r) (few : l.length ≤ cap) (inside : ∀ i ∈ l, i < 2^u.k)
    (h : u.test t C (C*V) G z δ l = true) {j : Nat} (hj : j < 2^u.k) (hl : j ∉ l) {m : Int} (hm : m % 2 = 1) :
    G ≤ (C*r j + eval (scaled (2^u.k) z (2^δ)) j - m*2^t).natAbs := by
  obtain ⟨d, hd⟩ : ∃ d, u.n = d+1 := ⟨u.n-1, by have := ok.pos; omega⟩
  simp only [Lanes.test, coefs_eq (Nat.pow_pos (show 0 < 2 by decide)) (Nat.pow_pos (show 0 < 2 by decide)) z
    (Nat.pow_pos (show 0 < 2 by decide)), Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨room, wide⟩, small⟩, deep⟩, h⟩ := h
  rw [hd] at room
  have S := ok.spec
  rw [hd] at S
  have len : (scaled (2^u.k) z (2^δ)).length ≤ d+1 := by rw [scaled_length]; omega
  by_cases e : t = u.g.t
  · subst e
    rw [Nat.beq_refl, Bool.cond_true] at h
    exact clearOf_sound ok.grid S len hV deep wide small room few inside h hj hl hm
  · have : Nat.beq t u.g.t = false := by
      cases c : Nat.beq t u.g.t
      · rfl
      · exact absurd (Nat.beq_eq.mp c) e
    rw [this, Bool.cond_false] at h
    exact clearOf_sound rfl S len hV deep wide small room few inside h hj hl hm

/-! ### The packed reciprocals -/

/-- What a record of reciprocals must hold. -/
structure Comb.Ok (u : Comb) (τ T : Nat) : Prop where
  N : u.N = 2^τ
  A : u.A = 2^T
  R : u.R = 2^(u.w*u.B)
  mask : u.mask = (2^τ-1)*u.s.s0
  s : u.s.Of u.w u.B
  wide : 2^τ*powers u.B < 2^u.w

/-- `V` packs reciprocals of `B` numbers from `M` on. -/
def Holds (w τ T E B M V : Nat) : Prop := ∃ r, Packs w τ B V r ∧ Recip T E B M r

theorem Holds.append {w τ T E B B' M V V' : Nat} (h : Holds w τ T E B M V) (h' : Holds w τ T E B' (M+B) V') :
    Holds w τ T E (B+B') M (V'*2^(w*B)+V) := by
  obtain ⟨r, p, c⟩ := h
  obtain ⟨r', p', c'⟩ := h'
  refine ⟨fun j => if j < B then r j else r' (j-B), ?_, fun j hj => ?_⟩
  · unfold Packs at *
    rw [pack_append, p, p', Nat.mul_comm, Nat.add_comm]
    congr 1
    · exact pack_congr fun i hi => by simp [hi]
    · congr 1
      exact pack_congr fun i _ => by simp [show ¬ B+i < B by omega]
  · dsimp only
    by_cases lt : j < B
    · rw [ite_eq_left lt]; exact c j lt
    · rw [ite_eq_right lt]
      have := c' (j-B) (by omega)
      rwa [show M+B+(j-B) = M+j by omega] at this

theorem powers_pos (B : Nat) : 0 < powers B := by unfold powers; omega

theorem residue_nat (N a : Nat) : residue N (a : Int) = a % N := rfl

theorem Comb.single_sound {u : Comb} {τ T : Nat} (ok : u.Ok τ T) (b1 : u.B = 1) {M : Nat} (hM : 0 < M) (E1 : 1 ≤ u.E) {f : Nat → Bool}
    (h : u.single M f = true) : ∃ V, Holds u.w τ T u.E u.B M V ∧ f V = true := by
  simp only [Comb.single, forceNat_eq] at h
  refine ⟨_, ⟨fun _ => ((2^T/M : Nat) : Int), ?_, fun j hj => ?_⟩, h⟩
  · unfold Packs
    rw [b1, ok.A, ok.N]
    simp only [residue_nat, Packed.pack, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    rfl
  · obtain rfl : j = 0 := by omega
    have a := Nat.div_add_mod (2^T) M
    have b := Nat.mod_lt (2^T) hM
    have c := Nat.mul_le_mul_right M E1
    rw [Nat.add_zero]
    have p : ((2:Int)^T) = ((2^T : Nat) : Int) := by push_cast; rfl
    rw [p]
    generalize 2^T = P at *
    generalize hq : P/M = q at *
    generalize P%M = m at *
    have : ((q:Int)*(M:Int)) = ((M*q : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
    rw [this]
    omega

/-- The cubic for the reciprocals next to `M`. -/
theorem cubic_near {A M B j : Nat} (hM : 0 < M) (hj : j < B) :
    (((A/M : Nat) - (A/M/M : Nat)*j + (A/M/M/M : Nat)*(j*j) - (A/M/M/M/M : Nat)*(j*j*j) : Int)*(M+j : Nat) - A).natAbs ≤
      (powers B + (A/M/M/M/M)*(B*B*B*B)/M + 1)*(M+j) := by
  have e0 := Nat.div_add_mod A M
  have l0 := Nat.mod_lt A hM
  generalize A/M = p0 at *
  generalize A%M = r0 at *
  have e1 := Nat.div_add_mod p0 M
  have l1 := Nat.mod_lt p0 hM
  generalize p0/M = p1 at *
  generalize p0%M = r1 at *
  have e2 := Nat.div_add_mod p1 M
  have l2 := Nat.mod_lt p1 hM
  generalize p1/M = p2 at *
  generalize p1%M = r2 at *
  have e3 := Nat.div_add_mod p2 M
  have l3 := Nat.mod_lt p2 hM
  generalize p2/M = p3 at *
  generalize p2%M = r3 at *
  have key : ((p0 - p1*j + p2*(j*j) - p3*(j*j*j) : Int)*(M+j : Nat) - A) =
      ((r1*j + r3*(j*j*j) : Nat) : Int) - ((r0 + r2*(j*j) + p3*(j*j*j*j) : Nat) : Int) := by
    rw [← e0, ← e1, ← e2, ← e3]; push_cast; grind
  rw [key]
  have j1 : j ≤ B := Nat.le_of_lt hj
  have j2 := Nat.mul_le_mul j1 j1
  have j3 := Nat.mul_le_mul j2 j1
  have j4 := Nat.mul_le_mul j3 j1
  have a1 := Nat.mul_le_mul (Nat.le_of_lt l1) j1
  have a2 := Nat.mul_le_mul (Nat.le_of_lt l2) j2
  have a3 := Nat.mul_le_mul (Nat.le_of_lt l3) j3
  have a4 := Nat.mul_le_mul_left p3 j4
  have cut := Nat.lt_mul_div_succ (p3*(B*B*B*B)) hM
  generalize p3*(B*B*B*B)/M = q at *
  have big : (powers B + q + 1)*M ≤ (powers B + q + 1)*(M+j) := Nat.mul_le_mul_left _ (by omega)
  have ex : (powers B + q + 1)*M = M + M*B + M*(B*B) + M*(B*B*B) + M*(q+1) := by unfold powers; grind
  generalize (powers B + q + 1)*(M+j) = Z at *
  omega

/-- The coefficients of the cubic modulo `N`, made positive. -/
theorem cubic_residue {N : Nat} (hN : 0 < N) (p0 p1 p2 p3 i : Nat) :
    residue N (p0 - p1*i + p2*(i*i) - p3*(i*i*i) : Int) =
      (p0%N + (N-p1%N)*i + p2%N*(i*i) + (N-p3%N)*(i*i*i)) % N := by
  have w (p : Nat) : ∃ q m : Nat, m < N ∧ p = N*q+m ∧ p%N = m :=
    ⟨p/N, p%N, Nat.mod_lt p hN, (Nat.div_add_mod p N).symm, rfl⟩
  obtain ⟨q0, m0, l0, e0, r0⟩ := w p0
  obtain ⟨q1, m1, l1, e1, r1⟩ := w p1
  obtain ⟨q2, m2, l2, e2, r2⟩ := w p2
  obtain ⟨q3, m3, l3, e3, r3⟩ := w p3
  rw [r0, r1, r2, r3, e0, e1, e2, e3]
  obtain ⟨n1, h1⟩ : ∃ n, N - m1 = n := ⟨_, rfl⟩
  obtain ⟨n3, h3⟩ : ∃ n, N - m3 = n := ⟨_, rfl⟩
  have h1' : (m1:Int) = N - n1 := by omega
  have h3' : (m3:Int) = N - n3 := by omega
  rw [h1, h3]
  have split : (((N*q0+m0 : Nat) : Int) - (N*q1+m1 : Nat)*i + (N*q2+m2 : Nat)*(i*i) - (N*q3+m3 : Nat)*(i*i*i)) =
      ((m0 + n1*i + m2*(i*i) + n3*(i*i*i) : Nat) : Int) + (N:Int)*(q0 - (q1+1)*i + q2*(i*i) - (q3+1)*(i*i*i)) := by
    push_cast
    rw [h1', h3']
    grind
  rw [split]
  unfold residue
  rw [Int.add_mul_emod_self_left, ← Int.natCast_emod, Int.toNat_natCast]

theorem Comb.cubic_sound {u : Comb} {τ T : Nat} (ok : u.Ok τ T) {M : Nat} (hM : 0 < M) {f : Nat → Bool}
    (h : u.cubic M f = true) : ∃ V, Holds u.w τ T u.E u.B M V ∧ f V = true := by
  simp only [Comb.cubic, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hE, h⟩ := h
  refine ⟨_, ⟨fun j => (u.A/M : Nat) - (u.A/M/M : Nat)*j + (u.A/M/M/M : Nat)*(j*j) - (u.A/M/M/M/M : Nat)*(j*j*j), ?_, fun j hj => ?_⟩, h⟩
  · obtain ⟨s0, s1, s2, s3⟩ := ok.s
    have N0 : 0 < 2^τ := Nat.pow_pos (by decide)
    have wide := ok.wide
    have w0 : 0 < u.w := by
      rcases Nat.eq_zero_or_pos u.w with z | z
      · rw [z, Nat.pow_zero] at wide
        have := Nat.mul_pos N0 (powers_pos u.B)
        omega
      · exact z
    unfold Packs
    change Nat.land (u.A/M % u.N*u.s.s0 + (u.N - u.A/M/M % u.N)*u.s.s1 + u.A/M/M/M % u.N*u.s.s2 + (u.N - u.A/M/M/M/M % u.N)*u.s.s3) u.mask = _
    rw [ok.mask, ok.N]
    generalize u.A/M = p0
    generalize p0/M = p1
    generalize p1/M = p2
    generalize p2/M = p3
    generalize u.B = B at *
    obtain ⟨N, hN⟩ : ∃ N, N = 2^τ := ⟨_, rfl⟩
    rw [← hN] at N0 wide ⊢
    have m0 := Nat.mod_lt p0 N0
    have m1 := Nat.mod_lt p1 N0
    have m2 := Nat.mod_lt p2 N0
    have m3 := Nat.mod_lt p3 N0
    let g : Nat → Nat := fun j => p0%N + (N-p1%N)*j + p2%N*(j*j) + (N-p3%N)*(j*j*j)
    have shape : p0%N*u.s.s0 + (N-p1%N)*u.s.s1 + p2%N*u.s.s2 + (N-p3%N)*u.s.s3 = pack u.w g B := by
      rw [s0, s1, s2, s3, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_add, ← pack_add, ← pack_add]
      apply pack_congr
      intro i _
      simp only [g, Nat.mul_one]
    have bound : ∀ i < B, g i < 2^u.w := by
      intro i hi
      have i1 := Nat.le_of_lt hi
      have i2 := Nat.mul_le_mul i1 i1
      have a1 := Nat.mul_le_mul (show N-p1%N ≤ N by omega) i1
      have a2 := Nat.mul_le_mul (Nat.le_of_lt m2) i2
      have a3 := Nat.mul_le_mul (show N-p3%N ≤ N by omega) (Nat.mul_le_mul i2 i1)
      have ex : N*powers B = N + N*B + N*(B*B) + N*(B*B*B) := by unfold powers; grind
      simp only [g]
      omega
    have one : N ≤ 2^u.w := by
      have := Nat.mul_le_mul_left N (powers_pos B)
      omega
    rw [shape, s0, ← pack_const]
    change (Packed.pack u.w g B &&& Packed.pack u.w (fun _ => N-1) B) = _
    rw [pack_and w0 bound (fun _ _ => by omega)]
    apply pack_congr
    intro i _
    rw [cubic_residue N0]
    simp only [g]
    rw [hN, Nat.and_two_pow_sub_one_eq_mod]
  · have := cubic_near (A := u.A) (B := u.B) hM hj
    rw [ok.A] at this ⊢
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (M+j) hE)
    rw [ok.A]
    push_cast at this ⊢
    exact this

theorem Comb.tree_sound {u : Comb} {τ T : Nat} (ok : u.Ok τ T) {one : Bool} (h1 : one = true → u.B = 1 ∧ 1 ≤ u.E) {d M : Nat} (hM : 0 < M)
    {f : Nat → Bool} (h : u.tree one d M f = true) : ∃ V, Holds u.w τ T u.E (2^d*u.B) M V ∧ f V = true := by
  induction d generalizing M f with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    cases one with
    | true => exact u.single_sound ok (h1 rfl).1 hM (h1 rfl).2 h
    | false => exact u.cubic_sound ok hM h
  | succ d ih =>
    change u.tree one d M (fun lo => forceNat (M + 2^d*u.B) fun M' => u.tree one d M' fun hi => forceNat (hi <<< (u.w*(2^d*u.B)) + lo) f) = true at h
    obtain ⟨lo, a, h⟩ := ih hM h
    rw [forceNat_eq] at h
    obtain ⟨hi, b, h⟩ := ih (Nat.add_pos_left hM _) h
    rw [forceNat_eq, Nat.shiftLeft_eq] at h
    refine ⟨_, ?_, h⟩
    rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    exact a.append b

end AsIf.Tgamma
