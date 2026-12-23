import AsIf.MathCore.AsinCell
import AsIf.MathCore.Cut

/-!
Integer polynomials for the error function and its relatives. `below` compares two of them on
`[-1, 1]`, `erfList` holds the Maclaurin series, and `Band` keeps a polynomial away from the
rounding midpoints. The real numbers behind them are in `real/AsIfReal/ErfTools.lean`.
-/

namespace AsIf.Erf
open Packed Poly Sweep EFT.Lane MathCore
open Cell (moveI moveI_eq forceInts forceInts_eq)
open Arc (lineFrom low low_eq loss cutList cut_near)
set_option exponentiation.threshold 6000

variable {α : Type}

/-! ### Polynomials on `[-1, 1]` -/

/-- The sum of the absolute coefficients. -/
def total : List Int → Nat
  | [] => 0
  | a::l => a.natAbs + total l

noncomputable def totalN : List Int → Nat → (Nat → α) → α
  | [], s, f => f s
  | a::l, s, f => forceNat (a.natAbs + s) fun s => totalN l s f

theorem totalN_eq (l : List Int) (s : Nat) (f : Nat → α) : totalN l s f = f (total l + s) := by
  induction l generalizing s with
  | nil => simp [totalN, total]
  | cons a l ih => simp only [totalN, forceNat_eq, ih, total]; congr 1; omega

/-- Every coefficient divided by `M` and rounded down. -/
def floorAll (M : Nat) : List Int → List Int
  | [] => []
  | a::l => a/(M:Int) :: floorAll M l

noncomputable def floorI (M : Nat) : List Int → (List Int → α) → α
  | [], f => f []
  | a::l, f => forceInt (a/(M:Int)) fun a => floorI M l fun l => f (a::l)

theorem floorI_eq (M : Nat) (l : List Int) (f : List Int → α) : floorI M l f = f (floorAll M l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [floorI, forceInt_eq, ih, floorAll]

/-- The coefficients of `p((x+c)/2^g)`, rounded down. -/
def zoom (g : Nat) (c : Int) (l : List Int) : List Int :=
  floorAll (2^(g*(l.length-1))) (move c (lineFrom g (l.length-1) l))

noncomputable def zoomI (g : Nat) (c : Int) (l : List Int) (f : List Int → α) : α :=
  forceNat (l.length-1) fun n => forceNat (2^(g*n)) fun M =>
  moveI c (lineFrom g n l) fun p => floorI M p f

theorem zoomI_eq (g : Nat) (c : Int) (l : List Int) (f : List Int → α) :
    zoomI g c l f = f (zoom g c l) := by
  simp only [zoomI, forceNat_eq, moveI_eq, floorI_eq, zoom]

/-- The coefficients of `p(x/2^g)`, rounded down, from the power `i` on. -/
def fall (g : Nat) : Nat → List Int → List Int
  | _, [] => []
  | i, a::l => a/((2^(g*i) : Nat) : Int) :: fall g (i+1) l

/-- Subtract `c` from the constant term. -/
def lower (c : Nat) : List Int → List Int
  | [] => [-(c:Int)]
  | a::l => (a - c)::l

def sub : List Int → List Int → List Int
  | [], l => l.map fun a => -a
  | l, [] => l
  | a::l, b::r => (a-b)::sub l r

/-- The constant term of `b` outweighs its other terms and all of `p`. -/
noncomputable def plain (b p : List Int) : Bool :=
  match b with
  | [] => false
  | a::r => totalN r 0 fun s => totalN p s fun s => decide ((s:Int) ≤ a)

/-- `|p| ≤ b` on `[-1, 1]`, after at most `n` bisections. -/
noncomputable def below : Nat → List Int → List Int → Bool
  | 0, b, p => plain b p
  | n+1, b, p => plain b p || (forceNat (b.length + p.length) fun c =>
      (zoomI 1 1 b fun b => zoomI 1 1 p fun p => forceInts (lower c b) fun b => below n b p) &&
      (zoomI 1 (-1) b fun b => zoomI 1 (-1) p fun p => forceInts (lower c b) fun b => below n b p))

/-! ### The Maclaurin series -/

/-- `2/√π` in units of `2^-98`. -/
def kappa : Nat := 357597632113414018393641866235

/-- The coefficients of `Σ 2/√π*(-1)^k*4^(2k+1)*w^k/(k!*(2k+1))` from `k` on, in units of `2^-128`.
`d` is `k!`. -/
def series : Nat → Nat → Nat → List Int
  | 0, _, _ => []
  | n+1, k, d => cond (Nat.beq (k%2) 0) ((kappa*2^(32+4*k)/(d*(2*k+1)) : Nat) : Int)
      (-((kappa*2^(32+4*k)/(d*(2*k+1)) : Nat) : Int)) :: series n (k+1) (d*(k+1))

/-- `erf (4*v)` is nearly `v*p(v^2)` for `0 ≤ v ≤ 1`. -/
def erfList : List Int := series 90 0 1

/-- The coefficients of `x*p(x^2)`. -/
def odd : List Int → List Int
  | [] => []
  | a::l => 0::a::odd l

/-! ### The polynomials of the C code -/

/-- A table of pairs. -/
def pairs : List W → List W → List DF
  | h::a, l::b => ⟨h, l⟩ :: pairs a b
  | _, _ => []

/-- The values of the pairs in units of `2^-149`. -/
def ints : List DF → List Int
  | [] => []
  | c::l => (val c.hi + val c.lo) :: ints l

/-- `erf x = x*p(x^2)` below 1/2. -/
def headT : List DF := pairs ASIF_ERF0_HI ASIF_ERF0_LO

/-- `erf ((2*s+3)/4 + u) = p(u)` for `|u| ≤ 1/4`. -/
def segT (s : Nat) : List DF := pairs (ASIF_ERF_SEG_HI.getD s []) (ASIF_ERF_SEG_LO.getD s [])

/-- Horner's scheme. `f` multiplies by the argument. -/
def horner (f : DF → DF) : List DF → DF
  | [] => ⟨0#32, 0#32⟩
  | [c] => c
  | c::d::l => asif_df_add c (f (horner f (d::l)))

/-- `horner`, evaluated once per word. -/
noncomputable def hornerF (f : DF → (DF → α) → α) : List DF → (DF → α) → α
  | [], k => k ⟨0#32, 0#32⟩
  | [c], k => k c
  | c::d::l, k => hornerF f (d::l) fun p => f p fun p => Alg.dfAddF c p k

theorem hornerF_eq {f : DF → (DF → α) → α} {g : DF → DF} (h : ∀ p k, f p k = k (g p)) :
    (l : List DF) → (k : DF → α) → hornerF f l k = k (horner g l)
  | [], _ => rfl
  | [_], _ => rfl
  | c::d::l, k => by simp only [hornerF, hornerF_eq h (d::l), h, Alg.dfAddF_eq, horner]

/-- A normalized pair of finite words. -/
def wordsOk (c : DF) : Bool := decide (finite c.hi) && decide (finite c.lo) &&
  decide (2^24*(val c.lo).natAbs ≤ (val c.hi).natAbs)

/-- Whether no step of Horner's scheme leaves the range, a bound for the result and its error. `Q` bounds
the argument, and `m*2^-48` is the relative error of a product. -/
def reach (Q m : Rat) : List DF → Bool × Rat × Rat
  | [] => (true, 0, 0)
  | [c] => (wordsOk c, ((val c.hi).natAbs : Rat)/2^149, 0)
  | c::d::l =>
    let r := reach Q m (d::l)
    (r.1 && wordsOk c && decide (1/2^60 ≤ r.2.1*Q) && decide (r.2.1*Q ≤ 2^60) &&
        decide (((val c.hi).natAbs : Rat)/2^149 + r.2.1*Q*(1+1/2^19) ≤ 2^60),
      (((val c.hi).natAbs : Rat)/2^149 + r.2.1*Q*(1+1/2^19))*(1+1/2^19),
      r.2.2*(Q*(1+1/2^20)) + (m*(r.2.1*Q) + (3+1/2^6)*(((val c.hi).natAbs : Rat)/2^149 + r.2.1*Q*(1+1/2^19)))/2^48)

/-- The distance between `p(x^2)`, for the table `T`, and `erf x / x`, for `4*x^2 = (w+1)/2`, in units of `2^-130`. -/
noncomputable def headFit (T : List DF) (δ : Nat) : Bool :=
  forceInts erfList fun M => forceInts (fall 6 0 M) fun a => forceInts (ints T) fun c =>
  forceInts (fall 2 0 c) fun c => floorI (2^19) c fun c => forceInts (sub a c) fun p =>
  zoomI 1 1 p fun p => below 12 [(δ:Int)] p

/-- The distance between the polynomial `T` and the error function, for `4*u = w`, in units of `2^-128`. -/
noncomputable def segFit (T : List DF) (s δ : Nat) : Bool :=
  forceInts erfList fun M => zoomI 4 (2*s+3 : Nat) (odd M) fun z => forceInts (z.take 40) fun a =>
  totalN (z.drop 40) 0 fun r => forceInts (ints T) fun c => forceInts (fall 2 0 c) fun c =>
  floorI (2^21) c fun c => forceInts (sub a c) fun p => Nat.ble r δ && below 12 [((δ-r:Nat):Int)] p

/-- The tables of the C code. -/
noncomputable def headOk (δ : Nat) : Bool := headFit headT δ
noncomputable def segOk (s δ : Nat) : Bool := segFit (segT s) s δ

/-! ### Bands: a polynomial at consecutive integers -/

/-- The numbers `lo, ..., lo+n-1`, in blocks of `2^k`. The kernel tests a polynomial with `deg`
coefficients in units of `2^-e`, which differs by at most `c` such units. The midpoints are the odd
multiples of `2^-h`, and the distance is at least `D` units. -/
structure Band where
  lo : Nat
  n : Nat
  h : Nat
  k : Nat
  deg : Nat
  e : Nat
  c : Nat
  D : Nat
  skip : List Nat

/-- The shape of the lanes. -/
abbrev Band.t (u : Band) : Nat := 3*u.k + 26
abbrev Band.w (u : Band) : Nat := 6*u.k + 28

def Band.blocks (u : Band) : Nat := (u.n + 2^u.k - 1)/2^u.k

/-- The listed numbers, counted from `lo`. -/
def shift (a : Nat) : List Nat → List Nat
  | [] => []
  | x::l => (x-a)::shift a l

/-- `L` is the polynomial of `m-o` in units of `2^-U`. -/
noncomputable def Band.clear (L : List Int) (U : Nat) (o : Int) (u : Band) : Bool :=
  Nat.ble u.e U && Nat.ble (u.h+u.t) u.e && u.skip.all (Nat.ble u.lo ·) &&
  moveI ((u.lo:Int)-o) L fun p => forceNat (2^(U-u.e)) fun M =>
  forceNat (loss M (u.blocks*2^u.k) u.deg p) fun R => Nat.ble R (u.c*M) &&
  low M u.deg p fun q => forceList (shift u.lo u.skip) fun l => forceMoments (moments u.w u.k) fun s =>
  sweep s u.w u.k (u.e-u.h-u.t) u.t (u.D+u.c) u.blocks q l

theorem mem_shift {a : Nat} {l : List Nat} (h : ∀ x ∈ l, a ≤ x) {i : Nat} (m : i ∈ shift a l) :
    a + i ∈ l := by
  induction l with
  | nil => simp [shift] at m
  | cons x l ih =>
    rcases List.mem_cons.mp m with rfl | m
    · have := h x List.mem_cons_self
      rw [show a + (x-a) = x by omega]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) m)

theorem Band.clear_sound {L : List Int} {U : Nat} {o : Int} {u : Band} (h : u.clear L U o = true) {m : Nat}
    (lo : u.lo ≤ m) (hi : m < u.lo + u.n) (hs : m ∉ u.skip) {z : Int} (hz : z % 2 = 1) :
    u.D*2^(U-u.e) ≤ (eval L (m-o) - z*2^(U-u.h)).natAbs := by
  simp only [Band.clear, moveI_eq, forceNat_eq, low_eq, forceList_eq, forceMoments_eq, Bool.and_eq_true,
    Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨e1, e2⟩, above⟩, r, h⟩ := h
  have block : m - u.lo < u.blocks*2^u.k := by
    have := Nat.lt_div_mul_add (a := u.n + 2^u.k - 1) (Nat.pow_pos (n := u.k) (show 0 < 2 by decide))
    unfold Band.blocks
    omega
  have M0 : 0 < 2^(U-u.e) := Nat.pow_pos (by decide)
  have near := Nat.le_trans (cut_near M0 u.deg (move ((u.lo:Int)-o) L) (Nat.le_of_lt block)) r
  have far := sweep_sound (moments_of u.w u.k) h block
    (fun c => hs (by have := mem_shift above c; rwa [show u.lo + (m-u.lo) = m by omega] at this)) hz
  rw [show u.e-u.h-u.t+u.t = u.e-u.h by omega] at far
  have at' : eval (move ((u.lo:Int)-o) L) ((m-u.lo : Nat) : Int) = eval L (m-o) := by
    rw [eval_move]; congr 1; omega
  rw [at'] at near
  have s1 : (2:Int)^(U-u.h) = ((2^(U-u.e) : Nat) : Int)*2^(u.e-u.h) := by
    push_cast; rw [← Int.pow_add]; congr 1; omega
  rw [s1]
  generalize eval (cutList (2^(U-u.e)) u.deg (move ((u.lo:Int)-o) L)) ((m-u.lo : Nat) : Int) = q at *
  generalize eval L (m-o) = P at *
  generalize 2^(U-u.e) = M at *
  generalize (2:Int)^(u.e-u.h) = H at *
  have f2 := Nat.mul_le_mul_left M far
  rw [show M * (q - z*H).natAbs = (M*(q - z*H) : Int).natAbs by
    rw [Int.natAbs_mul, Int.natAbs_natCast]] at f2
  have e3 : (M:Int)*(q - z*H) = M*q - z*(M*H) := by grind
  have e4 : M*(u.D+u.c) = u.D*M + u.c*M := by grind
  rw [e3, e4] at f2
  generalize z*((M:Int)*H) = Y at *
  generalize (M:Int)*q = Z at *
  generalize u.D*M = A at *
  generalize u.c*M = B at *
  omega

/-- Inputs `m/2^g`, for `m` in a band, whose polynomial lies between `2^-j` and `2^(1-j)`. -/
structure Piece where
  g : Nat
  j : Nat
  band : Band

/-- The first and the last number of a band. -/
abbrev Band.last (u : Band) : Nat := u.lo + u.n - 1

/-- The value `a` is between `2^-j` and `2^(1-j)`, up to a relative `2^-28`. -/
def between (U j : Nat) (a : Int) : Bool :=
  decide ((2^28-1)*((2^(U-j-28) : Nat) : Int) ≤ a) && decide (a ≤ (2^28+1)*((2^(U-j-27) : Nat) : Int))

/-- The polynomial `L` of `m-o`, in units of `2^-U`, stays away from the midpoints, and its errors take less
than `need*2^-(60+g)`. The function is `2^E` times the polynomial. Subnormal results have fewer midpoints. -/
noncomputable def Piece.ok (L : List Int) (U : Nat) (o E : Int) (need : Nat) (u : Piece) : Bool :=
  Nat.beq (u.band.h + (-126-(E-u.j)).toNat) (24+u.j) && Nat.ble (u.j+28) U && Nat.blt 0 u.band.n &&
  Nat.blt (need*2^u.band.e) (u.band.D*2^(60+u.g)) && Nat.ble (need*2^(u.j+28)) (2^(60+u.g)) &&
  (Arc.evalI L ((u.band.lo:Int)-o) fun a => between U u.j a) &&
  (Arc.evalI L ((u.band.last:Int)-o) fun a => between U u.j a) && u.band.clear L U o

/-- The pieces are adjacent, from `a` up to `z`. -/
def chain (z : Nat) : List Piece → Nat → Bool
  | [], a => Nat.beq a z
  | u::l, a => Nat.beq u.band.lo a && chain z l (a+u.band.n)

theorem chain_spec {l : List Piece} {a z m : Nat} (h : chain z l a = true) (lo : a ≤ m) (hi : m < z) :
    ∃ u ∈ l, u.band.lo ≤ m ∧ m < u.band.lo+u.band.n := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons u l ih =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < a+u.band.n
    · exact ⟨u, List.mem_cons_self, by omega, by omega⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

/-- `S*2^-T` with the error `R*2^-T` lies between the midpoints next to the word `y`. -/
def inside (T : Nat) (S R : Int) (y : Nat) : Bool :=
  Nat.blt 0 y && Nat.blt y 0x7f800000 && Nat.ble 150 T &&
  decide (((MathCore.mid (y-1)*2^(T-150) : Nat) : Int) + R < S) && decide (S + R < ((MathCore.mid y*2^(T-150) : Nat) : Int))

end AsIf.Erf
