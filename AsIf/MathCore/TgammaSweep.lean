import AsIf.MathCore.TgammaLane

/-!
Sweeps over many functions at once. A node is a range of `2^(ν+1)` numbers `M` from `B0` on, and the functions on it are
`C*2^T/M` plus a polynomial of `w = (M-B0)/2^ν - 1`. All functions of a node share the packed reciprocals.
-/

namespace AsIf.Tgamma
open Packed Poly Sweep EFT.Lane
open Cell (powers powers_eq forceInts)
set_option exponentiation.threshold 3000

variable {α : Type}

/-- A function on a node: the factor of the pole, the polynomial `L` with the error `e`, the error of the computed
values in units of `2^-60`, and the exponent of the smallest midpoint. -/
structure Fn where
  C : Nat
  L : List Int
  e : Nat
  need : Nat
  low : Nat

/-- The listed inputs of a block: for some functions, by their index, the lanes. -/
abbrev Skips := List (Nat × List Nat)

/-- All functions on one block. -/
noncomputable def Lanes.fns (u : Lanes) (V lo hi E γ : Nat) (c : Int) (δ : Nat) (Fs : List Fn) : Nat → Skips → Bool :=
  List.rec (motive := fun _ => Nat → Skips → Bool) (fun _ _ => true) (fun F _ ih i S =>
    forceNat (Nat.succ i) fun i' => forceNat (Nat.mul F.C V) fun X => forceNat (Nat.mul F.C lo) fun lo => forceNat (Nat.mul F.C hi) fun hi =>
    List.rec (motive := fun _ => Bool) (u.block F.C X lo hi E γ c F.L F.e δ F.need F.low [] && ih i' [])
      (fun p S _ => cond (Nat.beq p.1 i) (u.block F.C X lo hi E γ c F.L F.e δ F.need F.low p.2 && ih i' S)
        (u.block F.C X lo hi E γ c F.L F.e δ F.need F.low [] && ih i' (p::S))) S) Fs

/-- The blocks `i, ..., i+m-1` of the node. For functions without a pole there are no reciprocals. `one` computes the reciprocals
one by one. `R` is the number of blocks of reciprocals in a block of lanes. -/
noncomputable def Lanes.node (u : Lanes) (cb : Comb) (pole one : Bool) (R B0 γ δ : Nat) (Fs : List Fn) (m : Nat) :
    Nat → List Skips → Bool :=
  Nat.rec (motive := fun _ => Nat → List Skips → Bool) (fun _ _ => true) (fun _ ih i S =>
    forceNat (B0+i*2^u.k) fun M => diff i (2^γ) fun c => forceNat (Nat.succ i) fun i' =>
    cond pole (Nat.blt 0 M && Nat.beq (2^Nat.log2 R*cb.B) (2^u.k) && cb.tree one (Nat.log2 R) M fun V => forceNat (cb.A/(M+2^u.k)) fun lo => forceNat (Nat.succ (cb.A/M)) fun hi =>
        u.fns V lo hi cb.E γ c δ Fs 0 (S.headD []) && ih i' S.tail)
      (u.fns 0 0 0 0 γ c δ Fs 0 (S.headD []) && ih i' S.tail)) m

/-- `S` lists every function at most once and in order, so that `fns` looks at each entry. The proofs do not need it. -/
theorem Lanes.fns_sound {u : Lanes} {V lo hi E γ : Nat} {c : Int} {δ : Nat} {Fs : List Fn} {i : Nat} {S : Skips}
    (h : u.fns V lo hi E γ c δ Fs i S = true) {q : Nat} {F : Fn} (hq : Fs[q]? = some F) :
    ∃ l, (l = [] ∨ (i+q, l) ∈ S) ∧ u.block F.C (F.C*V) (F.C*lo) (F.C*hi) E γ c F.L F.e δ F.need F.low l = true := by
  induction Fs generalizing i S q with
  | nil => simp at hq
  | cons G Fs ih =>
    have later {S' : Skips} (sub : ∀ x ∈ S', x ∈ S) (h' : u.fns V lo hi E γ c δ Fs (i+1) S' = true) {q : Nat} (hq : Fs[q]? = some F) :
        ∃ l, (l = [] ∨ (i+(q+1), l) ∈ S) ∧ u.block F.C (F.C*V) (F.C*lo) (F.C*hi) E γ c F.L F.e δ F.need F.low l = true := by
      obtain ⟨l, m, b⟩ := ih h' hq
      refine ⟨l, m.imp id fun m => ?_, b⟩
      have := sub _ m
      rwa [show i+1+q = i+(q+1) by omega] at this
    cases S with
    | nil =>
      change forceNat (i+1) (fun i' => forceNat (G.C*V) fun X => forceNat (G.C*lo) fun lo => forceNat (G.C*hi) fun hi =>
        u.block G.C X lo hi E γ c G.L G.e δ G.need G.low [] && u.fns V _ _ E γ c δ Fs i' []) = true at h
      simp only [forceNat_eq, Bool.and_eq_true] at h
      cases q with
      | zero => obtain rfl : G = F := by simpa using hq
                exact ⟨[], .inl rfl, h.1⟩
      | succ q => exact later (fun _ h => h) h.2 (by simpa using hq)
    | cons p S =>
      change forceNat (i+1) (fun i' => forceNat (G.C*V) fun X => forceNat (G.C*lo) fun lo' => forceNat (G.C*hi) fun hi' =>
        cond (Nat.beq p.1 i) (u.block G.C X lo' hi' E γ c G.L G.e δ G.need G.low p.2 && u.fns V lo hi E γ c δ Fs i' S)
          (u.block G.C X lo' hi' E γ c G.L G.e δ G.need G.low [] && u.fns V lo hi E γ c δ Fs i' (p::S))) = true at h
      simp only [forceNat_eq] at h
      cases b : Nat.beq p.1 i with
      | true =>
        rw [b, Bool.cond_true, Bool.and_eq_true] at h
        cases q with
        | zero =>
          obtain rfl : G = F := by simpa using hq
          refine ⟨p.2, .inr ?_, h.1⟩
          rw [Nat.add_zero, ← Nat.beq_eq.mp b]
          exact List.mem_cons_self
        | succ q => exact later (fun _ h => List.mem_cons_of_mem _ h) h.2 (by simpa using hq)
      | false =>
        rw [b, Bool.cond_false, Bool.and_eq_true] at h
        cases q with
        | zero => obtain rfl : G = F := by simpa using hq
                  exact ⟨[], .inl rfl, h.1⟩
        | succ q => exact later (fun _ h => h) h.2 (by simpa using hq)

/-- What the blocks of a node prove. -/
theorem Lanes.node_sound {u : Lanes} {cb : Comb} {pole one : Bool} {R B0 γ δ τ T : Nat} {Fs : List Fn}
    (ok : pole = true → cb.Ok τ T ∧ (one = true → cb.B = 1 ∧ 1 ≤ cb.E) ∧ R*cb.B = 2^u.k) {m i : Nat} {S : List Skips}
    (h : u.node cb pole one R B0 γ δ Fs m i S = true) {a : Nat} (ha : a < m) {q : Nat} {F : Fn} (hq : Fs[q]? = some F) :
    ∃ l V lo hi E, (l = [] ∨ (q, l) ∈ S.getD a []) ∧
      u.block F.C (F.C*V) (F.C*lo) (F.C*hi) E γ ((i+a : Nat) - (2^γ : Nat)) F.L F.e δ F.need F.low l = true ∧
      cond pole (0 < B0+(i+a)*2^u.k ∧ Holds cb.w τ T E (2^u.k) (B0+(i+a)*2^u.k) V ∧ lo = 2^T/(B0+(i+a)*2^u.k+2^u.k) ∧ hi = 2^T/(B0+(i+a)*2^u.k)+1)
        (lo = 0 ∧ hi = 0) := by
  induction m generalizing i S a with
  | zero => omega
  | succ m ih =>
    have here {V lo hi E : Nat} (h : u.fns V lo hi E γ ((i:Int) - (2^γ : Nat)) δ Fs 0 (S.headD []) = true)
        (p : cond pole (0 < B0+i*2^u.k ∧ Holds cb.w τ T E (2^u.k) (B0+i*2^u.k) V ∧ lo = 2^T/(B0+i*2^u.k+2^u.k) ∧ hi = 2^T/(B0+i*2^u.k)+1)
          (lo = 0 ∧ hi = 0)) (more : u.node cb pole one R B0 γ δ Fs m (i+1) S.tail = true) :
        ∃ l V lo hi E, (l = [] ∨ (q, l) ∈ S.getD a []) ∧
          u.block F.C (F.C*V) (F.C*lo) (F.C*hi) E γ ((i+a : Nat) - (2^γ : Nat)) F.L F.e δ F.need F.low l = true ∧
          cond pole (0 < B0+(i+a)*2^u.k ∧ Holds cb.w τ T E (2^u.k) (B0+(i+a)*2^u.k) V ∧ lo = 2^T/(B0+(i+a)*2^u.k+2^u.k) ∧ hi = 2^T/(B0+(i+a)*2^u.k)+1)
            (lo = 0 ∧ hi = 0) := by
      cases a with
      | zero =>
        obtain ⟨l, m, b⟩ := u.fns_sound h hq
        refine ⟨l, V, lo, hi, E, ?_, b, p⟩
        cases S <;> simpa using m
      | succ a =>
        have := ih more (show a < m by omega)
        rw [show i+1+a = i+(a+1) by omega] at this
        cases S <;> simpa using this
    cases pole with
    | false =>
      change forceNat (B0+i*2^u.k) (fun M => diff i (2^γ) fun c => forceNat (i+1) fun i' =>
        u.fns 0 0 0 0 γ c δ Fs 0 (S.headD []) && u.node cb false one R B0 γ δ Fs m i' S.tail) = true at h
      simp only [forceNat_eq, diff_eq, Bool.and_eq_true] at h
      exact here h.1 ⟨rfl, rfl⟩ h.2
    | true =>
      obtain ⟨cok, c1, -⟩ := ok rfl
      change forceNat (B0+i*2^u.k) (fun M => diff i (2^γ) fun c => forceNat (i+1) fun i' =>
        Nat.blt 0 M && Nat.beq (2^Nat.log2 R*cb.B) (2^u.k) && cb.tree one (Nat.log2 R) M fun V => forceNat (cb.A/(M+2^u.k)) fun lo => forceNat (cb.A/M+1) fun hi =>
        u.fns V lo hi cb.E γ c δ Fs 0 (S.headD []) && u.node cb true one R B0 γ δ Fs m i' S.tail) = true at h
      simp only [forceNat_eq, diff_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
      obtain ⟨⟨M0, size⟩, h⟩ := h
      obtain ⟨V, hV, h⟩ := cb.tree_sound cok c1 M0 h
      rw [size] at hV
      rw [Bool.and_eq_true, cok.A] at h
      exact here h.1 ⟨M0, hV, rfl, rfl⟩ h.2

/-! ### The records -/

/-- Supplies the lanes: `2^k` of them, `n` powers, `w` bits, for the midpoints `odd*2^t` and reciprocals modulo `2^τ`. -/
noncomputable def mkLanes (w k n τ t : Nat) (f : Lanes → Bool) : Bool := powers w n k fun S =>
  List.rec (motive := fun _ => Bool) false (fun s0 P _ => forceNat ((2^(t+1)-1)*s0) fun mask => forceNat (2^(t+1)*s0) fun top =>
    f ⟨w, k, n, τ, s0, P, ⟨t, mask, top⟩⟩) S

theorem mkLanes_sound {w k n τ t : Nat} {f : Lanes → Bool} (h : mkLanes w k n τ t f = true) :
    ∃ u : Lanes, u.Ok ∧ u.w = w ∧ u.k = k ∧ u.n = n ∧ u.τ = τ ∧ f u = true := by
  rw [mkLanes, powers_eq] at h
  cases n with
  | zero => exact Bool.noConfusion h
  | succ n =>
    simp only [Cell.spec, forceNat_eq] at h
    exact ⟨_, ⟨Nat.succ_pos n, rfl, rfl⟩, rfl, rfl, rfl, rfl, h⟩

/-- Supplies the reciprocals `2^T/M`, in blocks of `2^κ`, off by at most `E`. -/
noncomputable def mkComb (w τ T κ E : Nat) (f : Comb → Bool) : Bool := forceMoments (moments w κ) fun s =>
  forceNat (2^τ) fun N => forceNat (2^T) fun A => forceNat (2^κ) fun B => forceNat (2^(w*B)) fun R =>
  forceNat ((N-1)*s.s0) fun mask => Nat.blt (N*Sweep.powers B) (2^w) && f ⟨w, N, A, B, E, R, mask, s⟩

theorem mkComb_sound {w τ T κ E : Nat} {f : Comb → Bool} (h : mkComb w τ T κ E f = true) :
    ∃ cb : Comb, cb.Ok τ T ∧ cb.w = w ∧ cb.B = 2^κ ∧ cb.E = E ∧ f cb = true := by
  simp only [mkComb, forceMoments_eq, forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨_, ⟨rfl, rfl, rfl, rfl, moments_of w κ, h.1⟩, rfl, rfl, rfl, h.2⟩

end AsIf.Tgamma
