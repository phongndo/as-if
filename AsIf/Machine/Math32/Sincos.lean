import AsIf.Machine.Link32
import AsIf.Machine.Math64.HeapCalls
import AsIf.MathCore.Source

/-!
The contract of `as_if_sincosf_cr(x, out_s, out_c)`. It is the only function of the binary32 library
that gives its results in memory, so its contract is about a heap, as in `Math64/LimbCalls.lean`.

Both addresses have to be 4 bytes that can be written. They may be equal or overlap: the function
stores the sine first and then the cosine. If they do not overlap, `Sincos.words` says that the
sine is at `out_s` and the cosine at `out_c`. A word in memory is that of the source definition, or
both are a NaN. Nothing else of the heap changes.
-/

namespace AsIf.Machine

open AsIf.Math64 AsIf.MathCore Sym

namespace Sincos

def pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [_, s, c] => h.Array 4 s.toNat 1 true ∧ h.Array 4 c.toNat 1 true
  | _ => False

def post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [x, s, c] => vs = [] ∧ ∃ a b : W,
      Tag.s.Same (up a) (up (as_if_sincosf_cr (lo x)).1) ∧
      Tag.s.Same (up b) (up (as_if_sincosf_cr (lo x)).2) ∧
      h' = (h.fill 4 s.toNat [up a]).fill 4 c.toNat [up b]
  | _ => False

def callee (c : Call) : HCallee := ⟨{ c with heap := true }, pre, post⟩

variable {h h' : Heap} {x s c : W64} {vs : List W64}

/-- A store of 4 bytes makes an array of one element. -/
theorem store_one {p : Nat} (v : W64) : h.store p 4 v.toNat = h.fill 4 p [up (lo v)] := by
  have e := Heap.store_fill (h := h) (k := 4) (p := p) (l := h.words 4 p 1) (i := 0)
    (by rw [Heap.words_length]; decide) v
  rw [Heap.fill_words (by decide)] at e
  refine Eq.trans e (Heap.ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  change cond (h.wr x && span p (4*1) x) (Heap.byteAt 4 [v] (x-p)) (h.mem x) =
    cond (h.wr x && span p (4*1) x) (Heap.byteAt 4 [up (lo v)] (x-p)) (h.mem x)
  cases i : span p (4*1) x with
  | false => rw [Bool.and_false]; rfl
  | true =>
    have lt : x - p < 4 := by rw [span_iff] at i; omega
    refine congrArg (cond _ · _) ?_
    unfold Heap.byteAt
    rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, List.getD_cons_zero, List.getD_cons_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, toNat_up, show (lo v).toNat = v.toNat % 2^32 from
      BitVec.toNat_setWidth 32 v]
    generalize x - p = j at lt
    match j, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ => omega

theorem writable {p : Nat} (a : h.Array 4 p 1 true) : allowed h.wr p 4 = true :=
  allowed_iff_range.2 ⟨a.room, fun x le lt => a.ok x (span_iff.2 (by omega))⟩

/-- The heap after the two stores of the code. A stored word is the result, or both are a NaN. -/
theorem stored {a b : W64} (hs : Tag.s.Same a (up (as_if_sinf_cr (lo x))))
    (hc : Tag.s.Same b (up (as_if_cosf_cr (lo x)))) :
    post [x, s, c] h [] ((h.store s.toNat 4 a.toNat).store c.toNat 4 b.toNat) := by
  refine ⟨rfl, lo a, lo b, ?_, ?_, by rw [store_one, store_one]⟩
  · unfold as_if_sincosf_cr Tag.Same at *
    rw [lo_up]; exact hs
  · unfold as_if_sincosf_cr Tag.Same at *
    rw [lo_up]; exact hc

/-- What a caller finds at two addresses that do not overlap. -/
theorem words (p : pre [x, s, c] h) (q : post [x, s, c] h vs h')
    (o : Apart s.toNat 4 c.toNat 4) : ∃ a b : W,
      Tag.s.Same (up a) (up (as_if_sincosf_cr (lo x)).1) ∧
      Tag.s.Same (up b) (up (as_if_sincosf_cr (lo x)).2) ∧
      h'.words 4 s.toNat 1 = [up a] ∧ h'.words 4 c.toNat 1 = [up b] := by
  obtain ⟨-, a, b, ha, hb, rfl⟩ := q
  have small : ∀ d : W, ∀ y ∈ [up d], y.toNat < 256^4 := fun d y m => by
    rw [List.mem_singleton.1 m, toNat_up]; exact d.isLt
  refine ⟨a, b, ha, hb, ?_, Heap.words_fill (l := [up b]) p.2.fill (small b)⟩
  rw [Heap.words_fill_apart (l := [up b]) o]
  exact Heap.words_fill (l := [up a]) p.1 (small a)

end Sincos

/-- The function at `d.call.id` of the binary32 image for x86-64 has the contract `d`. -/
def X64.HFn32 (E : Env) (Ab : State → Prop) (d : HCallee) : Prop :=
  Transforms abi [text32, rodata32] E Ab (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post

/-- The same for the image for AArch64. -/
def A64.HFn32 (E : Env) (Ab : State → Prop) (d : HCallee) : Prop :=
  Transforms abi [text32, rodata32] E Ab (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post

end AsIf.Machine
