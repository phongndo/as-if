import AsIf.GPU.Convert

/-!
A fragment of SPIR-V 1.3 for the one-dimensional compute entry point.
The header, type and interface declarations and control-flow skeleton
are fixed. Decode the operands, SSA result IDs and operations separately.
Use `spirv-val` separately for module validation.
-/

namespace AsIf.GPU.SPIRV

structure Raw where
  opcode : Nat
  args : List Nat
  deriving DecidableEq

def parse : Nat → List Nat → Option (List Raw)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, w::ws => do
    let n := w / 65536
    guard (0 < n ∧ n ≤ ws.length+1)
    let rest ← parse fuel (ws.drop (n-1))
    return ⟨w % 65536, ws.take (n-1)⟩ :: rest

def records (words : List Nat) : Option (List Raw) := do
  guard (words.all (· < 2^32))
  let 0x07230203 :: 0x10300 :: 0x70000 :: 41 :: 0 :: body := words | none
  parse body.length body

/-- Logical/GLSL450 compute `main`, local size (64,1,1), input variable
2 is GlobalInvocationId. Bindings 0 and 1 of set 0 are storage buffers
containing a single runtime array at offset 0 with byte stride 4. -/
def declarations : List Raw :=
  [⟨17,[1]⟩, ⟨14,[0,1]⟩, ⟨15,[5,1,0x6e69616d,0,2]⟩, ⟨16,[1,17,64,1,1]⟩,
   ⟨71,[2,11,28]⟩, ⟨71,[3,6,4]⟩, ⟨72,[4,0,35,0]⟩, ⟨71,[4,2]⟩,
   ⟨71,[5,34,0]⟩, ⟨71,[5,33,0]⟩, ⟨71,[5,24]⟩,
   ⟨71,[6,34,0]⟩, ⟨71,[6,33,1]⟩, ⟨71,[6,25]⟩,
   ⟨19,[7]⟩, ⟨33,[8,7]⟩, ⟨20,[9]⟩, ⟨21,[10,32,0]⟩, ⟨23,[11,10,3]⟩,
   ⟨32,[12,1,11]⟩, ⟨59,[12,2,1]⟩, ⟨29,[3,10]⟩, ⟨30,[4,3]⟩,
   ⟨32,[13,12,4]⟩, ⟨32,[14,12,10]⟩, ⟨59,[13,5,12]⟩, ⟨59,[13,6,12]⟩]

inductive Bin where
  | plus | shr | band | bor | lt | gt
  deriving DecidableEq

inductive Expr where
  | literal (v : Nat)
  | global
  | x (vector : Nat)
  | length (buffer : Nat)
  | access (buffer member index : Nat)
  | binary (op : Bin) (a b : Nat)
  | select (cond yes no : Nat)
  deriving DecidableEq

inductive Op where
  | bind (id : Nat) (expr : Expr)
  | load (id ptr : Nat)
  | store (ptr value : Nat)
  | branch (cond : Nat)
  deriving DecidableEq

def constant : Raw → Option Op
  | ⟨43, [10, id, n]⟩ => some (.bind id (.literal n))
  | _ => none

def instruction : Raw → Option Op
  | ⟨61, [11, id, 2]⟩ => some (.bind id .global)
  | ⟨81, [10, id, v, 0]⟩ => some (.bind id (.x v))
  | ⟨68, [10, id, b, 0]⟩ => some (.bind id (.length b))
  | ⟨65, [14, id, b, member, i]⟩ => some (.bind id (.access b member i))
  | ⟨61, [10, id, p]⟩ => some (.load id p)
  | ⟨128, [10, id, a, b]⟩ => some (.bind id (.binary .plus a b))
  | ⟨194, [10, id, a, b]⟩ => some (.bind id (.binary .shr a b))
  | ⟨197, [10, id, a, b]⟩ => some (.bind id (.binary .bor a b))
  | ⟨199, [10, id, a, b]⟩ => some (.bind id (.binary .band a b))
  | ⟨172, [9, id, a, b]⟩ => some (.bind id (.binary .gt a b))
  | ⟨176, [9, id, a, b]⟩ => some (.bind id (.binary .lt a b))
  | ⟨169, [10, id, c, a, b]⟩ => some (.bind id (.select c a b))
  | ⟨62, [p, x]⟩ => some (.store p x)
  | _ => none

def resultId : Op → Nat
  | .bind id _ | .load id _ => id
  | _ => 0

/-- Only one selection: its false target and the jump at the end of
the true block both lead directly to the unique return. Check every
result number, including gaps occupied by block labels. -/
def decode (words : List Nat) : Option (List Op) := do
  let records ← records words
  guard (records.take declarations.length = declarations)
  let fn := records.drop declarations.length
  let constants ← (fn.take 7).mapM constant
  let ⟨54,[7,1,0,8]⟩ :: ⟨248,[22]⟩ :: pre := fn.drop 7 | none
  let setup ← (pre.take 4).mapM instruction
  let ⟨247,[27,0]⟩ :: ⟨250,[cond,28,27]⟩ :: ⟨248,[28]⟩ :: body := pre.drop 4 | none
  let work ← (body.take 13).mapM instruction
  guard (body.drop 13 = [⟨249,[27]⟩, ⟨248,[27]⟩, ⟨253,[]⟩, ⟨56,[]⟩])
  guard (constants.map resultId = List.range' 15 7)
  guard (setup.map resultId = List.range' 23 4)
  guard (work.map resultId = List.range' 29 12 ++ [0])
  return constants ++ setup ++ .branch cond :: work

inductive Value where
  | u (n : Word)
  | flag (v : Bool)
  | vector (x y z : Word)
  | ptr (buffer index : Nat)

abbrev Regs := Nat → Option Value

def set (r : Regs) (id : Nat) (v : Value) : Regs := fun j => if j = id then some v else r j

def evalBin (x y : Word) : Bin → Option Value
  | .plus => some (.u (x + y))
  | .shr => if y.toNat < 32 then some (.u (x >>> y.toNat)) else none
  | .band => some (.u (x &&& y))
  | .bor => some (.u (x ||| y))
  | .lt => some (.flag (decide (x.toNat < y.toNat)))
  | .gt => some (.flag (decide (x.toNat > y.toNat)))

def eval (d : Layout) (i : Nat) (r : Regs) : Expr → Option Value
  | .literal n => some (.u (BitVec.ofNat 32 n))
  | .global => some (.vector (BitVec.ofNat 32 i) 0 0)
  | .x id => do
    let .vector x _ _ ← r id | none
    return .u x
  | .length b => do
    let n ← match b with
      | 5 => some d.srcBytes
      | 6 => some d.dstBytes
      | _ => none
    return .u (BitVec.ofNat 32 (n / 4))
  | .access b m index => do
    guard (b = 5 ∨ b = 6)
    let .u field ← r m | none
    guard (field.toNat = 0)
    let .u j ← r index | none
    return .ptr b j.toNat
  | .binary op a b => do
    let .u x ← r a | none
    let .u y ← r b | none
    evalBin x y op
  | .select c a b => do
    let .flag p ← r c | none
    let .u x ← r a | none
    let .u y ← r b | none
    return .u (if p then x else y)

/-- Missing IDs, wrong operand types, invalid shifts, invalid pointers
and out-of-range dereferences all give `fault`. A load suspends execution
until that lane actually gets the word from shared memory. -/
def execute (d : Layout) (i : Nat) : List Op → Regs → Task
  | [], _ => .done
  | .bind id e :: rest, r =>
    match eval d i r e with
    | some x => execute d i rest (set r id x)
    | none => .fault
  | .branch c :: rest, r =>
    match r c with
    | some (.flag p) => if p then execute d i rest r else .done
    | _ => .fault
  | .load id ptr :: rest, r =>
    match r ptr with
    | some (.ptr 5 j) =>
      if 4*j + 4 ≤ d.srcBytes then
        .load (d.src + 4*j) fun x => execute d i rest (set r id (.u x))
      else .fault
    | _ => .fault
  | .store ptr value :: rest, r =>
    match r ptr, r value with
    | some (.ptr 6 j), some (.u v) =>
      if 4*j + 4 ≤ d.dstBytes then .store (d.dst + 4*j) v (execute d i rest r)
      else .fault
    | _, _ => .fault

def invoke (words : List Nat) (d : Layout) (i : Nat) : Task :=
  match decode words with
  | some ops => execute d i ops (fun _ => none)
  | none => .fault

def program : List Op :=
  [.bind 15 (.literal 0), .bind 16 (.literal 1), .bind 17 (.literal 16),
   .bind 18 (.literal 64), .bind 19 (.literal 0x7fff), .bind 20 (.literal 0x7fffffff),
   .bind 21 (.literal 0x7f800000), .bind 23 .global, .bind 24 (.x 23),
   .bind 25 (.length 5), .bind 26 (.binary .lt 24 25), .branch 26,
   .bind 29 (.access 5 15 24), .load 30 29,
   .bind 31 (.binary .shr 30 17), .bind 32 (.binary .band 31 16),
   .bind 33 (.binary .plus 30 19), .bind 34 (.binary .plus 33 32),
   .bind 35 (.binary .shr 34 17), .bind 36 (.binary .band 30 20),
   .bind 37 (.binary .gt 36 21), .bind 38 (.binary .bor 31 18),
   .bind 39 (.select 37 38 35), .bind 40 (.access 6 15 24), .store 40 39]

set_option maxRecDepth 8192 in
private theorem evaluated (d : Layout) (i : Nat) :
    execute d i program (fun _ => none) =
      let j := (BitVec.ofNat 32 i).toNat
      if decide (j < (BitVec.ofNat 32 d.count).toNat) then
        if 4*j + 4 ≤ d.srcBytes then
          .load (d.input j) (fun x =>
            if 4*j + 4 ≤ d.dstBytes then
              .store (d.output j)
                (if decide ((x &&& 0x7fffffff).toNat > 0x7f800000)
                 then (x >>> 16) ||| 64 else (x + 0x7fff + ((x >>> 16) &&& 1)) >>> 16)
                .done
            else .fault)
        else .fault
      else .done := by rfl

theorem exact_of_decode {d : Layout} (h : Valid d) {words : List Nat}
    (cert : decode words = some program) : Exact d (invoke words d) := by
  intro i hi
  have ci := Nat.lt_of_lt_of_le hi h.grid
  have cn : d.count < 2^32 := by
    have := h.fits
    have := h.offsets
    unfold Layout.count
    omega
  rw [invoke, cert]
  change execute d i program _ = _
  rw [evaluated]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ci, Nat.mod_eq_of_lt cn,
    decide_eq_true_eq, ideal]
  split
  · rename_i active
    have src : 4*i+4 ≤ d.srcBytes := by unfold Layout.count at active; omega
    have dst := Nat.le_trans src h.fits
    simp only [src, dst, ↓reduceIte, fetch]
    congr 1
    funext x
    rw [← convert_eq]
    rfl
  · rfl

end AsIf.GPU.SPIRV
