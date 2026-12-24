import AsIf.GPU.PTX64.Machine

/-!
Executes the functions of `tests/isa/ptx_forms.py` with the parser and the machine of `AsIf/GPU/PTX64`,
and writes the words that they return. A GPU has to give the same words.

    lake env lean --run tests/isa/PtxForms.lean forms.list expected.bin

`next` is one choice of each step of `AsIf.GPU.PTX64.Step`: the memory of a call is at a fixed address
for each depth, and the registers and the bytes that PTX leaves open are noise.
-/

open AsIf.GPU.PTX64 AsIf.Machine AsIf.Math64

namespace PtxForms

def noise (n : Nat) : W64 := BitVec.ofNat 64 ((n + 77) * 0x9e3779b97f4a7c15 + 0xbadbadbad)

/-- Where the memory of a call at the depth `n` starts. -/
def place (n : Nat) : Nat := 2^40 + 4096 * n

/-- The state at the start of `f`, with the arguments `args` in its first registers. -/
def enter (W : World) (f : Func) (s : State) (d : Nat) (args : Nat → W64) : State :=
  { s with
    reg := fun r =>
      if r < 64 then args r else if r = localEnd then BitVec.ofNat 64 (d + f.size) else
      match f.tables[r - 65]? with
      | some n => if 65 < r then W.addr n else noise r
      | none => noise r
    mem := fun a => cond (inside d f.size a) ((noise a).setWidth 8) (s.mem a)
    rd := fun a => s.rd a || inside d f.size a
    wr := fun a => s.wr a || inside d f.size a
    tick := s.tick + 1 }

def tick (s : State) : State := AsIf.GPU.PTX64.State.next s

def next (W : World) (t : Thread) : Except String Thread :=
  let f := t.f
  let s := t.s
  match f.code[t.pos]? with
  | some (.op ms) => match execAll (W.env f) ms s with
    | some u => .ok { t with pos := t.pos + 1, s := tick u }
    | none => .error s!"fault at {t.pos}"
  | some (.label _) => .ok { t with pos := t.pos + 1, s := tick s }
  | some (.jump l) => .ok { t with pos := l, s := tick s }
  | some (.branch neg p l) =>
    .ok { t with pos := cond ((s.reg p == 0#64) == neg) l (t.pos + 1), s := tick s }
  | some (.call n sizes res) => match W.find n with
    | none => .error s!"no function for the call at {t.pos}"
    | some g => if g.params = sizes ∧ g.res = res then
        let d := place (t.up.length + 1)
        .ok ⟨g, 0, enter W g s d fun i => s.reg (outSlot 0 (4*i)), ⟨f, t.pos, s, d⟩ :: t.up, none⟩
      else .error s!"other parameters in the call at {t.pos}"
  | some .ret => match t.up with
    | [] => .error "no caller"
    | c :: up => .ok ⟨c.f, c.pos + 1, { s with
        reg := fun r => match (List.range 8).find? fun i => r = gotSlot (4*i) with
          | some i => s.reg (retSlot (4*i))
          | none => if r = carryFlag then noise 1 else c.s.reg r
        rd := fun a => s.rd a && !inside c.start f.size a
        wr := fun a => s.wr a && !inside c.start f.size a
        tick := s.tick + 1 }, up, none⟩
  | some .exit | some .trap => .error "exit"
  | some (.bad l) => .error s!"unknown statement {l}"
  | none => .error s!"no statement {t.pos}"

def run (W : World) : Nat → Thread → Except String State
  | 0, _ => .error "no fuel left"
  | n+1, t => match t.up, t.f.code[t.pos]? with
    | [], some .ret => .ok t.s
    | _, _ => match next W t with
      | .ok u => run W n u
      | .error e => .error e

/-- The function `f` for the arguments `args`, 8 bytes each. -/
def call (W : World) (f : Func) (args : List W64) : Except String State :=
  let byte (a : Nat) : Byte := match W.tables.find? fun t => inside (W.addr t.name).toNat t.size a with
    | some t => BitVec.ofNat 8 (t.data / 256^(a - (W.addr t.name).toNat))
    | none => (noise a).setWidth 8
  let s : State := ⟨noise, byte, fun a => W.tables.any fun t => inside (W.addr t.name).toNat t.size a,
    fun _ => false, 0#64, 0#64, 0, fun _ => none⟩
  run W 1000000 ⟨f, 0, enter W f s (place 0) fun r =>
    if r % 2 = 0 then args.getD (r/8) (noise r) else noise r, [], none⟩

def world (lib : List Func) (tables : List Table) : World where
  lib := lib
  tables := tables
  addr := fun n => BitVec.ofNat 64 (2^33 + 2^20 * ((tables.findIdx? fun t => t.name == n).getD 999))
  nan1 := fun _ _ _ => 0x7ff80000ffc00000#64
  nan2 := fun _ _ _ _ => 0x7ff80000ffc00000#64
  nan3 := fun _ _ _ _ _ => 0x7ff80000ffc00000#64
  junk := fun n r => noise (n + 1000*r)

def nameOf (s : String) : Nat := s.toUTF8.foldl (fun n b => 256*n + b.toNat) 0

/-- The statements that the parser does not know. -/
def unknown (f : Func) : String :=
  "\n".intercalate (f.code.filterMap fun
    | .bad l => some (" ".intercalate (l.map spell))
    | _ => none)
where spell (n : Nat) : String :=
  String.ofList (((List.range 40).map fun i => n / 256^i % 256).filter (· != 0) |>.reverse.map Char.ofNat)

def push (b : ByteArray) (v : W64) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (v.toNat / 256^i))) b

end PtxForms

open PtxForms in
def main (args : List String) : IO UInt32 := do
  let [list, out] := args | throw <| .userError "usage: PtxForms.lean LIST OUT"
  let mut lib : List Func := []
  let mut tables : List Table := []
  let mut tests : List (Nat × Nat × List (Array W64)) := []
  for line in ← IO.FS.lines list do
    match line.splitOn " " with
    | ["func", uses, size, text] =>
      let names := if uses = "-" then [] else [nameOf uses]
      match func names size.toNat! text.toNat! with
      | some f =>
        unless f.known do throw <| .userError s!"unknown statements: {unknown f}"
        lib := f :: lib
      | none => throw <| .userError s!"no function: {line.take 100}"
    | ["table", name, size, data] => tables := ⟨nameOf name, 8, size.toNat!, data.toNat!⟩ :: tables
    | "test" :: name :: words :: l =>
      tests := (nameOf name, words.toNat!, l.map fun x =>
        ((x.splitOn ",").map fun n => BitVec.ofNat 64 n.toNat!).toArray) :: tests
    | _ => pure ()
  let W := world lib tables
  let mut b := ByteArray.empty
  let mut rows := 0
  for (name, words, l) in tests.reverse do
    let some f := W.find name | throw <| .userError s!"no function {name}"
    for z in l[2]! do for y in l[1]! do for x in l[0]! do
      match call W f [x, y, z] with
      | .ok s => for i in [0:words] do b := push b (s.reg (retSlot (8*i)))
      | .error e => throw <| .userError s!"function {name} for {x} {y} {z}: {e}"
      rows := rows + 1
  IO.FS.writeBinFile out b
  IO.println s!"{lib.length} functions, {tests.length} tests, {rows} rows, {b.size} bytes"
  return 0
