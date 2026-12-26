"""Change each bit of a compiled function once, and find the changes that the executors of the
proofs do not see.

Run from the repository root in the pinned shell. It builds the modules of the theorems first:

    python3 -B tests/machine/bits.py [--jobs N] [--timeout S] [x86] [arm64] [FUNCTION ...]

x86 and arm64 are the code of `_uniform_filter_groups` for the two machines. FUNCTION is the text of
one of four PTX functions. lines.py and ptx.py change chosen places and run a proof again. This
changes every bit, one at a time, and runs no proof. The executor computes the programs that the
theorem is about, from the start of the function and from the head of each loop, for the right code
and for the changed one. Most changes give other programs, or are not read at all.

SAME below lists the changes that give the same programs, with the reason: the changed code does the
same for the caller, or nothing reaches it. For PTX these are the changes that tools/ptx_rules.py
accepts, too, since the theorems trust it. There the changes in a comment are not in the list, but
all of them have to pass.

A change that gives the same programs and is not in the list is a gap or needs a new reason. A
change in the list that gives other programs is wrong there. Both are failures.

A control runs with a faulty check each time. For the CPUs one byte is always read from the right
code. For PTX the rules are not asked. Each time a change that is not in the list has to turn up.

The status is 0 if the changes are those of the list and each control ends as it must, 1 if not, and
2 if a part has no result.
"""

import argparse
import re
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

import bytes as machine

sys.path.insert(0, str(machine.ROOT / "tools"))
import ptx64_text
import ptx_rules

# How many bytes one run of Lean changes.
STEP = {"x86": 64, "arm64": 64}
STEP_PTX = 512
LIBRARY = "kernels/ptx/math64/library.ptx"

# For each reason the bits that change nothing, as a mask for the bytes from an offset, and the
# offsets. They count from the start of the image, and for PTX from the start of the function.
SAME = {
    "x86": {
        "the bit R of the prefix, which the instruction ignores": {
            "04000000": [
                0x1000,
                0x1034,
                0x1041,
                0x104D,
                0x1051,
                0x105F,
                0x1118,
                0x11D8,
                0x1335,
            ],
            "040000": [0x111C, 0x1339],
        },
        "another form of the xor of a register with itself": {
            "0200": [0x1006],
            "080200": [0x1069, 0x11E2],
        },
        "behind a jump, so nothing reaches it": {
            "ffff": [0x106E],
            "ffffffffffffffffffffffffff": [0x1123],
        },
        "the operand of a nop": {
            "000003ff": [0x10BC],
            "000000ffffffffff": [0x11E8],
        },
        "a jump to the nop in front of the loop": {
            "0004": [0x111F],
            "000008000000": [0x133C],
        },
    },
    "arm64": {
        "a register changes too whose value nothing reads": {
            "10000000": [0x3DE4],
            "00008000": [0x3E00, 0x3E14, 0x3F2C],
        },
        "the same step or constant in another form": {
            "00006080": [0x3DEC, 0x3DF4],
            "00004000": [0x3DF0],
            "00000001": [0x3DF8, 0x3E0C],
            "00000080": [0x3E40],
            "00008000": [0x3EB4, 0x3F08, 0x3F90],
            "00020000": [0x3F38],
        },
        "a shift by 0 of another kind": {
            "0000c000": [
                0x3E04,
                0x3E08,
                0x3E18,
                0x3E1C,
                0x3E4C,
                0x3E50,
                0x3E54,
                0x3E58,
                0x3E5C,
                0x3E60,
                0x3E68,
                0x3E78,
                0x3E80,
                0x3F38,
                0x3F3C,
                0x3F40,
            ],
        },
        "another way to clear a vector register": {
            "00000060": [
                0x3E6C,
                0x3E7C,
                0x3E84,
                0x3E88,
                0x3E8C,
                0x3E90,
                0x3E94,
                0x3E98,
                0x3EDC,
                0x3EE0,
                0x3EE4,
                0x3EE8,
                0x3EEC,
                0x3EF0,
                0x3EF4,
            ],
        },
    },
    "ln_two": {
        "more registers are declared": {"05": [182], "01": [202]},
    },
    "ln_split": {
        "more registers are declared": {"01": [218]},
    },
    "ln_two_sum": {
        "more registers are declared": {"04": [198], "01": [218]},
        "the line of `.pragma` becomes a part of the comment before it": {"ff": [977]},
    },
    "exp_limbs": {
        "more registers are declared": {"02": [276], "05": [295], "0e0e": [315]},
        "the line of `.pragma` becomes a part of the comment before it": {
            "ff": [2634, 4320]
        },
    },
}

# The byte that the control does not see: the code of an addition.
HIDDEN = {"x86": 0x10C9, "arm64": 0x3EA2}

# The table that a PTX function reads, if it has one, and whether it has loops.
PTX = {
    "ln_two": ("ASIF_M64_LN2", False),
    "ln_split": (None, False),
    "ln_two_sum": (None, True),
    "exp_limbs": (None, True),
}

LOOP = """import AsIf.ISA.Lines.UniformGroups
open AsIf AsIf.Machine AsIf.Machine.Sym AsIf.ISA.Ndimage
/-- The code with one bit changed in the byte at `off`. -/
def other (C : Cfg) (off bit hidden : Nat) : Cfg :=
  if off = hidden then C else
  { C with code := { C.code with data := C.code.data ^^^ 2 ^ (8 * (off - C.code.off) + bit) } }
/-- The programs from the start and from the head of each loop, each with its own fuel. -/
def pieces (c : Call) (H : Heads) : List (Nat → Cfg → Prog) :=
  (fun n C => C.prog c.args n) :: H.map fun d => fun n C => run C n d.1 (d.2.state C)
/-- The least fuel that gives the same program as `top`. -/
def least (p : Nat → Prog) (top : Nat) : Nat :=
  let s := toString (repr (p top))
  ((List.range (top + 1)).find? fun n => toString (repr (p n)) == s).getD top
def compareBits (C : Cfg) (c : Call) (H : Heads) (top off lo hi hidden : Nat) : IO Unit := do
  let ps := pieces c H
  let fuel := ps.map fun p => least (fun n => p n C) top
  let all := (ps.zip fuel).map fun (p, n) => (p, n, toString (repr (p n C)))
  if fuel.any (· == top) then throw (IO.userError "not enough fuel")
  let mut n := 0
  for b in [off + lo:off + hi] do
    for i in List.range 8 do
      n := n + 1
      let D := other C b i hidden
      if all.all fun (p, m, s) => toString (repr (p m D)) == s then IO.println s!"same {b} {i}"
  IO.println s!"changes {n}"
#eval compareBits UniformGroups.cfg UniformGroups.self.call UniformGroups.heads 300
  AsIf.ISA.ImageNdimage.uniform_filter_groups.offset LO HI HIDDEN
"""

TEXT = """import AsIf.GPU.PTX64.Math64.ExpLimbs
open AsIf AsIf.Machine AsIf.Machine.Sym AsIf.GPU.PTX64 AsIf.GPU.PTX64.Machine64
/-- The programs of a function from its start and from the head of each loop. -/
def programs (f : Func) (c : HSpec) (hs : List AsIf.GPU.PTX64.HCallee) (rom : Chunk) (H : Heads) :
    List String :=
  let C := f.hcfg [] hs f.reads rom H.cut 10 (f.hcall c) f.loose
  toString (repr (C.prog c.args 2000)) ::
    H.map fun d => toString (repr (run C 2000 d.1 (d.2.state C)))
def compareBits (f : Func) (c : HSpec) (hs : List AsIf.GPU.PTX64.HCallee) (rom : Chunk)
    (H : Heads) (tables : List Nat) (size text lo hi : Nat) : IO Unit := do
  unless func tables size text = some f do throw (IO.userError "not the text of the function")
  unless f.hfits c hs f.reads rom.size do throw (IO.userError "the callees do not fit")
  let right := programs f c hs rom H
  let mut n := 0
  for i in [lo:hi] do
    for b in List.range 8 do
      n := n + 1
      let some g := func tables size (text ^^^ (1 <<< (8 * i + b))) | continue
      if g.known && (g = f || g.name == f.name && g.hfits c hs g.reads rom.size &&
          programs g c hs rom H == right) then IO.println s!"same {i} {b}"
  IO.println s!"changes {n}"
#eval compareBits Lib.NAME HSpecs.NAME [CALLEES] ROM HEADS [TABLES] SIZE NUMBER LO HI
"""


def expected(name):
    """The changes of the list with their reasons, as pairs of an offset and a bit."""
    found = {}
    for reason, masks in SAME[name].items():
        for mask, places in masks.items():
            for at in places:
                for i, byte in enumerate(bytes.fromhex(mask)):
                    for bit in range(8):
                        if byte >> bit & 1:
                            if (at + i, bit) in found:
                                raise SystemExit(
                                    f"twice in the list: {at + i:#x}, {bit}"
                                )
                            found[at + i, bit] = reason
    return found


def part(source, low, high, timeout):
    """The changes of the bytes from `low` to `high` that give the same programs."""
    source = source.replace("LO HI", f"{low} {high}")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "Bits.lean"
        path.write_text(source)
        done = machine.execute(
            ["lake", "env", "lean", path], env=machine.worker_env(), timeout=timeout
        )
    said = done.stdout.splitlines()
    if done.returncode or f"changes {8 * (high - low)}" not in said:
        raise machine.Unknown((done.stdout + done.stderr)[-500:])
    found = [re.fullmatch(r"same (\d+) (\d)", line) for line in said]
    return {(int(m[1]), int(m[2])) for m in found if m}


def parts(source, size, step, args):
    """The same for all bytes."""
    with ThreadPoolExecutor(args.jobs) as pool:
        runs = [
            pool.submit(part, source, low, min(low + step, size), args.timeout)
            for low in range(0, size, step)
        ]
        return set().union(*(run.result() for run in runs))


def compare(name, found, want):
    """Whether the changes are the expected ones. Prints the others."""
    for byte, bit in sorted(found ^ set(want)):
        what = "changes nothing" if (byte, bit) in found else "gives other programs"
        print(
            f"{name}: bit {bit} of the byte at {byte:#x} {what}, and the list says otherwise"
        )
    for reason in dict.fromkeys(want.values()):
        print(f"  {list(want.values()).count(reason)}: {reason}")
    return found == set(want)


def loops(arch, args):
    isa = machine.ISA[arch][0]
    begin, size = (
        int(x, 16)
        for x in re.findall(
            r"^def uniform_filter_groups\.(?:offset|size) : Nat := (0x[0-9a-f]+)$",
            machine.read(f"AsIf.{isa}.ImageNdimage"),
            re.MULTILINE,
        )
    )
    source, want, at = LOOP.replace("ISA", isa), expected(arch), HIDDEN[arch]
    found = parts(source.replace("HIDDEN", "0"), size, STEP[arch], args)
    control = part(
        source.replace("HIDDEN", str(at)), at - begin, at - begin + 1, args.timeout
    )
    seen = control == {(at, bit) for bit in range(8)} and not control <= set(want)
    print(
        f"{arch}: {8 * size} changes, {8 * size - len(found)} give other programs or a stop, "
        f"{len(found)} the same programs; the control {'is seen' if seen else 'is NOT SEEN'}"
    )
    return compare(arch, found, want) and seen


def changed(text, byte, bit):
    return text[:byte] + bytes([text[byte] ^ 1 << bit]) + text[byte + 1 :]


def accepted(case):
    """Whether tools/ptx_rules.py has nothing against the module with this change."""
    text, byte, bit = case
    module = (machine.ROOT / LIBRARY).read_bytes()
    if module.count(text) != 1:
        raise machine.Unknown("the text is not in the module once")
    module = module.replace(text, changed(text, byte, bit))
    return not ptx_rules.refused(module.decode("latin-1"))


def ptx(name, args):
    function = f"asif_m64_{name}"
    module = (machine.ROOT / LIBRARY).read_bytes()
    text = dict(ptx64_text.split(module)[1])[function]
    if ptx_rules.refused(module.decode("latin-1")):
        raise machine.Unknown(f"the rules refuse {LIBRARY}")
    table, heads = PTX[name]
    calls = dict.fromkeys(re.findall(rb"call\.uni (?:\(\w+\), )?(\w+),", text))
    values = {
        "NAME": function,
        "CALLEES": ", ".join(
            f"Lib.{c.decode()}.hcallee HSpecs.{c.decode()}" for c in calls
        ),
        "ROM": f"Lib.{table}.chunk" if table else "noTable",
        "HEADS": f"Progs.{function}.heads" if heads else "[]",
        "TABLES": f'ptx% "{table}"' if table else "",
        "SIZE": str(len(text)),
        "NUMBER": ptx64_text.number(text),
    }
    source = re.sub(rf"\b(?:{'|'.join(values)})\b", lambda m: values[m[0]], TEXT)
    same = sorted(parts(source, len(text), STEP_PTX, args))
    with ProcessPoolExecutor(args.jobs) as pool:
        passed = pool.map(accepted, ((text, *change) for change in same), chunksize=64)
        found = {change for change, passes in zip(same, passed, strict=True) if passes}
    # Behind the two slashes of a comment each change has to pass, but not one that ends the line.
    inside = {
        (byte, bit)
        for m in re.finditer(rb"//[^\n]*", text)
        for byte in range(m.start() + 2, m.end())
        for bit in range(8)
        if text[byte] ^ 1 << bit != ord("\n")
    }
    want = expected(name) | dict.fromkeys(sorted(inside), "in a comment")
    seen = not set(same) <= set(want)
    print(
        f"{name}: {8 * len(text)} changes, {len(same)} give the same programs in Lean, "
        f"tools/ptx_rules.py refuses {len(same) - len(found)} of these and accepts {len(found)}, "
        f"{len(found & inside)} of them in a comment; "
        f"the control {'is seen' if seen else 'is NOT SEEN'}"
    )
    return compare(name, found, want) and seen


def main():
    parser = argparse.ArgumentParser(
        description=" ".join(__doc__.split("\n\n")[0].split())
    )
    parser.add_argument(
        "names", nargs="*", help=f"some of {', '.join(SAME)}; default: all"
    )
    parser.add_argument(
        "--timeout", type=float, default=900, help="seconds for one part"
    )
    args = machine.parse_worker_args(parser)
    if unknown := set(args.names) - set(SAME):
        parser.error(f"unknown: {' '.join(sorted(unknown))}")
    names = args.names or list(SAME)
    modules = [
        "AsIf.GPU.PTX64.Math64.ExpLimbs"
        if name in PTX
        else f"AsIf.{machine.ISA[name][0]}.Lines.UniformGroups"
        for name in names
    ]
    command = [sys.executable, "-B", "tools/lean_build.py", *dict.fromkeys(modules)]
    done = machine.execute(command)
    if done.returncode:
        print(f"the modules do not build:\n{(done.stdout + done.stderr)[-2000:]}")
        return 2
    status = 0
    for name in names:
        try:
            right = (ptx if name in PTX else loops)(name, args)
        except (machine.Unknown, machine.subprocess.TimeoutExpired) as e:
            print(f"{name}: a part has no result, so nothing is known: {str(e)[-500:]}")
            status = 2
        else:
            status = status or int(not right)
        sys.stdout.flush()
    return status


if __name__ == "__main__":
    sys.exit(main())
