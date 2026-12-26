"""Reflect the exact inputs of the four fused Alive2 comparison suites.

The original solver query masks the result to zero to isolate poison. Check
the *unmasked* opt output before that edit, with the same naming pass. A
certificate combines its defined-word equation and the joint-choice rule.
The translation and the correspondence of those rules to LLVM remain trusted.
"""

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path
from textwrap import indent

import difference
import divide
import dynamic
import refine
from roots import FORMATS, PREDS, Format

FAMILIES = {
    "as-if-fma": "root",
    "as-if-divide-difference": "difference",
    "as-if-divide-fma": "residual",
    "as-if-divide-bits": "mixed",
}


@dataclass(frozen=True)
class Filter:
    family: str
    f: Format
    pred: str
    word: int = 0
    extended: bool = False

    @property
    def name(self):
        suffix = f"_{self.word:x}" if self.word else ""
        return f"{self.family}_{self.f.suffix}{suffix}_{self.pred}"

    @property
    def parameters(self):
        return f"{self.f.ty} %x, {self.f.ty} %y"

    def source(self):
        """Independently spell the SSA uses and the comparison in the proof."""
        t = self.f.ty
        ty = "double" if self.extended else t
        decl, out = "", "%r"
        if self.family == "root":
            op = f"@llvm.sqrt.{self.f.suffix}"
            steps = f"%q = call {t} {op}({t} %x)"
            decl = f"\ndeclare {t} {op}({t})"
            right = "%y"
        else:
            right = f"f0x{self.word:0{16 if ty == 'double' else 8}X}"
            if self.family == "difference":
                out = "%c"
                q = "%d" if self.extended else "%q"
                steps = f"%den = fsub {t} %y, %x\n  {q} = fdiv {t} %x, %den"
                if self.extended:
                    steps += f"\n  %q = fpext {t} %d to double"
            else:
                steps = f"%q = fdiv {t} %x, %y"
        return f"""define i1 @f({self.parameters}) {{
  {steps}
  {out} = fcmp {self.pred} {ty} %q, {right}
  ret i1 {out}
}}{decl}"""

    def proof(self, body, split):
        f = self.f
        p = PREDS.index(self.pred)
        inv = p >= 8
        base = p ^ (15 if inv else 0)
        if self.family == "root":
            return dynamic.statement(
                f, p, base in (2, 5), base in (3, 5), inv, body, name=self.name
            )
        if base not in (2, 3):
            raise ValueError(self.name)
        inc = base == 3
        # Inclusive sources use this exact literal. The pass takes the
        # predecessor at comparison precision before any promotion is undone.
        args = f, self.word - inc, p, inc, inv, False
        if self.family == "difference":
            expr = difference.parse(f, 0, body, difference.constants(body), False)
            return difference.statement(*args, self.extended, *expr, name=self.name)
        words = divide.constants(body)
        expr = divide.parse(f, 0, body, words)
        plan = expr[1]
        if not isinstance(plan, divide.Residual) or (plan.down is None) != (
            self.family == "mixed"
        ):
            raise ValueError("incorrect residual strategy")
        altered, other, _ = divide.parse(f, 0, split, words, split=True)
        if other != plan:
            raise ValueError("split changed the residual plan")
        return divide.statement(*args, *expr, name=self.name, split=altered)


def contract(q):
    family = FAMILIES[q.fold]
    (f,) = (x for x in FORMATS[2:] if x.ty == q.ty)
    if family == "root":
        spec = Filter(family, f, q.what)
    else:
        value, pred = q.what.split()
        if family == "difference":
            word = int(value, 16)
            spec = Filter(family, f, pred, word, word >= 1 << f.width)
        else:
            spec = Filter(family, f, pred, refine.WORDS[q.ty][value])
    if q.shape != "poison" or q.source.rstrip() != spec.source():
        raise ValueError(f"source differs from comparison contract: {q.name}")
    return spec


def inputs(spec, ir):
    """Reject new parameter promises and every unfrozen or duplicated read."""
    m = re.search(r"^define i1 @f\(([^)]*)\) \{\nbb:\n([^{}]+)\n}", ir, re.MULTILINE)
    if not m or ir.count("define ") != 1:
        raise ValueError("unexpected function")
    params, body = m.groups()
    dynamic.check_inputs(spec.f.ty, params, body, defined=False)
    return body


def split_read(spec, ir):
    """Duplicate a live freeze and route only its last use to the new choice."""
    operand = "x" if spec.family == "root" else "y"
    name = "%asif." + operand
    (rhs,) = re.findall(
        rf"^  {re.escape(name)} = (freeze \w+ %[\w.]+)$", ir, re.MULTILINE
    )
    if ir.count(name) < 3 or "%second" in ir:
        raise ValueError("expected two live reads")
    before, _, after = ir.rpartition(name)
    second = f"  %second = {rhs}\n"
    changed = (before + "%second" + after).replace(
        f"  {name} = {rhs}\n", f"  {name} = {rhs}\n" + second
    )
    if changed.count(second) != 1:
        raise ValueError("missing duplicate freeze")
    return changed, second


def controls(spec, ir):
    changed, second = split_read(spec, ir)
    for bad, reason in (
        (ir.replace(" %x,", " noundef %x,", 1), "parameters"),
        (ir.replace(" %y)", " noundef %y)", 1), "parameters"),
        (changed, "reads"),
    ):
        # A malformed edit would be a weak test of the reflection check.
        subprocess.run(
            ["opt", "-passes=verify", "-disable-output"],
            input=bad,
            text=True,
            check=True,
        )
        try:
            inputs(spec, bad)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError(f"accepted altered {reason} in {spec.name}")
    # To evaluate the split, bind the extra freeze result to an independent
    # word. Preserve every other instruction, including the original freeze.
    return inputs(spec, changed.replace(second, ""))


def counterexample(spec, split):
    """Put the changed target and the exclusion of its answer in one theorem."""
    f = spec.f
    exclusion = spec.family
    if spec.name == "root_f32_ole":
        x, y, z = "0xff800000", "0xbf800000", "0"
        params = "let f := Format.binary32\n    let nan := (0x7fc00000#32)"
        source = """source (.undef : Input (BitVec 32)) (.fixed 0xbf800000)
        (fun x y _ => Relation.test 5 (RootCompare.source .binary32 x.toNat y.toNat))"""
        expr = dynamic.emit(f, split, split=True)
    elif spec.name == "difference_f32_3f000000_ogt":
        x, y, z = "0", "0xbf800000", "0x3f800000"
        params = "let n2 := 0x7fc00000"
        source = """source (.fixed (0 : BitVec 32)) .undef
        (fun x y z => reference .binary32 2 false
          (divide .binary32 0x7fc00000 x.toNat
            (NMS.IoU.sub .binary32 0x7fc00000 y.toNat z.toNat)) 0x3f000000)"""
        expr, _ = difference.parse(
            f, 0, split, difference.constants(split), False, split=True
        )
    elif spec.name in {"residual_f32_3e99999a_ogt", "mixed_f32_3e99999a_ogt"}:
        x, y, z = "0x3f800000", "0x7f800000", "0xbf800000"
        exclusion = "residual"
        source = """answers False (fun y : BitVec 32 => y = 0xbf800000 ∨ y = 0x7f800000)
        (fun y => reference .binary32 2 false
          (divide .binary32 0x7fc00000 0x3f800000 y.toNat) 0x3e99999a)"""
        params = "\n    ".join(
            f"let n{i} := 0x7fc00000"
            for i in ((1, 2, 3) if spec.family == "residual" else (1, 3))
        )
        expr, _, _ = divide.parse(f, 0, split, divide.constants(split), split=True)
    else:
        return None
    body = indent(f"    {params}\n{expr}", "  ")
    return f"""open Observation.Frozen in
theorem bad_{spec.family} :
    let run := fun (x y z : BitVec 32) =>
{body}
    run {x}#32 {y}#32 {z}#32 = true ∧
      ¬Observation.Frozen.{source} true := by
  refine ⟨?_, Observation.Frozen.{exclusion}_never⟩
  decide +kernel"""


def generate(cases):
    """Receive exactly the unmasked modules whose masked forms were checked."""
    proofs, witnesses = {}, {}
    for q, ir in cases:
        spec = contract(q)
        if spec.name in proofs:
            raise ValueError("duplicate certificate")
        body = inputs(spec, ir)
        split = controls(spec, ir)
        proofs[spec.name] = spec.proof(body, split)
        if witness := counterexample(spec, split):
            witnesses[spec.family] = witness
    if len(proofs) != 68 or len(witnesses) != 4:
        raise ValueError("incomplete comparison suite")
    lines = [
        "import AsIf.Optimizations.FrozenComparisons",
        "namespace CheckFrozen",
        "open AsIf AsIf.RootFMA AsIf.Division",
        "set_option exponentiation.threshold 4096",
        *proofs.values(),
        *witnesses.values(),
        "end CheckFrozen",
    ]
    Path("build/CheckFrozen.lean").write_text("\n\n".join(lines) + "\n")
    print(
        f"Reflected {len(proofs)} scalar filters and rejected {3 * len(proofs)} verified IR edits"
    )
