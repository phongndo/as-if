# LLVM defect: `-fma(a, b, c)` loses the sign of a zero on AArch64

**Already reported, so there is nothing to file.** LLVM's
[issue 188554](https://github.com/llvm/llvm-project/issues/188554) of 2026-03-25 is the same defect,
and [pull request 255978](https://github.com/llvm/llvm-project/pull/255978) of 2026-12-24 says that
it repairs it. Both were open on 2026-12-24. When the pinned LLVM has the repair, the check below
fails, and this page goes.

The text between the rules is the draft that was written before we found them. It was not sent.
`make aarch64-fnmadd` compiles the
[reproducer](../../tests/llvm/upstream/aarch64_fnmadd.ll) with the pinned LLVM 23.1.5,
[checks](../../tests/llvm/upstream/aarch64_fnmadd.py) the instructions below, and runs
the code on an AArch64 host.

Two web searches on 2026-12-24 did not find the issue; a search of LLVM's issue tracker did. The web
searches found two related changes that ask for `nsz`: the [SVE rule](https://lists.llvm.org/pipermail/llvm-commits/Week-of-Mon-20211213/988580.html)
for `fneg (fma)`, and the [combine](https://reviews.llvm.org/D149260) of `fneg (fmadd)`.

It was found by the proof of `cospi` from the bytes of the AArch64 library. It does not reach
a result there: `AsIf.Machine.Math64.Trig.core_zero` in
[TrigPi.lean](../../AsIf/Machine/Math64/TrigPi.lean) proves that the pair which
`asif_m64_sine_core` computes from this zero is the same for +0 and for −0, for every index of
its table.

The two AArch64 images have the instruction in five places: in `asif_m64_sinpi_guess`, which is
the one above, and in the binary32 functions `erfcf`, `logerfcf`, `exp_neg_sqf` and `cauchy_pdff`.
Each of these four gives no wrong result on an M4 Max for any of the 2^32 inputs
([archive](../../tests/isa/math32-image.json)). A proof from their bytes does not exist yet.

---

**[AArch64] `fneg (fma a, b, c)` is selected as `fnmadd` without `nsz`**

`FNMADD` computes `(-a)*b - c`, not `-(a*b + c)`. The two differ when the sum is an
exact zero: under round-to-nearest `a*b + c` is `+0`, so its negation is `-0`, and `FNMADD`
gives `+0`.

```llvm
define double @plain(double %a, double %b, double %c) {
  %r = call double @llvm.fma.f64(double %a, double %b, double %c)
  %n = fneg double %r
  ret double %n
}
```

`llc -mtriple=aarch64`, at `-O0` and `-O2`, with SelectionDAG and GlobalISel:

```asm
fnmadd  d0, d0, d1, d2
```

`plain(1.0, 1.0, -1.0)` returns `0x0000000000000000`. The expected value is
`0x8000000000000000`. `float` has the same problem. In C it is `-fma(1.0, 1.0, -1.0)`
with `-ffp-contract=off` and no fast-math option.

RISC-V has an instruction with the same definition, and LLVM selects `fmadd.d` and
`fneg.d` there unless both operations have `nsz`. x86 also negates separately.
