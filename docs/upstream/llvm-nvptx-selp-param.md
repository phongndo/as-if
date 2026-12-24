# Draft LLVM issue: `ld.param` through a selected address on NVPTX

**Not sent.** Filing it needs the maintainer's approval. The text between the rules is the proposed
issue. We do not know whether NVIDIA regards this form as valid. `ptxas` 13.0 accepts it, and on the one
GPU where it ran it gave the right word. So the report is about the text of the manual, and not about a
wrong result.

`python3 -B tests/llvm/upstream/nvptx_selp_param.py` compiles the
[IR](../../tests/llvm/upstream/nvptx_selp_param.ll) and the
[C function](../../tests/llvm/upstream/nvptx_selp_param.c) with the pinned LLVM 23.1.5 and
[checks](../../tests/llvm/upstream/nvptx_selp_param.py) the instructions below. Two web searches
and seven searches of LLVM's issue tracker on 2026-12-24 found no report of this. In the tracker only
the titles were read, so a report with other words can exist. One open change is about the same step:
[pull request 252921](https://github.com/llvm/llvm-project/pull/252921) of 2026-12-15 decides for each
use of a parameter how it is lowered, and also converts a `select`. We have not tried whether LLVM
still writes this form with it, and that should be known before the draft is sent.

A review of the [PTX semantics](../ptx.md) in Lean found it, in `asif_m64_ln_term` of the
[binary64 module](../../kernels/ptx/math64/library.ptx). The proofs about the eight public functions that
call it assume that such an instruction reads the parameter. The evidence for that is
[one test](../../tests/isa/ptx_forms.py) and the runs of these functions, all on a Tesla T4.

---

**[NVPTX] A `select` of two parameters becomes `ld.param` through a register with a `.local` address**

```llvm
target triple = "nvptx64-nvidia-cuda"

define i64 @word(i64 %p, i64 %q, i32 %c) {
  %z = icmp eq i32 %c, 0
  %r = select i1 %z, i64 %q, i64 %p
  ret i64 %r
}
```

`llc -mcpu=sm_75 -mattr=+ptx63`, and the same for `sm_90` with `ptx78` and `sm_100` with `ptx86`:

```
ld.param.b32  %r1, [word_param_2];
setp.eq.b32   %p1, %r1, 0;
mov.b64       %rd1, word_param_0;
mov.b64       %rd2, word_param_1;
selp.b64      %rd3, %rd2, %rd1, %p1;
ld.param.b64  %rd4, [%rd3];
```

In C it is `return c ? p : q;` with `-O1` or `-O2`.

At `-O0`, and at `-O2` with `--debug-counter=dagcombine=0`, `llc` reads both parameters by name and then
chooses a value:

```
ld.param.b64  %rd2, [word_param_1];
ld.param.b64  %rd1, [word_param_0];
selp.b64      %rd3, %rd2, %rd1, %p1;
```

So a DAG combine makes the other form. The generic one that turns a `select` of two loads into a load
from a `select` of their addresses would explain it. We did not trace which one it is.

The PTX ISA manual, version 9.5, says about the address of an input parameter of a device function
(5.1.6.4): "In PTX, the address of a function input parameter may be moved into a register using the mov
instruction. Note that the parameter will be copied to the stack if necessary, and so the address will be
in the .local state space and is accessed via ld.local and st.local instructions." About `ld` it says
(9.7.10.8): "For ld.param::func instruction, operand a must be a device function parameter address,
otherwise behavior is undefined." As we read the two together, the last instruction has to be `ld.local`, or
two `ld.param` by name have to come before the `selp`. For a structure that is passed by value LLVM does
write `ld.local` after such a `mov`.
