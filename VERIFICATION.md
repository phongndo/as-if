# What each check shows

A result here usually rests on several kinds of evidence. Each answers one
question and leaves others open. The [claim register](docs/claim-register.md)
says which kinds support which claim. The [run guide](docs/running.md) has
every command.

| Evidence | It shows | It does not show |
| --- | --- | --- |
| Lean theorem | The statement holds for its model, under its hypotheses | That the model matches the hardware, or that a compiler emits the modeled code |
| Byte check | The assembled and linked bytes equal the ones in the theorem | What another build or a driver would produce |
| Exhaustive run | The tested binary gave the reference result on every input in the domain | Anything about other binaries or modes, or errors shared with the reference |
| Differential or sampled run | Agreement on those inputs | Agreement elsewhere |
| Emulated run | The code works on that emulator | How physical hardware behaves |
| Paired timing | The ratio on one machine, build and input set | Speed elsewhere, or in an application |

A skipped check is not a pass, and a timeout is unknown. Read a theorem's
hypotheses before relying on its name.

## One example from end to end

Take the binary32 word `0x00010000`. Under the [BF16 contract](docs/bf16.md)
its high half survives as `0x0001`. A conversion that flushes it to zero
breaks the contract, although the error is tiny.

| Question | Answer |
| --- | --- |
| What is the contract? | All binary32 words, nearest rounding with ties to even, including subnormals, signed zeros and infinities. A NaN is quieted and keeps its sign and high payload bits. Exception flags are not covered. |
| What is proved? | [`BF16Row.correct`](AsIf/X86/BF16Row.lean): the 316-byte routine returns and writes the specified bytes, under its argument, memory and [instruction-model](docs/x86.md) assumptions. |
| Is that the code that ran? | `make row-text` compares those bytes with the object and the linked image. |
| Does the hardware agree? | `make cpu-all packed-all` runs every binary32 word on the host CPU. `make gpu-isa` compares one RADV binary, which is what the driver reports rather than what the GPU fetches. |

On Linux x86-64, in the development shell:

```sh
make doctor proof replay
make x86-text row-text cpu-all
make packed packed-all   # needs AVX-512 BF16
make gpu-isa             # needs a supported AMD GPU with RADV
```

`make proof` builds the proofs and checks their axioms. `make replay` checks
them again with a separate process that trusts only the Lean kernel.

## What is trusted

- The Lean kernel, and the axioms `propext`, `Classical.choice` and
  `Quot.sound`.
- The hand-written models of x86, AArch64, RISC-V, SPIR-V and RDNA 2
  instructions. The x86 leaf theorems assume that
  [MXCSR](docs/x86-isa.md) selects nearest rounding with DAZ and FTZ off.
- The interval libraries behind the elementary functions (FLINT and MPFR).
  [36 of the 100 functions](docs/math-audit.md) were also compared with
  CORE-MATH.
- The compiler, assembler and loader, except where a byte check covers them.

[Planted defects](tests/mutations.py) test whether the main checks can fail.
They cover a fixed list only.

## Optional model reproduction

This demonstration downloads external files. Review the
[input sources](docs/llama.md) first. It needs Linux x86-64 with AVX-512 VNNI
and the development shell. Build and run on the same host.

```sh
make smol-fetch llama-build
bash tools/prepare-smol.sh
make llm-smol llm-sampling llm-paged-attn
```

The helper checks the hash of the input and of the Q4 model it writes. Some
of these tests skip the model part when the weights are missing, so read the
output.

A match on the [41-token prompt](docs/smol-4silicon.md) is evidence for that
workload, batch size and thread count. The proofs of single operations do not
imply that arbitrary model runs agree. Timings against llama.cpp are not
comparable, because the two runtimes scale activations differently.

### Compare CPU and Vulkan bytes on the AMD host

```sh
make inference-vulkan
```

The Vulkan program checks four reference hashes and writes its full trace to
`build/inference-vulkan.words`. The CPU program checks the model and its own
digest, then compares every word after removing alignment padding.

| Compared item | 32-bit words |
| --- | ---: |
| Generated token IDs | 24 |
| All 24 score rows | 1,179,648 |
| Keys, 30 layers | 374,400 |
| Values, 30 layers | 374,400 |

The prompt produces the first token and 23 more passes produce the rest. Each
cache reserves 65 positions and fills 64, so 11,520 of the words are zeros
that no computation wrote. On a Ryzen 9 9950X and its RADV GPU all 1,928,472
words matched. Their SHA-256 is
`e447b7decba2ff96f8fd85bac0e45c30888e36745fb1ca50cb62159d3a479197`.
Hidden activations are not compared. An earlier version of this test
[could pass without the GPU's output](docs/inference-audit.md).
