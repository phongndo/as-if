# What does as-if verify?

Start with a single binary32 encoding, `0x00010000`. Under the [BF16 contract](docs/bf16.md), its high half survives as `0x0001`. A conversion that flushes this input to zero violates the contract, even though the absolute numerical difference is tiny.

## Reproduce the BF16 result

In the pinned development shell on Linux x86-64 with the required AVX-512 features, run the following from the source root.

```sh
make doctor
make check
make replay cpu-all artifacts
# On supported AMD Vulkan hardware with RADV
make gpu-isa
```

| Question | Evidence and limit |
| --- | --- |
| What is rounded? | All binary32 bit patterns, nearest with ties to even, including subnormal outputs, signed zeros and infinities. Quiet NaNs while retaining sign and upper payload. Floating-point exception flags are outside this interface. |
| Which program is proved? | [BF16Row.correct](AsIf/X86/BF16Row.lean) proves execution, return and output writes for the specified byte list under its argument, memory and ISA assumptions. Inspect [the x86 model](docs/x86.md). |
| Which code ran? | The row text check compares the 316-byte Lean literal to the object and linked image. It covers that symbol on that build. |
| What did hardware do? | CPU enumeration and GPU testing apply to the tested binaries and hardware. GPU disassembly records driver output. It does not establish a proof of the entire driver. |

## Optional model reproduction

The optional demo uses external downloads. Review [input sources](docs/llama.md) before fetching. Use Linux x86-64 with AVX-512 VNNI, the pinned shell, and the same host for compilation and execution.

```sh
make smol-fetch llama-build
bash tools/prepare-smol.sh
make llm-smol llm-sampling llm-paged-attn
```

The helper checks both hashes, accepts an existing matching model and stops on a mismatch. The expected Q4 SHA-256 is `dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307`. Check the real-model output explicitly. Some tests can skip it when weights are absent.

For the [41-token prompt](docs/smol-4silicon.md), compare the printed hashes for generated tokens, final logits, K and V separately. The tests compare specific batch and thread settings. A match is evidence for that workload. The proofs of individual operations do not establish end-to-end equality of arbitrary model executions.

Benchmarks against stock llama.cpp use different activation scales. Report those differences alongside any timings. Follow [the benchmark protocol](benchmarks/README.md) before making a speed claim.

### Compare CPU and Vulkan bytes on the AMD host

```sh
make inference-vulkan
```

The compatibility command `python3 tools/compare-smol.py` runs this
target too. The Vulkan harness compares four reference hashes and
writes the full decision trace to `build/inference-vulkan.words`.
The CPU oracle checks the model and reference digest, then compares
each word with the GPU trace after removing layer alignment padding.

| Compared item | 32-bit words |
| --- | ---: |
| Generated token IDs | 24 |
| All 24 decision rows | 1,179,648 |
| Keys, 30 layers | 374,400 |
| Values, 30 layers | 374,400 |

The 41-token prompt produces the first token. Another 23 forward passes
produce the remaining tokens. Each cache reserves 65 positions and
populates 64, leaving 11,520 reserved zeros across K and V. The rerun
on z following [a broken CLI](docs/inference-audit.md#broken-legacy-vulkan-comparison)
matched all 1,928,472 words including the zeros on CPU and RADV
RAPHAEL_MENDOCINO. The SHA-256 was
`e447b7decba2ff96f8fd85bac0e45c30888e36745fb1ca50cb62159d3a479197`.
This checks one workload and excludes hidden activations.

## Historical final-buffer run

The computation at revision `8a15147d` on a Ryzen 9 9950X with RADV
RAPHAEL_MENDOCINO produced the same 3,191,904 bytes on CPU and Vulkan.
The SHA-256 of tokens, final logits, keys and values concatenated in that
order was `a8fa9690e0d6946b910f2e540d210367b90128bb88ef2d3d0b5b309212f8a532`.
This check reused the pinned local library and input weights. It did not
measure performance or repeat the Apple runs.
