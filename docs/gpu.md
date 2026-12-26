# Checking the BF16 shader and its RADV executable

The Vulkan test reads a binary32 word and writes a zero-extended BF16
encoding as a **32-bit** word. A 956-byte SPIR-V module and the 132-byte
instruction sequence in a RADV export each have a Lean interpreter and
a correctness proof. For valid descriptors and disjoint buffers,
[both models](../AsIf/GPU/Comparison.lean) produce the same final memory
under any two complete schedules of the specified loads and stores.
Each active invocation must run both actions, with no outside writes.
The driver supplies the executable
bytes and the GPU supplies the observed outputs. We cannot directly
inspect the instructions fetched by the GPU.

## What runs

1. Assemble [bf16.spvasm](../kernels/vulkan/bf16.spvasm) for Vulkan 1.1
   and check it with `spirv-val`. The [host](../tests/kernels/vulkan.c)
   saves the actual byte range at `pCode` just before `vkCreateShaderModule`.
   Compare it to the file and to the dwords in [Shader.lean](../AsIf/GPU/Shader.lean).
2. Run the ordinary descriptor-set path on RADV with shader logging
   and the shader cache disabled. Separately run the same shader with
   a [diagnostic host](../tests/kernels/vulkan_capture.h) using Vulkan
   1.4, `VK_EXT_descriptor_buffer`, `VK_KHR_pipeline_binary` and
   `VK_KHR_pipeline_executable_properties`.
3. The diagnostic records a single wave64 compute executable, three
   internal representations, the global, pipeline and shader keys,
   and the binary returned by `vkGetPipelineBinaryDataKHR`. It destroys
   the binary handle and releases the captured data. It then imports
   the same key and bytes **in that process on that device**, reads
   them back, requires byte equality and creates another pipeline
   with a null shader module. Both pipelines execute. Their NIR, ACO IR
   and assembly strings must agree.
4. The [offline reader](../tools/check_radv.py) compares code from a
   fixed record offset to the dwords printed alongside every instruction.
   It also compares the diagnostic listing to the ordinary one. LLVM MC
   disassembles and reassembles all 33 dwords with `--mcpu=gfx1036
   --mattr=+wavefrontsize64,-wavefrontsize32`. A [separate check](../tools/check_rdna.py)
   uses AMD's XML instruction sizes, identifier masks, opcodes and bit
   ranges for 175 fields in 21 instructions. It compares them to operands
   read from the assembly, including zero modifiers and reserved bits.
5. Two generated Lean modules reflect the shader, the actual fixed
   header and code region, and the bytes returned by `vkGetDescriptorEXT`.
   The little-endian readers and decoders run inside kernel-checked
   proofs. The modules check axiom dependencies and replay with
   `leanchecker --fresh`. The regular `make check` also checks the
   assembled bytes against the proved image without a GPU.

Only driver-produced data goes to the import API. Corruptions and
retained evidence stay offline. This reader is specific to the pinned
driver version and host layout.

## What the proof covers

For every binary32 encoding the specification rounds to nearest, ties to
even, with gradual underflow. It preserves signs including signed zeros,
overflows to signed infinity at the nearest-even boundary, preserves
infinities, and quiets NaNs while retaining the six high payload bits.
See [`BF16.finite`, `infinity`, `nan` and `fits`](../AsIf/Kernels/BF16Correct.lean).
The [conversion proof](../AsIf/GPU/Convert.lean) uses wrapping 32-bit
addition. A NaN takes its upper bits from the original input even when
the unused rounding sum wraps.

The [shared memory model](../AsIf/GPU/Dispatch.lean) has a byte memory,
an invocation state for every global index and a separate scheduling
step for each dword load or store. `Valid` requires:

- one-dimensional groups of 64, a grid covering the entire input and
  at most 2³² invocations;
- disjoint, dword-aligned source and destination regions in 48-bit
  address space, a positive multiple of four source bytes and enough
  destination bytes, also a multiple of four, below 2³¹;
- accessible storage and a caller maintaining the bindings and the
  input while the dispatch executes. The model uses total byte memory;
  bounds are proved relative to the stated regions.

`Exact` identifies the entire memory action of each invocation:
one input load followed by one store of the specified encoding, or
no data access at all for a padded lane. `race_free` excludes a write
overlapping any access by a different invocation, including a partial
overlap of the four bytes. `any_order` proves termination, every value
and the memory frame for **every permutation** with two occurrences
of each active index. Its first occurrence reads and the second writes.
`prefix_frame` holds even while other invocations are pending. The
schedule overapproximates some hardware orderings. It assumes complete
dispatches with no external writers, successful memory accesses and
visibility to the host after synchronization.

The [SPIR-V 1.3 decoder](../AsIf/GPU/SPIRV.lean) parses instruction
lengths and opcodes, checks the exact header, declarations, decorations
and single-selection control flow, and decodes IDs and operands. The
interpreter models the one-dimensional `GlobalInvocationId`, array
length from descriptor range and stride, unsigned comparisons, shifts,
addition, bit operations, selection and indexed memory operations.
`SPIRV.loaded` starts from the module bytes. General module validation,
the Vulkan interfaces and resource creation are outside this interpreter.

The [RDNA 2 decoder](../AsIf/GPU/AMDCode.lean) reads one-, two- and
three-dword instructions. It checks that `s_cbranch_execz` targets
the final `s_endpgm` 22 dwords from the next instruction. Its
[wave entry](../AsIf/GPU/AMDScalar.lean) starts with all 64 lanes
enabled. The scalar descriptor loads reserve four registers each.
`s_waitcnt lgkmcnt(0)` releases their data; `vmcnt(0)` releases the
vector load. A use before the relevant wait fails in this model.
[Mask and branch proofs](../AsIf/GPU/AMDWave.lean) show that a wave
falls through exactly when its first index is in range. In a mixed
wave even a masked lane sees the common scalar descriptor load;
only enabled lanes access the data. The [body](../AsIf/GPU/AMDLane.lean)
models each lane's registers, unsigned SDWA `WORD_1` and `DWORD`,
the three-input add, comparison into VCC, conditional selection and
buffer accesses. The body has no further cross-lane arithmetic.

[`GPU.matched`](../AsIf/GPU/Comparison.lean) combines those independent
executions. [`AMD.equivalent`](../AsIf/GPU/Legacy.lean) starts from
the fixed prefix of the exported record. [`Allocation.submitted`](../AsIf/GPU/Launch.lean)
reads the descriptor slots from the **same** byte memory as the data
and proves they still decode to the original descriptors after any
schedule prefix. It compares final memories for arbitrary input data,
every positive length leaving space for the extra group, and independent
data schedules. `Sweep.cover` assigns every word a unique chunk and
offset; `Sweep.observed` applies the postcondition to that input.

These are deliberately small instruction models. Their interpretation
of the specifications, the register and lane assignment at entry, normal
completion of issued operations, GPU coherence, the API, loader, C host,
capture and extraction tools, and the relation between the returned
binary and the device's instruction memory remain outside Lean. There
is no general theorem about RADV compilation, instruction hazards, other
wave sizes or arbitrary SPIR-V modules.

## Driver layout and ABI

The device is the integrated GPU of the Ryzen 9 9950X on Linux x86-64,
PCI `1002:13c0`, RADV RAPHAEL_MENDOCINO, Mesa 26.3.1. The diagnostic
uses queue family 0. The descriptor-buffer address is in the high
32-bit address window selected by this RADV configuration. Project
canonical addresses to their low 48 bits. Each raw buffer descriptor
consists of the low and high base fields, a byte length and
`0x31016fac`: zero stride, no swizzle, raw bounds checking, resource
level one, format `32_FLOAT`. Untyped dword accesses leave the input
bits intact. The proof checks the entire four-byte payload is in range.

The pinned `COMPUTE_PGM_RSRC2 = 0x86` selects three user SGPRs, only
the X workgroup ID and one local ID component. The recorded shader
metadata places ring offsets in `s0:s1` and the set-0 pointer in `s2`.
`s3` initially holds the workgroup X coordinate and `v0` the local X.
The shader saves the group number and sets `s3` with `s_movk_i32
0x8000`, sign-extending to `0xffff8000`. The descriptor pair at
`s[2:3]` starts at offsets 0 and 16. These assignments follow the
driver's argument setup and metadata. We did not observe live registers.

The host export has this layout (offsets in bytes):

| Offset | Length | Field |
| ---: | ---: | --- |
| 0 | 640 | `radv_shader_binary`, including the legacy tag, config, shader info and `total_size = 4721` at 632 |
| 640 | 24 | code, executable, IR, listing, statistics and debug-info sizes: `152,132,2147,1758,0,0` |
| 664 | 132 | executable through `s_endpgm` |
| 796 | 20 | five `0xbf9f0000` (`s_code_end`) dwords |
| 816 | 2147 | ACO text |
| 2963 | 1758 | assembly text including its NUL |
| 4721 | 3 | zero alignment padding |
| 4724 | 4 | size of the attached SPIR-V |
| 4728 | 956 | same bytes as the module argument |
| 5684 | 2739 | NIR text |
| 8423 | 1 | empty argument string |

Lean examines the first 816 bytes, checking selected config, stage,
workgroup and ABI fields, length relationships and code padding. The
trailing data is arbitrary in the theorem. Python also checks every
attachment against the separate queries. Four captures varied at bytes
60, 61, 636 and 637 in structure padding. The complete blob hash is
therefore specific to one capture. Offline replay clears both padding
dwords at 60 and 636. All live certificates use the original prefix.

| Artifact | SHA-256 |
| --- | --- |
| Supplied SPIR-V | `9d17a49d4a8bf1143a4959a452316c22e58e80ab5244efd30dac2c24cae92300` |
| First 816 bytes with the two padding dwords cleared | `438c4caa9f035a26b450fc24bfbe56879b447c3de360ec7602c97f133f56e103` |
| Executable field | `7e1fbd299cd9bdbf40d1c28a546404d6627a9793a21871d30b47f16cad221ff8` |
| Code including its five padding dwords | `211ff1a4070d902fef5a9c1b2ee998aea823c8b65334552ac27b7081ba1a1261` |
| Queried assembly including final NUL | `04822a9347a4ccd26907898daef0d7dd9bfab38d0e7bfdb731407cc64eb2ee61` |

## Exhaustive hardware result

At `713c9f95e6ef0291a170087b47fe51ee5a2ae28d` on z (Linux 6.18.67,
Vulkan loader and device API 1.4.363), **both pipelines matched all
4,294,967,296 inputs**. This includes all NaNs, signed zeros, gradual
underflow and overflow. Each pipeline also matched on 401,473 diagnostic
words. The runner checked the full dword, its unchanged source, the
unchanged descriptor bytes, and 274,495 inactive lanes per pipeline
with distinct source and destination canaries. Each comparison ran
after a compute-to-host dependency and a queue wait. The ordinary
descriptor-set control covered 393,217 words with 63 inactive lanes.

Each pipeline used 4,225 dispatches. First test lengths 1 through 128,
then 393,217 boundary words (every retained half with low halves 0, 1,
32767, 32768, 32769 and 65535, then `0x00010000`). Then 4,096 chunks
of 1,048,576 consecutive inputs, unsigned and ascending. Every dispatch
adds one inactive group, so there are 16,385 groups per full chunk.
The stride was 1,048,640 dwords, memory type 6 (flags `0x0e`, heap 0).
The buffer address was `0xffff800000000000`; output and descriptor table
started at byte offsets `0x400100` and `0x800200`.

The [retained capture](../benchmarks/evidence/radv.json) contains the
cleared header and code, device properties, sizes, counts and hashes.
For each pipeline the host saved one 56-byte record per dispatch:
four little-endian dwords for count, group count, chunk base and sweep
flag, a 64-bit table address and both 16-byte descriptors. The two
236,600-byte traces were identical. SHA-256 covers active words in
dispatch order, including the diagnostic prefix and excluding padding.

| Data | SHA-256 |
| --- | --- |
| Runner | `192d868b4a092f5bb2f9ee4fbd9d9c6975e5301720b902368f39c378c5989cb0` |
| Retained JSON | `99cccbb4c42b0335d788cdb34ea6d6e60c134e0d3dff233b8f07b0ce37ecab62` |
| Dispatch trace | `67b5fdb27a05e9526ab4b4d14ae100478e8966eeb963602be2995c4f21ff6dd3` |
| 4,295,368,769 input words | `ada46352b257d7efe29181a796ad229502b8dd96d2f03df37759a7b492f829b4` |
| 4,295,368,769 output words | `e1068c41e1ff3e3eac98ce2d9b01bb7acde96ac1006012600663e9c257d73a31` |

[`replay_radv.py`](../tools/replay_radv.py) regenerates the records,
the 130 distinct tables and the boundary vectors. `make evidence` runs
these checks and checks the recorded stream hashes against the pins.
`make gpu-evidence` additionally rebuilds the two streams, reassembles
the executable and checks the generated Lean module in a fresh kernel.
Both targets reject 26 changes to the retained prefix (half with an
updated prefix hash) and 19 changes to the reconstructed dispatch trace.
The offline `CheckArchive.lean` using the cleared prefix had SHA-256
`8e77247862786f67de12f535e8d324918e5e101fe7cf617777455a236db8e2c5`.
The output generator emits runs of repeated words for each upper half,
using its parity and the infinity/NaN boundary to split the runs. The
live host instead compares each word individually. The archive contains
no opaque export or debug strings; their hashes describe the original
observations. A replay cannot authenticate a hardware run.

## Reproduction

Run inside the pinned development shell:

```sh
make check replay shader-check
make gpu-soft                     # software Vulkan control
make gpu-isa gpu-capture          # on the pinned AMD hardware
VK_LAYER_PATH="$AS_IF_LAYER_DIR" VK_INSTANCE_LAYERS=VK_LAYER_KHRONOS_validation \
  make gpu-all                    # includes every binary32 encoding twice
make gpu-evidence                 # offline, including both 16 GiB streams
make rdna-fetch                   # optional pinned AMD XML download
make gpu-evidence RDNA_XML=.local/refs/rdna2.xml
```

`gpu-capture` and `gpu-all` print a fresh directory under `build/`.
The recorded run used `LEAN_NUM_THREADS=2` and the explicit Khronos
validation layer 1.4.363.0. Neither diagnostic pipeline reported a
validation error or warning. The live `CheckSuppliedShader` and
`CheckExport` certificates replayed with SHA-256
`57e17d6954a91ae7f54fa2557232bee3b0ab6c448139584a0d9bec849009144e`
and `28270d89af8ff3012a89d4719bc07c3a3e88da6055235d862a113c97f1674bd6`.
Negative controls changed 24 SPIR-V and 33 native dwords, eight
descriptor fields, ten record bytes, nine command traces and 52
offline capture inputs. Additional semantic probes tested a one-unit
bias error, missing waits and a misaddressed scalar descriptor load.
The diagnostic uses `clang -std=c11 -Wall -Wextra -Werror -O3
-fno-fast-math -ffp-contract=off -fno-lto -DAS_IF_CAPTURE`, the Vulkan
loader and libcrypto for streaming SHA-256. These are correctness runs
using host-visible, coherent, cached memory. They establish no throughput
result for a packed 16-bit tensor.

## Sources

- [SPIR-V unified specification](https://registry.khronos.org/SPIR-V/specs/unified1/SPIRV.html)
  and Vulkan [shader interfaces](https://docs.vulkan.org/spec/latest/chapters/interfaces.html),
  [pipeline binaries](https://docs.vulkan.org/refpages/latest/refpages/source/VK_KHR_pipeline_binary.html)
  and [descriptor buffers](https://docs.vulkan.org/refpages/latest/refpages/source/VK_EXT_descriptor_buffer.html).
- AMD [RDNA 2 Instruction Set Architecture](https://gpuopen.com/download/rdna2-shader-instruction-set-architecture.pdf),
  chapters 4–8, 12 and 13, SHA-256
  `22aec03f2706dba2e148ffde1f3a25d5cdd42c71a96f95240aeb48d995d44795`.
  The [machine-readable archive](https://gpuopen.com/download/AMD_GPU_MR_ISA_XML_2026_08_06.zip)
  contains `amdgpu_isa_rdna2.xml`, release 2026-02-20, schema 1.1.1,
  AMD Public Use, MIT. Archive and XML hashes are pinned in
  [reference.py](../tools/reference.py).
- [Mesa 26.3.1](https://gitlab.freedesktop.org/mesa/mesa/-/tree/mesa-26.3.1/src/amd)
  at the Nix pin: `common/ac_binary.h:21–37`, `vulkan/radv_shader.h:352–375`,
  `vulkan/radv_shader_info.h:79–120,226–230`, `vulkan/radv_shader_args.c:610–689`,
  `vulkan/radv_pipeline_cache.c:73–134`, `vulkan/radv_shader.c:2736–2768,3408–3430`,
  `compiler/aco_assembler.cpp:1893`, `common/ac_descriptors.c:879–895`,
  `registers/gfx103.json`, `registers/gfx10-rsrc.json` and `../util/blob.c`.
