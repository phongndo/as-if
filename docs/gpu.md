# Checking the BF16 shader and its RADV executable

The Vulkan test reads a binary32 word and writes a zero-extended BF16
encoding as a **32-bit** word. A 956-byte SPIR-V module and the 132-byte
instruction sequence in a RADV export each have a Lean interpreter and
a correctness proof. They agree on every output byte, even with different
interleavings of loads and stores. This comparison applies to the two
specific programs in the models below. The driver supplies the executable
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

## Reproduction

Run inside the pinned development shell:

```sh
make check replay shader-check
make gpu-soft                     # software Vulkan control
make gpu-isa gpu-capture          # on the pinned AMD hardware
make gpu-all                      # includes every binary32 encoding twice
make gpu-evidence                 # offline, including both 16 GiB streams
make rdna-fetch                   # optional pinned AMD XML download
make gpu-evidence RDNA_XML=.local/refs/rdna2.xml
```

`gpu-capture` and `gpu-all` print a fresh directory under `build/`.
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
