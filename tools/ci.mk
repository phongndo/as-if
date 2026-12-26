# Linux x86-64 with the pinned development shell. Cross-target object
# checks never enter the vector functions. Use separate clean builds
# for baseline-ISA binaries and native runs (see tools/ci.sh).
.PHONY: portable portable-proof portable-objects portable-kernels portable-backends
portable: portable-proof portable-kernels portable-images portable-backends

# These machine models run even when the runner cannot execute AVX-512.
portable-backends: machine-stops tpu-text tpu-text-proof ptx64-text ptx64-record ptx64-lean machine-ptx

portable-objects: proof build/bf16-x86_64.o build/test-cpu
	python3 -BO tools/test_text.py
	python3 -BO tools/portable_bytes.py

portable-proof: proof proof-coverage portable-objects x86-text row-text \
    scalar-isa rms-isa promote-isa divide-core-isa x86-isa-record x86-micro arm-micro machine-defects machine-bytes-ci machine-order x86-zmm-record quant-tile quant-defects machine-lines-concrete shader-image shader-check \
    $(LLVM_PROOF_CHECKS) bfone-cross-replay

portable-kernels: ir smoke objects cpu shader lowering artifacts cpu-all gpu-soft exhaustive \
    $(LLVM_IR_CHECKS) $(LLVM_NATIVE_SAMPLES) multiarch-codegen up-inverse-ir \
    math-contracts llvm-lowering bf16-freeze aarch64-fnmadd nvptx-selp-param hypot-preimages hypot-midpoint-scalar residual3 norm3-scalar q4-limits shifted test-discover \
    gpu-hypot-soft gpu-cbrt-soft gpu-explog-soft llm-spirv-strict gpu-llm-soft gpu-rmsnorm-soft \
    gpu-quantdot-soft gpu-transformer-soft gpu-model-controls gpu-autoreg-soft vulkan-sync vulkan-queue \
    cuda-ptx-check tpu-dryrun colab-check rsqrt-cr-scalar direct-correction direct-mpfr direct-seeds rsqrt-split math-core-cr image64-x86 image64-arm64-object scale-down llm-pool \
    oracle-scalar-regression oracle-coverage oracle-filters oracle-thread-errors scale-df \
    scientific-cpu scientific-reject scientific-reference root-probe cuda-pilot-record \
    reduction-order scale-sources scale-cuda-host scale-vulkan-soft rn32-vulkan-soft \
    smol-alias smol-trace-controls check-dot16 qwen-ledger head-test smol-coupled \
    smol-law smol-seeds smol-translation smol-cuda-controls staged-grid cross-reference root-mpfr
