ARCH := $(subst arm64,aarch64,$(shell uname -m))
CPU_SRC := kernels/$(ARCH)/bf16.S
CPU_TEST := tests/kernels/cpu.c
GPU_TEST := tests/kernels/vulkan.c
VK := build/bf16.spv
ICD = $(AS_IF_ICD_DIR)/$(1)_icd.$(ARCH).json

.PHONY: cpu cpu-all objects shader gpu gpu-amd gpu-soft gpu-isa lowering artifacts

check: cpu objects shader lowering

build/test-cpu: $(CPU_SRC) $(CPU_TEST) tests/kernels/vectors.h tests/kernels/live.h kernels/targets.mk | build
	clang $(FLAGS) $(CPU_SRC) $(CPU_TEST) -o $@

cpu: build/test-cpu
	./$<

cpu-all: build/test-cpu
	./$< --all

# Cross-assemble both ELF targets even on a host with only one CPU ISA.
build/bf16-%.o: kernels/%/bf16.S kernels/targets.mk | build
	"$$(clang -print-prog-name=clang)" --target=$*-unknown-linux-gnu -c $< -o $@

objects: build/bf16-x86_64.o build/bf16-aarch64.o
	@for f in $^; do \
		llvm-objdump -dr "$$f" > "$$f.dis"; \
		llvm-objcopy --dump-section .text="$$f.text" "$$f" /dev/null; \
		test -s "$$f.text"; \
	done

.PHONY: x86-text multiarch-text
check: x86-text multiarch-text
X86_CPU := $(if $(filter x86_64,$(ARCH)),build/test-cpu)
x86-text: proof build/bf16-x86_64.o $(X86_CPU)
	python3 tools/check_text.py AsIf.X86.BF16Scalar.bytes as_if_bf16 build/bf16-x86_64.o $(X86_CPU)

build/hypot_lt-aarch64.o: kernels/aarch64/hypot_lt.S kernels/targets.mk | build
	"$$(clang -print-prog-name=clang)" --target=aarch64-unknown-linux-gnu -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/hypot_lt-riscv64.o: kernels/riscv64/hypot_lt.S kernels/targets.mk | build
	"$$(clang -print-prog-name=clang)" --target=riscv64-unknown-linux-gnu -march=rv64gcv -mabi=lp64d -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

multiarch-text: proof build/hypot_lt-aarch64.o build/hypot_lt-riscv64.o
	python3 tools/check_text.py AsIf.AArch64.HypotBlock.bytes as_if_hypotf_lt_block4 build/hypot_lt-aarch64.o
	python3 tools/check_text.py AsIf.RISCV.HypotBlock.bytes as_if_hypotf_lt_rvv build/hypot_lt-riscv64.o

ifeq ($(ARCH),x86_64)
.PHONY: scalar-isa
check: scalar-isa
build/scalar-isa: tests/isa/scalar.c kernels/targets.mk | build
	clang $(FLAGS) $< -o $@

scalar-isa: build/scalar-isa proof
	llvm-objdump -d $< >$<.dis
	grep -Fq '<main>:' $<.dis
	! grep -E '[[:space:]](lahf|sahf)([[:space:]]|$$)' $<.dis
	./$< >$<.out
	echo '7511938be4120371a1848cea5219ebaac9c8847c161c06890f566fe966d0b74b  $<.out' | sha256sum -c -
	lake env lean -DwarningAsError=true --run tests/isa/Scalar.lean <$<.out

ifeq ($(shell uname -s),Linux)
PACKED_ISA := -mavx512f -mavx512vl -mavx512bw -mavx512dq -mavx512bf16
PACKED_ASM := kernels/x86_64/row.S
build/row-x86_64.o: $(PACKED_ASM) kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis
build/row-masked-x86_64.o: kernels/x86_64/row_masked.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis
ROW_OBJECTS := build/row-x86_64.o build/row-masked-x86_64.o
.PHONY: packed packed-all row-text packed-isa fused-isa rms-isa rms-all
check: packed row-text packed-isa fused-isa rms-isa divide-isa iou-isa difference-isa
.PHONY: divide-isa promote-isa promote-all iou-isa iou-all
.PHONY: difference-isa difference-all
.PHONY: dot-isa dot-text tile-isa dot merge-isa merge-all x86-isa hypot hypot-text cbrt cbrt-all llm-softmax online-rescale-text rope-text fft-bfly-text ln-affine-text trsm-update-text comp-sgd-text adamw-moments-text attn-score-shift-text adamw-weight-update-text swiglu-res-text moe-top2-merge-text lora-merge-text flash-attn-vacc-text cfg-lerp-text cmul-conj-text res-add-scale-text rmsnorm-bwd-text flash-bwd-ds-text layernorm-bwd-text ce-bwd-text power-spec-text mse-sq-text momentum-sgd-text swiglu-bwd-text axpby-text eft-twosum-text eft-twoprod-text eft-comp-fma-text df-add-text df-mul-text df-div-text df-sqrt-text df-rsqrt-text
check: dot-isa dot-text tile-isa dot merge-isa x86-isa hypot hypot-text cbrt llm-softmax online-rescale-text rope-text fft-bfly-text ln-affine-text trsm-update-text comp-sgd-text adamw-moments-text attn-score-shift-text adamw-weight-update-text swiglu-res-text moe-top2-merge-text lora-merge-text flash-attn-vacc-text cfg-lerp-text cmul-conj-text res-add-scale-text rmsnorm-bwd-text flash-bwd-ds-text layernorm-bwd-text ce-bwd-text power-spec-text mse-sq-text momentum-sgd-text swiglu-bwd-text axpby-text eft-twosum-text eft-twoprod-text eft-comp-fma-text df-add-text df-mul-text df-div-text df-sqrt-text df-rsqrt-text

.PHONY: wide-root-text wide-root-full
check: wide-root-text
build/wide-root-x86_64.o: kernels/x86_64/wide_root.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/wide-parallel-x86_64.o: kernels/x86_64/wide_parallel.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

WIDE_LEAVES := build/wide-root-x86_64.o build/wide-parallel-x86_64.o
build/test-wide-root: tests/kernels/wide_root.cpp tests/colab/root_oracle.h tests/kernels/live.h $(WIDE_LEAVES) kernels/targets.mk | build
	clang++ -std=c++17 $(filter-out -std=c11,$(FLAGS)) -mavx512f $< $(WIDE_LEAVES) -o $@

wide-root-text: proof $(WIDE_LEAVES) build/test-wide-root
	python3 tools/check_text.py AsIf.X86.WideRootLeaf.bytes as_if_wide_root8 build/wide-root-x86_64.o build/test-wide-root
	python3 tools/check_text.py AsIf.X86.WideParallelLeaf.bytes as_if_wide_parallel8 build/wide-parallel-x86_64.o build/test-wide-root
	./build/test-wide-root
wide-root-full: wide-root-text
	./build/test-wide-root --full

build/df_rsqrt-x86_64.o: kernels/x86_64/df_rsqrt.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-df-rsqrt-x86: tests/kernels/df_rsqrt_x86.c tests/kernels/live.h build/df_rsqrt-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/df_rsqrt-x86_64.o -lm -o $@

df-rsqrt-text: proof build/df_rsqrt-x86_64.o build/test-df-rsqrt-x86
	python3 tools/check_text.py AsIf.X86.DFRsqrt.bytesDFRsqrt16 as_if_df_rsqrt16_avx512 build/df_rsqrt-x86_64.o build/test-df-rsqrt-x86
	./build/test-df-rsqrt-x86

build/df_sqrt-x86_64.o: kernels/x86_64/df_sqrt.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-df-sqrt-x86: tests/kernels/df_sqrt_x86.c tests/kernels/live.h build/df_sqrt-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/df_sqrt-x86_64.o -lm -o $@

df-sqrt-text: proof build/df_sqrt-x86_64.o build/test-df-sqrt-x86
	python3 tools/check_text.py AsIf.X86.DFSqrt.bytesDFSqrt16 as_if_df_sqrt16_avx512 build/df_sqrt-x86_64.o build/test-df-sqrt-x86
	./build/test-df-sqrt-x86

build/df_div-x86_64.o: kernels/x86_64/df_div.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-df-div-x86: tests/kernels/df_div_x86.c tests/kernels/live.h build/df_div-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/df_div-x86_64.o -lm -o $@

df-div-text: proof build/df_div-x86_64.o build/test-df-div-x86
	python3 tools/check_text.py AsIf.X86.DFDiv.bytesDFDiv16 as_if_df_div16_avx512 build/df_div-x86_64.o build/test-df-div-x86
	./build/test-df-div-x86

build/df_mul-x86_64.o: kernels/x86_64/df_mul.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-df-mul-x86: tests/kernels/df_mul_x86.c tests/kernels/live.h build/df_mul-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/df_mul-x86_64.o -lm -o $@

df-mul-text: proof build/df_mul-x86_64.o build/test-df-mul-x86
	python3 tools/check_text.py AsIf.X86.DFMul.bytesDFMul16 as_if_df_mul16_avx512 build/df_mul-x86_64.o build/test-df-mul-x86
	./build/test-df-mul-x86

build/df_add-x86_64.o: kernels/x86_64/df_add.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-df-add-x86: tests/kernels/df_add_x86.c tests/kernels/live.h build/df_add-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/df_add-x86_64.o -lm -o $@

df-add-text: proof build/df_add-x86_64.o build/test-df-add-x86
	python3 tools/check_text.py AsIf.X86.DFAdd.bytesDFAdd16 as_if_df_add16_avx512 build/df_add-x86_64.o build/test-df-add-x86
	./build/test-df-add-x86

build/eft_comp_fma-x86_64.o: kernels/x86_64/eft_comp_fma.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-eft-comp-fma-x86: tests/kernels/eft_comp_fma_x86.c tests/kernels/live.h build/eft_comp_fma-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/eft_comp_fma-x86_64.o -lm -o $@

eft-comp-fma-text: proof build/eft_comp_fma-x86_64.o build/test-eft-comp-fma-x86
	python3 tools/check_text.py AsIf.X86.EFTCompFMA.bytesEFTCompFMA16 as_if_eft_comp_fma16_avx512 build/eft_comp_fma-x86_64.o build/test-eft-comp-fma-x86
	./build/test-eft-comp-fma-x86

build/eft_twoprod-x86_64.o: kernels/x86_64/eft_twoprod.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-eft-twoprod-x86: tests/kernels/eft_twoprod_x86.c tests/kernels/live.h build/eft_twoprod-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/eft_twoprod-x86_64.o -lm -o $@

eft-twoprod-text: proof build/eft_twoprod-x86_64.o build/test-eft-twoprod-x86
	python3 tools/check_text.py AsIf.X86.EFT2Prod.bytesEFT2Prod16 as_if_eft_twoprod16_avx512 build/eft_twoprod-x86_64.o build/test-eft-twoprod-x86
	./build/test-eft-twoprod-x86

.PHONY: eft-twosum-abs-text
check: eft-twosum-abs-text

build/eft_twosum_abs-x86_64.o: kernels/x86_64/eft_twosum_abs.S | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-eft-twosum-abs: tests/kernels/eft_twosum_abs.c tests/kernels/live.h build/eft_twosum_abs-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512dq $< build/eft_twosum_abs-x86_64.o -o $@

build/test-eft-twosum-family: tests/cross/twosum.c tests/cross/report.h build/eft_twosum_abs-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -DASIF_ABS $< build/eft_twosum_abs-x86_64.o -o $@

eft-twosum-abs-text: proof build/eft_twosum_abs-x86_64.o build/test-eft-twosum-abs build/test-eft-twosum-family
	python3 tools/check_text.py AsIf.X86.AbsTwoSum.bytes as_if_eft_twosum_abs16_avx512 build/eft_twosum_abs-x86_64.o build/test-eft-twosum-abs
	./build/test-eft-twosum-abs
	./build/test-eft-twosum-family

build/eft_twosum-x86_64.o: kernels/x86_64/eft_twosum.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-eft-twosum-x86: tests/kernels/eft_twosum_x86.c tests/kernels/live.h build/eft_twosum-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/eft_twosum-x86_64.o -lm -o $@

eft-twosum-text: proof build/eft_twosum-x86_64.o build/test-eft-twosum-x86
	python3 tools/check_text.py AsIf.X86.EFT2Sum.bytesEFT2Sum16 as_if_eft_twosum16_avx512 build/eft_twosum-x86_64.o build/test-eft-twosum-x86
	./build/test-eft-twosum-x86

build/axpby-x86_64.o: kernels/x86_64/axpby.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-axpby-x86: tests/kernels/axpby_x86.c tests/kernels/live.h build/axpby-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/axpby-x86_64.o -lm -o $@

axpby-text: proof build/axpby-x86_64.o build/test-axpby-x86
	python3 tools/check_text.py AsIf.X86.AXPBY.bytesAXPBY16 as_if_axpby16_avx512 build/axpby-x86_64.o build/test-axpby-x86
	./build/test-axpby-x86

build/momentum_sgd-x86_64.o: kernels/x86_64/momentum_sgd.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-momentum-sgd-x86: tests/kernels/momentum_sgd_x86.c tests/kernels/live.h build/momentum_sgd-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/momentum_sgd-x86_64.o -lm -o $@

momentum-sgd-text: proof build/momentum_sgd-x86_64.o build/test-momentum-sgd-x86
	python3 tools/check_text.py AsIf.X86.MomentumSGD.bytesMomentumSGD16 as_if_momentum_sgd16_avx512 build/momentum_sgd-x86_64.o build/test-momentum-sgd-x86
	./build/test-momentum-sgd-x86

build/swiglu_bwd-x86_64.o: kernels/x86_64/swiglu_bwd.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-swiglu-bwd-x86: tests/kernels/swiglu_bwd_x86.c tests/kernels/live.h build/swiglu_bwd-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/swiglu_bwd-x86_64.o -lm -o $@

swiglu-bwd-text: proof build/swiglu_bwd-x86_64.o build/test-swiglu-bwd-x86
	python3 tools/check_text.py AsIf.X86.SwiGLUBwd.bytesSwiGLUBwd16 as_if_swiglu_bwd16_avx512 build/swiglu_bwd-x86_64.o build/test-swiglu-bwd-x86
	./build/test-swiglu-bwd-x86

build/mse_sq-x86_64.o: kernels/x86_64/mse_sq.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-mse-sq-x86: tests/kernels/mse_sq_x86.c tests/kernels/live.h build/mse_sq-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/mse_sq-x86_64.o -lm -o $@

mse-sq-text: proof build/mse_sq-x86_64.o build/test-mse-sq-x86
	python3 tools/check_text.py AsIf.X86.MSESq.bytesMSESq16 as_if_mse_sq16_avx512 build/mse_sq-x86_64.o build/test-mse-sq-x86
	./build/test-mse-sq-x86

build/power_spec-x86_64.o: kernels/x86_64/power_spec.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-power-spec-x86: tests/kernels/power_spec_x86.c tests/kernels/live.h build/power_spec-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/power_spec-x86_64.o -lm -o $@

power-spec-text: proof build/power_spec-x86_64.o build/test-power-spec-x86
	python3 tools/check_text.py AsIf.X86.PowerSpec.bytesPowerSpec16 as_if_power_spec16_avx512 build/power_spec-x86_64.o build/test-power-spec-x86
	./build/test-power-spec-x86

build/ce_bwd-x86_64.o: kernels/x86_64/ce_bwd.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-ce-bwd-x86: tests/kernels/ce_bwd_x86.c tests/kernels/live.h build/ce_bwd-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/ce_bwd-x86_64.o -lm -o $@

ce-bwd-text: proof build/ce_bwd-x86_64.o build/test-ce-bwd-x86
	python3 tools/check_text.py AsIf.X86.CrossEntropyBwd.bytesCEBwd16 as_if_ce_bwd16_avx512 build/ce_bwd-x86_64.o build/test-ce-bwd-x86
	./build/test-ce-bwd-x86

build/layernorm_bwd-x86_64.o: kernels/x86_64/layernorm_bwd.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-layernorm-bwd-x86: tests/kernels/layernorm_bwd_x86.c tests/kernels/live.h build/layernorm_bwd-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/layernorm_bwd-x86_64.o -lm -o $@

layernorm-bwd-text: proof build/layernorm_bwd-x86_64.o build/test-layernorm-bwd-x86
	python3 tools/check_text.py AsIf.X86.LayerNormBwd.bytesLayerNormBwd16 as_if_layernorm_bwd16_avx512 build/layernorm_bwd-x86_64.o build/test-layernorm-bwd-x86
	./build/test-layernorm-bwd-x86

build/flash_bwd_ds-x86_64.o: kernels/x86_64/flash_bwd_ds.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-flash-bwd-ds-x86: tests/kernels/flash_bwd_ds_x86.c tests/kernels/live.h build/flash_bwd_ds-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/flash_bwd_ds-x86_64.o -lm -o $@

flash-bwd-ds-text: proof build/flash_bwd_ds-x86_64.o build/test-flash-bwd-ds-x86
	python3 tools/check_text.py AsIf.X86.FlashBwdDS.bytesFlashBwdDS16 as_if_flash_bwd_ds16_avx512 build/flash_bwd_ds-x86_64.o build/test-flash-bwd-ds-x86
	./build/test-flash-bwd-ds-x86

build/rmsnorm_bwd-x86_64.o: kernels/x86_64/rmsnorm_bwd.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-rmsnorm-bwd-x86: tests/kernels/rmsnorm_bwd_x86.c tests/kernels/live.h build/rmsnorm_bwd-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/rmsnorm_bwd-x86_64.o -lm -o $@

rmsnorm-bwd-text: proof build/rmsnorm_bwd-x86_64.o build/test-rmsnorm-bwd-x86
	python3 tools/check_text.py AsIf.X86.RMSNormBwd.bytesRMSNormBwd16 as_if_rmsnorm_bwd16_avx512 build/rmsnorm_bwd-x86_64.o build/test-rmsnorm-bwd-x86
	./build/test-rmsnorm-bwd-x86

build/res_add_scale-x86_64.o: kernels/x86_64/res_add_scale.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-res-add-scale-x86: tests/kernels/res_add_scale_x86.c tests/kernels/live.h build/res_add_scale-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/res_add_scale-x86_64.o -lm -o $@

res-add-scale-text: proof build/res_add_scale-x86_64.o build/test-res-add-scale-x86
	python3 tools/check_text.py AsIf.X86.ResAddScale.bytesResAddScale16 as_if_res_add_scale16_avx512 build/res_add_scale-x86_64.o build/test-res-add-scale-x86
	./build/test-res-add-scale-x86

build/cmul_conj-x86_64.o: kernels/x86_64/cmul_conj.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-cmul-conj-x86: tests/kernels/cmul_conj_x86.c tests/kernels/live.h build/cmul_conj-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/cmul_conj-x86_64.o -lm -o $@

cmul-conj-text: proof build/cmul_conj-x86_64.o build/test-cmul-conj-x86
	python3 tools/check_text.py AsIf.X86.CMulConj.bytesCMulConj16 as_if_cmul_conj16_avx512 build/cmul_conj-x86_64.o build/test-cmul-conj-x86
	./build/test-cmul-conj-x86

build/cfg_lerp-x86_64.o: kernels/x86_64/cfg_lerp.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-cfg-lerp-x86: tests/kernels/cfg_lerp_x86.c tests/kernels/live.h build/cfg_lerp-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/cfg_lerp-x86_64.o -lm -o $@

cfg-lerp-text: proof build/cfg_lerp-x86_64.o build/test-cfg-lerp-x86
	python3 tools/check_text.py AsIf.X86.CFGLerp.bytesCFGLerp16 as_if_cfg_lerp16_avx512 build/cfg_lerp-x86_64.o build/test-cfg-lerp-x86
	./build/test-cfg-lerp-x86

build/flash_attn_vacc-x86_64.o: kernels/x86_64/flash_attn_vacc.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-flash-attn-vacc-x86: tests/kernels/flash_attn_vacc_x86.c tests/kernels/live.h build/flash_attn_vacc-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/flash_attn_vacc-x86_64.o -lm -o $@

flash-attn-vacc-text: proof build/flash_attn_vacc-x86_64.o build/test-flash-attn-vacc-x86
	python3 tools/check_text.py AsIf.X86.FlashAttnVAcc.bytesFlashAttnVAcc16 as_if_flash_attn_vacc16_avx512 build/flash_attn_vacc-x86_64.o build/test-flash-attn-vacc-x86
	./build/test-flash-attn-vacc-x86

build/lora_merge-x86_64.o: kernels/x86_64/lora_merge.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-lora-merge-x86: tests/kernels/lora_merge_x86.c tests/kernels/live.h build/lora_merge-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/lora_merge-x86_64.o -lm -o $@

lora-merge-text: proof build/lora_merge-x86_64.o build/test-lora-merge-x86
	python3 tools/check_text.py AsIf.X86.LoRAMerge.bytesLoRAMerge16 as_if_lora_merge16_avx512 build/lora_merge-x86_64.o build/test-lora-merge-x86
	./build/test-lora-merge-x86

build/moe_top2_merge-x86_64.o: kernels/x86_64/moe_top2_merge.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-moe-top2-merge-x86: tests/kernels/moe_top2_merge_x86.c tests/kernels/live.h build/moe_top2_merge-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/moe_top2_merge-x86_64.o -lm -o $@

moe-top2-merge-text: proof build/moe_top2_merge-x86_64.o build/test-moe-top2-merge-x86
	python3 tools/check_text.py AsIf.X86.MoETop2Merge.bytesMoETop2Merge16 as_if_moe_top2_merge16_avx512 build/moe_top2_merge-x86_64.o build/test-moe-top2-merge-x86
	./build/test-moe-top2-merge-x86

build/swiglu_res-x86_64.o: kernels/x86_64/swiglu_res.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-swiglu-res-x86: tests/kernels/swiglu_res_x86.c tests/kernels/live.h build/swiglu_res-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/swiglu_res-x86_64.o -lm -o $@

swiglu-res-text: proof build/swiglu_res-x86_64.o build/test-swiglu-res-x86
	python3 tools/check_text.py AsIf.X86.SwiGLURes.bytesSwiGLURes16 as_if_swiglu_res16_avx512 build/swiglu_res-x86_64.o build/test-swiglu-res-x86
	./build/test-swiglu-res-x86

build/adamw_weight_update-x86_64.o: kernels/x86_64/adamw_weight_update.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-adamw-weight-update-x86: tests/kernels/adamw_weight_update_x86.c tests/kernels/live.h build/adamw_weight_update-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/adamw_weight_update-x86_64.o -lm -o $@

adamw-weight-update-text: proof build/adamw_weight_update-x86_64.o build/test-adamw-weight-update-x86
	python3 tools/check_text.py AsIf.X86.AdamWWeightUpdate.bytesAdamWUpdate16 as_if_adamw_weight_update16_avx512 build/adamw_weight_update-x86_64.o build/test-adamw-weight-update-x86
	./build/test-adamw-weight-update-x86

build/attn_score_shift-x86_64.o: kernels/x86_64/attn_score_shift.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-attn-score-shift-x86: tests/kernels/attn_score_shift_x86.c tests/kernels/live.h build/attn_score_shift-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/attn_score_shift-x86_64.o -lm -o $@

attn-score-shift-text: proof build/attn_score_shift-x86_64.o build/test-attn-score-shift-x86
	python3 tools/check_text.py AsIf.X86.AttnScoreShift.bytesAttnScore16 as_if_attn_score_shift16_avx512 build/attn_score_shift-x86_64.o build/test-attn-score-shift-x86
	./build/test-attn-score-shift-x86

build/adamw_moments-x86_64.o: kernels/x86_64/adamw_moments.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-adamw-moments-x86: tests/kernels/adamw_moments_x86.c tests/kernels/live.h build/adamw_moments-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/adamw_moments-x86_64.o -lm -o $@

adamw-moments-text: proof build/adamw_moments-x86_64.o build/test-adamw-moments-x86
	python3 tools/check_text.py AsIf.X86.AdamWMoments.bytesAdamW16 as_if_adamw_moments16_avx512 build/adamw_moments-x86_64.o build/test-adamw-moments-x86
	./build/test-adamw-moments-x86

build/comp_sgd-x86_64.o: kernels/x86_64/comp_sgd.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-comp-sgd-x86: tests/kernels/comp_sgd_x86.c tests/kernels/live.h build/comp_sgd-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/comp_sgd-x86_64.o -lm -o $@

comp-sgd-text: proof build/comp_sgd-x86_64.o build/test-comp-sgd-x86
	python3 tools/check_text.py AsIf.X86.CompSGD.bytesCompSgd16 as_if_comp_sgd16_avx512 build/comp_sgd-x86_64.o build/test-comp-sgd-x86
	./build/test-comp-sgd-x86

build/trsm_update-x86_64.o: kernels/x86_64/trsm_update.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-trsm-update-x86: tests/kernels/trsm_update_x86.c tests/kernels/live.h build/trsm_update-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/trsm_update-x86_64.o -lm -o $@

trsm-update-text: proof build/trsm_update-x86_64.o build/test-trsm-update-x86
	python3 tools/check_text.py AsIf.X86.TRSMUpdate.bytesTrsm16 as_if_trsm_update16_avx512 build/trsm_update-x86_64.o build/test-trsm-update-x86
	./build/test-trsm-update-x86

build/layernorm_affine-x86_64.o: kernels/x86_64/layernorm_affine.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-ln-affine-x86: tests/kernels/layernorm_affine_x86.c tests/kernels/live.h build/layernorm_affine-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/layernorm_affine-x86_64.o -lm -o $@

ln-affine-text: proof build/layernorm_affine-x86_64.o build/test-ln-affine-x86
	python3 tools/check_text.py AsIf.X86.LayerNormAffine.bytesAffine16 as_if_ln_affine16_avx512 build/layernorm_affine-x86_64.o build/test-ln-affine-x86
	./build/test-ln-affine-x86

build/fft_bfly-x86_64.o: kernels/x86_64/fft_bfly.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-fft-bfly-x86: tests/kernels/fft_bfly_x86.c tests/kernels/live.h build/fft_bfly-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/fft_bfly-x86_64.o -lm -o $@

fft-bfly-text: proof build/fft_bfly-x86_64.o build/test-fft-bfly-x86
	python3 tools/check_text.py AsIf.X86.FFTBfly.bytesBfly16 as_if_fft_bfly16_avx512 build/fft_bfly-x86_64.o build/test-fft-bfly-x86
	./build/test-fft-bfly-x86

build/rope-x86_64.o: kernels/x86_64/rope.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-rope-x86: tests/kernels/rope_x86.c tests/kernels/live.h build/rope-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< build/rope-x86_64.o -lm -o $@

rope-text: proof build/rope-x86_64.o build/test-rope-x86
	python3 tools/check_text.py AsIf.X86.RoPE.bytesRope16 as_if_rope16_avx512 build/rope-x86_64.o build/test-rope-x86
	./build/test-rope-x86

build/online_rescale-x86_64.o: kernels/x86_64/online_rescale.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-llm-softmax: tests/kernels/llm_softmax.c kernels/x86_64/llm_softmax.h kernels/x86_64/scale_down.h tests/kernels/live.h build/online_rescale-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f -mavx512vl -mavx512bw -mavx512dq $< build/online_rescale-x86_64.o -lm -lmvec -o $@

llm-softmax: build/test-llm-softmax
	./$<

online-rescale-text: proof build/online_rescale-x86_64.o build/test-llm-softmax
	python3 tools/check_text.py AsIf.X86.OnlineRescale.bytesRescale16 as_if_online_rescale_add16 build/online_rescale-x86_64.o build/test-llm-softmax

build/hypot_lt-x86_64.o: kernels/x86_64/hypot_lt.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/hypot_cr-x86_64.o: kernels/x86_64/hypot_cr.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-hypot: tests/kernels/hypot.c kernels/x86_64/hypot.h tests/kernels/live.h build/hypot_lt-x86_64.o build/hypot_cr-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -mavx512f -mavx512vl -mavx512bw -mavx512dq $< build/hypot_lt-x86_64.o build/hypot_cr-x86_64.o -lm -o $@

build/test-cbrt: tests/kernels/cbrt.c kernels/x86_64/cbrt.h kernels/targets.mk | build
	clang $(FLAGS) -mavx512f -mavx512vl -mavx512bw -mavx512dq $< -lm -o $@

cbrt: build/test-cbrt
	./$<

cbrt-all: build/test-cbrt
	./$< --all

build/hypot-widen: tests/kernels/hypot_widen.c kernels/hypot_midpoint.h kernels/x86_64/hypot.h build/hypot_cr-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -march=x86-64-v4 $< build/hypot_cr-x86_64.o -lm -o $@

.PHONY: hypot-widen
hypot-widen: build/hypot-widen
	./$<

hypot: build/test-hypot hypot-widen
	./$<

hypot-text: proof build/hypot_lt-x86_64.o build/hypot_cr-x86_64.o build/test-hypot
	python3 tools/check_text.py AsIf.X86.HypotBlock.bytes32 as_if_hypotf_lt_block16 build/hypot_lt-x86_64.o build/test-hypot
	python3 tools/check_text.py AsIf.X86.HypotLoop.bytesRow32 as_if_hypotf_lt_row build/hypot_lt-x86_64.o build/test-hypot
	python3 tools/check_text.py AsIf.X86.HypotBlock.bytes64 as_if_hypot_lt_block8 build/hypot_lt-x86_64.o build/test-hypot
	python3 tools/check_text.py AsIf.X86.HypotLoop64.bytesRow64 as_if_hypot_lt_row build/hypot_lt-x86_64.o build/test-hypot
	python3 tools/check_text.py AsIf.X86.HypotF64Block.bytesF64Block8 as_if_hypotf_lt_f64_block8 build/hypot_lt-x86_64.o build/test-hypot
	python3 tools/check_text.py AsIf.X86.HypotCRBlock.bytesCR32 as_if_hypotf_cr_block8 build/hypot_cr-x86_64.o build/test-hypot

build/x86-isa: tests/isa/x86_isa.c tests/isa/x86_isa.S kernels/targets.mk | build
	clang $(FLAGS) -mavx512f -mavx512vl -mavx512bw -mavx512dq $< tests/isa/x86_isa.S -o $@

.PHONY: x86-isa-record
x86-isa-record: proof build/x86-isa
	python3 -BO tests/isa/x86_capture.py build/x86-isa

x86-isa: proof build/x86-isa
	python3 -BO tests/isa/x86_capture.py build/x86-isa --execute

.PHONY: x86-zmm
build/x86-zmm: tests/isa/x86_zmm.c kernels/targets.mk | build
	clang $(FLAGS) -mavx512f $< -o $@

x86-zmm: proof build/x86-zmm
	python3 -BO tests/isa/x86_zmm.py execute build/x86-zmm

DOT_TILES := build/dot-x86_64.o build/dot-narrow.o
DOT_HEADERS := kernels/x86_64/dot.h tests/kernels/live.h tests/kernels/dot_text.h
DOT_DEPS := tests/kernels/dot.c tests/kernels/dot_reference.h $(DOT_HEADERS) $(DOT_TILES) kernels/targets.mk

build/test-dot: $(DOT_DEPS)
	clang $(FLAGS) $< $(DOT_TILES) -o $@

dot: build/test-dot
	./$<

define CHECK_TILES
python3 tools/check_text.py AsIf.X86.Dot.bytes as_if_bf16_4x2 build/dot-x86_64.o $(1)
python3 tools/check_text.py AsIf.X86.Dot.Narrow.bytes as_if_bf16_4x2_narrow build/dot-narrow.o $(1)
endef

dot-text: proof build/test-dot build/tile-isa
	$(call CHECK_TILES,build/test-dot build/tile-isa)

build/dot-isa: tests/isa/dot.c kernels/targets.mk | build
	clang $(FLAGS) $< -o $@

dot-isa: proof build/dot-isa
	./build/dot-isa | lake env lean --run tests/isa/Dot.lean

build/merge-isa: tests/isa/merge.c kernels/targets.mk | build
	clang $(FLAGS) $< -o $@

merge-isa: build/merge-isa
	./$<

merge-all: build/merge-isa
	./$< --all

build/tile-isa: tests/isa/tile.c tests/isa/tile.S $(DOT_HEADERS) $(DOT_TILES) kernels/targets.mk
	clang $(FLAGS) $< tests/isa/tile.S $(DOT_TILES) -o $@

tile-isa: proof build/tile-isa
	./build/tile-isa | lake env lean --run tests/isa/Tile.lean

$(DOT_TILES): kernels/x86_64/dot.S kernels/targets.mk | build
	clang $(if $(filter build/dot-narrow.o,$@),-DNARROW_MERGE) -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/divide-isa: tests/isa/divide.c tests/llvm/divide_oracle.h kernels/targets.mk | build
	clang $(FLAGS) -fno-math-errno $< -o $@

build/residual-isa: tests/isa/residual.c tests/llvm/divide_oracle.h experiments/divide/plan.h kernels/targets.mk | build
	clang $(FLAGS) -fno-math-errno $< -o $@

build/promote-isa: tests/isa/promote.c tests/llvm/divide_oracle.h experiments/divide/promote.h kernels/targets.mk | build
	clang $(FLAGS) -fno-math-errno $< -o $@

promote-isa: proof build/promote-isa
	./build/promote-isa | lake env lean --run tests/isa/Promote.lean

promote-all: build/promote-isa
	./$< --all

build/iou-isa: tests/isa/iou.c experiments/nms/iou.h experiments/divide/plan.h \
		experiments/divide/promote.h tests/llvm/divide_oracle.h kernels/targets.mk | build
	clang $(FLAGS) -fno-math-errno $< -o $@

iou-isa: proof build/iou-isa
	./build/iou-isa | lake env lean --run tests/isa/IoU.lean

iou-all: build/iou-isa
	./$< --all

.PHONY: divide-core-isa
divide-core-isa: proof build/divide-isa
	./build/divide-isa | lake env lean --run tests/isa/Division.lean

divide-isa: divide-core-isa build/residual-isa promote-isa
	./build/residual-isa | lake env lean --run tests/isa/Residual.lean

build/difference-isa: tests/isa/difference.c tests/llvm/difference_cases.h \
		tests/llvm/subtract.h tests/llvm/divide_oracle.h kernels/targets.mk | build
	clang $(FLAGS) -fno-math-errno $< -o $@

difference-isa: proof build/difference-isa
	./build/difference-isa | lake env lean --run tests/isa/Difference.lean

difference-all: build/difference-isa
	./$< --all

build/rms-isa: tests/isa/rms.c experiments/rms/cut.h kernels/targets.mk | build
	clang $(FLAGS) -fno-math-errno $< -o $@

rms-isa: proof build/rms-isa
	./build/rms-isa | lake env lean --run tests/isa/RMS.lean
	./build/rms-isa --bulk

rms-all: build/rms-isa
	./build/rms-isa --all

build/fused-isa: tests/isa/fused.c kernels/targets.mk | build
	clang $(FLAGS) $< -o $@

fused-isa: proof build/fused-isa
	./build/fused-isa | lake env lean --run tests/isa/Fused.lean

build/packed.o: experiments/bf16/packed.c experiments/bf16/packed.h kernels/targets.mk | build
	clang $(FLAGS) $(PACKED_ISA) -c $< -o $@
PACKED_DEPS := tests/kernels/packed.c build/packed.o $(ROW_OBJECTS) tests/kernels/vectors.h tests/kernels/live.h kernels/targets.mk
build/test-packed: $(PACKED_DEPS)
	clang $(FLAGS) $< build/packed.o $(ROW_OBJECTS) -o $@

packed: build/test-packed
	./$<

row-text: proof build/test-packed build/packed-isa build/test-schedules
	python3 tools/check_text.py AsIf.X86.BF16Row.bytes as_if_bf16_row build/row-x86_64.o build/test-packed build/packed-isa build/test-schedules
	python3 tools/check_text.py AsIf.X86.BF16Masked.bytes as_if_bf16_masked build/row-masked-x86_64.o build/test-packed build/packed-isa build/test-schedules

build/packed-isa: tests/isa/packed.c tests/isa/packed.S $(ROW_OBJECTS) tests/kernels/vectors.h tests/kernels/live.h kernels/targets.mk
	clang $(FLAGS) $< tests/isa/packed.S $(ROW_OBJECTS) -o $@

packed-isa: proof build/packed-isa
	./build/packed-isa | lake env lean --run tests/isa/Packed.lean

packed-all: build/test-packed
	./$< --all
endif
endif

$(VK): kernels/vulkan/bf16.spvasm kernels/targets.mk | build
	spirv-as --target-env vulkan1.1 $< -o $@

shader: $(VK)
	spirv-val --target-env vulkan1.1 $<
	spirv-dis $< -o build/bf16.spv.dis

.PHONY: shader-image shader-check gpu-capture gpu-all gpu-evidence rdna-fetch
check: shader-image
shader-image: proof shader
	python3 -B tools/check_shader.py --image-only

shader-check: proof shader
	python3 -B tools/check_shader.py

rdna-fetch:
	python3 -B tools/reference.py rdna

gpu-evidence: proof shader
	python3 -B tools/replay_radv.py $(if $(RDNA_XML),--xml "$(RDNA_XML)")

build/test-radv: $(GPU_TEST) tests/kernels/vulkan_capture.h tests/kernels/vectors.h kernels/targets.mk | build
	clang $(FLAGS) -DAS_IF_CAPTURE $< -lvulkan $$(pkg-config --cflags --libs libcrypto) -o $@

gpu-capture gpu-all: proof gpu-isa build/test-radv
	VK_DRIVER_FILES=$(call ICD,radeon) python3 -B tools/check_radv.py $(if $(filter gpu-all,$@),--all)

build/test-vulkan: $(GPU_TEST) tests/kernels/vectors.h kernels/targets.mk | build
	clang $(FLAGS) $< -lvulkan -o $@

gpu: shader build/test-vulkan
	./build/test-vulkan $(VK)

gpu-amd: shader build/test-vulkan
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan $(VK)

gpu-soft: shader build/test-vulkan
	VK_DRIVER_FILES=$(call ICD,lvp) ./build/test-vulkan $(VK) --software

HYPOT_SPVS := build/hypot_lt_core.spv build/hypot_lt_asif.spv build/hypot_lt_base.spv build/hypot_lt_f64.spv \
	build/hypot_pair_asif.spv build/hypot_pair_base.spv build/hypot_pair_f64.spv

build/hypot_%.spv: kernels/vulkan/hypot_%.spvasm kernels/targets.mk | build
	spirv-as --target-env vulkan1.1 $< -o $@
	spirv-val --target-env vulkan1.1 $@

build/test-vulkan-hypot: tests/kernels/vulkan_hypot.c tests/kernels/vulkan_sync.h tests/kernels/hypot_exact.h kernels/targets.mk | build
	clang $(FLAGS) $< -lvulkan -lm -o $@

.PHONY: gpu-hypot-soft gpu-hypot gpu-hypot-bench gpu-hypot-isa
check: gpu-hypot-soft
gpu-hypot-soft: $(HYPOT_SPVS) build/test-vulkan-hypot
	LP_NUM_THREADS=1 VK_DRIVER_FILES=$(call ICD,lvp) python3 -BO tests/kernels/vulkan_hypot_controls.py

gpu-hypot: $(HYPOT_SPVS) build/test-vulkan-hypot
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-hypot build

gpu-hypot-bench: $(HYPOT_SPVS) build/test-vulkan-hypot
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-hypot --bench --pair build

gpu-hypot-isa: proof $(HYPOT_SPVS) build/test-vulkan-hypot
	python3 -B tools/check_radv_hypot.py

CBRT_SPVS := build/cbrtf_cr.spv build/cbrtf_base.spv
build/cbrtf_%.spv: kernels/vulkan/cbrtf_%.spvasm kernels/targets.mk | build
	spirv-as --target-env vulkan1.1 $< -o $@
	spirv-val --target-env vulkan1.1 $@

build/test-vulkan-cbrt: tests/kernels/vulkan_cbrt.c tests/kernels/vulkan_sync.h \
        tests/kernels/vulkan_queue.h tests/oracle/cube_midpoint.h kernels/cuda/root_check.h kernels/targets.mk | build
	clang $(FLAGS) $< -lvulkan -o $@

.PHONY: gpu-cbrt-soft gpu-cbrt-all gpu-cbrt-bench gpu-cbrt-special
check: gpu-cbrt-soft
gpu-cbrt-soft: $(CBRT_SPVS) build/test-vulkan-cbrt
	VK_DRIVER_FILES=$(call ICD,lvp) ./build/test-vulkan-cbrt --software build
	LP_NUM_THREADS=1 VK_DRIVER_FILES=$(call ICD,lvp) ./build/test-vulkan-cbrt --software --nonfinite build
	LP_NUM_THREADS=1 VK_DRIVER_FILES=$(call ICD,lvp) python3 -BO tests/oracle/cube_controls.py

gpu-cbrt-special: $(CBRT_SPVS) build/test-vulkan-cbrt
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-cbrt --nonfinite build

gpu-cbrt-all: $(CBRT_SPVS) build/test-vulkan-cbrt
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-cbrt --all build

gpu-cbrt-bench: $(CBRT_SPVS) build/test-vulkan-cbrt
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-cbrt --bench build

EXPLOG_SPVS := build/explog_gpu_asif.spv build/explog_gpu_base.spv
build/explog_gpu_%.spv: kernels/vulkan/explog_gpu_%.spvasm kernels/targets.mk | build
	spirv-as --target-env vulkan1.1 $< -o $@
	spirv-val --target-env vulkan1.1 $@

build/test-vulkan-explog: tests/kernels/vulkan_explog.c tests/kernels/vulkan_sync.h tests/kernels/vulkan_queue.h kernels/targets.mk | build
	clang $(FLAGS) $< -lvulkan -lm -o $@

.PHONY: gpu-explog-soft gpu-explog gpu-explog-bench
check: gpu-explog-soft
gpu-explog-soft: $(EXPLOG_SPVS) build/test-vulkan-explog
	LP_NUM_THREADS=1 VK_DRIVER_FILES=$(call ICD,lvp) python3 -BO tests/kernels/vulkan_explog_controls.py

gpu-explog: $(EXPLOG_SPVS) build/test-vulkan-explog
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-explog build

gpu-explog-bench: $(EXPLOG_SPVS) build/test-vulkan-explog
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-explog --bench build

LLM_SPIRV := tools/llm_spirv.py kernels/vulkan/rn32.spvinc kernels/targets.mk

build/llm_%.spv: kernels/vulkan/llm_%.spvasm $(LLM_SPIRV) | build
	python3 -B tools/llm_spirv.py $< >$@.s
	spirv-as --target-env vulkan1.1 $@.s -o $@
	spirv-val --target-env vulkan1.1 $@

build/llm_%.strict.spv: kernels/vulkan/llm_%.spvasm $(LLM_SPIRV) | build
	python3 -B tools/llm_spirv.py --strict $< >$@.s
	spirv-as --target-env vulkan1.1 $@.s -o $@
	spirv-val --target-env vulkan1.1 $@

LLM_STRICT := $(patsubst kernels/vulkan/%.spvasm,build/%.strict.spv,$(wildcard kernels/vulkan/llm_*.spvasm))
.PHONY: llm-spirv-strict
llm-spirv-strict: $(LLM_STRICT)
	python3 -BO tests/inference/strict_modules.py $^
check: llm-spirv-strict

build/test-vulkan-llm-softmax: tests/kernels/vulkan_llm_softmax.c tests/kernels/vulkan_llm.h tests/kernels/vulkan_queue.h tests/kernels/vulkan_sync.h \
        tests/kernels/vulkan_llm_check.h kernels/x86_64/llm_softmax.h kernels/x86_64/scale_down.h kernels/targets.mk | build
	clang $(FLAGS) $< -lvulkan -lm -o $@

.PHONY: gpu-llm-soft gpu-llm
check: gpu-llm-soft
gpu-llm-soft: build/llm_softmax_pow2.spv build/test-vulkan-llm-softmax
	VK_DRIVER_FILES=$(call ICD,lvp) ./build/test-vulkan-llm-softmax --software build/llm_softmax_pow2.spv

gpu-llm: build/llm_softmax_pow2.spv build/test-vulkan-llm-softmax
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-llm-softmax build/llm_softmax_pow2.spv

build/rmsnorm-x86_64.o: kernels/x86_64/rmsnorm.S kernels/targets.mk | build
	clang -c $< -o $@

build/test-llm-rmsnorm: tests/kernels/llm_rmsnorm.c kernels/x86_64/llm_rmsnorm.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/llm_rmsnorm.c build/rmsnorm-x86_64.o -lm -o $@

.PHONY: llm-rmsnorm rmsnorm-text
check: llm-rmsnorm rmsnorm-text
llm-rmsnorm: build/test-llm-rmsnorm
	./build/test-llm-rmsnorm

rmsnorm-text: proof build/rmsnorm-x86_64.o build/test-llm-rmsnorm
	python3 tools/check_text.py AsIf.X86.RMSNorm.bytesSq32 as_if_rmsnorm_sq32_loop build/rmsnorm-x86_64.o build/test-llm-rmsnorm
	python3 tools/check_text.py AsIf.X86.RMSNorm.bytesScale32 as_if_rmsnorm_scale32_loop build/rmsnorm-x86_64.o build/test-llm-rmsnorm

build/test-vulkan-llm-rmsnorm: tests/kernels/vulkan_llm_rmsnorm.c tests/cross/rms_rows.h tests/kernels/vulkan_llm.h tests/kernels/vulkan_queue.h tests/kernels/vulkan_sync.h kernels/x86_64/llm_rmsnorm.h kernels/targets.mk | build
	clang $(FLAGS) tests/kernels/vulkan_llm_rmsnorm.c -lvulkan -lm -o $@

.PHONY: gpu-rmsnorm-soft gpu-rmsnorm
check: gpu-rmsnorm-soft
gpu-rmsnorm-soft: build/llm_rmsnorm_32.spv build/test-vulkan-llm-rmsnorm
	VK_DRIVER_FILES=$(call ICD,lvp) ./build/test-vulkan-llm-rmsnorm build/llm_rmsnorm_32.spv --soft
	VK_DRIVER_FILES=$(call ICD,lvp) python3 -B tests/cross/rms_rows.py build/test-vulkan-llm-rmsnorm build/llm_rmsnorm_32.spv --soft

gpu-rmsnorm: build/llm_rmsnorm_32.spv build/test-vulkan-llm-rmsnorm
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-llm-rmsnorm build/llm_rmsnorm_32.spv
	VK_DRIVER_FILES=$(call ICD,radeon) python3 -B tests/cross/rms_rows.py build/test-vulkan-llm-rmsnorm build/llm_rmsnorm_32.spv

build/quantdot_vnni-x86_64.o: kernels/x86_64/quantdot_vnni.S kernels/targets.mk | build
	clang -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/test-llm-quantdot: tests/kernels/llm_quantdot.c kernels/x86_64/llm_quantdot.h build/quantdot_vnni-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/llm_quantdot.c build/quantdot_vnni-x86_64.o -lm -o $@

.PHONY: llm-quantdot quantdot-text
check: llm-quantdot quantdot-text
llm-quantdot: build/test-llm-quantdot
	./build/test-llm-quantdot

quantdot-text: proof build/quantdot_vnni-x86_64.o build/test-llm-quantdot
	python3 tools/check_text.py AsIf.X86.QuantDot.bytes as_if_vnni_dot64_loop build/quantdot_vnni-x86_64.o build/test-llm-quantdot

build/test-vulkan-llm-q4-q8: tests/kernels/vulkan_llm_q4_q8.c tests/kernels/vulkan_llm.h tests/kernels/vulkan_queue.h tests/kernels/vulkan_sync.h kernels/x86_64/llm_quantdot.h \
        tests/kernels/vulkan_llm_check.h kernels/targets.mk | build
	clang $(FLAGS) tests/kernels/vulkan_llm_q4_q8.c -lvulkan -lm -o $@

.PHONY: gpu-quantdot-soft gpu-quantdot
check: gpu-quantdot-soft
gpu-quantdot-soft: build/llm_q4_q8.spv build/test-vulkan-llm-q4-q8
	VK_DRIVER_FILES=$(call ICD,lvp) ./build/test-vulkan-llm-q4-q8 --software build/llm_q4_q8.spv

gpu-quantdot: build/llm_q4_q8.spv build/test-vulkan-llm-q4-q8
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-llm-q4-q8 build/llm_q4_q8.spv

build/test-llm-transformer: tests/kernels/llm_transformer.c kernels/x86_64/llm_transformer.h kernels/x86_64/scale_down.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_quantdot.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/llm_transformer.c build/rmsnorm-x86_64.o -lm -o $@

.PHONY: llm-transformer
check: llm-transformer
llm-transformer: build/test-llm-transformer
	./build/test-llm-transformer

TF_SPV := build/llm_rmsnorm_32.spv build/llm_e8m0_quant.spv build/llm_q4_q8.spv build/llm_mha_pow2.spv build/llm_vec_add.spv build/llm_swiglu.spv

build/test-vulkan-llm-transformer: tests/kernels/vulkan_llm_transformer.c tests/kernels/vulkan_llm.h tests/kernels/vulkan_queue.h tests/kernels/vulkan_sync.h \
        tests/kernels/vulkan_llm_check.h kernels/x86_64/llm_transformer.h kernels/x86_64/llm_quantdot.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/scale_down.h kernels/targets.mk | build
	clang $(FLAGS) tests/kernels/vulkan_llm_transformer.c -lvulkan -lm -o $@

.PHONY: gpu-transformer-soft gpu-transformer
check: gpu-transformer-soft
gpu-transformer-soft: $(TF_SPV) build/test-vulkan-llm-transformer
	VK_DRIVER_FILES=$(call ICD,lvp) ./build/test-vulkan-llm-transformer --software

.PHONY: gpu-model-controls
check: gpu-model-controls
gpu-model-controls: $(TF_SPV) build/llm_softmax_pow2.spv \
        $(addprefix build/test-vulkan-llm-,softmax transformer q4-q8)
	LP_NUM_THREADS=1 VK_DRIVER_FILES=$(call ICD,lvp) python3 -BO tests/kernels/vulkan_llm_controls.py

gpu-transformer: $(TF_SPV) build/test-vulkan-llm-transformer
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-llm-transformer

build/test-llm-autoreg: tests/kernels/llm_autoreg.c kernels/x86_64/llm_transformer.h kernels/x86_64/scale_down.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_quantdot.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/llm_autoreg.c build/rmsnorm-x86_64.o -lm -o $@

.PHONY: llm-autoreg
check: llm-autoreg
llm-autoreg: build/test-llm-autoreg
	./build/test-llm-autoreg

AR_SPV := build/llm_rmsnorm_32.spv build/llm_e8m0_quant.spv build/llm_q4_q8.spv build/llm_rope_kv.spv build/llm_mha_causal.spv build/llm_vec_add.spv build/llm_swiglu.spv

build/test-vulkan-llm-autoreg: tests/kernels/vulkan_llm_autoreg.c tests/kernels/vulkan_llm.h tests/kernels/vulkan_queue.h tests/kernels/vulkan_sync.h \
        tests/kernels/vulkan_llm_check.h kernels/x86_64/llm_transformer.h kernels/x86_64/llm_quantdot.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/scale_down.h kernels/targets.mk | build
	clang $(FLAGS) tests/kernels/vulkan_llm_autoreg.c -lvulkan -lm -o $@

.PHONY: gpu-autoreg-soft gpu-autoreg
check: gpu-autoreg-soft
gpu-autoreg-soft: $(AR_SPV) build/test-vulkan-llm-autoreg
	LP_NUM_THREADS=1 VK_DRIVER_FILES=$(call ICD,lvp) python3 -BO tests/kernels/vulkan_autoreg_controls.py

gpu-autoreg: $(AR_SPV) build/test-vulkan-llm-autoreg
	VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-llm-autoreg

build/test-llm-smol: tests/kernels/llm_smol.c kernels/x86_64/llm_smol.h kernels/x86_64/llm_transformer.h kernels/x86_64/scale_down.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_quantdot.h kernels/x86_64/llm_quantgemm.h kernels/x86_64/llm_paged_attn.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) -pthread tests/kernels/llm_smol.c build/rmsnorm-x86_64.o -lm -o $@

build/test-llm-smol-serve: tests/kernels/llm_smol_serve.c tests/inference/pages.h kernels/x86_64/llm_smol.h kernels/x86_64/llm_sampling.h kernels/x86_64/llm_paged_attn.h kernels/x86_64/llm_transformer.h kernels/x86_64/scale_down.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_quantdot.h kernels/x86_64/llm_quantgemm.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) -pthread tests/kernels/llm_smol_serve.c build/rmsnorm-x86_64.o -lm -o $@

build/test-vulkan-llm-smol: tests/kernels/vulkan_llm_smol.c tests/inference/request.h tests/inference/words.h kernels/x86_64/llm_quantgemm.h kernels/x86_64/llm_paged_attn.h tests/kernels/vulkan_llm.h tests/kernels/vulkan_queue.h tests/kernels/vulkan_sync.h kernels/x86_64/llm_smol.h kernels/x86_64/llm_transformer.h kernels/x86_64/scale_down.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_quantdot.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -pthread tests/kernels/vulkan_llm_smol.c build/rmsnorm-x86_64.o -lvulkan -lm -o $@

.PHONY: llm-smol llm-smol-serve gpu-smol
llm-smol: build/test-llm-smol smol-weights
	./build/test-llm-smol .local/refs/smol-q4_0.gguf

llm-smol-serve: build/test-llm-smol-serve smol-weights
	./build/test-llm-smol-serve .local/refs/smol-q4_0.gguf

gpu-smol: $(AR_SPV) build/test-vulkan-llm-smol smol-weights
	AS_IF_VK_STRICT=0 VK_DRIVER_FILES=$(call ICD,radeon) ./build/test-vulkan-llm-smol .local/refs/smol-q4_0.gguf

# Cloud accelerator pre-validation (Hopper SM_90 NVPTX codegen + TPU stdlib dry-run + Colab notebooks)
.PHONY: cuda-ptx-check tpu-dryrun colab-check
check: cuda-ptx-check tpu-dryrun colab-check

cuda-ptx-check: kernels/cuda/root_check.h kernels/cuda/asif_cuda_math.h kernels/cuda/asif_h100_ptx_probe.c kernels/targets.mk | build
	clang -Wall -Wextra -Werror -O3 -D__NVPTX__ -fno-fast-math -ffp-contract=off -S -emit-llvm kernels/cuda/asif_h100_ptx_probe.c -o build/asif_h100_sm90.ll
	llc -mtriple=nvptx64-nvidia-cuda -mcpu=sm_90 -fp-contract=off build/asif_h100_sm90.ll -o build/asif_h100_sm90.ptx
	grep -Fq "ptx_check_rsqrt(" build/asif_h100_sm90.ptx
	grep -Fq "ptx_check_cbrt(" build/asif_h100_sm90.ptx
	grep -Eq "div\.rn\.f32|rcp\.rn\.f32" build/asif_h100_sm90.ptx
	! grep -Eq "rcp\.approx|rsqrt\.approx|div\.approx|sqrt\.approx" build/asif_h100_sm90.ptx

build/test-smol-cuda-host: kernels/cuda/asif_smol_cuda.cu kernels/targets.mk | build
	clang++ -x c++ -std=c++17 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -DASIF_HOST_ONLY $< -lm -o $@

tpu-dryrun: kernels/tpu/asif_tpu_v6e.py kernels/tpu/asif_smol_tpu.py kernels/tpu/asif_scilin_tpu.py build/test-smol-cuda-host
	python3 kernels/tpu/asif_tpu_v6e.py --dry-run-stdlib
	python3 kernels/tpu/asif_smol_tpu.py --dry-run-stdlib
	python3 kernels/tpu/asif_scilin_tpu.py --dry-run-stdlib

colab-check: tools/gen_colab_notebooks.py kernels/cuda/root_check.h kernels/cuda/asif_cuda_math.h kernels/cuda/asif_h100.cu kernels/tpu/asif_tpu_v6e.py kernels/tpu/binary32_jax.py
	python3 -B tools/gen_colab_notebooks.py --check

# The decoders of AsIf/Machine replay what a Zen 5 and two Apple CPUs did, and each planted defect has to show.
.PHONY: x86-micro arm-micro
check: x86-micro arm-micro

x86-micro: proof
	python3 -BO tests/isa/x86_micro.py

.PHONY: x86-zmm-record
check: x86-zmm-record

x86-zmm-record: proof
	python3 -BO tests/isa/x86_zmm.py

arm-micro: proof
	lake env lean -DwarningAsError=true --run tests/isa/ArmMicro.lean check tests/isa/apple-micro.vectors
	python3 -B tests/isa/arm_micro.py plant tests/isa/apple-micro.vectors

# A theorem about machine code has to fail with a wrong rule in the executor or a changed byte in the image.
.PHONY: machine-defects machine-bytes machine-bytes32 machine-bytes-ci portable-images
check: machine-defects portable-images
portable-images: machine-bytes machine-bytes32
machine-defects: proof
	python3 -B tests/machine/defects.py

machine-bytes: proof
	python3 -B tests/machine/bytes.py

machine-bytes32: proof
	python3 -B tests/machine/bytes32.py

.PHONY: machine-order
check: machine-order
machine-order: proof
	python3 -B tests/machine/order.py

.PHONY: machine-stops
check: machine-stops
machine-stops: proof
	python3 -B tests/machine/stops.py

.PHONY: quant-tile
check: quant-tile
# The hypotheses about the Q4 tiles can be met, and changed instructions are refused.
quant-tile: proof
	lake env lean -DwarningAsError=true --run tests/isa/QuantTile.lean

.PHONY: quant-defects
check: quant-defects
# Changed instructions of quant_image: each theorem has to fail.
quant-defects: proof
	python3 -B tests/machine/quant.py

# Fast subset for portable-proof. The hosted machine job runs the full list.
machine-bytes-ci: proof
	python3 -B tests/machine/bytes.py asif_m64_normalize asif_m64_cbrt_search asif_m64_cbrt_guess

# The same with one changed instruction in a loop image. It builds its modules itself. It is for a run by hand and not
# in `check`, because it compiles a proof again for each change.
.PHONY: machine-lines
machine-lines:
	python3 -B tests/machine/lines.py

# For changes at which Lean gives up there: the changed loop gives another result on concrete arrays.
.PHONY: machine-lines-concrete
check: machine-lines-concrete
machine-lines-concrete: proof
	lake env lean --run tests/machine/LinesConcrete.lean

# The bytes in AsIf/X86/Image64.lean are what the compiler and the linker make of kernels/math64_image, and
# what the loader maps. The Mach-O image needs the linker of Apple, so `image64-arm64` runs on a Mac only.
# `image64-arm64-object` compares its code with object files, which Clang makes on any host. It leaves out what the
# linker does, and it plants its own defects.
.PHONY: image64-x86 image64-arm64 image64-arm64-object
check: image64-x86 image64-arm64-object
image64-x86: | build
	python3 -B tools/image64.py check --arch x86 --width 64
	python3 -B tests/isa/image64_test.py defects --arch x86 --width 64
	python3 -B tools/image64.py check --arch x86 --width 32
	python3 -B tests/isa/image64_test.py defects --arch x86 --width 32
	python3 -B tools/image64.py check --arch x86 --width leaf
	python3 -B tests/isa/image64_test.py defects --arch x86 --width leaf
	python3 -B tools/image64.py check --arch x86 --width loop
	python3 -B tests/isa/image64_test.py defects --arch x86 --width loop
	python3 -B tools/image64.py check --arch x86 --width quant
	python3 -B tests/isa/image64_test.py defects --arch x86 --width quant
	python3 -B tools/image64.py check --arch x86 --width tile
	python3 -B tests/isa/image64_test.py defects --arch x86 --width tile
	python3 -B tools/image64.py check --arch x86 --width ndimage
	python3 -B tests/isa/image64_test.py defects --arch x86 --width ndimage
	python3 -B tests/isa/image32_record.py --arch x86

image64-arm64: | build
	python3 -B tools/image64.py check --arch arm64 --width 64
	python3 -B tests/isa/image64_test.py defects --arch arm64 --width 64
	python3 -B tools/image64.py check --arch arm64 --width 32
	python3 -B tests/isa/image64_test.py defects --arch arm64 --width 32
	python3 -B tools/image64.py check --arch arm64 --width leaf
	python3 -B tests/isa/image64_test.py defects --arch arm64 --width leaf
	python3 -B tools/image64.py check --arch arm64 --width loop
	python3 -B tests/isa/image64_test.py defects --arch arm64 --width loop
	python3 -B tools/image64.py check --arch arm64 --width quant
	python3 -B tests/isa/image64_test.py defects --arch arm64 --width quant
	python3 -B tools/image64.py check --arch arm64 --width ndimage
	python3 -B tests/isa/image64_test.py defects --arch arm64 --width ndimage
	python3 -B tests/isa/image32_record.py --arch arm64

image64-arm64-object:
	python3 -B tools/image64_object.py

# The linked functions against plain C. On x86-64 this runs code with AVX-512 and VNNI.
.PHONY: image-compare-x86 image-compare-arm64
check: image-compare-x86
image-compare-x86: | build
	python3 -B tools/image64.py build --arch x86 --width quant
	python3 -B tests/isa/image64_test.py compare --arch x86 --width quant
	python3 -B tools/image64.py build --arch x86 --width tile
	python3 -B tests/isa/image64_test.py compare --arch x86 --width tile
	python3 -B tools/image64.py build --arch x86 --width ndimage
	python3 -B tests/isa/image64_test.py compare --arch x86 --width ndimage

image-compare-arm64: | build
	python3 -B tools/image64.py build --arch arm64 --width quant
	python3 -B tests/isa/image64_test.py compare --arch arm64 --width quant
	python3 -B tools/image64.py build --arch arm64 --width ndimage
	python3 -B tests/isa/image64_test.py compare --arch arm64 --width ndimage

# The StableHLO of the math functions is what the headers become, and each public function in it equals its
# Lean definition.
.PHONY: tpu-text tpu-text-proof
check: tpu-text tpu-text-proof
tpu-text:
	python3 -B tools/hlo64.py check
	python3 -B tools/hlo64.py planted
	python3 -B tools/hlo64.py evidence

tpu-text-proof: proof
	python3 -B tools/hlo_lean.py check

# The PTX of the math functions beyond 2^32 inputs and of the binary32 core is what the headers compile to,
# and the record of the runs on a GPU belongs to exactly this PTX.
.PHONY: ptx64-text ptx64-record
check: ptx64-text ptx64-record

ptx64-text: | build
	python3 -B tools/ptx64.py check

ptx64-record:
	python3 -B tests/cross/ptx64_record.py

# The Lean data of the binary64 PTX is the text of the tracked modules, its semantics gives the words that a
# GPU gave, each public function has its theorem, and a changed statement makes its theorem fail.
.PHONY: ptx64-lean machine-ptx
check: ptx64-lean machine-ptx
ptx64-lean: proof
	python3 -B tools/ptx64_text.py check
	mkdir -p build/ptx-forms
	python3 -B tests/isa/ptx_forms.py make build/ptx-forms
	lake env lean -DwarningAsError=true --run tests/isa/PtxForms.lean build/ptx-forms/forms.list build/ptx-forms/expected.bin
	python3 -B tests/isa/ptx_forms_record.py build/ptx-forms
	python3 -B tests/machine/ptx_public.py

machine-ptx: proof
	python3 -B tests/machine/ptx.py

.PHONY: test-discover
check: test-discover
test-discover: tools/discover.py benchmarks/test_discover.py
	python3 benchmarks/test_discover.py

RSQRT_CR_INPUTS := tests/kernels/rsqrt_cr.c kernels/x86_64/rsqrt_cr.h kernels/targets.mk Makefile
build/test-rsqrt-cr: $(RSQRT_CR_INPUTS) | build
	$(ROW_CC) $< -lm -o $@
build/test-rsqrt-cr-scalar: $(RSQRT_CR_INPUTS) | build
	clang $(FLAGS) -DRSQRT_TEST_SCALAR $< -lm -o $@

.PHONY: rsqrt-cr rsqrt-cr-scalar rsqrt-cr-full
check: rsqrt-cr rsqrt-cr-scalar
rsqrt-cr: build/test-rsqrt-cr
	./build/test-rsqrt-cr
rsqrt-cr-scalar: build/test-rsqrt-cr-scalar
	./build/test-rsqrt-cr-scalar
rsqrt-cr-full: build/test-rsqrt-cr-scalar build/test-rsqrt-cr
	./build/test-rsqrt-cr --full-avx512
	./build/test-rsqrt-cr-scalar --full

build/test-llm-frontiers: tests/kernels/llm_frontiers.c kernels/x86_64/llm_frontiers.h kernels/x86_64/llm_transformer.h kernels/x86_64/llm_quantdot.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/scale_down.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/llm_frontiers.c build/rmsnorm-x86_64.o -lm -o $@

.PHONY: llm-frontiers llm-sampling llm-layernorm layernorm-text llm-paged-attn math-core-cr
.PHONY: math-core-cr-all math-core-avx512 sci-linalg packed-gemm-vnni packed-gemm-vnni-text
check: llm-frontiers llm-sampling llm-layernorm layernorm-text llm-paged-attn math-core-cr
llm-frontiers: build/test-llm-frontiers
	./build/test-llm-frontiers

build/test-llm-sampling: tests/kernels/llm_sampling.c kernels/x86_64/llm_sampling.h kernels/x86_64/llm_smol.h kernels/x86_64/llm_paged_attn.h kernels/x86_64/llm_quantgemm.h kernels/x86_64/llm_quantdot.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_transformer.h kernels/x86_64/scale_down.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) -pthread tests/kernels/llm_sampling.c build/rmsnorm-x86_64.o -lm -o $@

llm-sampling: build/test-llm-sampling
	./build/test-llm-sampling

build/layernorm-x86_64.o: kernels/x86_64/layernorm.S kernels/targets.mk | build
	clang -c $< -o $@

build/test-llm-layernorm: tests/kernels/llm_layernorm.c kernels/x86_64/llm_layernorm.h kernels/x86_64/rsqrt_cr.h build/layernorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/llm_layernorm.c build/layernorm-x86_64.o -lm -o $@

llm-layernorm: build/test-llm-layernorm
	./build/test-llm-layernorm

layernorm-text: proof build/layernorm-x86_64.o build/test-llm-layernorm
	python3 tools/check_text.py AsIf.X86.LayerNorm.bytesSum32 as_if_layernorm_sum32_loop build/layernorm-x86_64.o build/test-llm-layernorm
	python3 tools/check_text.py AsIf.X86.LayerNorm.bytesVar32 as_if_layernorm_var32_loop build/layernorm-x86_64.o build/test-llm-layernorm

build/test-llm-paged-attn: tests/kernels/llm_paged_attn.c tests/inference/pages.h kernels/x86_64/llm_paged_attn.h kernels/x86_64/llm_smol.h kernels/x86_64/llm_quantgemm.h kernels/x86_64/llm_quantdot.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_transformer.h kernels/x86_64/scale_down.h build/rmsnorm-x86_64.o kernels/targets.mk | build
	$(ROW_CC) -pthread tests/kernels/llm_paged_attn.c build/rmsnorm-x86_64.o -lm -o $@

llm-paged-attn: build/test-llm-paged-attn
	./build/test-llm-paged-attn

build/test-math-core-cr: tests/kernels/math_core_cr.c kernels/x86_64/math_core_cr.h tests/sweep_threads.h kernels/targets.mk | build
	$(ROW_CC) -pthread tests/kernels/math_core_cr.c -lm -o $@

math-core-cr: build/test-math-core-cr
	./build/test-math-core-cr

math-core-cr-all: build/test-math-core-cr
	./build/test-math-core-cr --all

build/test-math-core-avx512: tests/kernels/math_core_avx512.c kernels/x86_64/math_core_avx512.h kernels/x86_64/math_core_cr.h kernels/targets.mk | build
	$(ROW_CC) tests/kernels/math_core_avx512.c -lm -o $@

math-core-avx512: build/test-math-core-avx512
	./build/test-math-core-avx512

build/test-sci-linalg: tests/kernels/sci_linalg.c kernels/x86_64/sci_linalg.h kernels/x86_64/scale_down.h kernels/x86_64/math_core_cr.h kernels/x86_64/rsqrt_cr.h kernels/targets.mk | build
	$(ROW_CC) tests/kernels/sci_linalg.c -lm -o $@

sci-linalg: build/test-sci-linalg
	./build/test-sci-linalg

build/packed_gemm_vnni-x86_64.o: kernels/x86_64/packed_gemm_vnni.S kernels/targets.mk | build
	clang -c $< -o $@

build/test-packed-gemm-vnni: tests/kernels/packed_gemm_vnni.c build/packed_gemm_vnni-x86_64.o build/quantdot_vnni-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/packed_gemm_vnni.c build/packed_gemm_vnni-x86_64.o build/quantdot_vnni-x86_64.o -o $@

packed-gemm-vnni: build/test-packed-gemm-vnni
	./build/test-packed-gemm-vnni

packed-gemm-vnni-text: proof build/packed_gemm_vnni-x86_64.o build/test-packed-gemm-vnni
	python3 tools/check_text.py AsIf.X86.PackedGemmVNNI.bytes as_if_vnni_gemm_2x2_loop build/packed_gemm_vnni-x86_64.o build/test-packed-gemm-vnni

build/eft_dot2-x86_64.o: kernels/x86_64/eft_dot2.S kernels/targets.mk | build
	clang -c $< -o $@

build/test-eft-dot2: tests/kernels/eft_dot2.c build/eft_dot2-x86_64.o kernels/targets.mk | build
	$(ROW_CC) tests/kernels/eft_dot2.c build/eft_dot2-x86_64.o -lm -o $@

.PHONY: eft-dot2 eft-dot2-text
check: eft-dot2 eft-dot2-text
eft-dot2: build/test-eft-dot2
	./build/test-eft-dot2

eft-dot2-text: proof build/eft_dot2-x86_64.o build/test-eft-dot2
	python3 tools/check_text.py AsIf.X86.EFTDot2.bytes as_if_dot2_avx512_loop build/eft_dot2-x86_64.o build/test-eft-dot2

build/quantdot_sdot-aarch64.o: kernels/aarch64/quantdot_sdot.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -march=armv8.4-a+dotprod -c $< -o $@

build/packed_gemm_sdot-aarch64.o: kernels/aarch64/packed_gemm_sdot.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -march=armv8.4-a+dotprod -c $< -o $@

build/eft_dot2_neon-aarch64.o: kernels/aarch64/eft_dot2_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/rmsnorm_neon-aarch64.o: kernels/aarch64/rmsnorm_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/layernorm_neon-aarch64.o: kernels/aarch64/layernorm_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/online_rescale_neon-aarch64.o: kernels/aarch64/online_rescale_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/rope_neon-aarch64.o: kernels/aarch64/rope_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/fft_bfly_neon-aarch64.o: kernels/aarch64/fft_bfly_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/layernorm_affine_neon-aarch64.o: kernels/aarch64/layernorm_affine_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/trsm_update_neon-aarch64.o: kernels/aarch64/trsm_update_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/comp_sgd_neon-aarch64.o: kernels/aarch64/comp_sgd_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/adamw_moments_neon-aarch64.o: kernels/aarch64/adamw_moments_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/attn_score_shift_neon-aarch64.o: kernels/aarch64/attn_score_shift_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/adamw_weight_update_neon-aarch64.o: kernels/aarch64/adamw_weight_update_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/swiglu_res_neon-aarch64.o: kernels/aarch64/swiglu_res_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/moe_top2_merge_neon-aarch64.o: kernels/aarch64/moe_top2_merge_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/lora_merge_neon-aarch64.o: kernels/aarch64/lora_merge_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/flash_attn_vacc_neon-aarch64.o: kernels/aarch64/flash_attn_vacc_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/cfg_lerp_neon-aarch64.o: kernels/aarch64/cfg_lerp_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/cmul_conj_neon-aarch64.o: kernels/aarch64/cmul_conj_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/res_add_scale_neon-aarch64.o: kernels/aarch64/res_add_scale_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/rmsnorm_bwd_neon-aarch64.o: kernels/aarch64/rmsnorm_bwd_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/flash_bwd_ds_neon-aarch64.o: kernels/aarch64/flash_bwd_ds_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/layernorm_bwd_neon-aarch64.o: kernels/aarch64/layernorm_bwd_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/ce_bwd_neon-aarch64.o: kernels/aarch64/ce_bwd_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/power_spec_neon-aarch64.o: kernels/aarch64/power_spec_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/mse_sq_neon-aarch64.o: kernels/aarch64/mse_sq_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/momentum_sgd_neon-aarch64.o: kernels/aarch64/momentum_sgd_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/swiglu_bwd_neon-aarch64.o: kernels/aarch64/swiglu_bwd_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/axpby_neon-aarch64.o: kernels/aarch64/axpby_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/eft_twosum_neon-aarch64.o: kernels/aarch64/eft_twosum_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/eft_twoprod_neon-aarch64.o: kernels/aarch64/eft_twoprod_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/eft_comp_fma_neon-aarch64.o: kernels/aarch64/eft_comp_fma_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/df_add_neon-aarch64.o: kernels/aarch64/df_add_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/df_mul_neon-aarch64.o: kernels/aarch64/df_mul_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/df_div_neon-aarch64.o: kernels/aarch64/df_div_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/df_sqrt_neon-aarch64.o: kernels/aarch64/df_sqrt_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

build/df_rsqrt_neon-aarch64.o: kernels/aarch64/df_rsqrt_neon.S kernels/targets.mk | build
	clang --target=aarch64-linux-gnu -c $< -o $@

.PHONY: arm64-sdot-text
arm64-sdot-text: proof build/quantdot_sdot-aarch64.o build/packed_gemm_sdot-aarch64.o build/eft_dot2_neon-aarch64.o build/rmsnorm_neon-aarch64.o build/layernorm_neon-aarch64.o build/online_rescale_neon-aarch64.o build/rope_neon-aarch64.o build/fft_bfly_neon-aarch64.o build/layernorm_affine_neon-aarch64.o build/trsm_update_neon-aarch64.o build/comp_sgd_neon-aarch64.o build/adamw_moments_neon-aarch64.o build/attn_score_shift_neon-aarch64.o build/adamw_weight_update_neon-aarch64.o build/swiglu_res_neon-aarch64.o build/moe_top2_merge_neon-aarch64.o build/lora_merge_neon-aarch64.o build/flash_attn_vacc_neon-aarch64.o build/cfg_lerp_neon-aarch64.o build/cmul_conj_neon-aarch64.o build/res_add_scale_neon-aarch64.o build/rmsnorm_bwd_neon-aarch64.o build/flash_bwd_ds_neon-aarch64.o build/layernorm_bwd_neon-aarch64.o build/ce_bwd_neon-aarch64.o build/power_spec_neon-aarch64.o build/mse_sq_neon-aarch64.o build/momentum_sgd_neon-aarch64.o build/swiglu_bwd_neon-aarch64.o build/axpby_neon-aarch64.o build/eft_twosum_neon-aarch64.o build/eft_twoprod_neon-aarch64.o build/eft_comp_fma_neon-aarch64.o build/df_add_neon-aarch64.o build/df_mul_neon-aarch64.o build/df_div_neon-aarch64.o build/df_sqrt_neon-aarch64.o build/df_rsqrt_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.QuantDotSDOT.bytes as_if_arm64_sdot_block32 build/quantdot_sdot-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.PackedGemmSDOT.bytes as_if_arm64_sdot_gemm_2x2_block32 build/packed_gemm_sdot-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.EFTDot2NEON.bytes as_if_dot2_neon_loop build/eft_dot2_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.RMSNormNEON.bytes as_if_rmsnorm_scale_neon_loop build/rmsnorm_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.RMSNormNEON.bytesSq as_if_rmsnorm_sq_neon_loop build/rmsnorm_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.LayerNormNEON.bytesSum as_if_layernorm_sum_neon_loop build/layernorm_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.LayerNormNEON.bytesVar as_if_layernorm_var_neon_loop build/layernorm_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.OnlineRescaleNEON.bytes as_if_online_rescale_neon_loop build/online_rescale_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.RoPENEON.bytes as_if_rope_neon_loop build/rope_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.FFTBflyNEON.bytes as_if_fft_bfly_neon_loop build/fft_bfly_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.LayerNormAffineNEON.bytes as_if_ln_affine_neon_loop build/layernorm_affine_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.TRSMUpdateNEON.bytes as_if_trsm_update_neon_loop build/trsm_update_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.CompSGDNEON.bytes as_if_comp_sgd_neon_loop build/comp_sgd_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.AdamWMomentsNEON.bytes as_if_adamw_moments_neon_loop build/adamw_moments_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.AttnScoreShiftNEON.bytes as_if_attn_score_shift_neon_loop build/attn_score_shift_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.AdamWWeightUpdateNEON.bytes as_if_adamw_weight_update_neon_loop build/adamw_weight_update_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.SwiGLUResNEON.bytes as_if_swiglu_res_neon_loop build/swiglu_res_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.MoETop2MergeNEON.bytes as_if_moe_top2_merge_neon_loop build/moe_top2_merge_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.LoRAMergeNEON.bytes as_if_lora_merge_neon_loop build/lora_merge_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.FlashAttnVAccNEON.bytes as_if_flash_attn_vacc_neon_loop build/flash_attn_vacc_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.CFGLerpNEON.bytes as_if_cfg_lerp_neon_loop build/cfg_lerp_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.CMulConjNEON.bytes as_if_cmul_conj_neon_loop build/cmul_conj_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.ResAddScaleNEON.bytes as_if_res_add_scale_neon_loop build/res_add_scale_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.RMSNormBwdNEON.bytes as_if_rmsnorm_bwd_neon_loop build/rmsnorm_bwd_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.FlashBwdDSNEON.bytes as_if_flash_bwd_ds_neon_loop build/flash_bwd_ds_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.LayerNormBwdNEON.bytes as_if_layernorm_bwd_neon_loop build/layernorm_bwd_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.CrossEntropyBwdNEON.bytes as_if_ce_bwd_neon_loop build/ce_bwd_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.PowerSpecNEON.bytes as_if_power_spec_neon_loop build/power_spec_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.MSESqNEON.bytes as_if_mse_sq_neon_loop build/mse_sq_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.MomentumSGDNEON.bytes as_if_momentum_sgd_neon_loop build/momentum_sgd_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.SwiGLUBwdNEON.bytes as_if_swiglu_bwd_neon_loop build/swiglu_bwd_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.AXPBYNEON.bytes as_if_axpby_neon_loop build/axpby_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.EFT2SumNEON.bytes as_if_eft_twosum_neon_loop build/eft_twosum_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.EFT2ProdNEON.bytes as_if_eft_twoprod_neon_loop build/eft_twoprod_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.EFTCompFMANEON.bytes as_if_eft_comp_fma_neon_loop build/eft_comp_fma_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.DFAddNEON.bytes as_if_df_add_neon_loop build/df_add_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.DFMulNEON.bytes as_if_df_mul_neon_loop build/df_mul_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.DFDivNEON.bytes as_if_df_div_neon_loop build/df_div_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.DFSqrtNEON.bytes as_if_df_sqrt_neon_loop build/df_sqrt_neon-aarch64.o
	python3 tools/check_text.py AsIf.AArch64.DFRsqrtNEON.bytes as_if_df_rsqrt_neon_loop build/df_rsqrt_neon-aarch64.o

build/quantdot_rvv-riscv64.o: kernels/riscv/quantdot_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/eft_dot2_rvv-riscv64.o: kernels/riscv/eft_dot2_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/rmsnorm_rvv-riscv64.o: kernels/riscv/rmsnorm_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/layernorm_rvv-riscv64.o: kernels/riscv/layernorm_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/online_rescale_rvv-riscv64.o: kernels/riscv/online_rescale_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/packed_gemm_rvv-riscv64.o: kernels/riscv/packed_gemm_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/rope_rvv-riscv64.o: kernels/riscv/rope_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/fft_bfly_rvv-riscv64.o: kernels/riscv/fft_bfly_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/layernorm_affine_rvv-riscv64.o: kernels/riscv/layernorm_affine_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/trsm_update_rvv-riscv64.o: kernels/riscv/trsm_update_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/comp_sgd_rvv-riscv64.o: kernels/riscv/comp_sgd_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/adamw_moments_rvv-riscv64.o: kernels/riscv/adamw_moments_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/attn_score_shift_rvv-riscv64.o: kernels/riscv/attn_score_shift_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/adamw_weight_update_rvv-riscv64.o: kernels/riscv/adamw_weight_update_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/swiglu_res_rvv-riscv64.o: kernels/riscv/swiglu_res_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/moe_top2_merge_rvv-riscv64.o: kernels/riscv/moe_top2_merge_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/lora_merge_rvv-riscv64.o: kernels/riscv/lora_merge_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/flash_attn_vacc_rvv-riscv64.o: kernels/riscv/flash_attn_vacc_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/cfg_lerp_rvv-riscv64.o: kernels/riscv/cfg_lerp_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/cmul_conj_rvv-riscv64.o: kernels/riscv/cmul_conj_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/res_add_scale_rvv-riscv64.o: kernels/riscv/res_add_scale_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/rmsnorm_bwd_rvv-riscv64.o: kernels/riscv/rmsnorm_bwd_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/flash_bwd_ds_rvv-riscv64.o: kernels/riscv/flash_bwd_ds_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/layernorm_bwd_rvv-riscv64.o: kernels/riscv/layernorm_bwd_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/ce_bwd_rvv-riscv64.o: kernels/riscv/ce_bwd_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/power_spec_rvv-riscv64.o: kernels/riscv/power_spec_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/mse_sq_rvv-riscv64.o: kernels/riscv/mse_sq_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/momentum_sgd_rvv-riscv64.o: kernels/riscv/momentum_sgd_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/swiglu_bwd_rvv-riscv64.o: kernels/riscv/swiglu_bwd_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/axpby_rvv-riscv64.o: kernels/riscv/axpby_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/eft_twosum_rvv-riscv64.o: kernels/riscv/eft_twosum_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/eft_twoprod_rvv-riscv64.o: kernels/riscv/eft_twoprod_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/eft_comp_fma_rvv-riscv64.o: kernels/riscv/eft_comp_fma_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/df_add_rvv-riscv64.o: kernels/riscv/df_add_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/df_mul_rvv-riscv64.o: kernels/riscv/df_mul_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/df_div_rvv-riscv64.o: kernels/riscv/df_div_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/df_sqrt_rvv-riscv64.o: kernels/riscv/df_sqrt_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

build/df_rsqrt_rvv-riscv64.o: kernels/riscv/df_rsqrt_rvv.S kernels/targets.mk | build
	clang --target=riscv64-linux-gnu -march=rv64gcv -c $< -o $@

.PHONY: riscv-rvv-text
check: riscv-rvv-text
riscv-rvv-text: proof build/quantdot_rvv-riscv64.o build/eft_dot2_rvv-riscv64.o build/rmsnorm_rvv-riscv64.o build/layernorm_rvv-riscv64.o build/online_rescale_rvv-riscv64.o build/packed_gemm_rvv-riscv64.o build/rope_rvv-riscv64.o build/fft_bfly_rvv-riscv64.o build/layernorm_affine_rvv-riscv64.o build/trsm_update_rvv-riscv64.o build/comp_sgd_rvv-riscv64.o build/adamw_moments_rvv-riscv64.o build/attn_score_shift_rvv-riscv64.o build/adamw_weight_update_rvv-riscv64.o build/swiglu_res_rvv-riscv64.o build/moe_top2_merge_rvv-riscv64.o build/lora_merge_rvv-riscv64.o build/flash_attn_vacc_rvv-riscv64.o build/cfg_lerp_rvv-riscv64.o build/cmul_conj_rvv-riscv64.o build/res_add_scale_rvv-riscv64.o build/rmsnorm_bwd_rvv-riscv64.o build/flash_bwd_ds_rvv-riscv64.o build/layernorm_bwd_rvv-riscv64.o build/ce_bwd_rvv-riscv64.o build/power_spec_rvv-riscv64.o build/mse_sq_rvv-riscv64.o build/momentum_sgd_rvv-riscv64.o build/swiglu_bwd_rvv-riscv64.o build/axpby_rvv-riscv64.o build/eft_twosum_rvv-riscv64.o build/eft_twoprod_rvv-riscv64.o build/eft_comp_fma_rvv-riscv64.o build/df_add_rvv-riscv64.o build/df_mul_rvv-riscv64.o build/df_div_rvv-riscv64.o build/df_sqrt_rvv-riscv64.o build/df_rsqrt_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.QuantDotRVV.bytes as_if_rvv_quantdot_block32 build/quantdot_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.EFTDot2RVV.bytes as_if_rvv_dot2_step build/eft_dot2_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.RMSNormRVV.bytes as_if_rmsnorm_scale_rvv_step build/rmsnorm_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.RMSNormRVV.bytesSq as_if_rmsnorm_sq_rvv_step build/rmsnorm_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.LayerNormRVV.bytesSum as_if_layernorm_sum_rvv_step build/layernorm_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.LayerNormRVV.bytesVar as_if_layernorm_var_rvv_step build/layernorm_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.OnlineRescaleRVV.bytes as_if_online_rescale_rvv_step build/online_rescale_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.PackedGemmRVV.bytes as_if_rvv_gemm_2x2_block32 build/packed_gemm_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.RoPERVV.bytes as_if_rope_rvv_step build/rope_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.FFTBflyRVV.bytes as_if_fft_bfly_rvv_step build/fft_bfly_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.LayerNormAffineRVV.bytes as_if_ln_affine_rvv_step build/layernorm_affine_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.TRSMUpdateRVV.bytes as_if_trsm_update_rvv_step build/trsm_update_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.CompSGDRVV.bytes as_if_comp_sgd_rvv_step build/comp_sgd_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.AdamWMomentsRVV.bytes as_if_adamw_moments_rvv_step build/adamw_moments_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.AttnScoreShiftRVV.bytes as_if_attn_score_shift_rvv_step build/attn_score_shift_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.AdamWWeightUpdateRVV.bytes as_if_adamw_weight_update_rvv_step build/adamw_weight_update_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.SwiGLUResRVV.bytes as_if_swiglu_res_rvv_step build/swiglu_res_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.MoETop2MergeRVV.bytes as_if_moe_top2_merge_rvv_step build/moe_top2_merge_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.LoRAMergeRVV.bytes as_if_lora_merge_rvv_step build/lora_merge_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.FlashAttnVAccRVV.bytes as_if_flash_attn_vacc_rvv_step build/flash_attn_vacc_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.CFGLerpRVV.bytes as_if_cfg_lerp_rvv_step build/cfg_lerp_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.CMulConjRVV.bytes as_if_cmul_conj_rvv_step build/cmul_conj_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.ResAddScaleRVV.bytes as_if_res_add_scale_rvv_step build/res_add_scale_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.RMSNormBwdRVV.bytes as_if_rmsnorm_bwd_rvv_step build/rmsnorm_bwd_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.FlashBwdDSRVV.bytes as_if_flash_bwd_ds_rvv_step build/flash_bwd_ds_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.LayerNormBwdRVV.bytes as_if_layernorm_bwd_rvv_step build/layernorm_bwd_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.CrossEntropyBwdRVV.bytes as_if_ce_bwd_rvv_step build/ce_bwd_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.PowerSpecRVV.bytes as_if_power_spec_rvv_step build/power_spec_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.MSESqRVV.bytes as_if_mse_sq_rvv_step build/mse_sq_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.MomentumSGDRVV.bytes as_if_momentum_sgd_rvv_step build/momentum_sgd_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.SwiGLUBwdRVV.bytes as_if_swiglu_bwd_rvv_step build/swiglu_bwd_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.AXPBYRVV.bytes as_if_axpby_rvv_step build/axpby_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.EFT2SumRVV.bytes as_if_eft_twosum_rvv_step build/eft_twosum_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.EFT2ProdRVV.bytes as_if_eft_twoprod_rvv_step build/eft_twoprod_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.EFTCompFMARVV.bytes as_if_eft_comp_fma_rvv_step build/eft_comp_fma_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.DFAddRVV.bytes as_if_df_add_rvv_step build/df_add_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.DFMulRVV.bytes as_if_df_mul_rvv_step build/df_mul_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.DFDivRVV.bytes as_if_df_div_rvv_step build/df_div_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.DFSqrtRVV.bytes as_if_df_sqrt_rvv_step build/df_sqrt_rvv-riscv64.o
	python3 tools/check_text.py AsIf.RISCV.DFRsqrtRVV.bytes as_if_df_rsqrt_rvv_step build/df_rsqrt_rvv-riscv64.o

# RADV prints the native compute program after the compiler's intermediate forms.
gpu-isa: shader build/test-vulkan
	VK_DRIVER_FILES=$(call ICD,radeon) MESA_SHADER_CACHE_DISABLE=true RADV_DEBUG=shaders \
		./build/test-vulkan $(VK) 2>build/radv.log || { tail -20 build/radv.log; exit 1; }
	sed -n '/^disasm:/,$$p' build/radv.log > build/bf16-amd.dis
	grep -q s_endpgm build/bf16-amd.dis

# Deliberately host-specific: the Nix compiler wrapper filters -march=native
# by default. Restrict the override to these three local comparison commands.
ROW_CC := env -u NIX_ENFORCE_NO_NATIVE clang $(FLAGS) -march=native
SCHEDULES := experiments/bf16/schedule.S
BF_BENCH := benchmarks/bf16.c benchmarks/repeat.S experiments/bf16/row.c experiments/bf16/packed.c $(SCHEDULES) $(PACKED_ASM)
BF_DEPS := $(BF_BENCH) benchmarks/clock.h experiments/bf16/packed.h tests/kernels/vectors.h kernels/targets.mk
build/bench-bf16.so: $(BF_DEPS) | build
	$(ROW_CC) -fPIC -shared $(BF_BENCH) -o $@

build/bench-bf16-alt.so: $(BF_DEPS) | build
	$(ROW_CC) -fPIC -shared $(PACKED_ASM) $(SCHEDULES) experiments/bf16/packed.c \
		experiments/bf16/row.c benchmarks/repeat.S benchmarks/bf16.c -o $@

.PHONY: bench-bf16
bench-bf16: build/bench-bf16.so build/bench-bf16-alt.so

build/test-schedules: $(PACKED_DEPS) $(SCHEDULES)
	clang $(FLAGS) -DTRIAL_SCHEDULES $< build/packed.o $(ROW_OBJECTS) $(SCHEDULES) -o $@

.PHONY: schedules
schedules: build/test-schedules
	./$<

lowering: | build
	$(ROW_CC) -S -emit-llvm experiments/bf16/row.c -o build/row.ll
	opt -passes=verify -disable-output build/row.ll
	$(ROW_CC) -S experiments/bf16/row.c -o build/row.s
	$(ROW_CC) experiments/bf16/row.c tests/kernels/row.c -o build/test-row
	./build/test-row

artifacts: objects shader
	sha256sum build/bf16-{x86_64,aarch64}.o.text $(VK) >build/sha256sums
	cat build/sha256sums

.PHONY: scale-down scale-down-classes
check: scale-down

build/test-scale-down: tests/kernels/scale_down.c kernels/x86_64/scale_down.h kernels/x86_64/llm_softmax.h kernels/x86_64/sci_linalg.h kernels/x86_64/rsqrt_cr.h kernels/x86_64/math_core_cr.h kernels/targets.mk | build
	clang $(FLAGS) $< -lm -o $@

build/test-attention-boundary: tests/kernels/attention_boundary.c kernels/x86_64/scale_down.h kernels/x86_64/llm_softmax.h kernels/targets.mk | build
	clang $(FLAGS) $< -lm -o $@

scale-down: build/test-scale-down build/test-attention-boundary
	./build/test-scale-down
	./build/test-attention-boundary

scale-down-classes: build/test-scale-down
	./build/test-scale-down --classes

ifeq ($(ARCH),x86_64)
.PHONY: softmax-range
check: softmax-range

build/test-softmax-range: tests/kernels/softmax_range.c kernels/x86_64/llm_softmax.h kernels/x86_64/scale_down.h build/online_rescale-x86_64.o kernels/targets.mk | build
	clang $(FLAGS) -march=x86-64-v4 $< build/online_rescale-x86_64.o -lm -o $@

softmax-range: build/test-softmax-range
	./$<
endif

ifeq ($(ARCH),x86_64)
.PHONY: llm-pool
check: llm-pool
llm-pool: build/test-llm-pool
	./$<

build/test-llm-pool: tests/kernels/llm_pool.c kernels/x86_64/llm_smol.h kernels/x86_64/llm_transformer.h kernels/x86_64/llm_quantgemm.h kernels/x86_64/llm_paged_attn.h kernels/x86_64/scale_down.h kernels/x86_64/llm_rmsnorm.h kernels/x86_64/llm_quantdot.h kernels/targets.mk | build
	$(ROW_CC) -pthread $< -lm -o $@
endif

.PHONY: vulkan-sync
check: vulkan-sync
vulkan-sync: build/check-vulkan-sync
	$<
	! grep -nF 'vkEndCommandBuffer(' tests/kernels/vulkan_*.c

build/check-vulkan-sync: tests/kernels/check_vulkan_sync.c tests/kernels/vulkan_sync.h kernels/targets.mk | build
	clang $(FLAGS) $< -o $@

.PHONY: vulkan-queue
check: vulkan-queue
vulkan-queue: build/check-vulkan-queue
	$<

build/check-vulkan-queue: tests/kernels/check_vulkan_queue.c tests/kernels/vulkan_queue.h kernels/targets.mk | build
	clang $(FLAGS) $< -o $@
