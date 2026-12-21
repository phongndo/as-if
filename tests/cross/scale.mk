# Unit tests of the scale operation in the standalone accelerator sources.
build/test-scale-vulkan: tests/kernels/vulkan.c tests/cross/scale_vectors.h tests/cross/scale.mk | build
	clang $(FLAGS) -DAS_IF_VECTOR_HEADER='"../cross/scale_vectors.h"' $< -lvulkan -lm -o $@

build/scale-%.spv: kernels/vulkan/llm_mha_%.spvasm tests/cross/scale_spirv.py tests/cross/scale.mk | build
	python3 -B tests/cross/scale_spirv.py $< >$@.s
	spirv-as --target-env vulkan1.1 $@.s -o $@
	spirv-val --target-env vulkan1.1 $@

.PHONY: scale-vulkan scale-vulkan-soft
scale-vulkan scale-vulkan-soft: build/test-scale-vulkan build/scale-causal.spv build/scale-pow2.spv
	@status=0; for file in $(filter %.spv,$^); do \
	    echo $$file; \
	    VK_DRIVER_FILES=$(call ICD,$(if $(filter scale-vulkan-soft,$@),lvp,radeon)) \
	        $< $$file $(if $(filter scale-vulkan-soft,$@),--software) || status=1; \
	done; exit $$status

build/scale-reference: tests/cross/scale_reference.c tests/cross/scale_vectors.h tests/cross/scale.mk | build
	clang $(FLAGS) $< -lm -o $@

SCALE_MODES := ASIF_MATH ASIF_SMOL ASIF_SCIENCE __NVPTX__
SCALE_FILES := kernels/cuda/asif_cuda_math.h kernels/cuda/asif_smol_cuda.cu kernels/cuda/asif_math_sci_cuda.cu

build/scale-cuda-%: tests/cross/scale_cuda.cpp tests/cross/scale_vectors.h tests/cross/scale.mk $(SCALE_FILES) | build
	clang++ -std=c++17 $(ORACLE_FLAGS) -Wno-unused-function -DASIF_EXTREME_EXPONENT -D$* $< -lm -o $@

.PHONY: scale-cuda-host
scale-cuda-host: $(addprefix build/scale-cuda-,$(SCALE_MODES))
	@status=0; for test in $^; do echo $$test; $$test || status=1; done; exit $$status

.PHONY: scale-sources
scale-sources: | build
	python3 -B tools/scale_source.py
	python3 -B tools/gen_cuda_math_sci.py --check
	python3 -BO tests/cross/science_source.py

check: scale-sources scale-cuda-host scale-vulkan-soft

build/rn32-%.spv: kernels/vulkan/rn32.spvinc tests/cross/scale_spirv.py tests/cross/scale.mk | build
	python3 -B tests/cross/scale_spirv.py $< --operation $* >$@.s
	spirv-as --target-env vulkan1.1 $@.s -o $@
	spirv-val --target-env vulkan1.1 $@

build/test-rn32-%: tests/kernels/vulkan.c tests/cross/rn32_vectors.h tests/cross/scale.mk | build
	clang $(FLAGS) -DAS_IF_VECTOR_HEADER='"../cross/rn32_vectors.h"' \
	    -D$(if $(filter sqrt,$*),RN_SQRT,RN_RECIPROCAL) $< -lvulkan -lm -o $@

RN32_OPS := sqrt reciprocal
.PHONY: rn32-vulkan rn32-vulkan-soft
rn32-vulkan rn32-vulkan-soft: $(foreach op,$(RN32_OPS),build/test-rn32-$(op) build/rn32-$(op).spv)
	@set -eu; for op in $(RN32_OPS); do \
	    echo $$op; \
	    VK_DRIVER_FILES=$(call ICD,$(if $(filter rn32-vulkan-soft,$@),lvp,radeon)) \
	        build/test-rn32-$$op build/rn32-$$op.spv $(if $(filter rn32-vulkan-soft,$@),--software); \
	done

check: rn32-vulkan-soft
