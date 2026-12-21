SMOL_HEADERS := $(wildcard kernels/x86_64/llm_*.h) kernels/x86_64/scale_down.h
SMOL_OBJECT := $(if $(filter x86_64,$(ARCH)),build/rmsnorm-x86_64.o)
build/smol-words: tests/inference/trace.c tests/inference/request.h $(SMOL_HEADERS) $(SMOL_OBJECT) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< $(SMOL_OBJECT) -lm -o $@

.PHONY: inference-vulkan inference-soft
inference-vulkan inference-soft: build/smol-words $(AR_SPV) build/test-vulkan-llm-smol
	VK_DRIVER_FILES=$(call ICD,$(if $(filter inference-soft,$@),lvp,radeon)) \
	    build/test-vulkan-llm-smol .local/refs/smol-q4_0.gguf --trace build/$@.words
	python3 -B tests/inference/replay.py --compare build/$@.words

.PHONY: smol-alias
check: smol-alias
smol-alias:
	gcc -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -Werror=restrict -fno-fast-math -ffp-contract=off -fsyntax-only tests/kernels/llm_smol.c
