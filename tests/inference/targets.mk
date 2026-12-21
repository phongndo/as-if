SMOL_HEADERS := $(wildcard kernels/x86_64/llm_*.h) kernels/x86_64/scale_down.h
SMOL_OBJECT := $(if $(filter x86_64,$(ARCH)),build/rmsnorm-x86_64.o)
build/smol-words: tests/inference/trace.c $(SMOL_HEADERS) $(SMOL_OBJECT) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< $(SMOL_OBJECT) -lm -o $@

.PHONY: inference-vulkan inference-soft
inference-vulkan inference-soft: build/smol-words $(AR_SPV) build/test-vulkan-llm-smol
	VK_DRIVER_FILES=$(call ICD,$(if $(filter inference-soft,$@),lvp,radeon)) \
	    build/test-vulkan-llm-smol .local/refs/smol-q4_0.gguf --trace build/$@.words
	python3 -B tests/inference/replay.py --compare build/$@.words
