SMOL_HEADERS := $(wildcard kernels/x86_64/llm_*.h) kernels/x86_64/scale_down.h
build/smol-words: tests/inference/trace.c $(SMOL_HEADERS) build/rmsnorm-x86_64.o tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< build/rmsnorm-x86_64.o -lm -o $@
