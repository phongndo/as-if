# Reuse the packed study's timing, reference and packed implementation.
NVQD_OBJS := build/nvq-timer.o build/nvq-ggml.o build/nvq-x86.o build/nvq-pack.o build/nvqd-row.o build/nvqd-raw.o
NVQD_LIBS := build/nvqd.so build/nvqd-alt.so
build/nvqd-%.o: benchmarks/nv_q8_direct.c benchmarks/nv_q8_direct.mk $(NVQ_DEPS) kernels/x86_64/nv_q8_direct.h kernels/nv_q8.h kernels/nvfp4.h | build
	clang $(NVQ_FLAGS) -D$$(echo $* | tr a-z A-Z) -c $< -o $@
$(NVQD_LIBS): $(NVQD_OBJS) benchmarks/nv_q8_direct.mk
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$(NVQD_OBJS)),$(NVQD_OBJS)) -lm -o $@
.PHONY: nv-q8-direct-bench
nv-q8-direct-bench: $(NVQD_LIBS)
