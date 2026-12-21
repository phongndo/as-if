# Fixed Zen 5 benchmark, optional local CPU library and model slices.
NVQ_FLAGS := $(FLAGS) -march=znver5 -Ikernels -fPIC
NVQ_DEPS := benchmarks/nv_q8_bench.h benchmarks/nv_q8.mk Makefile
NVQ_ARMS := ggml x86 pack half lift
NVQ_OBJS := $(addprefix build/nvq-,$(addsuffix .o,timer $(NVQ_ARMS)))
NVQ_LIBS := build/nvq.so build/nvq-alt.so

build/nvq-%.o: benchmarks/nv_q8.c $(NVQ_DEPS) kernels/nv_q8.h kernels/x86_64/nv_q8.h kernels/nvfp4.h | build
	clang $(NVQ_FLAGS) -DARM=$* -D$$(echo $* | tr a-z A-Z) -c $< -o $@
build/nvq-timer.o: benchmarks/nv_q8_timer.c benchmarks/clock.h $(NVQ_DEPS) | build
	clang $(NVQ_FLAGS) -c $< -o $@
$(NVQ_LIBS): $(NVQ_OBJS)
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@
.PHONY: nv-q8-bench
nv-q8-bench: $(NVQ_LIBS)
