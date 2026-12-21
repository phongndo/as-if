# Optional, private ggml ABI in the pinned Zen 5 experiment only.
MB_CFLAGS := $(FLAGS) -march=znver5 -fno-math-errno -Ikernels -Ibuild/mean-abi -fPIC
MB_DEPS := benchmarks/mean_bench.h benchmarks/mean.mk Makefile
MB_ARMS := serial tile8 tile16 guarded
MB_OBJS := $(addprefix build/mean-,$(addsuffix .o,timer $(MB_ARMS)))
MB_LIBS := build/mean.so build/mean-alt.so

.PHONY: mean-abi mean-bench
mean-abi: | build
	test -n "$(GGML_INCLUDE)"
	echo "b9d78326a718c78caadb2d64663026853f3995587bbce6faf1a35baf1057cbc1  $(GGML_INCLUDE)/ggml.h" | sha256sum -c -
	mkdir -p build/mean-abi
	install -m 644 "$(GGML_INCLUDE)/ggml.h" build/mean-abi/ggml.h

build/mean-%.o: benchmarks/mean_operator.c $(MB_DEPS) kernels/square_mean.h mean-abi
	clang $(MB_CFLAGS) -DARM=$* -D$$(echo $* | tr a-z A-Z) -c $< -o $@
build/mean-timer.o: benchmarks/mean_timer.c benchmarks/clock.h $(MB_DEPS) mean-abi
	clang $(MB_CFLAGS) -c $< -o $@
$(MB_LIBS): $(MB_OBJS)
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@

mean-bench: $(MB_LIBS)
