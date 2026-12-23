# RowNest against stock builds: kernels, llama2.c, Darknet and R. See row-nest-plan.md.
ROWNEST_FLAGS := -O3 -fno-lto -fPIC -w
ROWNEST_v1 := x86-64
ROWNEST_v3 := x86-64-v3
ROWNEST_v5 := znver5
ROWNEST_LEVELS := v1 v3 v5
ROWNEST_CC_stock := clang $(ROWNEST_FLAGS)
ROWNEST_CC_pass := clang $(ROWNEST_FLAGS) -fpass-plugin=$(ROW_NEST_PASS)
ROWNEST_CC_ordered := clang $(ROWNEST_FLAGS) -mllvm -force-ordered-reductions=true
ROWNEST_CC_gcc := gcc $(ROWNEST_FLAGS)
ROWNEST_CC_ofast := clang $(ROWNEST_FLAGS) -Ofast
ROWNEST_STRICT := stock pass ordered gcc
comma := ,
ROWNEST_DEPS := $(ROW_NEST_PASS) benchmarks/row_nest.mk

build/rownest-harness-%.o: benchmarks/row_nest/%.c benchmarks/clock.h benchmarks/row_nest.mk | build
	clang -O2 -fPIC -Wall -Wextra -Werror $(ROWNEST_INC_$*) -c $< -o $@
build/rownest-bench.o: benchmarks/row_nest.c benchmarks/clock.h benchmarks/row_nest.mk | build
	clang -O2 -fPIC -Wall -Wextra -Werror -c $< -o $@

# $(1) build, $(2) level
define rownest_kernels
build/rownest-cases-$(1)-$(2).o: tests/kernels/row_nest_cases.c $(ROWNEST_DEPS) | build
	$$(ROWNEST_CC_$(1)) -march=$$(ROWNEST_$(2)) '-DF(x)=x##_$(1)_$(2)' -c $$< -o $$@
ROWNEST_CASES += build/rownest-cases-$(1)-$(2).o
endef
$(foreach t,$(ROWNEST_LEVELS),$(foreach b,$(ROWNEST_STRICT),$(eval $(call rownest_kernels,$(b),$(t)))))

build/bench-rownest.so: build/rownest-bench.o $(ROWNEST_CASES)
	clang -shared $^ -o $@
build/bench-rownest-alt.so: $(ROWNEST_CASES) build/rownest-bench.o
	clang -shared $(foreach t,v5 v3 v1,$(foreach b,gcc ordered pass stock,build/rownest-cases-$(b)-$(t).o)) build/rownest-bench.o -o $@

# LLAMA2_SOURCE holds run.c, LLAMA2_MODELS stories15M.bin and stories110M.bin, R_SOURCE
# kmeans.c, and DARKNET_SOURCE a checkout. OPENBLAS is a directory with libopenblas.so.
ROWNEST_DARKNET := 0e1c1a910854fa735d81e705d33f3f031797f944387b45312ff26eedf3708fab
ROWNEST_INC_darknet = -I$(DARKNET_SOURCE)/include

.PHONY: rownest-sources bench-rownest bench-rownest-programs
rownest-sources:
	mkdir -p build/rownest-sources
	ln -sfn "$(LLAMA2_SOURCE)/run.c" build/rownest-sources/run.c
	ln -sfn "$(R_SOURCE)/kmeans.c" build/rownest-sources/kmeans.c
	ln -sfn "$(LLAMA2_MODELS)/stories15M.bin" build/rownest-sources/stories15M.bin
	ln -sfn "$(LLAMA2_MODELS)/stories110M.bin" build/rownest-sources/stories110M.bin
	ln -sfn "$(DARKNET_SOURCE)/cfg/rnn.cfg" build/rownest-sources/rnn.cfg
	cd build/rownest-sources && sha256sum --quiet -c $(CURDIR)/benchmarks/row_nest/SHA256SUMS
	cd "$(DARKNET_SOURCE)" && export LC_ALL=C && sha256sum include/darknet.h src/*.[ch] cfg/rnn.cfg \
		| sha256sum | grep -q "^$(ROWNEST_DARKNET) "

# run.c with BLAS in place of its matmul. Only the name of the old function changes.
build/rownest-blas.c: benchmarks/row_nest.mk | build rownest-sources
	{ echo 'void cblas_sgemv(int, int, int, int, float, const float *, int, const float *, int, float, float *, int);'; \
	  echo 'static void matmul(float *y, float *x, float *w, int n, int d) { cblas_sgemv(101, 111, d, n, 1, w, n, x, 1, 0, y, 1); }'; \
	  sed 's/^void matmul(/void matmul_unused(/' build/rownest-sources/run.c; } > $@
	test "$$(grep -c '^void matmul_unused(' $@)" = 1

ROWNEST_DARKNET_C = $(filter-out %/compare.c,$(wildcard $(DARKNET_SOURCE)/src/*.c))
# $(1) build, $(2) level
define rownest_programs
build/rownest-llama2-$(1)-$(2).o: $(ROWNEST_DEPS) | build rownest-sources
	$$(ROWNEST_CC_$(1)) -march=$$(ROWNEST_$(2)) -DTESTING -c build/rownest-sources/run.c -o $$@
build/rownest-kmeans-$(1)-$(2).o: benchmarks/row_nest/modreg.h $(ROWNEST_DEPS) | build rownest-sources
	$$(ROWNEST_CC_$(1)) -march=$$(ROWNEST_$(2)) -Ibenchmarks/row_nest -c build/rownest-sources/kmeans.c -o $$@
build/rownest-darknet-$(1)-$(2).o: $(ROWNEST_DEPS) | build rownest-sources
	rm -rf $$@.d && mkdir $$@.d
	for f in $$(ROWNEST_DARKNET_C); do $$(ROWNEST_CC_$(1)) -march=$$(ROWNEST_$(2)) \
		-I$$(DARKNET_SOURCE)/include -I$$(DARKNET_SOURCE)/src -c $$$$f -o $$@.d/$$$$(basename $$$$f .c).o || exit 1; done
	clang -r $$@.d/*.o -o $$@
	rm -r $$@.d
endef
$(foreach t,$(ROWNEST_LEVELS),$(foreach b,$(ROWNEST_STRICT) ofast,$(eval $(call rownest_programs,$(b),$(t)))))
build/rownest-llama2-blas-v5.o: build/rownest-blas.c
	$(ROWNEST_CC_stock) -march=znver5 -DTESTING -c $< -o $@

# $(1) program, $(2) build and level, $(3) more to link
define rownest_library
build/bench-$(1)-$(2).so: build/rownest-harness-$(1).o build/rownest-$(1)-$(2).o
	clang -shared -Wl,-Bsymbolic $$^ $(3) -lm -lpthread -o $$@
build/bench-$(1)-$(2)-alt.so: build/rownest-$(1)-$(2).o build/rownest-harness-$(1).o
	clang -shared -Wl,-Bsymbolic $$^ $(3) -lm -lpthread -o $$@
ROWNEST_LIBS += build/bench-$(1)-$(2).so build/bench-$(1)-$(2)-alt.so
endef
$(foreach p,llama2 kmeans,$(foreach t,$(ROWNEST_LEVELS),$(foreach b,$(ROWNEST_STRICT),$(eval $(call rownest_library,$(p),$(b)-$(t),)))))
$(foreach t,v3 v5,$(foreach b,$(ROWNEST_STRICT),$(eval $(call rownest_library,darknet,$(b)-$(t),))))
$(foreach p,llama2 kmeans darknet,$(foreach t,v3 v5,$(eval $(call rownest_library,$(p),ofast-$(t),))))
$(eval $(call rownest_library,llama2,blas-v5,-L$$(OPENBLAS) -Wl$$(comma)-rpath$$(comma)$$(OPENBLAS) -lopenblas))

bench-rownest: build/bench-rownest.so build/bench-rownest-alt.so
	python3 -B benchmarks/row_nest.py kernels --check
bench-rownest-programs: $(ROWNEST_LIBS)
	python3 -B benchmarks/row_nest.py programs --check
