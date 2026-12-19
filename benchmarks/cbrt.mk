CBRT_CC := env -u NIX_ENFORCE_NO_NATIVE clang $(FLAGS) -fno-math-errno -march=native -fPIC

COREMATH_CBRTF := $(wildcard $(COREMATH_DIR)/src/binary32/cbrt/cbrtf.c)
COREMATH_CBRT := $(wildcard $(COREMATH_DIR)/src/binary64/cbrt/cbrt.c)

ifneq ($(and $(COREMATH_CBRTF),$(COREMATH_CBRT)),)
COREMATH_CBRT_OBJS := build/cr_cbrtf.o build/cr_cbrt.o
COREMATH_CBRT_DEF := -DHAVE_COREMATH
else
COREMATH_CBRT_OBJS :=
COREMATH_CBRT_DEF :=
endif

build/cr_cbrtf.o: $(COREMATH_CBRTF) benchmarks/cbrt.mk | build
	env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -O3 -fno-fast-math -ffp-contract=off -fno-math-errno -march=native -fPIC -c $< -o $@

build/cr_cbrt.o: $(COREMATH_CBRT) benchmarks/cbrt.mk | build
	env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -O3 -fno-fast-math -ffp-contract=off -fno-math-errno -march=native -fPIC -c $< -o $@

build/cbrt-llvm-stock.ll: benchmarks/cbrt_llvm.c benchmarks/cbrt.mk | build
	$(CBRT_CC) -O1 -S -emit-llvm $< -o $@

build/cbrt-llvm-opt-in.ll: benchmarks/cbrt_llvm.c benchmarks/cbrt.mk | build
	$(CBRT_CC) -O1 -DASIF_VARIANT -S -emit-llvm $< -o $@

build/cbrt-llvm-stock.o: build/cbrt-llvm-stock.ll | build
	opt -passes="default<O3>" $< -o build/cbrt-llvm-stock.bc
	$(CBRT_CC) -Wno-unused-command-line-argument -c build/cbrt-llvm-stock.bc -o $@

build/cbrt-llvm-opt.o: build/cbrt-llvm-opt-in.ll $(PLUGIN) | build
	opt -load-pass-plugin=$(PLUGIN) -passes="function(as-if-cbrt),default<O3>" -verify-each $< -o build/cbrt-llvm-opt.bc
	$(CBRT_CC) -Wno-unused-command-line-argument -c build/cbrt-llvm-opt.bc -o $@

build/cbrt-bench.o: benchmarks/cbrt.c kernels/x86_64/cbrt.h benchmarks/clock.h benchmarks/cbrt.mk | build
	$(CBRT_CC) $(COREMATH_CBRT_DEF) -c $< -o $@

build/bench-cbrt.so: build/cbrt-bench.o build/cbrt-llvm-stock.o build/cbrt-llvm-opt.o $(COREMATH_CBRT_OBJS) | build
	$(CBRT_CC) -shared $^ -lm -lmvec -o $@

build/bench-cbrt-alt.so: $(COREMATH_CBRT_OBJS) build/cbrt-llvm-opt.o build/cbrt-llvm-stock.o build/cbrt-bench.o | build
	$(CBRT_CC) -shared $^ -lm -lmvec -o $@

.PHONY: bench-cbrt
bench-cbrt: build/bench-cbrt.so build/bench-cbrt-alt.so
