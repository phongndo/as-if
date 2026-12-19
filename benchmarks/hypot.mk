HYPOT_CC := env -u NIX_ENFORCE_NO_NATIVE clang $(FLAGS) -fno-math-errno -march=native -fPIC
HYPOT_DEPS := benchmarks/hypot.c benchmarks/hypot_llvm.c kernels/x86_64/hypot.h kernels/x86_64/hypot_lt.S kernels/x86_64/hypot_cr.S benchmarks/clock.h benchmarks/hypot.mk

build/hypot-llvm-stock.ll: benchmarks/hypot_llvm.c benchmarks/hypot.mk | build
	$(HYPOT_CC) -O1 -S -emit-llvm $< -o $@

build/hypot-llvm-opt-in.ll: benchmarks/hypot_llvm.c benchmarks/hypot.mk | build
	$(HYPOT_CC) -O1 -DASIF_VARIANT -S -emit-llvm $< -o $@

build/hypot-llvm-stock.o: build/hypot-llvm-stock.ll | build
	opt -passes="default<O3>" $< -o build/hypot-llvm-stock.bc
	$(HYPOT_CC) -Wno-unused-command-line-argument -c build/hypot-llvm-stock.bc -o $@

build/hypot-llvm-opt.o: build/hypot-llvm-opt-in.ll $(PLUGIN) | build
	opt -load-pass-plugin=$(PLUGIN) -passes="function(as-if-hypot),default<O3>" -verify-each $< -o build/hypot-llvm-opt.bc
	$(HYPOT_CC) -Wno-unused-command-line-argument -c build/hypot-llvm-opt.bc -o $@

build/hypot-bench.o: benchmarks/hypot.c kernels/x86_64/hypot.h benchmarks/clock.h benchmarks/hypot.mk | build
	$(HYPOT_CC) -c $< -o $@

build/bench-hypot.so: build/hypot-bench.o build/hypot-llvm-stock.o build/hypot-llvm-opt.o build/hypot_lt-x86_64.o build/hypot_cr-x86_64.o | build
	$(HYPOT_CC) -shared $^ -lm -lmvec -o $@

build/bench-hypot-alt.so: build/hypot_cr-x86_64.o build/hypot_lt-x86_64.o build/hypot-llvm-opt.o build/hypot-llvm-stock.o build/hypot-bench.o | build
	$(HYPOT_CC) -shared $^ -lm -lmvec -o $@

.PHONY: bench-hypot
bench-hypot: build/bench-hypot.so build/bench-hypot-alt.so
