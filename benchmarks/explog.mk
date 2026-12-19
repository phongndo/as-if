EXPLOG_CC := env -u NIX_ENFORCE_NO_NATIVE clang $(FLAGS) -fno-math-errno -march=native -fPIC

build/explog-llvm-stock.ll: benchmarks/explog_llvm.c benchmarks/explog.mk | build
	$(EXPLOG_CC) -O1 -S -emit-llvm $< -o $@

build/explog-llvm-opt-in.ll: benchmarks/explog_llvm.c benchmarks/explog.mk | build
	$(EXPLOG_CC) -O1 -DASIF_VARIANT -S -emit-llvm $< -o $@

build/explog-llvm-stock.o: build/explog-llvm-stock.ll | build
	opt -passes="default<O3>" $< -o build/explog-llvm-stock.bc
	$(EXPLOG_CC) -Wno-unused-command-line-argument -c build/explog-llvm-stock.bc -o $@

build/explog-llvm-opt.o: build/explog-llvm-opt-in.ll $(PLUGIN) | build
	opt -load-pass-plugin=$(PLUGIN) -passes="function(as-if-explog),default<O3>" -verify-each $< -o build/explog-llvm-opt.bc
	$(EXPLOG_CC) -Wno-unused-command-line-argument -c build/explog-llvm-opt.bc -o $@

build/explog-bench.o: benchmarks/explog.c benchmarks/clock.h benchmarks/explog.mk | build
	$(EXPLOG_CC) -c $< -o $@

build/bench-explog.so: build/explog-bench.o build/explog-llvm-stock.o build/explog-llvm-opt.o | build
	$(EXPLOG_CC) -shared $^ -lm -lmvec -o $@

build/bench-explog-alt.so: build/explog-llvm-opt.o build/explog-llvm-stock.o build/explog-bench.o | build
	$(EXPLOG_CC) -shared $^ -lm -lmvec -o $@

.PHONY: bench-explog
bench-explog: build/bench-explog.so build/bench-explog-alt.so
