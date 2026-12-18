# Optional Linux x86-64 experiment. Check the emitted instructions, keep
# both link inputs, and give the same IR to both optimization pipelines.
ROOT_DIR := experiments/root
ROOT_DEPS := $(ROOT_DIR)/filters.h $(ROOT_DIR)/targets.mk Makefile
ROOT_CC := $(ROW_CC) -fno-math-errno -fPIC
ROOT_OBJS := build/root-stock.o build/root-opt.o build/root-directed.o build/root-hoisted.o

build/root-hoisted.o: $(ROOT_DIR)/hoisted.c experiments/rms/cut.h $(ROOT_DEPS) | build
	$(ROOT_CC) -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/root-input.ll: $(ROOT_DIR)/filters.c $(ROOT_DEPS) | build
	$(ROOT_CC) -S -emit-llvm $< -o $@

build/root-stock.ll: build/root-input.ll
	opt -passes='default<O3>' -verify-each -S $< -o $@

build/root-opt.ll: build/root-input.ll $(PLUGIN)
	opt -load-pass-plugin=$(PLUGIN) -passes='function(as-if-fma),default<O3>' \
		-verify-each -S $< -o $@

build/root-directed.o: $(ROOT_DIR)/directed.c $(ROOT_DEPS) | build
	$(ROOT_CC) -mavx512f -mavx512bw -mavx512vl -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/root-stock.o build/root-opt.o: build/root-%.o: build/root-%.ll
	llc -O3 -relocation-model=pic -filetype=obj $< -o $@.raw
	test -z "$$(llvm-nm --undefined-only $@.raw)"
	llvm-objcopy --prefix-symbols=$*_ $@.raw $@
	llvm-objdump -dr $@ > $@.dis

.PHONY: root-code
root-code: $(ROOT_OBJS)
	grep -q vsqrt build/root-stock.o.dis
	! grep -q vsqrt build/root-opt.o.dis
	grep -Eq 'vfm(add|sub)' build/root-opt.o.dis
	grep -Fq '{rd-sae}' build/root-directed.o.dis
	! grep -q vsqrt build/root-hoisted.o.dis

build/test-root: tests/llvm/native.c $(ROOT_OBJS) $(ROOT_DEPS)
	$(ROOT_CC) $< $(ROOT_OBJS) -o $@

.PHONY: root-native root-edges root-all
root-native: root-code build/test-root
	./build/test-root

root-edges: root-code build/test-root
	./build/test-root --edges

root-all: root-code build/test-root
	./build/test-root --all

ROOT_BENCH := benchmarks/root.c benchmarks/clock.h $(ROOT_OBJS) $(ROOT_DEPS)
build/bench-root.so: $(ROOT_BENCH)
	$(ROOT_CC) -shared $< $(ROOT_OBJS) -o $@

build/bench-root-alt.so: $(ROOT_BENCH)
	$(ROOT_CC) -shared build/root-hoisted.o build/root-directed.o build/root-opt.o build/root-stock.o $< -o $@

.PHONY: bench-root
bench-root: root-native build/bench-root.so build/bench-root-alt.so
	python3 -B benchmarks/root.py --check
