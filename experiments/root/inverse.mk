# Run a named late pass on the exact same optimized IR as the control.
UP_FLAGS := $(FLAGS) -march=znver5 -fno-math-errno -fPIC
UP_SRC := experiments/root/reciprocal.c
UP_DEPS := experiments/root/inverse.mk Makefile
UP_NAMES := map normalize force chain
UP_LLVM := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-up-inverse -verify-each
UP_RENAME = $(foreach name,$(UP_NAMES),--redefine-sym=root_$(name)=$*_$(name))

build/up-stock.ll: $(UP_SRC) $(UP_DEPS) | build
	clang $(UP_FLAGS) -S -emit-llvm $< -o $@

build/up-late.ll: build/up-stock.ll $(PLUGIN) $(UP_DEPS)
	$(UP_LLVM) -S $< -o $@
	grep -q 'call .*@llvm.x86.avx512.mask.fixupimm.ps.512' $@

build/up-%.raw.o: build/up-%.ll $(UP_DEPS)
	llc -O3 -relocation-model=pic -filetype=obj $< -o $@

build/up-clang.raw.o: $(UP_SRC) $(UP_DEPS) | build
	clang $(UP_FLAGS) -c $< -o $@

build/up-gcc.raw.o: $(UP_SRC) $(UP_DEPS) | build
	gcc $(UP_FLAGS) -c $< -o $@

build/up-%.o: build/up-%.raw.o $(UP_DEPS)
	llvm-objcopy $(UP_RENAME) $< $@
	llvm-objdump -dr $@ >$@.dis

.PHONY: up-inverse-ir
up-inverse-ir: $(PLUGIN) build/up-late.ll
	python3 -BO tests/llvm/up_inverse.py

build/up-mutant.ll: build/up-late.ll $(UP_DEPS)
	sed '/call .*@llvm.x86.avx512.vfmadd.ps.512/s/i32 10)/i32 8)/' $< >$@
	grep -q 'call .*@llvm.x86.avx512.vfmadd.ps.512.*i32 8)' $@

UP_OBJ := build/up-stock.o build/up-late.o build/up-gcc.o
build/test-up-inverse: tests/llvm/up_inverse.c tests/cross/staged_baseline.c $(UP_OBJ) build/up-mutant.o $(UP_DEPS)
	clang $(UP_FLAGS) $(filter %.c %.o,$^) -lm -o $@

.PHONY: up-inverse-native up-inverse-full
up-inverse-native: build/test-up-inverse
	$<
up-inverse-full: build/test-up-inverse
	$< --full

UP_LINK := $(UP_OBJ) build/staged-native.o build/staged-timer.o
build/bench-late.so: $(UP_LINK)
	clang -shared $^ -lm -o $@
build/bench-late-alt.so: $(UP_LINK)
	clang -shared build/staged-{timer,native}.o build/up-{gcc,late,stock}.o -lm -o $@

.PHONY: bench-late
bench-late: build/bench-late.so build/bench-late-alt.so build/up-clang.o
	llvm-objcopy --dump-section .text=build/up-stock.text build/up-stock.o /dev/null
	llvm-objcopy --dump-section .text=build/up-clang.text build/up-clang.o /dev/null
	cmp build/up-stock.text build/up-clang.text
	python3 -B benchmarks/staged.py --late --check
