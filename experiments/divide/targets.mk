# Paired quotient loops. All passes see the same Clang -O3 module.
QUOT_DIR := experiments/divide
QUOT_FLAGS := $(ROW_CC) -fno-math-errno -fPIC -I$(QUOT_DIR) -Itests/llvm
QUOT_CXX := env -u NIX_ENFORCE_NO_NATIVE clang++ -std=c++20 $(filter-out -std=c11,$(FLAGS)) \
	-march=native -fno-math-errno -fPIC
QUOT_DEPS := $(QUOT_DIR)/targets.mk Makefile
QUOT_NAMES := stock wide split mixed fused
QUOT_LOOPS := $(addprefix build/quotient-,$(addsuffix .o,$(QUOT_NAMES)))
QUOT_OBJS := $(QUOT_LOOPS) build/quotient-runtime.o build/quotient-simd.o build/quotient-clock.o

build/quotient-input.ll: $(QUOT_DIR)/filters.c $(QUOT_DEPS) | build
	$(QUOT_FLAGS) -S -emit-llvm $< -o $@

build/quotient-stock.ll: strategy := no-op-function
build/quotient-wide.ll: strategy := as-if-divide
build/quotient-split.ll: strategy := as-if-divide-fma
build/quotient-mixed.ll: strategy := as-if-divide-bits
build/quotient-fused.ll: strategy := as-if-divide-difference

$(QUOT_LOOPS:.o=.ll): build/quotient-%.ll: build/quotient-input.ll $(PLUGIN)
	opt -load-pass-plugin=$(PLUGIN) -passes='function($(strategy)),default<O3>' \
		-verify-each -S $< -o $@

$(QUOT_LOOPS): build/quotient-%.o: build/quotient-%.ll
	llc -O3 -relocation-model=pic -filetype=obj $< -o $@.raw
	test -z "$$(llvm-nm --undefined-only $@.raw)"
	llvm-objcopy --prefix-symbols=$*_ $@.raw $@
	llvm-objdump -dr $@ > $@.dis

build/quotient-runtime.o: $(QUOT_DIR)/runtime.cpp $(QUOT_DIR)/plan.h $(QUOT_DIR)/promote.h $(QUOT_DEPS) | build
	$(QUOT_CXX) -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/quotient-simd.o: $(QUOT_DIR)/simd.c \
		$(QUOT_DIR)/plan.h $(QUOT_DIR)/promote.h $(QUOT_DEPS) | build
	$(QUOT_FLAGS) -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/quotient-clock.o: benchmarks/quotient.c benchmarks/clock.h tests/llvm/difference_cases.h \
		tests/llvm/divide_oracle.h tests/llvm/subtract.h $(QUOT_DEPS) | build
	$(QUOT_FLAGS) -c $< -o $@

build/bench-quotient-main.so: $(QUOT_OBJS)
	$(QUOT_FLAGS) -Wl,-z,defs -shared $^ -o $@

build/bench-quotient-alt.so: $(QUOT_OBJS)
	$(QUOT_FLAGS) -Wl,-z,defs -shared build/quotient-{clock,simd,runtime,fused,mixed,split,wide,stock}.o -o $@

.PHONY: quotient-code bench-quotient
quotient-code: build/bench-quotient-main.so build/bench-quotient-alt.so
	python3 -B benchmarks/quotient_check.py

bench-quotient: quotient-code
	python3 -B benchmarks/quotient.py --check
