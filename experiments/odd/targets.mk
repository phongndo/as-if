# The host must support AVX-512F/BW/VL/BF16 and F16C, without AVX-512FP16.
ODD_DIR := experiments/odd
ODD_CC := $(ROW_CC) -fno-math-errno -fPIC
ODD_DEPS := $(ODD_DIR)/targets.mk Makefile
ODD_OBJS := build/odd-stock.o build/odd-opt.o build/odd-controls.o

build/bfone-census build/bfone-census-ubsan: tests/llvm/bfone_census.c tests/llvm/odd_oracle.h $(ODD_DEPS) | build
	$(ODD_CC) -std=c2x $(if $(filter %-ubsan,$@),-O2 -fsanitize=undefined -fsanitize-trap=all) $< -lm -o $@
	llvm-objdump -dr $@ > $@.dis
	grep -Eq 'vfm(add|sub)[0-9]+ss' $@.dis

# A second count that shares no arithmetic with the first. About one minute on
# 32 threads. Not part of CI.
build/bfone-recount: tests/llvm/bfone_recount.c experiments/odd/targets.mk | build
	gcc -std=gnu11 -O3 -Wall -Wextra -Werror -ffp-contract=off -march=x86-64-v4 -fopenmp $< -lm -o $@

.PHONY: bfone-recount
bfone-recount: build/bfone-recount
	./build/bfone-recount

.PHONY: bfone-census bfone-census-ubsan
bfone-census: build/bfone-census
	./$<

bfone-census-ubsan: build/bfone-census-ubsan
	./$<

build/bfone-precision build/bfone-precision-ubsan: tests/llvm/bfone_precision.c \
		tests/llvm/odd_oracle.h $(ODD_DEPS) | build
	$(ODD_CC) -std=c2x $(if $(filter %-ubsan,$@),-O2 -fsanitize=undefined -fsanitize-trap=all) $< -lm -o $@
	llvm-objdump -dr $@ > $@.dis
	grep -Eq 'vfm(add|sub)[0-9]+sd' $@.dis
	grep -q 'fmaf128' $@.dis

.PHONY: bfone-precision
bfone-precision: build/bfone-precision build/bfone-precision-ubsan proof
	./build/bfone-precision > build/bfone-precision.txt
	./build/bfone-precision-ubsan > build/bfone-precision-ubsan.txt
	cmp build/bfone-precision{,-ubsan}.txt
	lake env lean --run tests/isa/BFOnePrecision.lean < build/bfone-precision.txt

build/odd-controls.o: $(ODD_DIR)/controls.c $(ODD_DEPS) | build
	$(ODD_CC) -c $< -o $@
	test -z "$$(llvm-nm --undefined-only $@)"
	llvm-objdump -dr $@ > $@.dis

build/odd-input.ll: $(ODD_DIR)/rows.c $(ODD_DEPS) | build
	$(ODD_CC) -S -emit-llvm $< -o $@
	grep -Fq '@llvm.fma.v32f16' $@
	grep -Fq '@llvm.fma.v32bf16' $@

build/odd-stock.ll: build/odd-input.ll
	opt -passes='default<O3>' -verify-each -S $< -o $@

# Run late: subsequent SLP can reintroduce flushing BF16 inserts in tails.
build/odd-opt.ll: build/odd-stock.ll $(PLUGIN)
	$(OPT_ODD) -S $< -o $@
	! grep -Eq 'call .*@llvm\.fma\.' $@

build/odd-stock.o build/odd-opt.o: build/odd-%.o: build/odd-%.ll
	llc -O3 -relocation-model=pic -filetype=obj $< -o $@.raw
	llvm-objcopy --redefine-sym half_fma=$*_half_fma --redefine-sym bfloat_fma=$*_bfloat_fma $@.raw $@
	llvm-objdump -dr $@ > $@.dis

.PHONY: odd-code
odd-code: $(ODD_OBJS)
	grep -q __truncdfhf2 build/odd-stock.o.dis
	test -z "$$(llvm-nm --undefined-only build/odd-opt.o)"
	grep -Fq '{rd-sae}' build/odd-opt.o.dis
	grep -Fq '{ru-sae}' build/odd-opt.o.dis
	grep -q vcvtneps2bf16 build/odd-opt.o.dis
	! grep -Eq 'vcvtneps2bf16.*%xmm' build/odd-opt.o.dis

build/test-odd: tests/llvm/odd.c tests/llvm/odd_oracle.h tests/kernels/vectors.h $(ODD_OBJS) $(ODD_DEPS)
	$(ODD_CC) $< $(ODD_OBJS) -o $@

.PHONY: odd-native
odd-native: odd-code build/test-odd
	./build/test-odd

ODD_BENCH := benchmarks/odd.c benchmarks/clock.h tests/llvm/odd_oracle.h $(ODD_OBJS) $(ODD_DEPS)
build/bench-odd.so: $(ODD_BENCH)
	$(ODD_CC) -shared $< $(ODD_OBJS) -o $@

build/bench-odd-alt.so: $(ODD_BENCH)
	$(ODD_CC) -shared build/odd-controls.o build/odd-opt.o build/odd-stock.o $< -o $@

.PHONY: bench-odd
bench-odd: odd-native build/bench-odd.so build/bench-odd-alt.so
	python3 -B benchmarks/odd.py --check

build/odd-isa: tests/isa/odd.c tests/llvm/odd_oracle.h build/odd-opt.o $(ODD_DEPS)
	$(ODD_CC) $< build/odd-opt.o -o $@

.PHONY: odd-isa
odd-isa: proof build/odd-isa
	./build/odd-isa | lake env lean --run tests/isa/Odd.lean

.PHONY: odd-shapes
odd-shapes: odd-proof
	python3 -B tests/llvm/odd_shapes.py
	llc -O3 -mcpu=native -relocation-model=pic -filetype=obj build/odd-fixture.after.ll -o build/odd-fixture.o
	llc -O3 -mcpu=native -relocation-model=pic -filetype=obj build/odd-call.ll -o build/odd-call.o
	$(ODD_CC) -Ibuild tests/llvm/odd_shapes.c build/odd-{fixture,call}.o -o build/odd-shapes
	./build/odd-shapes

.PHONY: bfloat-pack
bfloat-pack: | build
	llc -O3 -mcpu=native -filetype=obj tests/llvm/bfloat-pack.ll -o build/bfloat-pack.o
	sed 's/@pack_/@soft_/g' tests/llvm/bfloat-pack.ll | \
		llc -O3 -mcpu=native -mattr=-avx512bf16 -filetype=obj -o build/bfloat-pack-soft.o
	llvm-objdump -dr build/bfloat-pack{,-soft}.o > build/bfloat-pack.dis
	$(ODD_CC) tests/llvm/bfloat-pack.c build/bfloat-pack{,-soft}.o -o build/bfloat-pack
	./build/bfloat-pack

include experiments/odd/bfone.mk
