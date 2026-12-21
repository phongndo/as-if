SHIFT_FLAGS := $(FLAGS) -march=znver5 -mprefer-vector-width=512 -fPIC
SHIFT_ARMS := offsets queries keys search permute reuse
SHIFT_OBJS := $(addprefix build/shift-bench-,$(addsuffix .o,$(SHIFT_ARMS)))
SHIFT_DEPS := kernels/x86_64/shifted_rank.h kernels/shifted_counts.h benchmarks/shifted.mk Makefile

build/shift-bench-%.o: benchmarks/shifted.c $(SHIFT_DEPS) | build
	clang $(SHIFT_FLAGS) -DARM=$* -D$$(echo $* | tr 'a-z' 'A-Z') -c $< -o $@

build/shift-bench-timer.o: benchmarks/shifted_timer.c benchmarks/clock.h $(SHIFT_DEPS) | build
	clang $(SHIFT_FLAGS) -fno-vectorize -fno-slp-vectorize -c $< -o $@

build/bench-shift.so: build/shift-bench-timer.o $(SHIFT_OBJS)
	clang -shared $^ -lm -o $@

build/bench-shift-alt.so: build/shift-bench-timer.o $(SHIFT_OBJS)
	clang -shared build/shift-bench-{reuse,permute,search,keys,queries,offsets,timer}.o -lm -o $@

.PHONY: bench-shift
bench-shift: build/bench-shift.so build/bench-shift-alt.so
	python3 -BO benchmarks/shifted.py --check
