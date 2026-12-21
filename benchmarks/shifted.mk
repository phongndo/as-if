SHIFT_FLAGS := $(FLAGS) -march=znver5 -mprefer-vector-width=512 -fPIC
SHIFT_ARMS := offsets queries keys search permute reuse
SHIFT_OBJS := $(addprefix build/shift-bench-,$(addsuffix .o,$(SHIFT_ARMS)))
SHIFT_DEPS := kernels/x86_64/shifted_sort.h kernels/x86_64/shifted_rank.h kernels/shifted_counts.h benchmarks/shifted.mk Makefile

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

SHIFT_FAST := $(addprefix build/shift-bench-,timer.o offsets.o permute.o network.o ordered.o)
build/bench-network.so: $(SHIFT_FAST)
	clang -shared $^ -lm -o $@

build/bench-network-alt.so: $(SHIFT_FAST)
	clang -shared build/shift-bench-{ordered,network,permute,offsets,timer}.o -lm -o $@

build/shifted-sort: tests/oracle/shifted_sort.c $(SHIFT_DEPS) | build
	clang $(FLAGS) -march=x86-64-v4 $< -lm -o $@

.PHONY: shifted-sort bench-network
shifted-directed: shifted-sort
shifted-sort: build/shifted-sort
	$<

bench-network: build/bench-network.so build/bench-network-alt.so shifted-sort
	python3 -BO benchmarks/shifted.py --network --check
