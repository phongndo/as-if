SHIFT_FLAGS := $(FLAGS) -march=znver5 -mprefer-vector-width=512 -fPIC
SHIFT_ARMS := offsets queries keys search permute reuse
SHIFT_OBJS := $(addprefix build/shift-bench-,$(addsuffix .o,$(SHIFT_ARMS)))
SHIFT_DEPS := kernels/x86_64/shifted_sort.h kernels/x86_64/shifted_rank.h kernels/shifted_counts.h benchmarks/shifted.mk Makefile

build/shift-bench-%.o: benchmarks/shifted.c benchmarks/shifted_extra.h $(SHIFT_DEPS) | build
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

SHIFT_COMPARE := offsets lanes packmask twoheap plain ordered
SHIFT_CONTROL_FLAGS := $(SHIFT_FLAGS) -fno-trapping-math -fno-math-errno
SHIFT_CONTROL_INPUTS := benchmarks/shifted.c benchmarks/shifted_extra.h $(SHIFT_DEPS)
SHIFT_CC_LIBS := $(foreach compiler,clang gcc,build/bench-rank-$(compiler).so build/bench-rank-$(compiler)-alt.so)
SHIFT_SHUFFLE := ordered twoheap direct shuffled pivots upper
SHIFT_SHUFFLE_LIBS := $(foreach compiler,clang gcc,build/bench-levels-$(compiler).so build/bench-levels-$(compiler)-alt.so)

define SHIFT_COMPILER
build/rank-$(1)-%.o: $$(SHIFT_CONTROL_INPUTS) | build
	$(1) $$(SHIFT_CONTROL_FLAGS) -DARM=$$* -D$$$$(echo $$* | tr 'a-z' 'A-Z') -c $$< -o $$@

build/bench-rank-$(1).so: build/shift-bench-timer.o $$(addprefix build/rank-$(1)-,$$(addsuffix .o,$$(SHIFT_COMPARE)))
	$(1) -shared $$^ -lm -o $$@

build/bench-rank-$(1)-alt.so: build/shift-bench-timer.o $$(addprefix build/rank-$(1)-,$$(addsuffix .o,$$(SHIFT_COMPARE)))
	$(1) -shared build/rank-$(1)-{ordered,plain,twoheap,packmask,lanes,offsets}.o build/shift-bench-timer.o -lm -o $$@

build/bench-levels-$(1).so: build/shift-bench-timer.o $$(addprefix build/rank-$(1)-,$$(addsuffix .o,$$(SHIFT_SHUFFLE)))
	$(1) -shared $$^ -lm -o $$@

build/bench-levels-$(1)-alt.so: build/shift-bench-timer.o $$(addprefix build/rank-$(1)-,$$(addsuffix .o,$$(SHIFT_SHUFFLE)))
	$(1) -shared build/rank-$(1)-{upper,pivots,shuffled,direct,twoheap,ordered}.o build/shift-bench-timer.o -lm -o $$@
endef

$(foreach compiler,clang gcc,$(eval $(call SHIFT_COMPILER,$(compiler))))

.PHONY: bench-rank
bench-rank: $(SHIFT_CC_LIBS) shifted-sort
	python3 -BO benchmarks/shifted.py --compilers --check

.PHONY: bench-levels
bench-levels: $(SHIFT_SHUFFLE_LIBS) shifted-sort
	python3 -BO benchmarks/shifted.py --levels --check
