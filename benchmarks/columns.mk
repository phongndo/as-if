COLUMNS_FLAGS := $(FLAGS) -march=znver5 -mprefer-vector-width=512 -fPIC
COLUMNS_DEPS := benchmarks/columns.h benchmarks/columns.mk Makefile
COLUMNS_OBJS := build/q4-rows.o build/q4-separate.o build/q4-guarded.o

build/q4-rows.o: MODE := 0
build/q4-separate.o: MODE := 1
build/q4-guarded.o: MODE := 2

$(COLUMNS_OBJS): build/q4-%.o: benchmarks/columns.c $(COLUMNS_DEPS) $(SMOL_HEADERS) kernels/x86_64/q4_columns.h | build
	clang $(COLUMNS_FLAGS) -DASIF_Q4_LAYOUT=$(MODE) -DARM=$* -c $< -o $@

build/q4-timer.o: benchmarks/columns_timer.c benchmarks/clock.h $(COLUMNS_DEPS) | build
	clang $(COLUMNS_FLAGS) -c $< -o $@

build/bench-columns.so: build/q4-timer.o $(COLUMNS_OBJS) $(SMOL_OBJECT)
	clang -shared -Wl,-z,defs $^ -lm -pthread -o $@

build/bench-columns-alt.so: $(SMOL_OBJECT) build/q4-guarded.o build/q4-separate.o build/q4-rows.o build/q4-timer.o
	clang -shared -Wl,-z,defs $^ -lm -pthread -o $@

.PHONY: bench-columns
bench-columns: smol-columns build/smol-words build/bench-columns.so build/bench-columns-alt.so
	python3 -BO tests/inference/columns_reference.py
	python3 -BO benchmarks/columns.py --check
