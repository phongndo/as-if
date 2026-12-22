# Kernels: three x86 levels by three builds. SQL queries: see exact-reduce-plan.md.
REDUCE_CASES := tests/kernels/exact_reduce_cases.c
REDUCE_FLAGS := -std=gnu11 -O3 -ffp-contract=on -fno-lto -fPIC -w
REDUCE_v1 := x86-64
REDUCE_v3 := x86-64-v3
REDUCE_v5 := znver5
REDUCE_OBJS :=

define reduce_level
build/reduce-stock-$(1).o: $(REDUCE_CASES) benchmarks/exact_reduce.mk | build
	clang $(REDUCE_FLAGS) -march=$(REDUCE_$(1)) '-DF(x)=x##_stock_$(1)' -c $$< -o $$@
build/reduce-exact-$(1).o: $(REDUCE_CASES) $(EXACT_PASS) benchmarks/exact_reduce.mk | build
	clang $(REDUCE_FLAGS) -march=$(REDUCE_$(1)) -fpass-plugin=$(EXACT_PASS) '-DF(x)=x##_exact_$(1)' -c $$< -o $$@
build/reduce-gcc-$(1).o: $(REDUCE_CASES) benchmarks/exact_reduce.mk | build
	gcc $(REDUCE_FLAGS) -march=$(REDUCE_$(1)) '-DF(x)=x##_gcc_$(1)' -c $$< -o $$@
REDUCE_OBJS += build/reduce-stock-$(1).o build/reduce-exact-$(1).o build/reduce-gcc-$(1).o
endef
$(foreach t,v1 v3 v5,$(eval $(call reduce_level,$(t))))

build/reduce-hand.o: benchmarks/exact_reduce_hand.c benchmarks/exact_reduce.mk | build
	clang $(REDUCE_FLAGS) -march=znver5 -c $< -o $@
build/reduce-bench.o: benchmarks/exact_reduce.c benchmarks/clock.h benchmarks/exact_reduce.mk | build
	clang $(REDUCE_FLAGS) -c $< -o $@

build/bench-reduce.so: build/reduce-bench.o $(REDUCE_OBJS) build/reduce-hand.o
	clang -shared $^ -lm -o $@
build/bench-reduce-alt.so: build/reduce-hand.o $(foreach t,v5 v3 v1,$(foreach b,gcc exact stock,build/reduce-$(b)-$(t).o)) build/reduce-bench.o
	clang -shared $^ -lm -o $@

.PHONY: bench-reduce bench-knn
bench-reduce: build/bench-reduce.so build/bench-reduce-alt.so
	python3 -B benchmarks/exact_reduce.py kernels --check

# SQLITE_VEC_DIR holds the files of benchmarks/sqlite_vec/SHA256SUMS.
# SQLITE_DEV and SQLITE_LIB come from
#   nix build --no-link --print-out-paths --inputs-from . nixpkgs#sqlite.dev nixpkgs#sqlite.out
KNN_BASE = -O3 -fPIC -w -DSQLITE_CORE -DSQLITE_VEC_STATIC -DSQLITE_VEC_ENABLE_AVX -I$(SQLITE_VEC_DIR) -I$(SQLITE_DEV)/include
KNN_avx2 := -mavx -mavx2
KNN_znver5 := -march=znver5
KNN_LIBS :=

.PHONY: knn-source
knn-source:
	cd "$(SQLITE_VEC_DIR)" && sha256sum --quiet -c $(CURDIR)/benchmarks/sqlite_vec/SHA256SUMS

define knn_level
build/knn-stock-$(1).o: benchmarks/exact_reduce.mk | build knn-source
	clang $$(KNN_BASE) $(KNN_$(1)) -c $$(SQLITE_VEC_DIR)/sqlite-vec.c -o $$@
build/knn-exact-$(1).o: $(EXACT_PASS) benchmarks/exact_reduce.mk | build knn-source
	clang $$(KNN_BASE) $(KNN_$(1)) -fpass-plugin=$(EXACT_PASS) -c $$(SQLITE_VEC_DIR)/sqlite-vec.c -o $$@
build/knn-gcc-$(1).o: benchmarks/exact_reduce.mk | build knn-source
	gcc $$(KNN_BASE) $(KNN_$(1)) -c $$(SQLITE_VEC_DIR)/sqlite-vec.c -o $$@
endef
$(foreach t,avx2 znver5,$(eval $(call knn_level,$(t))))

build/knn-query.o: benchmarks/sqlite_vec/knn.c benchmarks/clock.h benchmarks/exact_reduce.mk | build knn-source
	clang -O2 -fPIC -DSQLITE_CORE -DSQLITE_VEC_STATIC -I$(SQLITE_VEC_DIR) -I$(SQLITE_DEV)/include -c $< -o $@

define knn_library
build/bench-knn-$(1).so: build/knn-query.o build/knn-$(1).o
	clang -shared -Wl,-Bsymbolic $$^ -L$$(SQLITE_LIB)/lib -Wl,-rpath,$$(SQLITE_LIB)/lib -lsqlite3 -lm -o $$@
build/bench-knn-$(1)-alt.so: build/knn-$(1).o build/knn-query.o
	clang -shared -Wl,-Bsymbolic $$^ -L$$(SQLITE_LIB)/lib -Wl,-rpath,$$(SQLITE_LIB)/lib -lsqlite3 -lm -o $$@
KNN_LIBS += build/bench-knn-$(1).so build/bench-knn-$(1)-alt.so
endef
$(foreach t,avx2 znver5,$(foreach b,stock exact gcc,$(eval $(call knn_library,$(b)-$(t)))))

bench-knn: $(KNN_LIBS)
	python3 -B benchmarks/exact_reduce.py knn --check
