# fmod loops at three levels, and DuckDB queries. See frem-plan.md. The flags are
# clang's defaults, except that SLEEF does not set errno.
# SLEEF_DIR is an installed SLEEF 3.9.0: include/ and lib/libsleef.a.
FREM_FLAGS := -std=gnu11 -O3 -ffp-contract=off -fno-lto -fPIC -w
FREM_v1 := x86-64
FREM_v3 := x86-64-v3
FREM_v5 := znver5
FREM_f32 := float
FREM_f64 := double
FREM_LOOPS := tests/kernels/frem_loops.c
FREM_OBJS :=

build/FRemSleef.so: benchmarks/frem_sleef.cpp llvm/targets.mk benchmarks/frem.mk | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

define frem_level
build/frem-stock-$(1)-$(2).o: $(FREM_LOOPS) benchmarks/frem.mk | build
	clang $(FREM_FLAGS) -march=$(FREM_$(2)) -DREAL=$(FREM_$(1)) '-DF(x)=x##_$(1)_$(2)_stock' -c $$< -o $$@
build/frem-pass-$(1)-$(2).o: $(FREM_LOOPS) $(FREM_PASS) benchmarks/frem.mk | build
	clang $(FREM_FLAGS) -march=$(FREM_$(2)) -DREAL=$(FREM_$(1)) -fpass-plugin=$(FREM_PASS) '-DF(x)=x##_$(1)_$(2)_pass' -c $$< -o $$@
build/frem-sleef-$(1)-$(2).o: $(FREM_LOOPS) $(FREM_PASS) build/FRemSleef.so benchmarks/frem.mk | build
	clang $(FREM_FLAGS) -march=$(FREM_$(2)) -DREAL=$(FREM_$(1)) -fno-math-errno -fpass-plugin=build/FRemSleef.so -fpass-plugin=$(FREM_PASS) '-DF(x)=x##_$(1)_$(2)_sleef' -c $$< -o $$@
build/frem-gcc-$(1)-$(2).o: $(FREM_LOOPS) benchmarks/frem.mk | build
	gcc $(FREM_FLAGS) -march=$(FREM_$(2)) -DREAL=$(FREM_$(1)) '-DF(x)=x##_$(1)_$(2)_gcc' -c $$< -o $$@
FREM_OBJS += $(foreach a,stock pass sleef gcc,build/frem-$(a)-$(1)-$(2).o)
endef
$(foreach r,f32 f64,$(foreach t,v1 v3 v5,$(eval $(call frem_level,$(r),$(t)))))

build/frem-bench.o: benchmarks/frem.c benchmarks/clock.h benchmarks/frem.mk | build
	clang -std=gnu11 -O2 -fPIC -Wall -Wextra -Werror -c $< -o $@
build/bench-frem.so: build/frem-bench.o $(FREM_OBJS)
	clang -shared $^ $(SLEEF_DIR)/lib/libsleef.a -lm -o $@
build/bench-frem-alt.so: $(foreach t,v5 v3 v1,$(foreach r,f64 f32,$(foreach a,gcc sleef pass stock,build/frem-$(a)-$(r)-$(t).o))) build/frem-bench.o
	clang -shared $^ $(SLEEF_DIR)/lib/libsleef.a -lm -o $@

.PHONY: bench-frem
bench-frem: build/bench-frem.so build/bench-frem-alt.so
	python3 -B benchmarks/frem.py loops --check
