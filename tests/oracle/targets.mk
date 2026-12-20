ORACLE := tests/oracle
ORACLE_FLAGS := -O2 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -fno-lto
build/oracle-candidate.o: $(ORACLE)/candidate.c $(ORACLE)/functions.inc kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -mfma -c $< -o $@

build/oracle: $(ORACLE)/check.cpp $(ORACLE)/functions.inc $(ORACLE)/domain.h $(ORACLE)/reference.h $(ORACLE)/ball.h $(ORACLE)/targets.mk build/oracle-candidate.o | build
	clang++ -std=c++20 $(ORACLE_FLAGS) $< build/oracle-candidate.o $$(pkg-config --cflags --libs flint) -lm -o $@

build/oracle-orders: $(ORACLE)/orders.c $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

.PHONY: oracle-cases oracle-orders
oracle-cases: build/oracle
	python3 tests/oracle/cases.py | ./build/oracle

oracle-orders: build/oracle build/oracle-orders
	./build/oracle softplusf 39ea41d0
	./build/oracle logsigmoidf b9ea41d0
	./build/oracle mishf b3a00000
	./build/oracle normcdff 33a06c99
	./build/oracle normcdff b3206c99
	./build/oracle logndtrf d8800800
	./build/oracle logndtrf c481d7e3
	./build/oracle-orders

build/no-tables.h: $(ORACLE)/tables.py kernels/x86_64/math_core_cr.h | build
	python3 -B tests/oracle/tables.py --generate

build/oracle-no-tables: build/oracle build/no-tables.h
	clang -std=c11 $(ORACLE_FLAGS) -mfma -DNO_TABLES -Ibuild -c $(ORACLE)/candidate.c -o build/no-tables.o
	clang++ -std=c++20 $(ORACLE_FLAGS) $(ORACLE)/check.cpp build/no-tables.o $$(pkg-config --cflags --libs flint) -lm -o $@

.PHONY: oracle-tables
oracle-tables: build/oracle-no-tables
	python3 -B tests/oracle/tables.py

build/oracle-tails: $(ORACLE)/tails.c build/oracle-candidate.o
	clang -std=c11 $(ORACLE_FLAGS) $^ -lm -o $@

.PHONY: oracle-tails
oracle-tails: build/oracle-tails
	./build/oracle-tails

build/oracle.vectors: build/oracle $(ORACLE)/cases.py $(ORACLE)/tables.py $(ORACLE)/targets.mk
	python3 -B $(ORACLE)/cases.py | ./build/oracle --vectors >$@

build/oracle-avx512: $(ORACLE)/simd.c $(ORACLE)/vectors.h $(ORACLE)/functions.inc kernels/x86_64/math_core_avx512.h kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -march=x86-64-v4 $< -lm -o $@

.PHONY: oracle-avx512
oracle-avx512: build/oracle-avx512 build/oracle.vectors
	./build/oracle-avx512 <build/oracle.vectors

# This small fixed corpus can be run without FLINT in the default shell.
build/oracle-scalar: $(ORACLE)/simd.c $(ORACLE)/vectors.h $(ORACLE)/functions.inc kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -DSCALAR $(if $(filter x86_64,$(ARCH)),-mfma,) $< -lm -o $@

.PHONY: oracle-regression oracle-recheck
check: oracle-regression
oracle-regression: build/oracle-scalar $(if $(filter x86_64,$(ARCH)),build/oracle-avx512,)
	@for driver in $^; do ./$$driver <$(ORACLE)/regression.vectors; done

oracle-recheck: build/oracle
	awk '$$1 != "end" {print $$1, $$2}' $(ORACLE)/regression.vectors | ./build/oracle --vectors | cmp - $(ORACLE)/regression.vectors

.PHONY: oracle-coverage
check: oracle-coverage
oracle-coverage:
	python3 -B tests/oracle/test_sweep.py
	python3 -B tests/oracle/ledgers.py
