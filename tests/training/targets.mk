build/training-reference: tests/training/reference.cpp tests/training/targets.mk | build
	clang++ -std=c++20 $(ORACLE_FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

build/scientific.words: build/training-reference
	./$< >$@

build/scientific-cpu: tests/kernels/scilin_det_train.c tests/training/compare.h kernels/x86_64/math_core_cr.h tests/training/targets.mk | build
	clang $(FLAGS) $< -lm -o $@

.PHONY: scientific-cpu scientific-reference
scientific-cpu: build/scientific-cpu
	./$<

scientific-reference: build/scientific-cpu build/scientific.words build/scientific-mutation
	./$< build/scientific.words
	@status=0; ./build/scientific-mutation build/scientific.words 2>build/scientific-mutation.err || status=$$?; test "$$status" = 1
	@grep -F 'dK[0] got 00000000 expected ' build/scientific-mutation.err

build/scientific-mutation: tests/kernels/scilin_det_train.c tests/training/compare.h kernels/x86_64/math_core_cr.h tests/training/targets.mk | build
	clang $(FLAGS) -DASIF_TEST_CORRUPT_DK $< -lm -o $@

.PHONY: scientific-reject
scientific-reject: build/scientific-mutation
	@status=0; ./$< >build/scientific-mutation.log || status=$$?; test "$$status" = 1
	@grep -q 'h_dK=cf0a61b171eeca79' build/scientific-mutation.log

check: scientific-cpu scientific-reject

.PHONY: adamw-reference
check portable-kernels: adamw-reference
adamw-reference:
	python3 -BO tests/training/adamw.py
