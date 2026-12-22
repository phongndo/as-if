EXACT_PASS := build/ExactReduce.so
$(EXACT_PASS): llvm/ExactReduce.cpp llvm/targets.mk llvm/exact_reduce.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: exact-reduce exact-reduce-extended
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: exact-reduce
endif
exact-reduce: $(EXACT_PASS)
	python3 -BO tests/kernels/exact_reduce.py x86-64
exact-reduce-extended: exact-reduce
	python3 -BO tests/kernels/exact_reduce.py x86-64-v3 --first 10 --seeds 10
	python3 -BO tests/kernels/exact_reduce.py znver5 --first 20 --seeds 10
