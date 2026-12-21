SUM_PASS := build/OrderedSum.so
$(SUM_PASS): llvm/OrderedSum.cpp llvm/targets.mk llvm/ordered_sum.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: signed-llvm signed-llvm-extended
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: signed-llvm
endif
signed-llvm: $(SUM_PASS)
	python3 -BO tests/kernels/signed_llvm.py x86-64
signed-llvm-extended: signed-llvm
	python3 -BO tests/kernels/signed_llvm.py x86-64-v3
	python3 -BO tests/kernels/signed_llvm.py znver5
