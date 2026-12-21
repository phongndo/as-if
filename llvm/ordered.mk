# Explicit opt-in via Clang -fpass-plugin or opt -load-pass-plugin.
ORDERED_PASS := build/OrderedMean.so
$(ORDERED_PASS): llvm/OrderedMean.cpp llvm/OrderedTarget.h llvm/HardwareFP.h \
		llvm/targets.mk llvm/ordered.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: ordered-llvm ordered-llvm-extended
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: ordered-llvm
endif
ordered-llvm: $(ORDERED_PASS)
	python3 -BO tests/kernels/ordered_llvm.py x86-64
ordered-llvm-extended: ordered-llvm
	python3 -BO tests/kernels/ordered_llvm.py x86-64-v3
	python3 -BO tests/kernels/ordered_llvm.py znver5
