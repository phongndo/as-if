FREM_PASS := build/FRem.so
$(FREM_PASS): llvm/FRem.cpp llvm/targets.mk llvm/frem.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: frem frem-shapes
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: frem-shapes
check: frem
endif
# Reads IR only.
frem-shapes: $(FREM_PASS)
	python3 -BO tests/kernels/frem.py shapes
# Runs code with FMA and AVX-512.
frem: frem-shapes
	python3 -BO tests/kernels/frem.py pairs x86-64
	python3 -BO tests/kernels/frem.py pairs x86-64-v3
	python3 -BO tests/kernels/frem.py pairs x86-64-v4
	python3 -BO tests/kernels/frem.py half x86-64-v4
