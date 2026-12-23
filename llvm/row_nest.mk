ROW_NEST_PASS := build/RowNest.so
$(ROW_NEST_PASS): llvm/RowNest.cpp llvm/HardwareFP.h llvm/targets.mk llvm/row_nest.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: row-nest row-nest-extended
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: row-nest
endif
row-nest: $(ROW_NEST_PASS)
	python3 -BO tests/kernels/row_nest.py x86-64
row-nest-extended: row-nest
	python3 -BO tests/kernels/row_nest.py x86-64-v3 --first 10 --seeds 10
	python3 -BO tests/kernels/row_nest.py znver5 --first 20 --seeds 10
