# Explicit opt-in via Clang -fpass-plugin or opt -load-pass-plugin.
ORDERED_PASS := build/OrderedMean.so
$(ORDERED_PASS): llvm/OrderedMean.cpp llvm/targets.mk llvm/ordered.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@
