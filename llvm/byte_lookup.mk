# Build the plugin on the host. The ordinary tier only cross-compiles
# the generated test kernels, including on hosts without AVX-512.
build/ByteLookup.so: llvm/ByteLookup.cpp llvm/targets.mk llvm/byte_lookup.mk Makefile | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: byte-lookup-llvm byte-lookup-native
byte-lookup-llvm: build/ByteLookup.so
	python3 -BO tests/llvm/byte_lookup.py
byte-lookup-native: build/ByteLookup.so
	python3 -BO tests/llvm/byte_lookup.py --native

ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: byte-lookup-llvm
endif
