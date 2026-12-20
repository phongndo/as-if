// SPDX-License-Identifier: (Apache-2.0 WITH LLVM-exception) OR MIT
// Build with llama.cpp at the revision pinned by benchmarks/llama.mk.
#include <llama.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: prepare-smol INPUT-BF16 OUTPUT-Q4\n");
        return 2;
    }
    llama_model_quantize_params params = llama_model_quantize_default_params();
    params.ftype = LLAMA_FTYPE_MOSTLY_Q4_0;
    params.pure = true;
    params.quantize_output_tensor = true;
    params.nthread = 1;
    llama_backend_init();
    uint32_t result = llama_model_quantize(argv[1], argv[2], &params);
    llama_backend_free();
    return result == 0 ? 0 : 1;
}
