# Optional Linux measurements. Preserve the source suffix to distinguish the
# assembly dispatcher from its C clock, and the two unrelated row objects.
ROW_STUDY_DIR := build/row-study
ROW_STUDY_SRC := benchmarks/row_dispatch.c benchmarks/row_dispatch.S \
	benchmarks/bf16.c benchmarks/repeat.S experiments/bf16/row.c \
	experiments/bf16/packed.c experiments/bf16/schedule.S \
	kernels/x86_64/row.S kernels/x86_64/row_masked.S
ROW_STUDY_OBJ := $(addprefix $(ROW_STUDY_DIR)/,$(addsuffix .o,$(ROW_STUDY_SRC)))
ROW_STUDY_DEPS := benchmarks/row_study.mk benchmarks/clock.h \
	experiments/bf16/packed.h tests/kernels/vectors.h Makefile
ROW_STUDY_CC := env -u NIX_ENFORCE_NO_NATIVE clang $(FLAGS) -march=native -fPIC
ROW_STUDY_LINK := $(ROW_STUDY_CC) -shared -Wl,-Bsymbolic-functions -Wl,-z,now,-z,relro
row_reverse = $(if $(1),$(call row_reverse,$(wordlist 2,$(words $(1)),$(1))) $(firstword $(1)))

$(ROW_STUDY_OBJ): $(ROW_STUDY_DIR)/%.o: % $(ROW_STUDY_DEPS)
	mkdir -p $(@D)
	$(ROW_STUDY_CC) -c $< -o $@

$(ROW_STUDY_DIR)/main.so: $(ROW_STUDY_OBJ)
	$(ROW_STUDY_LINK) $^ -o $@

$(ROW_STUDY_DIR)/alt.so: $(ROW_STUDY_OBJ)
	$(ROW_STUDY_LINK) $(call row_reverse,$^) -o $@

.PHONY: row-study row-study-text
row-study: $(ROW_STUDY_DIR)/main.so $(ROW_STUDY_DIR)/alt.so

row-study-text: proof row-study
	python3 -B tools/check_text.py AsIf.X86.BF16Row.bytes as_if_bf16_row \
		$(ROW_STUDY_DIR)/kernels/x86_64/row.S.o \
		--shared $(ROW_STUDY_DIR)/main.so --shared $(ROW_STUDY_DIR)/alt.so
	python3 -B tools/check_text.py AsIf.X86.BF16Masked.bytes as_if_bf16_masked \
		$(ROW_STUDY_DIR)/kernels/x86_64/row_masked.S.o \
		--shared $(ROW_STUDY_DIR)/main.so --shared $(ROW_STUDY_DIR)/alt.so
