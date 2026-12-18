# Optional LGPL FFmpeg CPU filter study. Retain the public source tree
# unchanged and put configure output, libraries and variants under build/.
FF_REF := bd505dec27ddadfdee2ee870c7eec1660a6806ae
FF_SRC := $(CURDIR)/.local/FFmpeg-$(FF_REF)
FF_DIR := $(CURDIR)/build/ffmpeg
FF_ENV := env -u NIX_ENFORCE_NO_NATIVE GIT_CEILING_DIRECTORIES="$(CURDIR)/.local:$(CURDIR)/build" LC_ALL=C
FF_FLAGS := -O3 -march=native -fno-fast-math -ffp-contract=off -fno-lto -fno-math-errno

.PHONY: ffmpeg-fetch ffmpeg-build speech-fetch
ffmpeg-fetch:
	python3 -B tools/reference.py ffmpeg

speech-fetch:
	python3 -B tools/reference.py speech

ffmpeg-build: ffmpeg-fetch | build
	nasm -v
	mkdir -p $(FF_DIR)
	cd $(FF_DIR) && $(FF_ENV) $(FF_SRC)/configure --cc=clang --cxx=clang++ \
		--ar=llvm-ar --ranlib=llvm-ranlib --nm=llvm-nm --disable-autodetect \
		--disable-doc --disable-programs --disable-network --disable-debug \
		--disable-everything --disable-avdevice --disable-avformat --disable-avcodec \
		--disable-swresample --disable-swscale --enable-avfilter \
		--enable-filter=silenceremove --extra-cflags="$(FF_FLAGS)"
	$(FF_ENV) $(MAKE) -C $(FF_DIR) -j2 V=1 libavfilter/libavfilter.a libavutil/libavutil.a

FF_OBJECT := $(FF_DIR)/libavfilter/af_silenceremove.o
FF_VARIANTS := $(addprefix $(FF_DIR)/variants/,baseline.o direct.o cut.o channels.o combined.o trace.o)

$(FF_DIR)/variants/%.o: experiments/rms/ffmpeg.py experiments/rms/cut.h $(FF_OBJECT) benchmarks/ffmpeg.mk
	$(FF_ENV) python3 -B $< $*

.PHONY: ffmpeg-variants
ffmpeg-variants: $(FF_VARIANTS)

FF_LIBS := $(FF_DIR)/libavfilter/libavfilter.a $(FF_DIR)/libavutil/libavutil.a
FF_LINK := $(FF_ENV) clang -std=c17 -Wall -Wextra -Werror $(FF_FLAGS) -fPIC -shared \
	-I$(FF_DIR) -isystem $(FF_SRC) -Wl,-z,defs -Wl,-Bsymbolic
FF_LINK_LIBS := $(FF_LIBS) -lm -latomic -pthread
FF_DEPS := benchmarks/ffmpeg.c benchmarks/clock.h benchmarks/ffmpeg.mk $(FF_LIBS)

build/ff-original.so: $(FF_DEPS)
	$(FF_LINK) -DORIGINAL $< $(FF_LINK_LIBS) -o $@

build/ff-negative.so: $(FF_DEPS) $(FF_DIR)/variants/naive.o
	$(FF_LINK) -DNEGATIVE $< $(FF_DIR)/variants/naive.o $(FF_LINK_LIBS) -o $@

build/ff-forward.so: $(FF_DEPS) $(FF_VARIANTS)
	$(FF_LINK) $< $(FF_VARIANTS) $(FF_LINK_LIBS) -o $@

build/ff-reverse.so: $(FF_DEPS) $(FF_VARIANTS)
	$(FF_LINK) $< $(addprefix $(FF_DIR)/variants/,trace.o combined.o channels.o cut.o direct.o baseline.o) \
		$(FF_LINK_LIBS) -o $@

.PHONY: ffmpeg-drivers ffmpeg-check
ffmpeg-drivers: build/ff-original.so build/ff-negative.so build/ff-forward.so build/ff-reverse.so

ffmpeg-check: ffmpeg-drivers
	python3 -B benchmarks/ffmpeg.py --check
