/* Run a public abuffer -> silenceremove -> abuffersink graph. The internal
 * FFFilter type is used only to pass one of the separately compiled filter
 * descriptors to the public constructor. A trial includes construction,
 * buffer copies, scheduling, EOF, output collection and destruction. */
#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/channel_layout.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/log.h"
#include <immintrin.h>
#include <stdio.h>
#include <string.h>

extern const FFFilter ff_af_silenceremove;
#ifdef NEGATIVE
extern const FFFilter ff_af_silenceremove_naive;
#elif !defined(ORIGINAL)
extern const FFFilter ff_af_silenceremove_direct, ff_af_silenceremove_cut;
extern const FFFilter ff_af_silenceremove_channels, ff_af_silenceremove_combined;
extern const FFFilter ff_af_silenceremove_trace;
#endif

uint64_t asif_rms_counts[4];

static const AVFilter *detector(unsigned which) {
    const AVFilter *filters[] = {
        &ff_af_silenceremove.p,
#ifdef NEGATIVE
        &ff_af_silenceremove_naive.p,
#elif !defined(ORIGINAL)
        &ff_af_silenceremove_direct.p, &ff_af_silenceremove_cut.p,
        &ff_af_silenceremove_channels.p, &ff_af_silenceremove_combined.p,
        &ff_af_silenceremove_trace.p,
#endif
    };
    if (which >= sizeof filters / sizeof filters[0] ||
        filters[0] != avfilter_get_by_name("silenceremove")) abort();
    return filters[which];
}

static void check(int code, int line) {
    if (code >= 0) return;
    fprintf(stderr, "graph at line %d: %s\n", line, av_err2str(code));
    abort();
}

#define OK(x) check((x), __LINE__)

struct output {
    uint8_t *data;
    size_t capacity, used;
    int width, channels, rate;
    enum AVSampleFormat format;
};

static void append(struct output *o, const void *src, size_t size) {
    if (size > o->capacity - o->used) abort();
    memcpy(o->data + o->used, src, size);
    o->used += size;
}

static void drain(AVFilterContext *sink, AVFrame *frame, struct output *o, int eof) {
    for (;;) {
        int ret = av_buffersink_get_frame(sink, frame);
        if (ret == (eof ? AVERROR_EOF : AVERROR(EAGAIN))) return;
        OK(ret);
        if (frame->nb_samples <= 0 || frame->format != o->format ||
            frame->sample_rate != o->rate || frame->ch_layout.nb_channels != o->channels)
            abort();
        int64_t hdr[] = {frame->pts, frame->duration, frame->nb_samples};
        append(o, hdr, sizeof hdr);
        append(o, frame->data[0], (size_t)frame->nb_samples * o->channels * o->width);
        av_frame_unref(frame);
    }
}

uint64_t graph_run(unsigned which, const void *src, int samples, int width, int channels,
                   int rate, int block, const char *settings, int commands,
                   void *dst, size_t capacity, size_t *written, uint64_t *trace) {
    if ((width != 4 && width != 8) || channels < 1 || channels > 8 ||
        rate <= 0 || block < 1 || samples < 1 || (_mm_getcsr() & 0xffc0) != 0x1f80)
        abort();
    const AVFilter *filter = detector(which);
    enum AVSampleFormat fmt = width == 4 ? AV_SAMPLE_FMT_FLT : AV_SAMPLE_FMT_DBL;
    struct output o = {dst, capacity, 0, width, channels, rate, fmt};
    memset(asif_rms_counts, 0, sizeof asif_rms_counts);
    av_log_set_level(AV_LOG_ERROR);
    uint64_t start = ns();
    AVFilterGraph *graph = avfilter_graph_alloc();
    if (!graph) abort();
    graph->nb_threads = 1;
    AVFilterContext *input, *middle, *output;
    char input_desc[256];
    AVChannelLayout layout = {0};
    av_channel_layout_default(&layout, channels);
    char layout_name[64];
    OK(av_channel_layout_describe(&layout, layout_name, sizeof layout_name));
    int len = snprintf(input_desc, sizeof input_desc,
                       "time_base=1/%d:sample_rate=%d:sample_fmt=%s:channel_layout=%s",
                       rate, rate, av_get_sample_fmt_name(fmt), layout_name);
    if (len < 0 || len >= (int)sizeof input_desc) abort();
    OK(avfilter_graph_create_filter(&input, avfilter_get_by_name("abuffer"),
                                    "src", input_desc, NULL, graph));
    OK(avfilter_graph_create_filter(&middle, filter, "trim", settings, NULL, graph));
    OK(avfilter_graph_create_filter(&output, avfilter_get_by_name("abuffersink"),
                                    "sink", NULL, NULL, graph));
    if (middle->filter != filter) abort();
    OK(avfilter_link(input, 0, middle, 0));
    OK(avfilter_link(middle, 0, output, 0));
    OK(avfilter_graph_config(graph, NULL));
    AVRational tb = av_buffersink_get_time_base(output);
    if (tb.num != 1 || tb.den != rate) abort();
    AVFrame *frame = av_frame_alloc();
    if (!frame) abort();
    size_t stride = (size_t)width * channels;
    for (int i = 0, b = 0; i < samples; ++b) {
        int n = samples-i < block ? samples-i : block;
        if (commands && (b == 2 || b % 17 == 4)) {
            const char *value = b == 2 ? "0" : b % 2 ? "0.004" : "0.02";
            OK(avfilter_graph_send_command(graph, "trim", "stop_threshold", value, NULL, 0, 0));
            OK(avfilter_graph_send_command(graph, "trim", "start_threshold", value, NULL, 0, 0));
            OK(avfilter_graph_send_command(graph, "trim", "stop_mode",
                                           b % 2 ? "any" : "all", NULL, 0, 0));
        }
        frame->sample_rate = rate;
        frame->format = fmt;
        OK(av_channel_layout_copy(&frame->ch_layout, &layout));
        frame->nb_samples = n;
        frame->pts = i;
        frame->duration = n;
        OK(av_frame_get_buffer(frame, 0));
        memcpy(frame->data[0], (const uint8_t *)src + (size_t)i * stride, (size_t)n * stride);
        OK(av_buffersrc_add_frame(input, frame));
        drain(output, frame, &o, 0);
        i += n;
    }
    OK(av_buffersrc_close(input, samples, 0));
    drain(output, frame, &o, 1);
    av_frame_free(&frame);
    avfilter_graph_free(&graph);
    av_channel_layout_uninit(&layout);
    uint64_t elapsed = ns()-start;
    *written = o.used;
    memcpy(trace, asif_rms_counts, sizeof asif_rms_counts);
    return elapsed;
}
