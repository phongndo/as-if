/* One bad speculative round, then two ordinary greedy steps. The
 * reader starts with only the trimmed snapshot and the next ID. */
#ifndef AS_IF_REJECTED_H
#define AS_IF_REJECTED_H

static void output_state(struct snapshot kv) {
    emit(kv.p, kv.n);
    free(kv.p);
}

static int rejection(struct session writer, struct session reader, float *scores, int cpu) {
    for (;;) {
        uint32_t h[3];
        size_t got = fread(h, 1, sizeof h, stdin);
        if (!got && feof(stdin)) return 0;
        if (got != sizeof h || !supported(h[0]) || !h[1] || h[1] > limit ||
            h[2] == 216 || h[2] >= width) return 2;
        int mode = h[0], n = h[1];
        llama_token t[limit+1] = {83};  /* raw "c" */
        llama_memory_clear(writer.memory, true);
        process(writer, 'S', t, 0, 1, 1, scores);
        t[1] = top(scores);
        if (t[1] != 28) abort();
        for (int i = 2; i <= n; ++i) t[i] = h[2];
        emit(h, sizeof h);
        emit(scores, row);
        output_state(save(writer, 1));
        process(writer, mode, t, 1, n, 1, scores);
        emit(scores, n*row);
        output_state(save(writer, n+1));
        t[2] = top(scores);
        if (t[2] != 216 || (n > 1 && (unsigned)t[2] == h[2])) abort();
        if (n > 1 && !llama_memory_seq_rm(writer.memory, 0, 2, -1)) abort();
        struct snapshot trimmed = save(writer, 2);
        restore(reader, trimmed, 2);
        output_state(trimmed);

        for (int i = 2; i <= 3; ++i) {
            process(writer, 'S', t, i, 1, 1, scores);
            process(reader, 'S', t, i, 1, 1, scores+width);
            if (memcmp(scores, scores+width, row)) abort();
            emit(scores, row);
            if (i == 2) {
                t[3] = top(scores);
                if (t[3] != 33 && t[3] != 34) abort();
            }
            struct snapshot a = save(writer, i+1), b = save(reader, i+1);
            equal(a, b);
            output_state(a);
            free(b.p);
        }
        emit(t, 4*sizeof *t);
        if (fflush(stdout)) abort();
        (void)runnable_wait(cpu);
    }
}

#endif
