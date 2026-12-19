/* Teacher-forced requests on the same model and thread pool as the
 * generation driver. Each packet names one prefix and a sequence of
 * equal, external continuation IDs. Copy requested rows on the clock.
 * Save the serialized sequence after the clock, on every repetition. */
static void teacher_loop(struct context s) {
    float *out = malloc(capacity*stride);
    if (!out) abort();
    for (;;) {
        uint32_t h[4];
        size_t bytes = fread(h, 1, sizeof h, stdin);
        if (!bytes && feof(stdin)) break;
#ifdef AS_IF_DISPATCH
        if (bytes != sizeof h || !h[0] || h[0] > 127 || !strchr("S02UVRW", h[0]) ||
#else
        if (bytes != sizeof h || !h[0] || h[0] > 127 || !strchr("S02UVR", h[0]) ||
#endif
            h[1] > 1 || !h[2] || h[2] > batch_max || h[3] > batch_max) exit(2);
        int policy = h[0], all = h[1], prefix = h[2], steps = h[3];
        int rows = (all ? prefix : 1)+steps;
        llama_token t[capacity];
        read_bytes(t, (prefix+steps)*sizeof *t);
        for (int i = 0; i < prefix+steps; ++i) if ((unsigned)t[i] >= vocab) exit(2);
        struct sample before, after;
        llama_memory_clear(s.mem, true);
        pool_sample(&before);
        uint64_t start = ns();
        if (policy == 'S') {
            for (int i = 0; i < prefix; ++i) {
                const float *v = evaluate(s, 'S', t+i, i, 1, true);
                if (all || i+1 == prefix) memcpy(out+(all ? i*vocab : 0), v, stride);
            }
        } else {
            const float *v = evaluate(s, policy, t, 0, prefix, all);
            memcpy(out, v, (all ? prefix : 1)*stride);
        }
        for (int i = 0; i < steps; ++i) {
            const float *v = evaluate(s, policy, t+prefix+i, prefix+i, 1, true);
            memcpy(out+(rows-steps+i)*vocab, v, stride);
        }
        uint64_t stop = ns(), elapsed = stop-start;
        pool_sample(&after);
        if (stop <= start) abort();
        check_finite(out, rows);
        positions(s, prefix+steps);
        struct state kv = snapshot(s);
        if (kv.size != 752u + 23052u*(prefix+steps)) abort();
        emit(h, sizeof h);
        emit(t, (prefix+steps)*sizeof *t);
        emit(&elapsed, sizeof elapsed);
        pool_write(&before, &after);
        emit(out, rows*stride);
        emit(kv.bytes, kv.size);
        if (fflush(stdout)) abort();
        free(kv.bytes);
    }
    free(out);
}
