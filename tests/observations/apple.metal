// Appended only to the unmodified math core. The Flash comparator is
// compiled from asif_llm.metal by itself. No answer data goes to the GPU.
kernel void observation_row(device const uint *input [[buffer(0)]],
                            device uint *output [[buffer(1)]],
                            constant uint &builtin_exp [[buffer(2)]],
                            uint id [[thread_position_in_grid]]) {
    device const uint *x = input + 16 * id;
    device uint *y = output + 70 * id;
    float peak = as_type<float>(x[0]);
    for (uint i = 1; i < 16; ++i) {
        float v = as_type<float>(x[i]);
        if (v > peak) peak = v;
    }
    y[0] = id;
    y[1] = as_type<uint>(peak);
    float w[16], s[16];
    for (uint i = 0; i < 16; ++i) {
        float z = as_type<float>(x[i]) - peak;
        w[i] = builtin_exp ? exp(z) : as_if_expf_cr(z);
        s[i] = w[i];
        y[2+i] = as_type<uint>(z);
        y[18+i] = as_type<uint>(w[i]);
    }
    // Same index pairs and association as tree16_sum_tg, in one thread.
    for (uint step = 8; step; step >>= 1)
        for (uint i = 0; i < step; ++i)
            s[i] = s[i] + s[i+step];
    float d = s[0];
    float r = precise::divide(1.0f, d);
    y[34] = as_type<uint>(d);
    y[35] = as_type<uint>(r);
    uint first = 0, other = 0;
    float best = -1.0f, second = -1.0f;
    for (uint i = 0; i < 16; ++i) {
        float p = precise::divide(w[i], d), q = w[i] * r;
        y[36+i] = as_type<uint>(p);
        y[52+i] = as_type<uint>(q);
        if (p > best) { best = p; first = i; }
        if (q > second) { second = q; other = i; }
    }
    y[68] = first;
    y[69] = other;
}

kernel void observation_divide(device const uint *input [[buffer(0)]],
                               device uint4 *output [[buffer(1)]],
                               uint id [[thread_position_in_grid]]) {
    float d = as_type<float>(input[id]);
    float w = as_type<float>(0x3f7fffffu);
    float r = precise::divide(1.0f, d);
    float p = precise::divide(w, d);
    output[id] = uint4(input[id], as_type<uint>(r), as_type<uint>(p), as_type<uint>(w*r));
}
