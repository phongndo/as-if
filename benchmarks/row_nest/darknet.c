// Times the character network of an unchanged Darknet, as `darknet rnn generate` runs it.
// The weights are random. The running statistics are mean 0 and variance 1, so values stay finite.
#include <fcntl.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>

#include "../clock.h"
#include "darknet.h"

static network *net;
static float *input, *saved;
static int state_size;

static void normal(layer *l) {
    for (int i = 0; i < l->outputs; i++) l->rolling_variance[i] = 1;
}

static void each(int save) {
    float *p = saved;
    for (int i = 0; i < net->n; i++) {
        layer *l = net->layers + i;
        if (l->type != RNN) continue;
        memcpy(save ? p : l->state, save ? l->state : p, 4u * (size_t)l->outputs);
        p += l->outputs;
    }
}

// Returns the number of words in the output: the last prediction and all states.
int nest_open(char *path, int before, int count, int all) {
    (void)count, (void)all;
    srand(1);
    state_size = 0;
    // Darknet lists its layers on stderr.
    int quiet = open("/dev/null", O_WRONLY), old = dup(2);
    dup2(quiet, 2);
    net = load_network(path, 0, 0);
    dup2(old, 2), close(old), close(quiet);
    set_batch_network(net, 1);
    for (int i = 0; i < net->n; i++) {
        layer *l = net->layers + i;
        if (l->type != RNN) continue;
        normal(l->input_layer), normal(l->self_layer), normal(l->output_layer);
        state_size += l->outputs;
    }
    input = calloc((size_t)net->inputs, 4);
    saved = calloc((size_t)state_size, 4);
    for (int i = 0; i < before; i++) {
        input[32 + i % 95] = 1;
        network_predict(net, input);
        input[32 + i % 95] = 0;
    }
    each(1);
    return net->outputs + state_size;
}

void nest_close(void) { free_network(net), free(input), free(saved); }

uint64_t nest_run(void *out, int count, int all, uint64_t reps) {
    (void)all;
    uint64_t begin = ns();
    for (uint64_t r = 0; r < reps; r++) {
        each(0);
        for (int i = 0; i < count; i++) {
            int c = 97 + i % 26;
            input[c] = 1;
            float *p = network_predict(net, input);
            input[c] = 0;
            memcpy(out, p, 4u * (size_t)net->outputs);
        }
        float *p = (float *)out + net->outputs;
        for (int i = 0; i < net->n; i++) {
            if (net->layers[i].type != RNN) continue;
            memcpy(p, net->layers[i].state, 4u * (size_t)net->layers[i].outputs);
            p += net->layers[i].outputs;
        }
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    return ns() - begin;
}
