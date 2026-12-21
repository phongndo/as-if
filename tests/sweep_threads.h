// A zero pthread status alone does not show that the worker returned.
// A slot stays alive through the matching join. Its address serves as
// a completion token tied to that launch. The driver must additionally
// check how much work the worker performed.
#ifndef ASIF_TEST_SWEEP_THREADS_H
#define ASIF_TEST_SWEEP_THREADS_H

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    pthread_t thread;
    void *(*run)(void *);
    void *argument;
    int complete;
} SweepThread;

static inline void *sweep_entry(void *opaque) {
    SweepThread *slot = (SweepThread *)opaque;
    if (slot->run(slot->argument) != NULL)
        return NULL;
    slot->complete = 1;
    return slot;
}

static inline void sweep_start(SweepThread *slot, void *(*worker)(void *), void *argument) {
    slot->run = worker;
    slot->argument = argument;
    slot->complete = 0;
    int rc = pthread_create(&slot->thread, NULL, sweep_entry, slot);
    if (rc) {
        fprintf(stderr, "Incomplete sweep (pthread_create returned %d)\n", rc);
        exit(EXIT_FAILURE);
    }
}

static inline void sweep_join(SweepThread *slot) {
    void *result = NULL;
    int rc = pthread_join(slot->thread, &result);
    if (rc || result == PTHREAD_CANCELED) {
        fprintf(stderr, "Incomplete sweep (pthread_join returned %d, canceled=%d)\n",
                rc, !rc && result == PTHREAD_CANCELED);
        exit(EXIT_FAILURE);
    }
    if (result != slot || slot->complete != 1) {
        fputs("Incomplete sweep (missing worker completion)\n", stderr);
        exit(EXIT_FAILURE);
    }
    slot->complete = 0;
}
#endif
