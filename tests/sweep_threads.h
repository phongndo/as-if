// A missing worker must never contribute a zero-initialized error count
// to a successful sweep. These helpers are for standalone test drivers.
#ifndef ASIF_TEST_SWEEP_THREADS_H
#define ASIF_TEST_SWEEP_THREADS_H

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

static inline void sweep_start(pthread_t *thread, void *(*worker)(void *),
                               void *argument) {
    int rc = pthread_create(thread, NULL, worker, argument);
    if (rc) {
        fprintf(stderr, "Incomplete sweep (pthread_create returned %d)\n", rc);
        exit(EXIT_FAILURE);
    }
}

static inline void sweep_join(pthread_t thread) {
    void *result = NULL;
    int rc = pthread_join(thread, &result);
    if (rc || result == PTHREAD_CANCELED) {
        fprintf(stderr, "Incomplete sweep (pthread_join returned %d, canceled=%d)\n",
                rc, !rc && result == PTHREAD_CANCELED);
        exit(EXIT_FAILURE);
    }
}

#endif
