// Link to the actual scalar --all driver with GNU ld --wrap. No workers
// run. A missing worker or join must prevent a successful sweep report.
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

int __wrap_pthread_create(pthread_t *t, const pthread_attr_t *attr,
                          void *(*worker)(void *), void *arg) {
  (void)attr;
  (void)worker;
  (void)arg;
  *t = (pthread_t)0;
  if (getenv("TEST_FAILED_JOIN"))
    return 0;
  fputs("injected create failure\n", stderr);
  return EAGAIN;
}

int __wrap_pthread_join(pthread_t t, void **result) {
  (void)t;
  (void)result;
  fputs("injected join failure\n", stderr);
  return ESRCH;
}

// The old driver unconditionally ran an unrelated timer after --all.
int __wrap_clock_gettime(clockid_t id, struct timespec *t) {
  (void)id;
  *t = (struct timespec){0};
  return 0;
}
