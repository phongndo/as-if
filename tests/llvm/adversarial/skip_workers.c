/* Fault injection for the native drivers. Simulate a successful launch
 * and join without ever invoking a worker. No concurrency needed. */
#include <pthread.h>
#include <stdio.h>

static unsigned starts, joins;
int __wrap_pthread_create(pthread_t *t, const pthread_attr_t *attr,
                          void *(*entry)(void *), void *arg) {
    (void)attr; (void)entry; (void)arg;
    *t = pthread_self();
    ++starts;
    return 0;
}
int __wrap_pthread_join(pthread_t t, void **value) {
    (void)t;
    if (value)
        *value = NULL;
    ++joins;
    return 0;
}
__attribute__((destructor)) static void report(void) {
    fprintf(stderr, "fault injection starts=%u joins=%u executed=0\n", starts, joins);
}
