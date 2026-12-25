// A signed overflow, which C leaves undefined. `make build/undefined-seen` fails if a compiler of ours does not stop there.
#include <limits.h>

int main(int argc, char ** argv) {
    (void) argv;
    volatile int big = INT_MAX;
    return big + argc == 1;
}
