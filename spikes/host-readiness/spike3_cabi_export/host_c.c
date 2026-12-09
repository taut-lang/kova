// Independent C host linking `libkova_probe.a` using the auto-generated `kova_probe.h`
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "kova_probe.h"

int main(void) {
    int64_t ver = kova_probe_abi_version();
    assert(ver == 100);

    int64_t h1 = kova_probe_compile_fn(7, 256);
    int64_t h2 = kova_probe_compile_fn(7, 256);
    assert(h1 == h2 && h1 != -1 && h1 != -2);

    // Invalid input guard check
    assert(kova_probe_compile_fn(1, 0) == -1);

    // Stress 10,000 repeated FFI calls for zero crashes / memory stability
    int64_t acc = 0;
    for (int64_t i = 0; i < 10000; i++) {
        acc ^= kova_probe_compile_fn(i, 64);
    }

    printf("Spike 3 [C Host]: PASS (ver=%lld, h(7,256)=%lld, 10k_calls_xor=%lld)\n",
           (long long)ver, (long long)h1, (long long)acc);
    return 0;
}
