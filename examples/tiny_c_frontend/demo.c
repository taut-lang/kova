// examples/tiny_c_frontend/demo.c — Non-Taut C Frontend Demo Compiled Directly by Kova!
int64_t fib_iter(int64_t n) {
    int64_t a = 0;
    int64_t b = 1;
    int64_t i = 0;
    while (i < n) {
        int64_t t = a + b;
        a = b;
        b = t;
        i = i + 1;
    }
    return a;
}

int64_t clamp_add(int64_t x, int64_t y) {
    int64_t s = x + y;
    if (s > 100) {
        return 100;
    } else {
        return s;
    }
}

int64_t main() {
    // fib_iter(10) = 55; clamp_add(55, 17) = 72
    int64_t f = fib_iter(10);
    return clamp_add(f, 17);
}
