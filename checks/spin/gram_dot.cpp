// Optional acceleration for producing proof data. The kernel checks the output.
// A Gram entry in [-2^71,2^71) is split into a low 56-bit part and a signed
// 16-bit high part. With at most 8192 entries each sum fits in a signed 128-bit
// integer. The caller combines the three sums using unbounded integers.
#include <cstdint>

struct Pair {
    int64_t lo;
    int64_t hi;
};

extern "C" void gram_dot(const Pair *a, const Pair *b, unsigned n, uint64_t *output) {
    __int128 lo = 0, mid = 0, hi = 0;
    for (unsigned k = 0; k < n; ++k) {
        const auto x = a[k], y = b[k];
        lo += static_cast<__int128>(x.lo) * y.lo;
        mid += static_cast<__int128>(x.lo) * y.hi + static_cast<__int128>(x.hi) * y.lo;
        hi += static_cast<__int128>(x.hi) * y.hi;
    }
    auto store = [&](unsigned i, __int128 v) {
        output[i] = static_cast<uint64_t>(v);
        output[i+1] = static_cast<uint64_t>(static_cast<unsigned __int128>(v) >> 64);
    };
    store(0, lo);
    store(2, mid);
    store(4, hi);
}
