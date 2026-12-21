// Compile with c++ -O3 -std=c++17 check_windows.cpp -o check_windows
// Run without arguments. All bounds and certificate tests use integer arithmetic.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

class CountingSet {
    int size;
    std::vector<uint64_t> words;
    std::vector<int> prefix;

    int count_below(int n) const {
        n = std::clamp(n, 0, size);
        int word = n / 64, remainder = n % 64;
        uint64_t mask = (uint64_t(1) << remainder) - 1;
        return prefix[word] + (remainder ? __builtin_popcountll(words[word] & mask) : 0);
    }

public:
    explicit CountingSet(int n) : size(n), words((n + 63) / 64, ~uint64_t(0)),
                                  prefix(words.size() + 1) {}
    void remove(int n) { words[n / 64] &= ~(uint64_t(1) << (n % 64)); }
    void prepare() {
        for (size_t i = 0; i < words.size(); ++i)
            prefix[i + 1] = prefix[i] + __builtin_popcountll(words[i]);
    }
    int count(int first, int last) const {
        return first > last ? 0 : count_below(last + 1) - count_below(first);
    }
};

std::vector<int> primes_through(int n) {
    std::vector<bool> prime(n + 1, true);
    for (int p = 2; int64_t(p) * p <= n; ++p)
        if (prime[p])
            for (int k = p * p; k <= n; k += p) prime[k] = false;
    std::vector<int> result;
    for (int p = 2; p <= n; ++p) if (prime[p]) result.push_back(p);
    return result;
}

struct Certificate {
    const CountingSet &smooth, &rough;
    int64_t tested = 0;

    void check(int a, int b, int c, int d) {
        // Real x in [a,b], H in [c,d]. Use a subset of (x-H,x) and a
        // superset of (2x-35H/6,2x-10H/3] for the two respective counts.
        ++tested;
        int guaranteed = smooth.count(b - c + 1, a - 1);
        int possible = rough.count(2 * a - (35LL * d + 5) / 6,
                                   2 * b - 10LL * c / 3);
        if (guaranteed > possible) return;
        if (b - a <= 1 && d - c <= 1) {
            std::cerr << "Unresolved rectangle " << a << ' ' << b << ' '
                      << c << ' ' << d << '\n';
            throw std::runtime_error("certificate failed");
        }
        if (b - a >= d - c && b - a > 1) {
            int mid = (a + b) / 2;
            check(a, mid, c, d);
            check(mid, b, c, d);
        } else {
            int mid = (c + d) / 2;
            check(a, b, c, mid);
            check(a, b, mid, d);
        }
    }
};

int main() {
    constexpr int limit = 170000000;
    auto primes = primes_through(limit);
    int64_t total = 0;
    for (int lo = 900; lo < limit; ) {
        int hi = std::min(limit, lo + lo / 8);
        int q = std::max(31622, 2 * lo / 17) / 67;
        CountingSet smooth(hi + 1), rough(2 * hi + 1);
        smooth.remove(0);
        rough.remove(0);
        for (int p : primes) {
            if (p > hi) break;
            if (p < q) {
                for (int n = p; n <= 2 * hi; n += p) rough.remove(n);
            } else {
                for (int n = p; n <= hi; n += p) smooth.remove(n);
            }
        }
        smooth.prepare();
        rough.prepare();
        Certificate certificate{smooth, rough};
        for (int c = std::max(210, lo / 125); 5LL * c <= 3LL * hi; ) {
            int width = std::max(1, c / 16);
            int d = c + width;
            for (int a = lo; a < hi; a += width) {
                int b = std::min(hi, a + width);
                if (5LL * c <= 3LL * b) certificate.check(a, b, c, d);
            }
            c = d;
        }
        total += certificate.tested;
        lo = hi;
    }
    std::cout << "Covered x from 900 through " << limit << ", tested "
              << total << " rectangles\n";
}
