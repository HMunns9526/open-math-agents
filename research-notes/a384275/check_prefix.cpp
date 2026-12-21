// Compile with c++ -O3 -std=c++17. Runs without network access.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

int main() {
    constexpr int limit = 150000000, last_index = 100000000;
    constexpr int small = 25000;
    std::vector<uint16_t> divisor(limit + 1);
    for (int p = 2; p * p <= limit; ++p) {
        if (divisor[p] != 0) continue;
        for (int j = p * p; j <= limit; j += p)
            if (divisor[j] == 0) divisor[j] = p;
    }
    for (int p = 5; p < 250; ++p) {
        if (divisor[p] || p == 7) continue;
        int next = p + 1;
        while (divisor[next]) ++next;
        if (2 * next >= 3 * p) throw std::runtime_error("small prime gap");
    }
    auto factors = [&](int value, auto visit) {
        while (value > 1) {
            int p = divisor[value] == 0 ? value : divisor[value];
            visit(p);
            do { value /= p; } while (value % p == 0);
        }
    };
    std::vector<bool> used(limit + 1), older(limit + 1);
    std::vector<int> cursor(limit / 2 + 1);
    std::vector<int> hits(small + 1);
    used[1] = used[2] = used[4] = older[2] = true;
    int previous = 4, even_seen_early = 1; // 4 appeared at index 3.
    for (int index = 4; index <= last_index; ++index) {
        int best = limit + 1;
        factors(previous, [&](int p) {
            int v = (p < int(cursor.size()) && cursor[p]) ? cursor[p] : p;
            while (v <= limit && used[v]) v += p;
            if (p < int(cursor.size())) cursor[p] = v;
            if (!older[p]) {
                for (; v < best && v <= limit; v += p) {
                    if (used[v]) continue;
                    bool eligible = false;
                    factors(v, [&](int q) { if (older[q]) eligible = true; });
                    if (eligible) break;
                }
            }
            best = std::min(v, best);
        });
        if (best > limit) throw std::runtime_error("increase sieve bound");
        if ((index == 5 && best != 8) || (index == 14 && best != 16))
            throw std::runtime_error("exceptional fresh-prime step");
        if ((best == index) != (index == 9))
            throw std::runtime_error("unexpected fixed-point result");
        factors(best, [&](int p) {
            if (p < 3 || p > small) return;
            ++hits[p];
            if (hits[p] == 1 && best != 2*p)
                throw std::runtime_error("unexpected first multiple");
            if (p >= 5 && hits[p] == 2 && (best != 3*p || previous % 3 != 0))
                throw std::runtime_error("unexpected second multiple");
        });
        if (best % 2 == 0 && best <= last_index) {
            if (index >= best) throw std::runtime_error("even value was late");
            ++even_seen_early;
        }
        factors(previous, [&](int p) { older[p] = true; });
        used[best] = true;
        previous = best;
    }
    if (even_seen_early != last_index / 2 - 1)
        throw std::runtime_error("missing even value");
    int first = 0, second = 0;
    for (int p = 3; p <= small; ++p) {
        if (divisor[p]) continue;
        if (hits[p] < 2) throw std::runtime_error("incomplete prefix");
        ++first;
        if (p >= 5) ++second;
    }
    std::cout << "First multiples checked: " << first << "\nSecond multiples checked: "
              << second << "\nEven values 4 through 100000000 occurring early: " << even_seen_early << '\n';
}
