#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>

// Lengths in millionths of the minimum separation, angles in millidegrees.
namespace packing37 {
using i64 = std::int64_t;
using wide = __int128_t;
constexpr int one = 1'000'000, turn = 360'000;
constexpr int wall = 2'879'390, cap = 2'532'100, split = 1'969'620;
constexpr int low = 1'152'000, high = 1'800'000;
constexpr i64 scale = 1'000'000'000'000'000;

inline void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

// A lower bound for cos(angle). Start with 1-x^2/2 at x = angle / 4096.
// Truncation is downward, including when the resulting cosine is negative.
inline i64 cosine_floor(int angle) {
    constexpr i64 pi_up = 3'141'592'653'589'794;
    constexpr int divisor = 180'000 * 4096;
    wide x = (wide(angle) * pi_up + divisor - 1) / divisor;
    wide y = scale - (x * x + 2 * scale - 1) / (2 * scale);
    for (int k = 0; k < 12; ++k) {
        if (y < 0) return -scale;
        y = 2 * y * y / scale - scale;
    }
    return i64(y);
}

inline const auto cos_lower = [] {
    std::vector<i64> table(turn / 2 + 1);
    for (int i = 0; i <= turn / 2; ++i) table[i] = cosine_floor(i);
    return table;
}();

inline wide square(int x) { return wide(x) * x; }

inline int gap(int x, int y) {
    if (x + y < one) return turn;  // Only repeated visits to the same point are possible.
    if (x - y >= one || y - x >= one) return 0;
    const wide a = (square(x) + square(y) - square(one)) * scale;
    const wide b = wide(2) * x * y;
    int lo = 0, hi = turn / 2 + 1;
    while (hi - lo > 1) {
        int mid = (lo + hi) / 2;
        if (a <= b * cos_lower[mid]) lo = mid;
        else hi = mid;
    }
    return lo;
}

struct Band {
    int left, right;
    int at(int i, int n) const { return left + int(i64(right - left) * i / n); }
    Band part(int i, int n) const { return {at(i, n), at(i + 1, n)}; }
};

inline int gap(Band x, Band y) {
    return std::min({gap(x.left, y.left), gap(x.left, y.right),
                     gap(x.right, y.left), gap(x.right, y.right)});
}

// The charge is zero below 'split' in the relaxation. Above it use the
// outer angle bound at the rational, slightly enlarged wall.
inline int charge(int x, int price) {
    if (x < split) return 0;
    return price * std::clamp(gap(wall, x) - 10'000, 0, 10'000) / 10'000;
}

using Bands = std::vector<Band>;
inline void append(Bands& bins, int l, int r, int count) {
    require(l > 0 && r > l && count > 0 && count <= r - l, "bad radial partition");
    for (int k = 0; k < count; ++k) bins.push_back(Band{l, r}.part(k, count));
}

inline void upper_bins(Bands& bins, int n) {
    // The particular spacing only affects how sharp the bounds are.
    int l = split;
    for (int i = 1; i <= n; ++i) {
        int r = split + int(i64(cap - split) * i * (4 * i + n) / (5 * n * n));
        append(bins, l, r, 1);
        l = r;
    }
    require(l == cap, "uncovered outer radius");
}

constexpr int max_bins = 128;
using Row = std::array<int, max_bins>;
struct Table {
    int n;
    Row cost{};
    std::array<Row, max_bins> edge{};

    Table(const Bands& bins, int price, int central = 0) : n(int(bins.size())) {
        require(n > 0 && bins.size() <= max_bins && price > 0 && price <= 30'000, "bad table");
        struct Piece { Band radii; int fee; };
        std::vector<std::vector<Piece>> pieces(n);
        for (int i = 0; i < n; ++i) {
            int parts = bins[i].right > split ? 32 : 1;
            for (int k = 0; k < parts; ++k) {
                Band p = bins[i].part(k, parts);
                int fee = charge(p.left, price) + (p.right <= 300'000 ? central : 0);
                pieces[i].push_back({p, fee});
            }
            cost[i] = pieces[i].front().fee;
            for (auto a : pieces[i]) cost[i] = std::min(cost[i], a.fee);
            for (int j = 0; j <= i; ++j) {
                int best = 2 * turn;
                for (auto a : pieces[i]) for (auto b : pieces[j]) {
                    int value = gap(a.radii, b.radii) + (a.fee + b.fee) / 2;
                    best = std::min(best, value);
                }
                edge[i][j] = edge[j][i] = best;
            }
        }
    }
};
} // namespace packing37
