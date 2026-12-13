// g++ -O3 -std=c++17 check.cpp -o /tmp/check37 && /tmp/check37
#include "frontier.hpp"
#include <iostream>
#include <string>

namespace packing37 {
void coverage(const Bands& bins, int left, int gap_start, int gap_end) {
    require(!bins.empty() && bins.front().left == left && bins.back().right == cap,
            "missing endpoint");
    for (std::size_t i = 1; i < bins.size(); ++i) {
        int a = bins[i-1].right, b = bins[i].left;
        require(a == b || (a == gap_start && b == gap_end), "unexpected gap");
    }
}

void cycle(Band core, int a, int upper, int bonus, int price, int mean,
           int min_count, int free_count) {
    Bands bins;
    if (bonus) {
        require(core.right <= 300'000, "invalid central fee interval");
        append(bins, core.left, core.right, a / 4);
        append(bins, one - core.right, 950'000, a / 3);
    } else {
        if (core.left < 500'000) append(bins, core.left, 500'000, a / 3);
        int l = std::max(500'000, core.left);
        append(bins, l, 950'000, (3 * (950'000 - l) * a + 1'999'999) / 2'000'000);
    }
    append(bins, 950'000, 1'080'000, a / 3);
    append(bins, 1'080'000, 1'462'000, a / 2);
    append(bins, 1'462'000, 1'780'000, a / 3);
    append(bins, 1'780'000, split, a / 4);
    upper_bins(bins, upper);
    coverage(bins, core.left, core.right, one - core.right);
    require(mean > price && min_count * mean >= turn + bonus + (min_count - free_count) * price,
            "insufficient mean");
    const Table t(bins, price, bonus);
    Sweep sweep(t, bins, false);
    sweep.start_cycle(mean);
    for (int d = 2; d <= 160; ++d) {
        sweep.advance(mean);
        if (sweep.empty()) {
            std::cout << "cycle " << core.left << " bins=" << t.n << " empty at " << d << std::endl;
            return;
        }
    }
    throw std::runtime_error("surviving cycle prefixes: " + std::to_string(core.left));
}

void boundaries() {
    // cos(20 deg) <= -cos_lower[160 deg], hence 2*wall*sin(10 deg)>1.
    require(2 * square(wall) * (scale + cos_lower[160'000]) > square(one) * scale, "wall");
    require(i64(wall - cap) * wall < i64(one) * one, "cap");
    require(gap({split, cap}, {split, cap}) >= 20'000, "overlapping charge arcs");
    require(7 * gap({850'000, low}, {850'000, low}) > turn, "low annulus");
    Bands bins;
    append(bins, high, split, 5);
    upper_bins(bins, 28);
    coverage(bins, high, 0, 0);
    const int price = 22'300;
    const Table t(bins, price);
    int d = turn;
    for (int i = 0; i < t.n; ++i) for (int j = 0; j <= i; ++j) d = std::min(d, t.edge[i][j]);
    std::cout << "upper annulus weighted separation " << d << std::endl;
    require(13 * d > turn + price && d > price, "upper annulus");
}

// Place the minimum radius above 'low' at the seam. The other radii avoid
// the gap (low, anchor.left). The final entry is a target, not a letter.
void anchor(Band anchor, int price, int a, int upper, bool inner, std::vector<int> cuts) {
    Bands bins;
    append(bins, 850'000, 950'000, (3 * a + 19) / 20);
    append(bins, 950'000, 1'080'000, a / 3);
    append(bins, 1'080'000, low, a / 6);
    int lows = int(bins.size());
    append(bins, anchor.left, high, (i64(high - anchor.left) * a * 14 + 9'999'999) / 10'000'000);
    append(bins, high, split, a / 4);
    int uppers = int(bins.size());
    upper_bins(bins, upper);
    coverage(bins, 850'000, low, anchor.left);
    require(cuts.size() >= 2 && cuts.front() == 0 && std::is_sorted(cuts.begin(), cuts.end()),
            "invalid seam cover");
    bins.push_back(anchor);
    Table t(bins, price);
    const int end = t.n - 1;
    Row base = t.edge[end], u{};
    int first = inner ? 0 : uppers, last = inner ? lows : end;
    for (int i = first; i < last; ++i) {
        int r = bins[i].right;
        u[i] = inner ? std::min({34'000, 62'600 - 33 * r / 1000, 74'000 - 45 * r / 1000}) : 10'500;
        for (int j = first; j <= i; ++j) {
            int limit = gap(bins[i], bins[j]);
            u[i] = std::min(u[i], j == i ? limit / 2 : limit - u[j]);
        }
        require(u[i] >= 0 && u[i] <= cuts.back(), "invalid seam width");
    }
    int tight = turn;
    for (std::size_t z = 1; z < cuts.size(); ++z) {
        for (int i = first; i < last; ++i) {
            int h = u[i] + t.cost[i] / 2;
            t.edge[end][i] = std::max(base[i], h + cuts[z-1]);
            t.edge[i][end] = std::max(base[i], h - cuts[z]);
        }
        Sweep sweep(t, bins, true);
        for (int d = 1; d <= 19; ++d) {
            sweep.advance();
            if (d < 18) continue;
            require(!sweep.empty(), "missing path");
            int slack = sweep.finish() - turn - (d - 17) * price;
            if (slack <= 0) {
                std::cerr << "anchor=" << anchor.left << ':' << anchor.right
                          << " cut=" << cuts[z-1] << ':' << cuts[z]
                          << " k=" << d+1 << " slack=" << slack << '\n';
                throw std::runtime_error("anchor bound not strict");
            }
            tight = std::min(tight, slack);
        }
    }
    std::cout << "anchor " << anchor.left << ':' << anchor.right
              << " bins=" << t.n << " slack=" << tight << std::endl;
}

void anchors() {
    for (int x = low; x < high; ) {
        int y = std::min(high, x + (x < 1'600'000 ? 24'000 : 20'000));
        if (x == 1'368'000)
            anchor({x, y}, 17'600, 24, 27, false, {0, 5'500, 10'500});
        else if (x < 1'600'000)
            anchor({x, y}, 18'400, 21, 23, false, {0, 5'500, 10'500});
        else
            anchor({x, y}, 19'300, 24, 26, true, {0, 4'000, 8'000, 12'000, 17'000, 24'000, 34'000});
        x = y;
    }
}
} // namespace packing37

int main() {
    using namespace packing37;
    try {
        boundaries();
        cycle({300'000, cap}, 18, 19, 0, 18'800, 18'940, 20, 19);
        cycle({200'000, 300'000}, 18, 19, 10'000, 17'800, 19'390, 20, 19);
        cycle({150'000, 200'000}, 18, 19, 10'000, 17'800, 19'390, 20, 19);
        cycle({850'000, cap}, 27, 31, 0, 16'950, 19'570, 21, 18);
        anchors();
        std::cout << "Verified: 37 centers require at least 18 in the outer shell.\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
