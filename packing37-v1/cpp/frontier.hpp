#pragma once

#include "angles.hpp"
#include <climits>
#include <utility>

namespace packing37 {
using Frontier = std::vector<Row>;

// A vector is a lower bound on the next possible time for every radius bin.
// Keeping a smaller vector in place of a larger one relaxes all continuations.
class Sweep {
    const Table& table;
    int n, letters;
    std::array<int, 8> probes;
    Frontier frontier;

    bool below(const Row& a, const Row& b) const {
        for (int i : probes) if (a[i] > b[i]) return false;
        for (int i = 0; i < n; ++i) if (a[i] > b[i]) return false;
        return true;
    }

public:
    Sweep(const Table& t, const Bands& bins, bool anchored) :
        table(t), n(t.n), letters(n - int(anchored)) {
        int p = 0;
        for (int r : {0, 1'000'000, split, 1'500'000, cap, 1'200'000, 1'720'000, 850'000}) {
            int j = 0;
            while (j + 1 < letters && bins[j].right <= r) ++j;
            probes[p++] = j;
        }
        if (anchored) {
            frontier.push_back(table.edge[letters]);
            frontier.back()[letters] = 0;
        } else {
            frontier.assign(table.edge.begin(), table.edge.begin() + letters);
        }
    }

    void start_cycle(int mean) {
        for (auto& x : frontier) for (int k = 0; k < n; ++k) x[k] -= mean;
    }

    bool empty() const { return frontier.empty(); }
    int finish() const {
        int bound = INT_MAX;
        for (const Row& row : frontier) bound = std::min(bound, row[letters]);
        return bound;
    }

    void advance(int mean = 0) {
        Frontier out, minimal;
        std::vector<std::pair<int, std::size_t>> queue;
        for (int j = 0; j < letters; ++j) {
            queue.clear();
            minimal.clear();
            for (std::size_t id = 0; id < frontier.size(); ++id) {
                int start = frontier[id][j];
                if (!mean || start <= 0) queue.emplace_back(start, id);
            }
            std::sort(queue.begin(), queue.end());
            int cutoff = INT_MAX;
            for (auto [start, id] : queue) {
                if (start >= cutoff) break;
                const Row& old = frontier[id];
                Row x{};
                int excess = 0;
                for (int k = 0; k < n; ++k) {
                    int direct = start + table.edge[j][k];
                    int skip = old[k] + table.cost[j];
                    x[k] = std::max(direct, skip) - mean;
                    excess = std::max(excess, skip - direct);
                }
                // Beyond cutoff, even the direct term alone dominates x.
                cutoff = std::min(cutoff, start + excess);
                bool keep = true;
                for (std::size_t h = 0; h < minimal.size();) {
                    Row& y = minimal[h];
                    if (below(y, x)) { keep = false; break; }
                    if (x[j] == y[j] && below(x, y)) {
                        y = minimal.back();
                        minimal.pop_back();
                    } else {
                        ++h;
                    }
                }
                if (keep) minimal.push_back(x);
            }
            out.insert(out.end(), minimal.begin(), minimal.end());
        }
        frontier.swap(out);
    }
};
} // namespace packing37
